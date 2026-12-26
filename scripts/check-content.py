#!/usr/bin/env python3
"""Check rendered math, chapter navigation, and local links without a browser."""
from html.parser import HTMLParser
import argparse
from pathlib import Path
from public_files import is_public
import json
import re
import subprocess
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--explanation', type=Path, help='Also check a proposed, rendered explanation before acceptance')
parser.add_argument('--index', type=Path, help='Alternate docs/index.json to validate against')
parser.add_argument('--doc', action='append', default=[], help='Override a rendered book chapter as SOURCE=HTML')
args = parser.parse_args()

def label(path):
    return str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else path.name

class Content(HTMLParser):
    def __init__(self, path):
        super().__init__(); self.path=path; self.math=[]; self.links=[]; self.ids=set(); self.current=None
    def handle_starttag(self,tag,attrs):
        a=dict(attrs)
        if 'data-math' in a: self.current=[]
        if tag=='a': self.links.append(a.get('href',''))
        if 'id' in a: self.ids.add(a['id'])
    def handle_endtag(self,tag):
        if self.current is not None and tag in ('span','div'):
            self.math.append({'file':label(self.path), 'tex':''.join(self.current)})
            self.current=None
    def handle_data(self,text):
        if self.current is not None: self.current.append(text)

index=json.loads((args.index or (ROOT/'docs/index.json')).read_text())
pages={p['id']:p for p in index['pages']}
doc_overrides={}
for spec in args.doc:
    source, sep, html_path = spec.partition('=')
    if not sep:
        raise SystemExit(f'Invalid --doc argument (expected SOURCE=HTML): {spec}')
    doc_overrides[source] = Path(html_path).resolve()

page_files = {}
overridden_targets = set()
for p in index['pages']:
    default_target = (ROOT / p['content']).resolve()
    if p['source'] in doc_overrides:
        page_files[p['id']] = doc_overrides[p['source']]
        overridden_targets.add(default_target)
    else:
        page_files[p['id']] = default_target
if index.get('overview', {}).get('source') in doc_overrides:
    overridden_targets.add((ROOT / index['overview']['content']).resolve())

files = [p.resolve() for p in (ROOT/'assets/atlas').glob('*/*.html')]
files += [p.resolve() for p in (ROOT/'docs').glob('*.html') if p.resolve() not in overridden_targets]
files += [(ROOT/'index.html').resolve()]
for html_path in doc_overrides.values():
    if html_path not in files:
        files.append(html_path)
if args.explanation:
    files.append(args.explanation.resolve())

REPOSITORY='https://github.com/hodge-computer/sextics/blob/main/'
shown={p['source']:page_files[p['id']] for p in index['pages']}
book_routes={p['source']:'#technical-information/'+p['id'] for p in index['pages']}
if index.get('overview'):
    overview=index['overview']
    shown[overview['source']]=doc_overrides.get(overview['source'], (ROOT/overview['content']).resolve())
    book_routes[overview['source']]='#technical-information'
for source, html_path in doc_overrides.items():
    shown[source] = html_path
for kind in ('solution', 'why'):
    shown.update({f'data/{s.parent.name}/{kind}.md':s.resolve() for s in (ROOT/'assets/atlas').glob(f'*/{kind}.html')})
contents={}
for p in files:
    c=Content(p);c.feed(p.read_text());contents[p]=c
errors=[];math=[];route_links=[]

def check_anchor(origin, target, anchor, destination):
    if anchor and target in contents and anchor not in contents[target].ids:
        errors.append(f'{label(origin)}: missing heading #{anchor} in {destination}')

for p,c in contents.items():
    math.extend(c.math)
    for link in c.links:
        if link.startswith(REPOSITORY):
            # The website shows these sources on its own pages; their anchors
            # must name headings there as well as on GitHub.
            url=urlsplit(link)
            source=unquote(url.path.split('/main/', 1)[1])
            anchor=unquote(url.fragment)
            page=shown.get(source)
            check_anchor(p, page, anchor, source)
            if source in book_routes:
                route=book_routes[source]
                if anchor and route=='#technical-information':
                    errors.append(f'{label(p)}: overview heading cannot be routed: {link}')
                else:
                    route_links.append((p, route+('/'+url.fragment if anchor else ''), link))
            continue
        if link.startswith(('http://','https://','mailto:')):continue
        if link.startswith('#'):
            if p==(ROOT/'index.html').resolve() and link=='#main':
                # The shell's skip link is handled before hash navigation.
                check_anchor(p, p, 'main', label(p))
            else:
                route_links.append((p, link, link))
        elif link:
            url=urlsplit(link)
            path=unquote(url.path).lstrip('/')
            target=(ROOT/path).resolve()
            if not is_public(path) or not target.is_file():
                errors.append(f'{label(p)}: missing local link {link}')
            else:
                check_anchor(p, target, unquote(url.fragment), path)

# Use the browser's parser rather than a second list of permitted hash routes.
# A valid HTML heading alone is insufficient: an unlocalized #heading reaches
# the app router, which would otherwise send the reader to the home page.
route_node=r'''
const fs=require('fs'),routes=require('./assets/routes.js');
const hashes=JSON.parse(fs.readFileSync(0,'utf8'));
process.stdout.write(JSON.stringify(hashes.map(hash=>routes.parse(hash))));
'''
route_result=subprocess.run(['node','-e',route_node],input=json.dumps([route for _,route,_ in route_links]),text=True,cwd=ROOT,capture_output=True)
if route_result.returncode:
    errors.append(route_result.stderr)
else:
    records={record['id'] for record in json.loads((ROOT/'assets/atlas/index.json').read_text())['records']}
    for (origin,route,link), destination in zip(route_links,json.loads(route_result.stdout)):
        if destination is None:
            errors.append(f'{label(origin)}: unresolved fragment or invalid app route {link}')
        elif destination['page']=='technical-information' and destination.get('chapterId'):
            chapter=destination['chapterId']
            if chapter not in page_files:
                errors.append(f'{label(origin)}: unknown chapter {link}')
            else:
                check_anchor(origin, page_files[chapter], destination.get('anchor'), link)
        elif destination['page']=='case':
            case=destination['caseId']
            if case not in records:
                errors.append(f'{label(origin)}: unknown instance {link}')
            elif destination.get('solution'):
                target=(ROOT/f'assets/atlas/{case}/solution.html').resolve()
                if target not in contents:
                    errors.append(f'{label(origin)}: missing solution {link}')
                else:
                    check_anchor(origin, target, destination.get('anchor'), link)
for p in (ROOT/'assets/atlas').glob('*/record.json'):
    record=json.loads(p.read_text())
    for name in ('F','A','D'):
        if name in record and record[name].get('latex'):math.append({'file':str(p.relative_to(ROOT))+':'+name,'tex':record[name]['latex']})
    for tex in record.get('displayDefinitions',[]):math.append({'file':str(p.relative_to(ROOT))+':definition','tex':tex})
node=r'''
const fs=require('fs'),katex=require('./assets/vendor/katex.min.js');const formulas=JSON.parse(fs.readFileSync(0,'utf8'));let errors=[];
for(const f of formulas){try{katex.renderToString(f.tex,{throwOnError:true,strict:'error',trust:false});}catch(e){errors.push(`${f.file}: ${e.message}`);}}
if(errors.length){console.error(errors.join('\n'));process.exit(1);}console.log(`Rendered ${formulas.length} formulas with bundled KaTeX.`);
'''
result=subprocess.run(['node','-e',node],input=json.dumps(math),text=True,cwd=ROOT,capture_output=True)
if result.returncode:errors.append(result.stderr)
if errors:raise SystemExit('\n'.join(errors))
print(result.stdout.strip())
print(f'Checked local links and chapter routes in {len(files)} HTML files.')
