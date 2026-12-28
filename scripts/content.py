"""Shared Markdown rendering for published content and proposal preflight checks."""
import html
from pathlib import Path
import re
from urllib.parse import quote, unquote, urlsplit

import mistune
from mistune.scanner import Matcher
from public_files import is_public


SITE_ROUTE = re.compile(r'(?:case|technical-information|leaderboard)(?:[/?]|$)')
PULL_REQUEST = re.compile(r'/hodge-computer/sextics/pulls?(?:/|$)', re.I)
REPOSITORY_FILE = re.compile(r'/hodge-computer/sextics/(?:blob|tree)/', re.I)
PULL_REQUEST_TEXT = re.compile(r'\b(?:PRs?|pull requests?) ?#\d+', re.I)
BOOK_HISTORY = re.compile(
    r'\bdiscussion\s*#\d+|github\.com/(?:user-attachments/|'
    r'hodge-computer/sextics/(?:discussions|issues|commits?|pulls?)\b)|'
    r'user-images\.githubusercontent\.com/', re.I,
)


def link_resolver(root, source_path, extra_files=()):
    root = Path(root).resolve()
    source_path = Path(source_path)
    source = (root / source_path).resolve()
    extra_files = {(root / path).resolve() for path in extra_files}

    def check_reference(link, url):
        # Prose links within the repository. The website maps those links to its own pages.
        if url.netloc.lower() in {'hodge.computer', 'www.hodge.computer'} or (
                not url.scheme and not url.path and SITE_ROUTE.match(url.fragment)):
            raise ValueError(f'{source_path}: link {link} addresses the website; '
                             'link to the repository file instead')
        if url.netloc.lower() == 'github.com' and PULL_REQUEST.match(url.path):
            raise ValueError(f'{source_path}: link {link} cites a pull request; '
                             'cite the solve, instance or book section instead')
        if url.netloc.lower() == 'github.com' and REPOSITORY_FILE.match(url.path):
            raise ValueError(f'{source_path}: link {link} addresses a repository file by URL; '
                             'use a relative path, which the checks can verify')

    def exists(path):
        return path.is_relative_to(root) and (path.is_file() or path in extra_files)

    def resolve(link):
        url = urlsplit(link)
        check_reference(link, url)
        if url.scheme or url.netloc or not (url.path or url.fragment):
            return link
        path = unquote(url.path)
        # A fragment alone refers to this source, not the website's app hash.
        # A leading slash selects the repository root; all other paths are
        # relative to the source document, independent of which files exist.
        target = source if not path else (
            (root if path.startswith('/') else source.parent) / path.lstrip('/')
        ).resolve()
        if not exists(target):
            raise ValueError(f'{source_path}: missing local link {link}')
        relative = target.relative_to(root)
        # Markdown and Lean sources link to GitHub, where they live. The website
        # maps links to instances, solutions and book chapters to its own pages
        # when it shows them (assets/routes.js). Published data and media use a
        # site URL, regardless of how the source link was written.
        base = (
            '/' if is_public(relative.as_posix()) and target.suffix not in {'.md', '.lean'}
            else 'https://github.com/hodge-computer/sextics/blob/main/'
        )
        result = base + quote(relative.as_posix())
        if url.query:
            result += '?' + url.query
        if url.fragment:
            result += '#' + url.fragment
        return result
    return resolve


def slug(text):
    return re.sub(r'[^\w\s-]', '', text.lower()).strip().replace(' ', '-')


class MathMatcher(Matcher):
    # A display equation starts a block even without a preceding blank line.
    PARAGRAPH_END = re.compile(Matcher.PARAGRAPH_END.pattern + r'|(?:\n {0,3}(?:\\\[|\$\$))')


def math_plugin(markdown):
    markdown.block.scanner_cls = MathMatcher
    markdown.block.register_rule(
        'display_math', re.compile(r' {0,3}(?:\\\[([\s\S]*?)\\\]|\$\$([\s\S]*?)\$\$)[ \t]*(?:\n|$)'),
        lambda parser, match, state: {'type': 'display_math', 'raw': (match[1] or match[2] or '').strip()})
    for rules in (markdown.block.rules, markdown.block.block_quote_rules, markdown.block.list_rules):
        rules.insert(0, 'display_math')
    markdown.inline.register_rule(
        'inline_math', r'\\\([\s\S]*?\\\)',
        lambda parser, match, state: ('inline_math', match[0][2:-2].strip()))
    for rules in (markdown.inline.rules, markdown.inline.ref_link_rules):
        rules.insert(0, 'inline_math')


class Renderer(mistune.HTMLRenderer):
    def link(self, link, text=None, title=None):
        return super().link(self.resolve_link(link), text, title)

    def heading(self, text, level):
        identifier = slug(html.unescape(re.sub('<[^>]*>', '', text)))
        return f'<h{level} id="{html.escape(identifier)}">{text}</h{level}>\n'

    def text(self, text):
        # An escaped \$ arrives as its own "$" token; any other dollar is unrendered mathematics.
        if '$' in text and text != '$':
            raise ValueError(f'{self.source_path or "Markdown"}: "{text.strip()[:60]}" contains a "$" '
                             'that is not mathematics; write inline mathematics as \\(...\\), display '
                             'mathematics as $$...$$, and a literal dollar as \\$')
        return super().text(text)

    def inline_math(self, text):
        return f'<span class="inline-math" data-math>{html.escape(text)}</span>'

    def display_math(self, text):
        return f'<div class="page-equation" data-math data-display>{html.escape(text)}</div>\n'

    def statement(self, title, kind, label, number):
        link = self.link('#' + label, f'{kind.title()} {number}')
        name = f' <strong>{title}</strong>' if title else ''
        return (f'<section class="statement {kind}" id="{label}">\n'
                f'<header>{link}{name}</header>\n')

    def statement_end(self):
        return '</section>\n'

    def reference(self, label):
        if label not in self.references:
            raise ValueError(f'{self.source_path}: unknown statement [@{label}]')
        path, text = self.references[label]
        return self.link(f'/{path}#{label}', text)


def parser(source, *, root, source_path, extra_files, references):
    if source_path:
        cited = PULL_REQUEST_TEXT.search(source)
        if cited:
            raise ValueError(f'{source_path}: "{cited[0]}" cites a pull request; '
                             'cite the solve, instance or book section instead')
        # Catch bare references as well as Markdown links. Solutions may cite discussions.
        root = Path(root).resolve()
        if (root / source_path).resolve().is_relative_to(root / 'docs'):
            cited = BOOK_HISTORY.search(source)
            if cited:
                raise ValueError(f'{source_path}: "{cited[0]}" cites project history; '
                                 'include the argument in the book and credit the source in the PR description')
    renderer = Renderer(escape=True)
    renderer.source_path = source_path
    renderer.resolve_link = link_resolver(root, source_path, extra_files) if source_path else lambda link: link
    markdown = mistune.create_markdown(renderer=renderer, plugins=['table', 'strikethrough', math_plugin])
    if references is not None:
        renderer.references = references
        markdown.inline.register_rule(
            'reference', r'\[@[^\]\n]*\]',
            lambda parser, match, state: ('reference', match[0][2:-1]))
        markdown.inline.rules.insert(0, 'reference')
    return markdown


def render(source, *, root=None, source_path=None, extra_files=(), references=None):
    return parser(source, root=root, source_path=source_path, extra_files=extra_files,
                  references=references)(source)


STATEMENT = re.compile(
    r'::: (theorem|lemma|proposition|corollary|definition|example|remark) '
    r'([a-z][a-z0-9]*(?:-[a-z0-9]+)*)(?: (.+))?'
)


def number_statements(tokens, path, chapter, references):
    # Only top-level paragraphs are delimiters. Code, lists and display math
    # keep their normal meaning, including inside a statement.
    section = None
    sections = set()
    counter = 0
    opened = None
    for i, token in enumerate(tokens):
        if token['type'] == 'heading':
            if opened is not None:
                raise ValueError(f'{path}: close the statement before the next heading')
            if token['params'] == (2,):
                number = re.match(r'(\d+)\.(\d+)\s', token['text'])
                if number and number[1] != str(chapter):
                    raise ValueError(f'{path}: unexpected section {number[0]}')
                section = number[0].strip() if number else None
                if section in sections:
                    raise ValueError(f'{path}: duplicate section {section}')
                if section:
                    sections.add(section)
                counter = 0
        if token['type'] != 'paragraph' or not re.search(r'(?m)^:::', token['text']):
            continue
        line = token['text']
        if line == ':::':
            if opened is None or opened + 1 == i:
                raise ValueError(f'{path}: unmatched or empty statement')
            tokens[i] = {'type': 'statement_end', 'blank': True}
            opened = None
            continue
        match = STATEMENT.fullmatch(line)
        if not match or opened is not None or not section:
            raise ValueError(f'{path}: invalid statement in §{section}: {line[:100]}')
        kind, label, title = match.groups()
        if label in references:
            raise ValueError(f'{path}: duplicate statement label {label} (see {references[label][0]})')
        opened = i
        counter += 1
        number = f'{section}.{counter}'
        references[label] = (path, f'{kind.title()} {number}')
        tokens[i] = {'type': 'statement', 'text': title or '', 'params': (kind, label, number)}
    if opened is not None:
        raise ValueError(f'{path}: unclosed statement {tokens[opened]["params"][1]}')


def render_book(root, index, overrides=None, extra_files=()):
    """Index the book before rendering inline references, including forward citations."""
    overrides = overrides or {}
    references = {}
    chapters = {}
    for page in index['pages']:
        path = page['source']
        file = (root / path).resolve()
        if not file.is_relative_to(root.resolve() / 'docs'):
            raise ValueError(f'Chapter outside docs: {path}')
        source = overrides[path] if path in overrides else file.read_text()
        if not source.strip() or source.strip().startswith('<!--'):
            raise ValueError(f'Missing prose: {path}')
        # The page shell supplies the title.
        source = re.sub(r'^# [^\n]+\n', '', source, count=1)
        md = parser(source, root=root, source_path=path, extra_files=extra_files, references=references)
        source, state = md.before_parse(source, {})
        tokens = md.before_render(md.block.parse(source, state), state)
        number_statements(tokens, path, page.get('number'), references)
        chapters[path] = (md, tokens, state)

    pages = {}
    for path, (md, tokens, state) in chapters.items():
        pages[path] = md.after_render(md.block.render(tokens, md.inline, state), state)
        anchors = set()
        for anchor in re.findall(r'<(?:h[1-6]|section) [^>]*?id="([^"]+)"', pages[path]):
            if anchor in anchors:
                raise ValueError(f'{path}: duplicate anchor #{anchor}')
            anchors.add(anchor)
    return pages, references

