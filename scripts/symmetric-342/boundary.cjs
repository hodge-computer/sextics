// Run with Node from the repository root.
const data = require('node:fs').readFileSync('data/symmetric-sextic-residual/VerticalData.lean','utf8')
function check(b){ if(!b) throw Error('identity failed') }
function gcd(a,b){ return b ? gcd(b,a%b) : a<0n ? -a : a }
// Sparse rational polynomials. Exponents occupy radix-32 digits.
const P=(terms,d=1n)=>{
  let g=d
  for(const [i,n] of terms) if(!n) terms.delete(i); else g=gcd(g,n)
  if(d<0n) g=-g
  if(g!==1n) for(const [i,n] of terms) terms.set(i,n/g)
  return {t:terms,d:d/g}
}
const mon=(i,n=1n)=>P(new Map([[i,n]]))
const num=a=>a.t?a:mon(0,BigInt(a))
const add=(...args)=>args.map(num).reduce((a,b)=>{
  const t=new Map()
  for(const [i,n] of a.t)t.set(i,n*b.d)
  for(const [i,n] of b.t)t.set(i,(t.get(i)||0n)+n*a.d)
  return P(t,a.d*b.d)
})
const mul=(...args)=>args.map(num).reduce((a,b)=>{
  const t=new Map()
  for(const [i,n] of a.t)for(const [j,m] of b.t){
    for(let k=0;k<6;k++) check(deg(i,k)+deg(j,k)<32)
    t.set(i+j,(t.get(i+j)||0n)+n*m)
  }
  return P(t,a.d*b.d)
})
const sub=(a,b)=>add(a,mul(-1,b)),sq=a=>mul(a,a),cu=a=>mul(a,a,a)
const frac=(n,d)=>P(new Map([[0,BigInt(n)]]),BigInt(d))
const vars=Array.from({length:6},(_,i)=>mon(32**i))
const [S,Q,T,W,x,y]=vars
const deg=(k,i)=>Math.floor(k/32**i)%32
function divmod(a,b,i){
  b=num(b)
  const lead=Math.max(...[...b.t.keys()].map(k=>deg(k,i)))
  const top=[...b.t].filter(([k])=>deg(k,i)===lead)
  check(top.length===1)
  const [[key,c]]=top
  let q=num(0),r=a
  for(;;){
    const t=new Map()
    for(const [k,v] of r.t) if(deg(k,i)>=lead&&vars.every((_,j)=>deg(k,j)>=deg(key,j))) t.set(k-key,v*b.d)
    if(!t.size)return [q,r]
    const m=P(t,r.d*c)
    q=add(q,m);r=sub(r,mul(m,b))
  }
}
function div(a,b,i=0){const [q,r]=divmod(a,b,i);check(!r.t.size);return q}
function diff(a,i){return P(new Map([...a.t].filter(([k])=>deg(k,i)).map(([k,n])=>[k-32**i,n*BigInt(deg(k,i))])),a.d)}
function hom(a,n){
  return P(new Map([...a.t].map(([k,v])=>{
    const d=n-vars.reduce((s,_,j)=>s+deg(k,j),0)
    check(d>=0&&deg(k,3)===0)
    return [k+d*32**3,v]
  })),a.d)
}
const u=Array(7).fill(num(0))
let seen = 0
for(const [,i,j,k,body] of data.matchAll(/^def u(\d)_biv_x(\d+)y(\d+) : Expr := (.*)$/gm)){
  seen++
  const t=body.match(/\.\w+|-?\d+/g).reverse()
  function read(){
    let op=t.pop()
    if(op==='.var')return vars[t.pop()]
    if(op==='.num')return num(t.pop())
    if(op==='.neg')return mul(-1,read())
    if(op==='.pow'){let a=read();return mul(1,...Array(+t.pop()).fill(a))}
    return ({'.mul':mul,'.add':add,'.sub':sub})[op](read(),read())
  }
  u[i]=add(u[i],mul(read(),mon(32**4*j+32**5*k)))
  check(!t.length)
}
check(seen===24)
for(let i=0;i<7;i++)u[i]=mul(hom(u[i],i===6?7:4),frac(1,i===6?2096018977500:42775897500))
const X=sub(S,mul(3,Q)),Y=sub(T,mul(3,W)),chi=sub(mul(5,S),mul(9,Q)),psi=sub(mul(5,T),mul(9,W))
const D=mul(-25,S,sq(chi)),E=mul(-25,T,sq(psi))
const block=(X,Q)=>add(mul(143,cu(X)),mul(459,sq(X),Q),mul(297,X,sq(Q)),mul(27,cu(Q)))
const C=add(block(X,Q),block(Y,W),mul(frac(1215,7),Q,W,add(Q,mul(2,W))))
const H=div(add(C,D,E,mul(-4,cu(X)),mul(-4,cu(Y))),243)
const F=add(H,mul(3,S,sq(x)),mul(3,T,sq(y)))
const [fs,fq,ft,fw,fx,fy]=vars.map((_,i)=>diff(F,i))
const ma=mul(S,T,add(x,mul(-1,S),mul(2,Q)),add(y,mul(-1,T),mul(2,W)))
u[6]=div(u[6],H,1)
const dot=(a,b)=>add(...a.map((v,i)=>mul(v,b[i])))
const p=[0,1,2].map(i=>sub(mul(fx,u[i+3]),mul(fy,u[i])))
p.push(num(0),add(mul(-1,W,x,ma),mul(fy,u[6]),mul(-1,dot([fs,fq,ft],u.slice(3)))),add(mul(-1,W,y,ma),mul(-1,fx,u[6]),dot([fs,fq,ft],u)))
const mu=mul(chi,dot([frac(-19708,1257375),frac(1472,1257375),frac(-16,729),frac(188,2025)],vars))
const mv=mul(psi,dot([frac(-892,3645),frac(40,81),frac(-112,2395),frac(392,11975)],vars))
const R=mul(frac(5,27),chi),N=mul(frac(5,27),psi)
function mixed(rev){
  const a=rev?2:0,b=2-a,m=rev?mu:mv,z=vars[b]
  const o=[0,0,0,0].map(num),e=o.slice()
  o[a]=num(3);o[a+1]=num(1)
  e[b]=num(1);e[b+1]=frac(5,9)
  const j=e.map((v,i)=>add(mul(3,z,v),i===a?(rev?Y:X):0))
  const directional=(g,d)=>dot(d,d.map((_,i)=>diff(g,i)))
  const co=directional(C,o),r=div(directional(co,o),2),h=directional(co,j)
  const v=directional(r,j),w=div(dot(j,j.map((_,i)=>directional(diff(co,i),j))),2)
  const alpha=div(add(mul(-54,w),mul(27,h),sq(v),mul(frac(-4,3),v,r),mul(frac(1,3),sq(r))),729)
  const beta=div(sub(r,v),27)
  const mo=directional(m,o),mj=directional(m,j)
  const d=e.map((f,i)=>sub(mul(2,z,m,sub(f,mul(frac(1,81),directional(r,e),o[i]))),
    div(add(mul(alpha,mo,o[i]),mul(beta,add(mul(mj,o[i]),mul(mo,j[i]))),mul(3,mj,j[i])),9)))
  // Project to dW = 0 first.
  const [s,q,t]=d.map((f,i)=>sub(mul(W,f),mul(d[3],vars[i])))
  const r1=mul(frac(5,27),sub(mul(5,s),mul(9,q))),n1=mul(frac(25,27),t)
  const l=rev?R:sub(x,R),n=rev?sub(y,N):N
  const bx=rev?0:mul(-2,S,T,N),by=rev?mul(2,S,T,R):0
  const bc=add(mul(sub(mul(S,t),mul(T,s)),l,n),
      mul(2,S,T,rev?-1:1,add(mul(l,n1),mul(n,r1))))
  const fc=dot([fs,fq,ft],[s,q,t]),cy=sub(mul(fx,by),mul(fy,bx))
  return [mul(cy,s),mul(cy,q),mul(cy,t),num(0),sub(mul(fy,bc),mul(fc,by)),sub(mul(fc,bx),mul(fx,bc))].map(g=>div(g,rev?D:E,b))
}
const m1=mixed(false),m2=mixed(true)
const ll=div(div(mul(2,S,T,R,N,sub(mul(D,mv),mul(E,mu))),D,0),E,2)
const pole=mul(frac(12,729),S,T,add(mu,mv))
const rem=p.map((a,i)=>sub(a,mul(frac(729,16),add(m1[i],m2[i],
  i===4?mul(W,add(mul(fy,ll),mul(x,pole))):i===5?mul(W,sub(mul(y,pole),mul(fx,ll))):0))))
const K=rem.map(a=>{
  const [q,r]=divmod(a,sub(F,H),4)
  const k=sub(div(r,H,1),q)
  check(!sub(a,add(mul(F,q),mul(H,k))).t.size)
  return k
})
for(let i=0;i<6;i++){
  const v=div(add(K[i],mul(frac(14,479),S,T,vars[i])),W,3)
  for(const k of v.t.keys()){
    if(i!==4) check(2*deg(k,0)-deg(k,4)>=(i===0?2:1))
    if(i!==5) check(2*deg(k,2)-deg(k,5)>=(i===2?2:1))
  }
}
console.log('All five residual identities and Euler and axis checks passed.')
