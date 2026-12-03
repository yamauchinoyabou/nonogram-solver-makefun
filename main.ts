import{mkdirSync as MK,readdirSync as RD,readFileSync as RF,writeFileSync as WF}from'fs'
let {max:MX,min:MN,abs:AB}=Math,Z=1<<15,PP=new Float64Array(Z),AG=new Float64Array(Z),F=new Uint8Array(Z),B=new Uint8Array(Z),E=new Int32Array(Z),D=new Int32Array(Z),V=new Uint8Array(Z),T=new Float64Array(Z),G0=new Float64Array(Z),G1=new Float64Array(Z),q=new Float64Array(Z),U=new Float64Array(Z),w=0,lim=0,
ls=(c,l,n,k=c.length,K=k+1,i,j,e,s=0,v,f)=>{w+=n*K;F.fill(0,0,(n+1)*K);B.fill(0,0,(n+1)*K);E[0]=0
for(i=0;i<n;i++)E[i+1]=E[i]+(l[i]==2)
F[0]=1
for(i=0;i<n;i++)for(j=0;j<=k;j++)F[i*K+j]&&(l[i]!=1&&(F[i*K+K+j]=1),j<k&&(e=i+c[j])<=n&&E[e]==E[i]&&(e==n||l[e]!=1)&&(F[(e+(e<n))*K+j+1]=1))
if(!F[n*K+k])return 0
B[n*K+k]=1;D.fill(0,0,n+1);V.fill(0,0,n)
for(i=n;i--;)for(j=0;j<=k;j++){v=0;f=F[i*K+j];l[i]!=1&&B[i*K+K+j]&&(v=1,f&&(V[i]=1));j<k&&(e=i+c[j])<=n&&E[e]==E[i]&&(e==n||l[e]!=1)&&B[(e+(e<n))*K+j+1]&&(v=1,f&&(D[i]++,D[e]--,e<n&&(V[e]=1)));B[i*K+j]=v}
for(i=0;i<n;i++){f=(s+=D[i])>0;v=V[i];if(!f&&!v)return 0;l[i]=f?v?0:1:2}return 1},
mg=(p,b,n,R=p.length,S=R-1,i,s,o,a,x,m,f,g=G0,h=G1,z,y,t,lo,hi)=>{T.fill(0,n*R,n*R+R);T[n*R+S]=1
for(i=n;i--;){f=q[i];o=i*R;m=0;lo=MX(0,S-n+i);hi=MN(S,i);w+=2*(hi-lo+1);lo&&(T[o+lo-1]=0)
for(s=lo;s<=hi;s++){x=p[s]?(p[s]<2?f:1-f)*T[o+R+s+1]:0;if(b[s])x+=(1-f)*T[o+R+s];T[o+s]=x;x>m&&(m=x)}
if(!m)return 0
for(s=lo;s<=hi;s++)T[o+s]/=m}
if(!T[0])return 0
g.fill(0,0,R);g[0]=1
for(i=0;i<n;i++){f=q[i];o=i*R;y=z=0;lo=MX(0,S-n+i);hi=MN(S,i);h.fill(0,lo,hi+2)
for(s=lo;s<=hi;s++)if(g[s]&&T[o+s]){a=g[s]/T[o+s];if(p[s]){t=a*(p[s]<2?f:1-f)*T[o+R+s+1];p[s]<2?y+=t:z+=t;h[s+1]+=t}if(b[s]){t=a*(1-f)*T[o+R+s];z+=t;h[s]+=t}}
if(!(z+=y))return 0
U[i]=y/z;for(s=lo;s<=hi+1&&s<R;s++)h[s]/=z;t=g;g=h;h=t}return 1},
cl=x=>x<1e-9?1e-9:x>1-1e-9?1-1e-9:x,
{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env,ids=RD(I).sort()
ids.map((id,k)=>{let s=w,lf=MX(0,1.5e9-s),r=ids.length-1-k,ln=RF(`${I}/${id}/puzzle.txt`,'utf8').split('\n').map(s=>s.trim()),[W,H]=ln[0].split(/\s+/).map(Number),N=W*H,L=H+W,C=ln.slice(1,1+L).map(s=>(s||'').split(/\s+/).map(Number).filter(x=>x>0)),
AU=C.map(c=>((p=[],b=[])=>(c.map((x,j,t)=>{for(j&&p.push(2)&&b.push(0),t=0;t<x;)b.push(!t++),p.push(1)}),p.push(0),b.push(1),[Uint8Array.from(p),Uint8Array.from(b)]))()),
g=new Int8Array(N),P=new Float64Array(N).fill(1),bf=new Int8Array(Z),iq=new Uint8Array(L),st=[],
ce=(l,i)=>l<H?l*W+i:i*W+l-H,
lo=p=>[p/W|0,H+p%W],
ps=x=>iq[x]||(iq[x]=1,st.push(x)),
pr=(g,d,l,r,n,i,p)=>{for(l of d)ps(l)
for(;st.length;){if(w>lim)throw 0
iq[l=st.pop()]=0;n=(r=l<H)?W:H
for(i=0;i<n;i++)bf[i]=g[ce(l,i)]
if(!ls(C[l],bf,n)){for(;st.length;)iq[st.pop()]=0;return 0}
for(i=0;i<n;i++)g[p=ce(l,i)]!=bf[i]&&(g[p]=bf[i],ps(r?H+i:i))}return 1},
pb=(g,h=1,p,a,b,x,y,d,q)=>{for(;h;)for(h=p=0;p<N;p++)if(!g[p]){a=g.slice();b=g.slice();a[p]=1;b[p]=2;x=pr(a,lo(p));y=pr(b,lo(p))
if(!x&&!y)return 0
if(!x||!y){g.set(x?a:b);h=1;continue}
for(d=[],q=0;q<N;q++)!g[q]&&a[q]&&a[q]==b[q]&&(g[q]=a[q],d.push(...lo(q)))
if(d.length&&(h=1,!pr(g,d)))return 0}return 1},
bc=(g,u=new Int32Array(H),v=new Int32Array(W),p,b=-1,m=1e9,s)=>{for(p=0;p<N;p++)g[p]||(u[p/W|0]++,v[p%W]++)
for(p=0;p<N;p++)!g[p]&&(s=u[p/W|0]+v[p%W])<m&&(m=s,b=p);return b},
br=(g,b,f,v,a,r)=>{for(v of P[b]<.5?[2,1]:[1,2]){a=g.slice();a[b]=v;if(pr(a,lo(b))&&(r=f(a)))return r}return 0},
df=(g,b)=>pb(g)&&((b=bc(g))<0?g:br(g,b,df)),
bp=(g,R,K,s,d,l,r,n,i,p,u,A,Q,m,v,o,a)=>{for(s=0;s<30;s++){for(d=l=0;l<L;l++){if(w>lim)throw 0
n=(r=l<H)?W:H;A=r?K:R;Q=r?R:K
for(u=i=0;i<n;i++)p=ce(l,i),q[i]=g[p]?2-g[p]:(u++,A[p])
if(u){if(!mg(...AU[l],n))return 0
for(i=0;i<n;i++)if(!g[p=ce(l,i)]){m=cl(U[i]);v=q[i];a=m*(1-v);a/=a+(1-m)*v;o=Q[p];Q[p]=v=cl(.5*o+.5*a);(v=AB(v-o))>d&&(d=v)}}}
PP.set(P);for(p=0;p<N;p++)a=R[p]*K[p],P[p]=a/(a+(1-R[p])*(1-K[p]));if(d<.01)break}
for(p=0;p<N;p++)AG[p]=P[p]<.5?MN(1-R[p],1-K[p]):MN(R[p],K[p]);if(s>0)for(p=0;p<N;p++)(PP[p]<.5)!=(P[p]<.5)?P[p]=.5:P[p]<.5?P[p]=MX(P[p],PP[p]):P[p]=MN(P[p],PP[p]);return 1},
cf=p=>MX(P[p],1-P[p]),
pv=p=>P[p]<.5?2:1,
ap=(g,b,a=g.slice(),u=[],e)=>{for(e of b)a[e[0]]=e[1],u.push(...lo(e[0]));return pr(a,u)&&a},
so=(g,R,K,g0=g,H=[],u,b,a,c,x,y,m,v,kf,cn)=>{
kf=(c,v,x=-1,y=H.length,m)=>{if(ap(g,[[c,v]]))return y
for(;y-x>1;)m=x+y>>1,ap(g0,[...H.slice(0,m),[c,v]])?x=m:y=m;return y}
cn=c=>{for(;;){m=c<0?H.length:MX(kf(c,1),kf(c,2))
for(;m--&&H[m][2];);if(m<0)return 0
[c,v]=H[m];H.length=m;g=ap(g0,H);v=3-v
if(a=ap(g,[[c,v]]))return H.push([c,v,1]),g=a,1}}
for(;;){u=g.filter(x=>!x).length;if(!u)return g
if(u<=400){if(a=df(g.slice()))return a;if(!cn(-1))return 0;continue}
if(!bp(g,R,K)){if(!cn(-1))return 0;continue}
for(b=[],c=0;c<N;c++)g[c]||b.push(c)
b.sort((x,y)=>AG[y]-AG[x]||x-y);a=b.filter(p=>cf(p)>=.9999).slice(0,12);b=(a.length?a:[b[0]]).map(p=>[p,pv(p)])
if(a=ap(g,b)){for(c of b)H.push(c);g=a;continue}
for(x=0,y=b.length;y-x>1;)m=x+y>>1,ap(g,b.slice(0,m))?x=m:y=m
for(c=0;c<x;c++)H.push(b[c]);g=ap(g,b.slice(0,x));[c,v]=b[x];v=3-v
if(a=ap(g,[[c,v]])){H.push([c,v,1]);g=a;continue}
if(!cn(c))return 0}},
lim=s+MN(5e8,MX(lf/(r+1),lf-2e7*r))
try{pr(g,[...C.keys()])&&(g=so(g.slice(),new Float64Array(N).fill(.5),new Float64Array(N).fill(.5))||g)}catch{}
MK(`${O}/${id}`,{recursive:!0});WF(`${O}/${id}/solution.txt`,[...g].map((v,p)=>(v==1?'#':'.')+(p%W<W-1?'':'\n')).join(''))})