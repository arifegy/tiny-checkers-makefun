import json,os,urllib.request as U
S=[];J=[]
for q in range(32):
 r,c=q>>2,q&3;f=2*c+(r&1);s=[];j=[]
 for dr,df in((1,-1),(1,1),(-1,-1),(-1,1)):
  r1,f1=r+dr,f+df;o=0<=r1<8 and 0<=f1<8
  s.append(r1*4+(f1-(r1&1))//2 if o else -1)
  r2,f2=r1+dr,f1+df
  j.append(r2*4+(f2-(r2&1))//2 if o and 0<=r2<8 and 0<=f2<8 else -1)
 S.append(s);J.append(j)
PM=[6*(q>>2)+(3 if 1<=q&3<=2 else 0)+(6 if 24<=q<28 else 0) for q in range(32)]
KV=290;INF=10**9
VB=[100+x for x in PM]
VW=[100+PM[(7-(q>>2))*4+(q&3)] for q in range(32)]
def E(B,W,K):
 s=KV*((B&K).bit_count()-(W&K).bit_count())
 for bd,tb,sg in((B&~K,VB,1),(W&~K,VW,-1)):
  while bd:b=bd&-bd;s+=sg*tb[b.bit_length()-1];bd^=b
 if s:s=s*(124-(B|W).bit_count())//100
 return s
def G(B,W,K,sd):
 occ=B|W;mine=B if sd>0 else W;caps=[]
 m=mine
 while m:
  b=m&-m;sq=b.bit_length()-1;m^=b;king=(K>>sq)&1
  D=(0,1,2,3) if king else((0,1) if sd>0 else(2,3))
  st=[(B,W,K,sq,(sq,),0)]
  while st:
   Bc,Wc,Kc,s0,path,cv0=st.pop();occc=Bc|Wc;th=Wc if sd>0 else Bc;ext=False
   for d in D:
    mid=S[s0][d];land=J[s0][d]
    if land<0:continue
    if(th>>mid)&1 and not(occc>>land)&1:
     ext=True;cv=cv0+(KV if(Kc>>mid)&1 else 100);bs,bl,bm=1<<s0,1<<land,1<<mid
     if sd>0:B2=(Bc&~bs)|bl;W2=Wc&~bm
     else:W2=(Wc&~bs)|bl;B2=Bc&~bm
     K2=Kc&~bm
     if(Kc>>s0)&1:K2=(K2&~bs)|bl
     if not king and(land>=28 if sd>0 else land<4):caps.append((path+(land,),B2,W2,K2|bl,cv))
     else:st.append((B2,W2,K2,land,path+(land,),cv))
   if not ext and len(path)>1:caps.append((path,Bc,Wc,Kc,cv0))
 if caps:return caps
 moves=[];m=mine
 while m:
  b=m&-m;sq=b.bit_length()-1;m^=b;king=(K>>sq)&1
  D=(0,1,2,3) if king else((0,1) if sd>0 else(2,3))
  for d in D:
   t=S[sq][d]
   if t>=0 and not(occ>>t)&1:
    if sd>0:B2=(B&~(1<<sq))|(1<<t);W2=W
    else:W2=(W&~(1<<sq))|(1<<t);B2=B
    K2=K
    if(K>>sq)&1:K2=(K&~(1<<sq))|(1<<t)
    elif not king and(t>=28 if sd>0 else t<4):K2=K|(1<<t)
    moves.append(((sq,t),B2,W2,K2,0))
 return moves
class Abort(Exception):pass
TT={};ND=[0]
def SR(B,W,K,sd,ncp,dep,al,be,ply):
 ND[0]+=1
 if ND[0]>9900:raise Abort()
 if ncp>=40:return 0
 moves=G(B,W,K,sd)
 if not moves:return ply-100000
 if dep<=0 and not moves[0][4]:return E(B,W,K)*sd
 key=B|(W<<32)|(K<<64)|(sd<0)<<96;ent=TT.get(key);tm=None
 if ent is not None:
  ed,ev,ef,em=ent
  if ed>=dep:
   if ef==0:return ev
   if ef==1:al=max(al,ev)
   else:be=min(be,ev)
   if al>=be:return ev
  tm=em
 caps=[m for m in moves if m[4]];caps.sort(key=lambda m:-m[4])
 ordered=caps+[m for m in moves if not m[4]]
 ordered.sort(key=lambda m:m[0]!=tm)
 best=-INF;bm=None;a=al;first=True
 for mv in ordered:
  path,B2,W2,K2,cv=mv;nc=0 if cv else ncp+1
  if first:v=-SR(B2,W2,K2,-sd,nc,dep-1,-be,-a,ply+1);first=False
  else:
   v=-SR(B2,W2,K2,-sd,nc,dep-1,-a-1,-a,ply+1)
   if a<v<be:v=-SR(B2,W2,K2,-sd,nc,dep-1,-be,-a,ply+1)
  if v>best:best=v;bm=path
  if v>a:a=v
  if a>=be:break
 TT[key]=(dep,best,0 if al<best<be else(1 if best>=be else 2),bm)
 return best
def choose(B,W,K,sd,ncp):
 moves=G(B,W,K,sd)
 if len(moves)==1:return moves[0][0]
 bp=moves[0][0];dep=1
 try:
  while dep<=40:
   ND[0]=0;al=-INF;cb=None;cv2=-INF
   for mv in sorted(moves,key=lambda m:(m[0]!=bp,-m[4])):
    path,B2,W2,K2,cv=mv
    v=-SR(B2,W2,K2,-sd,0 if cv else ncp+1,dep-1,-INF,-al,1)
    if v>cv2:cv2=v;cb=path
    if v>al:al=v
   bp=cb;dep+=1
 except Abort:pass
 return bp
def parse(pos):
 p=pos.split();B=W=K=0
 for i,ch in enumerate(p[0]):
  if ch=='.':continue
  bit=1<<i
  if ch in'bB':B|=bit
  else:W|=bit
  if ch in'BW':K|=bit
 return B,W,K,2*(p[1]=='b')-1,int(p[2])
def post(path,body):
 req=U.Request(os.environ["MAKEFUN_ENV_URL"]+path,data=json.dumps(body).encode())
 with U.urlopen(req) as res:return json.load(res)
def main():
 while True:
  g=post("/game",{})
  if g["status"]=="done":break
  while g["status"]=="your_move":
   B,W,K,sd,ncp=parse(g["position"])
   path=choose(B,W,K,sd,ncp)
   mv="".join("abcdefgh"[2*(s&3)+((s>>2)&1)]+str((s>>2)+1) for s in path)
   if mv not in g["legal_moves"]:mv=g["legal_moves"][0]
   g=post("/move",{"game":g["game"],"move":mv})
main()
