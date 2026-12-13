"""Optional discovery reconstruction and rational certificate generation.

Requires NumPy and SciPy for discovery only. Floating-point geometry is rounded
and then independently certified with exact rational inequalities. The frozen
JSON is the canonical witness; regeneration may change the last grid unit
across platforms. Use replay_refined_roof.py on any resulting certificate.
No numerical optimizer, Lean command, or external verifier is invoked.
"""
from fractions import Fraction as F
import json, sys
from pathlib import Path
import numpy as np

# Original integer vertices are data from Seamons, Zenodo 24095174 (v3).
# Source: Linderholm_verification/polygon32.json. No source verifier is imported.
from scipy.optimize import brentq
if len(sys.argv) != 2:
    raise SystemExit("usage: construct_refined_roof.py NEW_CERTIFICATE.json")
if Path(sys.argv[1]).exists():
    raise FileExistsError("Choose a new output path; the frozen certificate is not overwritten.")
original_vertices = [[-1091968785, 1469472656], [-1000000000, 0], [1000000000, 0], [1091968785, 1469472656], [349869742, 1513802973], [328918963, 1514981454], [305114055, 1516208895], [281551473, 1517313391], [258227939, 1518297352], [245278210, 1518782967], [216700785, 1519838753], [190189025, 1520708670], [161639426, 1521511628], [132748011, 1522188770], [103565176, 1522735948], [74147890, 1523149629], [44558751, 1523427027], [14864679, 1523566218], [-14864679, 1523566218], [-44558751, 1523427027], [-74147890, 1523149629], [-103565176, 1522735948], [-132748011, 1522188770], [-161639426, 1521511628], [-190189025, 1520708670], [-216700785, 1519838753], [-245278210, 1518782967], [-258227939, 1518297352], [-281551473, 1517313391], [-305114055, 1516208895], [-328918963, 1514981454], [-349869742, 1513802973]]
pp=np.array(original_vertices,dtype=float)/10**9
model_product=3.184193226

def roof_y(x):
    return brentq(lambda y:(x*x+y*y-1)**2+8*model_product*y-4*model_product**2,1.50,1.53)

def clip_to_halfplane(poly,normal,offset):
    out=[]
    for a,b in zip(poly,np.roll(poly,-1,axis=0)):
        fa=a@normal-offset;fb=b@normal-offset
        if fa<=0:out.append(a)
        if (fa<0<fb) or (fb<0<fa):out.append(a+(b-a)*fa/(fa-fb))
    return np.array(out)

for x in np.linspace(-.22,.22,33):
    y=roof_y(x)
    slope=-x*(x*x+y*y-1)/(y*(x*x+y*y-1)+2*model_product)
    pp=clip_to_halfplane(pp,np.array([-slope,1.]),y-slope*x+1e-10)

# Force exact reflection by deriving all points from the nonnegative half.
rpts=[(int(round(abs(x)*10**12)),int(round(y*10**12))) for x,y in pp if x>=-1e-14]
verts=set(rpts+ [(-x,y) for x,y in rpts])
# Convex hull, standard exact integer cross-products.
def cross(o,a,b):return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
sortedp=sorted(verts);lo=[];up=[]
for p in sortedp:
 while len(lo)>=2 and cross(lo[-2],lo[-1],p)<=0:lo.pop()
 lo.append(p)
for p in reversed(sortedp):
 while len(up)>=2 and cross(up[-2],up[-1],p)<=0:up.pop()
 up.append(p)
p=lo[:-1]+up[:-1]
A=F(sum(p[i][0]*p[(i+1)%len(p)][1]-p[i][1]*p[(i+1)%len(p)][0] for i in range(len(p))),2)
q=F('2.0264864');M=q*A/2

def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def qmin(coeff,l,r):
 c,b,a=coeff;out=[c+b*l+a*l*l,c+b*r+a*r*r]
 if a>0 and l< -b/(2*a) <r:
  t=-b/(2*a);out.append(c+b*t+a*t*t)
 return min(out)

def make_row(s,l,r):
 t=(l+r)/2;u=(F(s),s*t);v=(-s*t,F(s));i=min(range(len(p)),key=lambda j:dot(p[j],u));j=min(range(len(p)),key=lambda j:dot(p[j],v))
 best=None
 for k in range(len(p)):
  z0=p[k];z1=p[(k+1)%len(p)];d=sub(z1,z0)
  x=dot(sub(z0,p[i]),u);y=dot(sub(z0,p[j]),v);dx=dot(d,u);dy=dot(d,v)
  aa=dx*dy;bb=x*dy+y*dx
  tau=min(F(1),max(F(0),-bb/(2*aa))) if aa<0 else F(0)
  val=(x+tau*dx)*(y+tau*dy)
  if best is None or val>best[0]:best=(val,k,tau)
 _,k,tau=best
 # A bounded denominator makes printed witnesses smaller; all subsequent
 # checks use exact Fraction arithmetic.
 tau=tau.limit_denominator(10**6)
 z=tuple((1-tau)*p[k][a]+tau*p[(k+1)%len(p)][a] for a in range(2))
 x0=s*(z[0]-p[i][0]);x1=s*(z[1]-p[i][1]);y0=s*(z[1]-p[j][1]);y1=-s*(z[0]-p[j][0])
 coeff=(x0*y0-M,x0*y1+x1*y0,x1*y1-M)
 nonneg=min(x0+x1*l,x0+x1*r,y0+y1*l,y0+y1*r)>=0
 mn=qmin(coeff,l,r)
 if nonneg and mn>0:
  return {'interval':[str(l),str(r)],'i':i,'j':j,'k':k,'tau':str(tau),'X':[str(x0),str(x1)],'Y':[str(y0),str(y1)],'Q':[str(x) for x in coeff],'minimum':str(mn)}
 return None

charts=[]
for s in [1,-1]:
 rows=[];stack=[(F(-1),F(1),0)]
 while stack:
  l,r,depth=stack.pop();row=make_row(s,l,r)
  if row is not None:rows.append(row)
  else:
   if depth>=25:raise ValueError(('too deep',s,l,r))
   mid=(l+r)/2;stack.append((mid,r,depth+1));stack.append((l,mid,depth+1))
 charts.append({'sign':s,'rows':rows})
 print('chart',s,'rows',len(rows),'maxdepth',max(max(F(z).denominator.bit_length()-1 for z in row['interval']) for row in rows),flush=True)
assert set(p)=={(-x,y) for x,y in p}
assert all(cross(p[i-1],p[i],p[(i+1)%len(p)])>0 for i in range(len(p)))
D={'name':'refined_roof_64','scale':10**12,'vertices':p,'area':str(A),'strict_ratio_lower_bound':str(q),'target_product':str(M),'charts':charts,'status':'exact rational point-product certificate; no Lean execution; no global extremality claim'}
out=Path(sys.argv[1]);out.write_text(json.dumps(D,indent=2)+'\n')
print('certificate',out,'vertices',len(p),'A',float(A/F(10**24)),'ratio threshold',q,'rows',sum(len(c['rows']) for c in charts),'bytes',out.stat().st_size)
