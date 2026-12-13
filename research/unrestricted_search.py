"""Exploratory minimum enclosing right-triangle calculations.

Numerical search only: none of this file is a formal proof dependency.
For a fixed oriented orthonormal frame, convexity gives the exact identity
minimum triangle area = 2 max_{z in P} X(z)Y(z), with X,Y measured from
the supporting coordinate lines. The polygon maximum is a quadratic edge
maximum, so there is no numerical optimization over triangle aspect ratios.
The remaining orientation minimization below is numerical and is NOT a
certificate. See docs/unrestricted/search-notes.md for interpretation.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.optimize import differential_evolution, minimize_scalar


def polygon_area(p):
    p=np.asarray(p,dtype=float)
    return abs(np.sum(p[:,0]*np.roll(p[:,1],-1)-p[:,1]*np.roll(p[:,0],-1)))/2


def frame_areas(p,theta):
    p=np.asarray(p,dtype=float)
    theta=np.atleast_1d(theta)
    c,s=np.cos(theta),np.sin(theta)
    x=c[:,None]*p[:,0]+s[:,None]*p[:,1]
    y=-s[:,None]*p[:,0]+c[:,None]*p[:,1]
    x-=x.min(axis=1)[:,None];y-=y.min(axis=1)[:,None]
    dx=np.roll(x,-1,axis=1)-x;dy=np.roll(y,-1,axis=1)-y
    a=dx*dy;b=x*dy+y*dx
    with np.errstate(divide='ignore',invalid='ignore'):
        t=np.where(a < -1e-15,np.clip(-b/(2*a),0,1),0)
    q=(x+t*dx)*(y+t*dy)
    return 2*np.max(np.maximum(x*y,q),axis=1)


def leg_angles(p):
    edge=np.roll(p,-1,axis=0)-p
    a=np.arctan2(edge[:,1],edge[:,0])
    return np.unique(np.concatenate([(a+k*np.pi/2)%(2*np.pi) for k in range(4)]))


def minimum_area(p,mesh=128,refine=True):
    p=np.asarray(p,dtype=float)
    ts=np.unique(np.r_[np.arange(mesh)*2*np.pi/mesh,leg_angles(p)])
    vals=frame_areas(p,ts)
    j=np.argmin(vals);best=(vals[j],ts[j])
    if refine:
        for j in range(len(ts)):
            if vals[j] <= vals[j-1] and vals[j] <= vals[(j+1)%len(ts)]:
                lo=ts[j-1] if j else ts[-1]-2*np.pi
                hi=ts[(j+1)%len(ts)] if j+1<len(ts) else ts[0]+2*np.pi
                r=minimize_scalar(lambda t:frame_areas(p,t)[0],bounds=(lo,hi),method='bounded',options={'xatol':1e-13})
                if r.fun<best[0]:best=(r.fun,r.x%(2*np.pi))
    return best


def pentagon(v):
    b,h,H=v
    return np.array([[-1,0],[1,0],[b,h],[0,H],[-b,h]])


def pentagon_objective(v):
    p=pentagon(v)
    if v[2]<v[1]:return 10+v[1]-v[2]
    return -minimum_area(p,mesh=48)[0]/polygon_area(p)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--pentagon-search',action='store_true');parser.add_argument('--polygon-json');args=parser.parse_args()
    if args.polygon_json:
        d=json.loads(Path(args.polygon_json).read_text());p=np.array(d['vertices'],dtype=float)
        a,t=minimum_area(p,mesh=2048);print(json.dumps({'area':polygon_area(p),'numerical_triangle_area':a,'numerical_ratio':a/polygon_area(p),'angle':t}))
    elif args.pentagon_search:
        r=differential_evolution(pentagon_objective,[(1.01,1.16),(1.3,1.7),(1.4,1.8)],seed=123,popsize=12,maxiter=120,tol=1e-8,polish=True,disp=False)
        p=pentagon(r.x);a,t=minimum_area(p,mesh=2048)
        print(json.dumps({'parameters':r.x.tolist(),'vertices':p.tolist(),'numerical_ratio':a/polygon_area(p),'angle':t}))
    else:
        p=np.array([[-38,0],[38,0],[41,55],[0,57],[-41,55]])
        a,t=minimum_area(p,mesh=1024);print(json.dumps({'known_pentagon_numerical_ratio':a/polygon_area(p),'exact_published_ratio':794766/392605,'angle':t}))



def flush_minimum_area(p, return_candidates=False):
    """Finite floating-point candidate calculation using the flush-side lemma.

    Root finding and sign checks are floating point: still not a certificate.
    Every polygon edge is tried as a leg and as a hypotenuse. Hypotenuse
    cells have linear contact inequalities and a quartic critical equation.
    """
    p=np.asarray(p,dtype=float)
    candidates=[]
    for theta in leg_angles(p):
        candidates.append((float(frame_areas(p,theta)[0]),'leg',float(theta)))
    edges=np.roll(p,-1,axis=0)-p
    for edgei,edge in enumerate(edges):
        n=np.array([edge[1],-edge[0]]);m=np.array([-n[1],n[0]])
        D=n@n;d=p[edgei]@n;pn=p@n;pm=p@m
        en=edges@n;em=edges@m
        with np.errstate(divide='ignore',invalid='ignore'):
            vals=np.r_[en/em,-em/en]
        breaks=np.unique(np.r_[0,vals[np.isfinite(vals)&(vals>1e-12)],np.inf])
        for lo,hi in zip(breaks[:-1],breaks[1:]):
            t=(lo+hi)/2 if np.isfinite(hi) else lo+max(1,lo)
            pi=np.argmin(pn-t*pm);qi=np.argmin(t*pn+pm)
            A=d-pn[pi];B=pm[pi]-pm[qi];C=d-pn[qi]
            roots=np.roots([C,-B,3*(C-A),B,-A])
            tests=[x for x in (lo,hi) if 1e-12<x<np.inf]
            tests.extend(float(z.real) for z in roots if abs(z.imag)<1e-8 and lo-1e-10<=z.real<=hi+1e-10 and z.real>0)
            for tt in tests:
                v=(A+B*tt+C*tt*tt)**2/(2*D*tt*(1+tt*tt))
                candidates.append((float(v),'hypotenuse',(edgei,int(pi),int(qi),tt)))
    candidates.sort(key=lambda x:x[0])
    return candidates if return_candidates else candidates[0]


if __name__ == '__main__':
    main()
