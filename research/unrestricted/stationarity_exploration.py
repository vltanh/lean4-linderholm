"""Exact fixed-cage scalar replay and numerical curvature-obstacle test.

The --cage-audit mode checks only explicit rational comparisons in the
written fixed-cage proof. The default mode is a numerical diagnostic for
a necessary first-variation condition, not a proof of local or global
optimality. Neither mode executes a Lean/build/CI command.
"""
from dataclasses import dataclass
import argparse
from fractions import Fraction as F
import numpy as np
from numpy.polynomial.legendre import leggauss
from continuum_sharp import Roof


def green(theta):
    theta=np.asarray(theta)%(2*np.pi)
    return ((np.pi-theta)*np.sin(theta))/(2*np.pi)-np.cos(theta)/(4*np.pi)


def reflect(a):
    return (np.pi-np.asarray(a))%(2*np.pi)


def atoms(frame_u,frame_v,X,Y):
    """Atomic coefficients of the support-linear sqrt(area) functional."""
    u=np.asarray(frame_u);v=np.asarray(frame_v)
    f=np.sqrt(2*X*Y);L=np.hypot(X,Y)
    vectors=np.vstack([-u,-v,(Y*u+X*v)/L])
    return np.arctan2(vectors[:,1],vectors[:,0]),np.array([Y,X,L])/f


@dataclass
class Calibration:
    roof: Roof
    quadrature: int = 160

    def __post_init__(self):
        r=self.roof
        self.arc_angles=[];self.arc_weights=[]
        nodes,weights=leggauss(self.quadrature)
        for x,wx in zip(r.xc*nodes,r.xc*weights):
            y=r.central(x);t=r.central_t(x,y)
            theta=.5*np.arctan2((1-x*x+y*y)/2,x*y)
            u=np.array([np.cos(theta),np.sin(theta)])
            v=np.array([-np.sin(theta),np.cos(theta)])
            X=(x+1)*u[0]+y*u[1]
            Y=(x-1)*v[0]+y*v[1]
            aa,ww=atoms(u,v,X,Y)
            self.add(aa,ww*wx*np.sqrt(1+t*t)/ww[2])
        for t,wt in zip((r.tc+r.ts)/2+(r.ts-r.tc)/2*nodes,(r.ts-r.tc)/2*weights):
            aa,ww=self.outer(t)
            ds=r.Hpp(t)*np.sqrt(1+t*t)*wt
            self.add(aa,ww*ds/ww[1],True)
        self.arc_angles=np.array(self.arc_angles);self.arc_weights=np.array(self.arc_weights)
        aa,cw=self.central(r.xc)
        ao,ow=self.outer(r.tc)
        self.bridge_length=(r.xj-r.xc)*np.sqrt(1+r.tc*r.tc)
        self.outer_length=(r.b-r.xs)*np.sqrt(1+r.ts*r.ts)
        self.flank_length=np.hypot(r.d,r.h)
        self.bridge_c=self.symmetric(aa,cw*self.bridge_length/cw[2])
        self.bridge_o=self.symmetric(ao,ow*self.bridge_length/ow[1])
        aa,ww=self.outer(r.ts)
        self.outer_endpoint=self.symmetric(aa,ww/ww[1])
        aa,ww=self.side()
        self.side_endpoint=self.symmetric(aa,ww/ww[0])
        self.poly=r.polygon(600)

    def add(self,a,w,symmetric=False):
        self.arc_angles.extend(a);self.arc_weights.extend(w)
        if symmetric:self.arc_angles.extend(reflect(a));self.arc_weights.extend(w)

    @staticmethod
    def symmetric(a,w):
        return np.r_[a,reflect(a)],np.r_[w,w]

    def central(self,x):
        r=self.roof;y=r.central(x)
        theta=.5*np.arctan2((1-x*x+y*y)/2,x*y)
        u=np.array([np.cos(theta),np.sin(theta)])
        v=np.array([-np.sin(theta),np.cos(theta)])
        X=(x+1)*u[0]+y*u[1];Y=(x-1)*v[0]+y*v[1]
        return atoms(u,v,X,Y)

    def outer(self,t):
        r=self.roof;norm=np.sqrt(1+t*t)
        u=np.array([-1,t])/norm;v=np.array([-t,-1])/norm
        X=(r.B-r.h*t)/norm;Y=(r.H(t)+t)/norm
        return atoms(u,v,X,Y)

    def side(self):
        r=self.roof;t=r.d/r.h;norm=np.sqrt(1+t*t)
        u=np.array([1,t])/norm;v=np.array([-t,1])/norm
        X=2*r.b/norm;Y=(r.h-r.d*t)/norm
        return atoms(u,v,X,Y)

    @staticmethod
    def potential(phi,measure):
        a,w=measure
        return green(np.atleast_1d(phi)[:,None]-a[None,:])@w

    def h(self,phi):
        phi=np.atleast_1d(phi)
        return (self.poly[:,0,None]*np.cos(phi)+self.poly[:,1,None]*np.sin(phi)).max(axis=0)

    def raw_columns(self,phi):
        phi=np.atleast_1d(phi)
        base=self.h(phi)-self.potential(phi,(self.arc_angles,self.arc_weights))-self.potential(phi,self.bridge_o)
        bridge=self.potential(phi,self.bridge_o)-self.potential(phi,self.bridge_c)
        outer=-self.potential(phi,self.outer_endpoint)
        side=-self.potential(phi,self.side_endpoint)
        raw=np.column_stack([base,bridge,outer,side])
        if len(phi)==1 and phi[0]==np.pi/2:return raw
        top=self.raw_columns(np.array([np.pi/2]))[0]
        return raw-np.sin(phi)[:,None]*top[None,:]

    def solve(self):
        r=self.roof
        angles=np.array([-np.pi/2,-np.arctan(r.d/r.h)])
        rows=self.raw_columns(angles)
        # The two complementarity equations determine outer/flank mass
        # affinely in the central share kappa of the bridge atom.
        coefficients=-np.linalg.solve(rows[:,2:],rows[:,:2])
        return coefficients



def cage_rational_audit():
    """Exact arithmetic for the fixed-cage theorem; no optimization is used."""
    b=F(273,250);h=F(29391,20000);B=b+1;d=b-1;r=d/h
    M0=2*b*h*(h*h-d*d)/(h*h+d*d)
    lower=F(31,10);upper=F(637,200);X=F(9,25)
    poly=lambda m,x,y:(x*x+y*y-1)**2+8*m*y-4*m*m
    parabola_residual=lambda m,x,y:(B*(x+1)+h*y)**2-4*m*(m+h*(x+1)-B*y)
    xp=lambda m,t:m*(2*B*t-h*t*t+h)/(B-h*t)**2-1
    shoulder=lambda m,t:(m+h*B)*t*t+(h*h-B*B)*t+m-h*B
    assert lower<M0<upper
    assert 0<r<F(1,10)
    assert poly(lower,1,1)<0<poly(M0,1,F(143,100))
    assert F(143,100)<h
    assert parabola_residual(M0,1,h)>0
    assert shoulder(lower,0)>0>shoulder(M0,r)
    tslo=F('0.0597663637779305');tshi=F('0.0597663637779307')
    assert shoulder(M0,tslo)>0>shoulder(M0,tshi)
    assert xp(M0,tshi)<X
    assert xp(lower,0)>0 and xp(M0,0)<F(1,10)
    assert h-B/5-h/100>0
    assert xp(M0,-F(1,10))<0 and xp(lower,F(1,10))>X
    yl=F(7,5);yu=F(153,100)
    assert poly(lower,X,yl)<0<poly(M0,0,yu)
    ql=yl*yl-1;qu=X*X+yu*yu-1
    Dl=yl*ql+2*lower;Du=yu*qu+2*upper
    assert 2*(lower-yu)/Du>F(9,25)
    assert 2*(upper-yl)/Dl<F(3,5)
    assert X*F(3,5)*4*upper*yu/(Dl*Dl)<F(1,10)
    assert -F(9,25)+(b-X)/10<0
    fXlo=F('1.5131536052164');fXhi=F('1.5131536052165')
    assert poly(M0,X,fXlo)<0<poly(M0,X,fXhi)
    qlo=X*X+fXlo*fXlo-1;qhi=X*X+fXhi*fXhi-1
    surplus=h-fXhi+(b-X)*X*qlo/(fXhi*qhi+2*M0)
    assert surplus>F(3,10000)
    assert F(101,100)/(B-h/10)<F(3,5)
    k=F(15227,10000)
    assert M0/B<k and poly(M0,F(1,10),k)<0
    growth=F(3,5)*(b+X)
    assert growth==F(1089,1250)
    assert growth*M0<B*h
    assert 2*lower/(B*h)<F(101,50)
    s=2*b*h/(h*h-d*d)
    assert s<2 and h-s*d>F(4,5)
    assert F(1,10)*(d+s*h)<F(4,5)
    print('Exact fixed-cage scalar audit passed.')
    print('M0 =',M0,'; core area =',B*h,'; area-growth constant =',growth)
    print('All root signs, derivative bounds, truncation signs and ratio comparisons passed.')
    print('This arithmetic replay does not prove an unrestricted contact-class reduction.')


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--quadrature',type=int,default=160)
    ap.add_argument('--cage-audit',action='store_true')
    args=ap.parse_args()
    if args.cage_audit:
        cage_rational_audit();return
    r=Roof(1.0920021672677134,1.46954842346277)
    c=Calibration(r,args.quadrature);coeff=c.solve()
    print('Diagnostic only: no local/global optimality certificate.')
    print('Outer face length',c.outer_length,'flank length',c.flank_length)
    print('Rows are outer/flank mass; columns constant and kappa coefficient:')
    print(coeff)
    for kappa in np.linspace(0,1,9):
        j,q=coeff@np.array([1,kappa])
        phi=np.linspace(-np.pi/2,np.pi/2,1801)
        values=c.raw_columns(phi)@np.array([1,kappa,j,q])
        print(dict(kappa=float(kappa),outer_mass=float(j),flank_mass=float(q),
                   all_masses_nonnegative=bool(j>=0 and q>=0),
                   within_face_lengths=bool(j<=c.outer_length and q<=c.flank_length),
                   sampled_potential_min=float(values.min()),sampled_potential_max=float(values.max())))

if __name__=='__main__':main()
