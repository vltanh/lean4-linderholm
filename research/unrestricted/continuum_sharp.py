"""Explore the exact quartic/parabolic continuum roof family.

This is a numerical research script, not a certificate of global optimality.
It invokes no Lean/Lake/build/CI command. NumPy and SciPy are used only for
quadrature, root finding, and parameter exploration. The equations and hand
proof obligations are documented in docs/unrestricted/continuum-sharp-candidate.md.
"""
from dataclasses import dataclass
from functools import lru_cache
from fractions import Fraction as F
import argparse
import math
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq, minimize


@dataclass
class Roof:
    b: float
    h: float
    M: float = None

    def __post_init__(self):
        self.B = self.b + 1.0
        self.d = self.b - 1.0
        self.side = 2*self.b*self.h*(self.h*self.h-self.d*self.d)/(self.h*self.h+self.d*self.d)
        if self.M is None:
            self.M = self.side
        if not (self.b > 1 and self.h > 1 and self.M > 2):
            raise ValueError("outside the studied parameter region")
        self.y0 = math.sqrt(2*self.M)-1
        discriminant = (self.B*self.B+self.h*self.h)**2-4*self.M*self.M
        if discriminant <= 0:
            raise ValueError("no shoulder tangent")
        self.ts = (self.B*self.B-self.h*self.h-math.sqrt(discriminant))/(2*(self.M+self.h*self.B))
        if not (0 < self.ts < self.B/self.h):
            raise ValueError("wrong shoulder tangent branch")
        self.xs, self.ys = self.parabola(self.ts)
        if not (0 < self.xs < self.b):
            raise ValueError("shoulder tangent does not meet the arc internally")
        # The first support-function crossing is the quartic-to-parabola join.
        def gap(x):
            y = self.central(x)
            t = self.central_t(x, y)
            return y+t*x-self.H(t)
        grid = np.linspace(0, min(self.xs, .75), 33)
        intervals = [(a, b) for a,b in zip(grid[:-1], grid[1:]) if gap(a)>0 and gap(b)<0]
        if not intervals:
            raise ValueError("no first quartic/parabola support crossing")
        self.xc = brentq(gap, *intervals[0], xtol=2e-14)
        self.yc = self.central(self.xc)
        self.tc = self.central_t(self.xc, self.yc)
        self.xj, self.yj = self.parabola(self.tc)
        if not (0 < self.tc < self.ts and self.xc < self.xj < self.xs):
            raise ValueError("wrong convex joining order")

    def central(self, x):
        # On this positive branch dF/dy is positive.
        return brentq(lambda y:(x*x+y*y-1)**2+8*self.M*y-4*self.M*self.M,
                      0, self.y0+1e-9, xtol=2e-14)

    def central_t(self, x, y=None):
        if y is None:
            y=self.central(x)
        q=x*x+y*y-1
        return x*q/(y*q+2*self.M)

    def H(self, t):
        return self.M*(1+t*t)/(self.B-self.h*t)-t

    def parabola(self, t):
        x=self.M*(2*self.B*t-self.h*t*t+self.h)/(self.B-self.h*t)**2-1
        return x, self.H(t)-t*x

    def Hpp(self, t):
        return 2*self.M*(self.B*self.B+self.h*self.h)/(self.B-self.h*t)**3

    def area(self):
        central=quad(self.central,0,self.xc,epsabs=2e-12,epsrel=2e-12)[0]
        bridge=(self.xj-self.xc)*(self.yj+self.yc)/2
        parabola=quad(lambda t:self.parabola(t)[1]*self.Hpp(t),self.tc,self.ts,
                      epsabs=2e-12,epsrel=2e-12)[0]
        shoulder=(self.b-self.xs)*(self.h+self.ys)/2
        return 2*(central+bridge+parabola+shoulder)-self.d*self.h

    def ratio(self):
        return 2*self.M/self.area()

    def polygon(self, n=128):
        central=np.array([(x,self.central(x)) for x in np.linspace(0,self.xc,n)])
        outer=np.array([self.parabola(t) for t in np.linspace(self.tc,self.ts,n)])
        half=np.vstack([central,outer,[[self.b,self.h]]])
        # Counterclockwise: bottom base, right shoulder, roof right-to-left.
        return np.vstack([[[-1.,0.],[1.,0.]],half[::-1],half[1:]*[-1,1]])

    def describe(self):
        return dict(b=self.b,h=self.h,M=self.M,area=self.area(),ratio=self.ratio(),
                    central_end=(self.xc,self.yc),common_tangent=self.tc,
                    parabola_start=(self.xj,self.yj),parabola_end=(self.xs,self.ys),
                    shoulder_tangent=self.ts,side_tangent=self.d/self.h)


def frame_products(p, theta):
    theta=np.asarray(theta)
    c,s=np.cos(theta),np.sin(theta)
    xx=p[:,0,None]*c+p[:,1,None]*s
    yy=-p[:,0,None]*s+p[:,1,None]*c
    xx-=xx.min(axis=0); yy-=yy.min(axis=0)
    dx=np.roll(xx,-1,axis=0)-xx;dy=np.roll(yy,-1,axis=0)-yy
    a=dx*dy;bb=xx*dy+yy*dx
    with np.errstate(divide='ignore',invalid='ignore'):
        t=np.where(a<0,np.clip(-bb/(2*a),0,1),0)
    return ((xx+t*dx)*(yy+t*dy)).max(axis=0)


def objective(z):
    try:
        r=Roof(*z)
        return -r.ratio()
    except (ValueError,OverflowError,ZeroDivisionError):
        return 1e3+sum(float(x*x) for x in z)


@dataclass(frozen=True)
class RationalInterval:
    """Small exact interval type; no floating point is used by rational_audit."""
    lo: F
    hi: F = None

    def __post_init__(self):
        object.__setattr__(self, 'lo', F(self.lo))
        object.__setattr__(self, 'hi', F(self.lo if self.hi is None else self.hi))
        assert self.lo <= self.hi

    @staticmethod
    def lift(other):
        return other if isinstance(other,RationalInterval) else RationalInterval(other)

    def __add__(self, other):
        other=self.lift(other)
        return RationalInterval(self.lo+other.lo,self.hi+other.hi)
    __radd__=__add__

    def __neg__(self):
        return RationalInterval(-self.hi,-self.lo)

    def __sub__(self, other):
        return self+-self.lift(other)

    def __rsub__(self, other):
        return self.lift(other)+-self

    def __mul__(self, other):
        other=self.lift(other)
        ends=[a*b for a in (self.lo,self.hi) for b in (other.lo,other.hi)]
        return RationalInterval(min(ends),max(ends))
    __rmul__=__mul__

    def __truediv__(self, other):
        other=self.lift(other)
        assert not other.lo <= 0 <= other.hi
        return self*RationalInterval(1/other.hi,1/other.lo)

    def __rtruediv__(self, other):
        return self.lift(other)/self

    def __pow__(self, n):
        assert isinstance(n,int) and n>=0
        result=RationalInterval(1)
        for _ in range(n):
            result=result*self
        return result


def rational_audit():
    """Check the displayed finite rational inequalities, including area < 3.14281507.

    The mathematical coverage argument is in the accompanying note. This is
    an independently rerunnable arithmetic aid, not a global optimization
    program and not a Lean kernel check.
    """
    I=RationalInterval
    b=F(273,250); h=F(29391,20000); B=b+1; d=b-1
    M=2*b*h*(h*h-d*d)/(h*h+d*d)
    C=B*B+h*h
    polynomial=lambda x,y:(x*x+y*y-1)**2+8*M*y-4*M*M
    H=lambda t:M*(1+t*t)/(B-h*t)-t
    xp=lambda t:M*(2*B*t-h*t*t+h)/(B-h*t)**2-1
    yp=lambda t:H(t)-t*xp(t)

    def central_point(x):
        # Exact integer bisection of the unique root in (1,1.53).
        scale=10**24
        lo,hi=scale,153*scale//100
        while hi-lo>1:
            mid=(lo+hi)//2
            if polynomial(x,F(mid,scale))<0:
                lo=mid
            else:
                hi=mid
        assert polynomial(x,F(lo,scale))<=0<=polynomial(x,F(hi,scale))
        return I(F(lo,scale),F(hi,scale))

    def central_interval(x):
        x=I.lift(x)
        return I(central_point(x.hi).lo,central_point(x.lo).hi)

    def tangent(x,y):
        q=x*x+y*y-1
        return x*q/(y*q+2*M)

    assert F('3.18')<M<F('3.185')
    assert h*h<b*b+1
    assert polynomial(1,1)<0<polynomial(1,F('1.43'))
    assert F('1.43')<h-d/3
    assert polynomial(F('.36'),F('1.51'))<0
    assert polynomial(0,F('1.53'))>0
    k=F(15227,10000); a=F(3,50); c=F(71,100)
    assert polynomial(F(1,10),k)<0
    endpoint_checks={
        'upward-negative endpoint':b*(h+B)-M,
        'downward r endpoint':2*h*(h*h+b*b-1)/(h*h+d*d)-M,
        'downward one endpoint':h+B-M,
        'negative small zero':B*k-M,
        'negative small a':(B+h*a)*(k-F(9,10)*a)-M*(1+a*a),
        'negative shoulder a':(B+h*a)*(h+d*a)-M*(1+a*a),
        'negative shoulder c':(B+h*c)*(h+d*c)-M*(1+c*c),
        'negative midpoint c':(b+h*c)*(h+b*c)-M*(1+c*c),
        'negative midpoint one':(b+h)**2-2*M,
    }
    assert all(value>0 for value in endpoint_checks.values())
    displayed_lowers=[F('.7'),F('.004'),F('.37'),F('.001'),F('.006'),
                      F('.02'),F('.022'),F('.0039'),F('.19')]
    assert all(value>lower for value,lower in zip(endpoint_checks.values(),displayed_lowers))
    assert -polynomial(F(1,10),k)>F('.0058')

    ts=I(F('.0597663637779305'),F('.0597663637779307'))
    shoulder_polynomial=lambda t:(M+h*B)*t*t+(h*h-B*B)*t+M-h*B
    assert shoulder_polynomial(ts.lo)>0>shoulder_polynomial(ts.hi)
    assert 0<ts.lo<ts.hi<d/h
    xs,ys=xp(ts),yp(ts)
    assert F('.35914')<xs.lo<xs.hi<F('.35915')
    assert h<ys.lo<ys.hi<F('1.514')
    assert F('1.513204')<central_interval(xs).lo<central_interval(xs).hi<F('1.513206')
    assert tangent(xs,central_interval(xs)).lo>F('.05983')>ts.hi

    xc=I(F('.2282587966538'),F('.2282587966539'))
    def join_gap(x):
        y=central_point(x)
        t=tangent(I(x),y)
        return y+t*x-H(t)
    assert join_gap(xc.lo).lo>0>join_gap(xc.hi).hi
    left_y=I(F('1.51950812478446720362'),F('1.51950812478446720364'))
    right_y=I(F('1.51950812478446352146'),F('1.51950812478446352147'))
    for x,y in [(xc.lo,left_y),(xc.hi,right_y)]:
        assert polynomial(x,y.lo)<0<polynomial(x,y.hi)
    left_t=tangent(I(xc.lo),left_y);right_t=tangent(I(xc.hi),right_y)
    assert (left_y+left_t*xc.lo-H(left_t)).lo>0
    assert (right_y+right_t*xc.hi-H(right_t)).hi<0
    yc=central_interval(xc);tc=tangent(xc,yc)
    xj,yj=xp(tc),yp(tc)
    assert 0<tc.lo<tc.hi<ts.lo
    assert 0<xc.lo<xc.hi<xj.lo<xj.hi<xs.lo<xs.hi<b
    assert 0<xp(I(0)).lo<=xp(I(0)).hi<xc.lo

    # Quantitative curvature comparison, valid for 0<=x<=.36.
    xmax=F('.36');ymin=F('1.51');ymax=F('1.53')
    mmin=F('3.18');mmax=F('3.19')
    qmin=ymin*ymin-1;qmax=xmax*xmax+ymax*ymax-1
    Dmin=ymin*qmin+2*mmin;tmax=xmax*qmax/Dmin
    central_curvature=(qmax*(1+tmax*tmax)/(ymin*qmax+2*mmin)
                       +8*mmax*mmax*xmax*xmax/Dmin**3)
    outer_curvature=(F('2.092')-F('1.47')*F('.06'))**3/(2*F('3.185')*(F('2.092')**2+F('1.47')**2))
    assert central_curvature<F(191,1000)<F(193,1000)<outer_curvature

    # A rational polynomial above the central quartic on [0,.23].
    pc=[F('1.52366303'),F('-.078828135'),F('-.017706507'),F('.001943683')]
    def add(left,right):
        out=[F(0)]*max(len(left),len(right))
        for j,v in enumerate(left):out[j]+=v
        for j,v in enumerate(right):out[j]+=v
        return out
    def multiply(left,right):
        out=[F(0)]*(len(left)+len(right)-1)
        for j,v in enumerate(left):
            for ell,w in enumerate(right):out[j+ell]+=v*w
        return out
    pp=add(multiply(pc,pc),[F(-1),F(1)])
    residual=add(multiply(pp,pp),[8*M*v for v in pc])
    residual[0]-=4*M*M
    z=F('0.23')**2
    negative_bounds={1:F('0.000000002'),2:F('0.000000009'),5:F('.001004'),
                     6:F('.000020'),8:F('.000001561'),11:F('.000000000521')}
    assert residual[0]>F(18,10**9)
    assert [j for j,v in enumerate(residual) if v<0]==list(negative_bounds)
    assert all(-residual[j]<bound for j,bound in negative_bounds.items())
    assert sum(bound*z**j for j,bound in negative_bounds.items())<F(1,10**9)
    residual_lower=residual[0]+sum(min(F(0),v)*z**j for j,v in enumerate(residual) if j)
    assert residual_lower>F(17,10**9)
    assert pc[0]+sum(min(F(0),v)*z**j for j,v in enumerate(pc) if j)>1
    upper_central_integral=sum(v*xc.hi**(2*j+1)/F(2*j+1) for j,v in enumerate(pc))

    def primitive(t):
        u=B-h*t
        return (4*M*M*C*C/(3*h**3*u**3)
                -M*M*B*C*C/(2*h**3*u**4)
                -M*M*B*C/(h**3*u**2))
    bridge=(xj-xc)*(yj+yc)/2
    outer_integral=primitive(ts)-primitive(tc)
    shoulder=(b-xs)*(h+ys)/2
    area_upper=2*(upper_central_integral+bridge.hi+outer_integral.hi+shoulder.hi)-d*h
    assert upper_central_integral<F('.347474810')
    assert bridge.hi<F('.023045675')
    assert outer_integral.hi<F('.175472189')
    assert shoulder.hi<F('1.093014158')
    # Also check the deliberately wider, hand-printable intervals in the note.
    displayed={
        'yc':I(F('1.519508124784'),F('1.519508124785')),
        'tc':I(F('.036821639169'),F('.036821639170')),
        'xj':I(F('.243428120805'),F('.243428120806')),
        'yj':I(F('1.518949565404'),F('1.518949565405')),
        'xs':I(F('.359146626280'),F('.359146626281')),
        'ys':I(F('1.513349981329'),F('1.513349981330')),
    }
    for name,value in [('yc',yc),('tc',tc),('xj',xj),('yj',yj),('xs',xs),('ys',ys)]:
        assert displayed[name].lo<value.lo<=value.hi<displayed[name].hi
    assert ((displayed['xj']-xc)*(displayed['yj']+displayed['yc'])/2).hi<F('.023045675')
    assert (primitive(ts)-primitive(displayed['tc'])).hi<F('.175472189')
    assert ((b-displayed['xs'])*(h+displayed['ys'])/2).hi<F('1.093014158')
    displayed_area_bound=F('3.14281507')
    ratio_bound=F('2.02648738')
    assert area_upper<displayed_area_bound
    assert 2*M>ratio_bound*displayed_area_bound
    print('Exact rational audit passed.')
    print('M =',M)
    print('All orientation endpoint inequalities are positive.')
    print('Quartic/parabola joining and curvature inequalities hold.')
    print('Area(K) <',displayed_area_bound,'and R(K) >',ratio_bound)
    print('No global-optimality claim and no Lean/build/CI execution.')
    return dict(central_integral_upper=I(upper_central_integral),
                bridge=bridge,outer_integral=outer_integral,shoulder=shoulder,
                area_upper=I(area_upper),yc=yc,tc=tc,xj=xj,yj=yj,xs=xs,ys=ys)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--optimize',action='store_true')
    parser.add_argument('--angles',type=int,default=0)
    parser.add_argument('--certify',action='store_true')
    args=parser.parse_args()
    if args.certify:
        rational_audit()
        return
    r=Roof(1.091968785,1.469472656)
    print('Published-parameter continuum:',r.describe())
    if args.optimize:
        out=minimize(objective,[r.b,r.h],method='Nelder-Mead',
                     options={'xatol':2e-12,'fatol':2e-14,'maxiter':1500})
        r=Roof(*out.x)
        print('Family numerical optimizer:',out.success,out.message)
        print(r.describe())
    if args.angles:
        p=r.polygon()
        theta=np.linspace(0,2*math.pi,args.angles,endpoint=False)
        products=frame_products(p,theta)
        k=int(np.argmin(products))
        print('Inscribed sampled polygon, numerical orientation audit:',
              {'minimum_product':float(products[k]),'angle':float(theta[k]),
               'target_M':r.M,'max_product':float(products.max()),
               'minimum_gap':float(products[k]-r.M)})

if __name__=='__main__':
    main()
