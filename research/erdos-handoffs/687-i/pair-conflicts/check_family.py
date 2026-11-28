"""Check the local factors, the collision volume, the wheel bound and sample graphs."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, log

def require(test):
    if not test:
        raise ArithmeticError('Arithmetic cross-check failed')

def prime_flags(n):
    flags=bytearray([1])*(n+1)
    flags[:2]=b'\0\0'
    for d in range(2,isqrt(n)+1):
        if flags[d]:
            flags[d*d::d] = bytes(len(flags[d*d::d]))
    return flags

def local_factors():
    # One configuration and its three possible shared coordinates.
    for ell in (2,3,5,7,11,13,17,19):
        prob=F(ell-1,ell)
        valid=lambda vals: all(n % ell for n in vals)
        m=sum(valid([h,u,u+2*h]) for h,u in product(range(ell),repeat=2))
        one=F(m,ell**2)/prob**3
        expected=F(1-(1 if ell==2 else 2)*F(1,ell),1)/prob**2
        require(one==expected)
        for a,b in ((1,2),(2,1),(-2,1)):
            total=sum(valid([h,u,v,a*u+b*h,a*v+b*h]) for h,u,v in product(range(ell),repeat=3))
            require(F(total,ell**3)/prob**5==one**2)
    print('Local factors agree for the three types of shared coordinate at all primes through 19.')

def integration():
    # For [0,1]^2 mapped by t=q+2p the section length has breakpoints 0,1,2,3.
    nodes=[(0,F(0)),(1,F(1,2)),(2,F(1,2)),(3,F(0))]
    vol=sum((b-a)*(u*u+u*v+v*v)/3 for (a,u),(b,v) in zip(nodes,nodes[1:]))
    require(vol==F(5,12))
    width=F(2,9)
    density=width/(2+vol)
    require(density==F(8,87) and 1/(1-density)==F(87,79))
    print('Collision volume = 5/12 on the unit box; guaranteed pair density = 8/87.')

def wheel():
    alpha=F(1,9)
    heights=[max(sum(gcd(a+i,30)==1 for i in range(k+1)) for a in range(30)) for k in range(22)]
    jumps=[k for k in range(1,22) if heights[k]>heights[k-1]]
    require(jumps==[2,6,8,12,16,20] and heights[-1]==7)
    def integral(c):
        span=c-alpha
        return sum(max(F(0), min(F(1),span/k if k else F(1))-max(alpha,span/(k+1)))*h
                   for k,h in enumerate(heights))
    for c in (F(249,100),F(307,123), F(5,2)):
        require(integral(c)==F(11,9)+F(39,80)*(c-alpha))
    gap=F(5,2)-alpha-integral(F(5,2))
    require(gap==F(1,480) and integral(F(307,123))==F(307,123)-alpha)
    print('Wheel jumps:',jumps,'; limsup bound = 307/123; strict margin at 5/2 = 1/480.')

def example(h):
    flags=prime_flags(h)
    values=[i for i in range(h//9+1,h//3+1) if flags[i]]
    shared_p=Counter();shared_q=Counter();shared_t=Counter()
    for p in values:
        for q in values:
            t=q+2*p
            if flags[t]:
                shared_p[p]+=1;shared_q[q]+=1;shared_t[t]+=1
    m=sum(shared_p.values())
    d=sum(v*v for counter in (shared_p,shared_q,shared_t) for v in counter.values())-2*m
    require(m==sum(shared_q.values())==sum(shared_t.values()))
    if h<=900:
        edges=[(p,q,q+2*p) for p,q in product(values,repeat=2) if flags[q+2*p]]
        require(d==sum(p==a or q==b or t==c for p,q,t in edges for a,b,c in edges))
    print(f'H={h}, candidates={m}, ordered conflicts including self={d}, '
          f'guaranteed pairs={-(-(m*m)//d)}, normalized ratio={m*m*log(h)/(d*h):.5f}.')

def threshold(x):
    h=31*x//30
    flags=prime_flags(h)
    low=x//3
    need=sum(flags[x+1:h+1])
    eligible=sum(flags[low+1:(h-low)//2+1])
    first_prime=next(p for p in range(x+1,h+1) if flags[p])
    require(need>eligible and first_prime<3*(2*x//5))
    # Independent parity check at the smaller scale: enumerate populated
    # residue classes and count colors whose actual maximum is two.
    if x==9000:
        survivors=[q for q in range(low+1,h+1) if flags[q]]
        pairs=0
        for p in range(low+1,x+1):
            if flags[p]:
                highest=max(Counter(q%p for q in survivors).values())
                require(highest<=2)
                pairs+=highest==2
        require(pairs<=eligible)
    print(f'x={x}, frozen at x/3, h={h}: {need} excess survivors, '
          f'at most {eligible} primes could save a choice.')

if __name__=='__main__':
    local_factors()
    integration()
    wheel()
    for height in (900,9000,36000,90000):
        example(height)
    for x in (9000,36000,90000):
        threshold(x)
