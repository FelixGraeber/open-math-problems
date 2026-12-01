from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from math import comb,factorial
def enumerate_tables(n):
    @lru_cache(None)
    def count(mask,a,b):
        if not mask:return 1
        total=0
        for x,y in combinations([i for i in range(2*n) if mask>>i&1],2):
            odd=sum(v>w for v in (a,b) for w in (x,y))%2
            total+=(1-2*odd)*count(mask^(1<<x)^(1<<y),x,y)
        return total
    return (2**n)*count((1<<(2*n))-1,-1,-1)
def step(f):
    # Differentiate twice: (Kf)'' = 2 f. The derivative vanishes at 1; its value at 0 is integral f.
    value=sum(c/(i+1) for i,c in enumerate(f))
    return [value, -2*value]+[2*c/((i+1)*(i+2)) for i,c in enumerate(f)]
a=[1];f=[Fraction(1)]
for n in range(1,13):
    a.append(2**n+sum((j-1)*2**j*comb(2*n,2*j)*a[n-j] for j in range(2,n+1)))
    via_area=factorial(2*n)*sum(c/(i+1) for i,c in enumerate(f))
    assert a[n]==via_area
    if n<=6:assert a[n]==enumerate_tables(n)
    f=step(f)
print(a[:8])
print('Exact signed enumeration n=1..6 and kernel integration n=1..12 agree with recurrence.')
