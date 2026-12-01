"""Compare formal mirror-map and elliptic theta expansions and the evaluation at z=1/4."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as R
from math import comb

N = 10

def add(x, y):
    return [x[i] + y[i] for i in range(N)]

def mul(x, y):
    return [sum((x[j] * y[i-j] for j in range(i+1)), R(0)) for i in range(N)]

def inv(x):
    y = [1 / x[0]]
    for i in range(1, N):
        y.append(-sum(x[j] * y[i-j] for j in range(1,i+1)) / x[0])
    return y

def compose(x, y):
    out = [R(0)] * N
    for t in reversed(x):
        out = mul(out, y)
        out[0] += t
    return out

def scale(s, x):
    return [s * t for t in x]

f = [R(comb(2*n,n)**3,64**n) for n in range(N)]
b = [a * sum((R(1,j) for j in range(n+1,2*n+1)), R(0)) for n,a in enumerate(f)]
r = scale(6,mul(b,inv(f)))
exp = [R(1)]
for n in range(1,N):
    exp.append(sum(j*r[j]*exp[n-j] for j in range(1,n+1))/n)
q_of_z = scale(R(1,64), [0]+exp[:-1])
# m=(theta2/theta3)^4 ; z=4m(1-m)
theta3=[R(0)]*N; theta3[0]=1
for n in range(1, N):
    if n*n < N:
        theta3[n*n]=2
theta2_bar=[R(0)]*N # theta2/(2*q^(1/4))
for n in range(N):
    if n*(n+1)<N:
        theta2_bar[n*(n+1)] = 1
t=mul(theta2_bar, inv(theta3))
t=mul(t,t); t=mul(t,t)
m=scale(16,[0]+t[:-1])
z=scale(4,add(m,scale(-1,mul(m,m))))
ident=compose(q_of_z,z)
assert ident == [R(0),R(1)]+[R(0)]*(N-2)
print('Verified q_mirror(z(theta(q))) = q mod q^10')
print('6B/F:',r[:5])

getcontext().prec=90
def agm(x,y):
    for _ in range(10): x,y=(x+y)/2,(x*y).sqrt()
    return x
# Salamin-Brent to compute pi.
a=D(1); b=1/D(2).sqrt(); t=D(1)/4; p=D(1)
for _ in range(8):
    an=(a+b)/2
    b=(a*b).sqrt()
    t=t-p*(a-an)**2
    a=an; p*=2
pi=(a+b)**2/(4*t)
z=D(1)/4; m=(1-(1-z).sqrt())/2
q_agm=(-pi*agm(1,(1-m).sqrt())/agm(1,m.sqrt())).exp()
q_cm=(-pi*D(3).sqrt()).exp()
F=D(0); H=D(0); A=D(1); delta=D(0)
for n in range(160):
    F+=A; H+=A*delta
    A*=D(2*n+1)**3/(32*D(n+1)**3)
    delta+=1/D(2*n+1)-1/D(2*n+2)
q_h=z/64*(6*H/F).exp()
print('q(evaluated independently via AGM)',q_agm)
print('q(evaluated through harmonic series)',q_h)
print('q(CM)',q_cm)
print('6H/F',6*H/F,'log256-pi*sqrt3',D(256).ln()-pi*D(3).sqrt())
assert max(abs(q_cm-q_h),abs(q_agm-q_cm))<D('1e-80')
