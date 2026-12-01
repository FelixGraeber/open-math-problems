"""Directly sum the 34 printed harmonic series from MO 507679, independently of the modular proof."""
from math import fsum, log, pi, sqrt

# Source row, signature denominator, base of the binomial denominator,
# square of -log|q|/pi, Cohen-Guillera table row.
ROWS = [
    (1,2,-512,4,34), (2,2,-64,2,33), (3,2,4096,7,36),
    (4,4,648,4,18), (5,4,-1024,5,12), (6,4,48**2,6,19),
    (7,4,-63**2,7,13), (8,4,12**4,10,20), (9,4,28**4,18,21),
    (10,4,-12288,9,14), (11,4,-2**10*3**4,13,15), (12,4,-2**10*21**4,37,17),
    (13,4,1584**2,22,22), (14,4,396**4,58,23), (15,4,-2**14*3**4*5,25,16),
    (16,3,216,8/3,30), (17,3,1458,16/3,31), (18,3,-12**3,17/3,25),
    (19,3,-8640,25/3,26), (20,3,15**3,20/3,32), (21,3,-48**3,41/3,27),
    (22,3,-300**3,89/3,29), (23,3,-326592,49/3,28),
    (24,6,-2**15,11,2), (25,6,-15**3,7,1), (26,6,20**3,8,8),
    (27,6,54000,12,9), (28,6,66**3,16,10), (29,6,-96**3,19,3),
    (30,6,-3*160**3,27,4), (31,6,255**3,28,11), (32,6,-960**3,43,5),
    (33,6,-5280**3,67,6), (34,6,-640320**3,163,7)
]
M = {2: 64, 3: 108, 4: 256, 6: 1728}
FULL_WEIGHT = {2: 6, 3: 1, 4: 4, 6: 3}

for row, d, D, tau2, table in ROWS:
    nmax = 80000 if row == 2 else 140
    harm = [0.0]
    for j in range(1,6*nmax+1):
        harm.append(harm[-1]+1/j)
    s, t, z = 1/d, 1., M[d]/D
    correct_const = (pi*sqrt(tau2)-log(abs(D)))/FULL_WEIGHT[d]
    print_const = {16: (2*sqrt(6)*pi-3*log(6))/3, 24:(sqrt(11)*pi-5*log(2))/3}.get(row, correct_const)
    printed, corrected = [], []
    for n in range(nmax+1):
        H = {2: harm[2*n]-harm[n],
             3: 3*(harm[3*n]-harm[n])+2*(harm[2*n]-harm[n]),
             4: harm[4*n]-harm[n],
             6: (harm[6*n]-harm[3*n])+(harm[6*n]-harm[n])}[d]
        printed.append(t*(H+print_const))
        corrected.append(t*(H+correct_const))
        t *= z*(n+.5)*(n+s)*(n+1-s)/(n+1)**3
    raw, fixed = fsum(printed), fsum(corrected)
    print(f'{row:2}  printed {raw: .12g}  corrected {fixed: .3g}  table {table:2}')
    assert abs(fixed) < (3e-8 if row==2 else 3e-13)
    assert (abs(raw)>1e-4) == (row in (16,24))
