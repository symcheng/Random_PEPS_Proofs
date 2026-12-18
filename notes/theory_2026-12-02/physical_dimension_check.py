"""Exact contour certificates for general physical dimension on square tori."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import factorial, prod

# Weights on lexicographic states (four labels) or least representatives of pair-relabeling orbits (eight labels).
# The proof also takes a maximum with the exact external-leg floor.
GAUGES = {
    (2, 18): (
        10000, 7263, 7263, 10000, 5000, 7263, 5886, 5886, 7263, 7263, 5886, 10000, 7263, 7264, 5916, 5886,
        7263, 7263, 10000, 5916, 7264,
    ),
    (3, 9): (
        10000, 5705, 5705, 10000, 3333, 5705, 3533, 3533, 5705, 5705, 3533, 10000, 5705, 5707, 3568, 3533,
        5705, 5705, 10000, 3568, 5707,
    ),
    (4, 5): (
        10000, 4526, 2500, 2196, 4483, 2221, 2500, 2965, 1285, 625, 1519, 709, 1522, 711, 3394, 1519,
        1385, 718, 2085, 625, 1022, 2064, 1033, 677, 650, 301, 1125, 536, 1118, 534, 2410, 1122,
        873, 537, 677, 651, 302, 1118, 533, 1121, 535, 2401, 873, 538, 2500, 1414, 1122, 5285,
        1886, 1129, 625, 1500, 670, 303, 537, 1120, 534, 873, 765, 537, 1499, 670, 1373, 672,
        1118, 533, 867, 536, 650, 534, 533, 864, 867, 536, 536, 765, 1868, 625, 189, 625,
        191, 236, 132, 132, 256, 132, 243, 133, 625, 256, 133, 243, 577, 313, 314, 606,
        317, 504, 1011, 510, 262, 261, 417, 262, 261, 418, 263, 309, 261, 359, 262, 308,
        629, 310, 260, 414, 261, 412, 414, 261, 261, 359, 2046, 1022, 731, 421, 516, 265,
        360, 264, 623, 360, 416, 263, 264, 359, 1255, 631, 722, 416, 415, 623, 311, 262,
        263, 360, 359, 263,
    ),
    (5, 4): (
        10000, 3788, 2000, 1513, 3769, 1530, 2000, 2326, 831, 400, 945, 365, 946, 365, 2540, 945,
        880, 369, 1450, 400, 582, 1441, 589, 449, 340, 165, 622, 245, 616, 243, 1610, 620,
        473, 244, 448, 340, 165, 616, 242, 615, 242, 1599, 472, 244, 2000, 892, 618, 4256,
        1236, 622, 400, 929, 345, 165, 244, 615, 242, 473, 405, 243, 928, 345, 868, 346,
        614, 241, 469, 243, 340, 243, 241, 468, 469, 242, 242, 404, 1222, 400, 103, 400,
        104, 130, 59, 60, 141, 60, 132, 60, 400, 141, 60, 132, 312, 135, 135, 323,
        136, 234, 578, 237, 98, 97, 186, 98, 97, 186, 98, 132, 97, 157, 97, 131,
        330, 132, 97, 184, 97, 184, 184, 97, 97, 157, 1434, 585, 394, 188, 240, 98,
        156, 98, 326, 157, 185, 98, 98, 156, 811, 331, 388, 185, 184, 326, 132, 97,
        97, 157, 156, 97,
    ),
    (6, 3): (
        10000, 3246, 1667, 1099, 3235, 1113, 1667, 2020, 624, 301, 662, 221, 671, 225, 2037, 662,
        636, 231, 1060, 278, 360, 1056, 364, 353, 204, 113, 379, 127, 374, 126, 1148, 377,
        285, 126, 353, 208, 113, 374, 125, 373, 125, 1138, 284, 126, 1667, 629, 376, 3549,
        871, 378, 304, 630, 201, 113, 126, 373, 125, 285, 240, 126, 630, 201, 599, 202,
        373, 125, 282, 125, 204, 126, 125, 281, 282, 125, 125, 240, 860, 278, 70, 278,
        70, 89, 36, 36, 96, 36, 90, 36, 298, 96, 36, 90, 192, 68, 69, 196,
        71, 122, 358, 124, 43, 43, 96, 43, 43, 95, 43, 66, 43, 79, 43, 66,
        195, 66, 43, 94, 43, 94, 94, 43, 43, 79, 1052, 363, 237, 96, 125, 43,
        79, 43, 192, 79, 95, 43, 43, 79, 581, 195, 233, 94, 94, 192, 66, 43,
        43, 79, 79, 43,
    ),
}

# m, one- and two-neighbor spin and inverse charges in thousandths, count mixing weights.
# The area count is replaced with the ordinary perimeter count in the last row.
CASES = {
    (2, 18): (2, 1821, 1228, 1157, 1074, 747, 72, 181),
    (3, 9):  (2, 1373, 1058, 1218, 1066, 424, 136, 440),
    (4, 5):  (4, 1828, 1106, 1214, 1048, 241, 254, 505),
    (5, 4):  (4, 1466, 1067, 1214, 1038, 31, 308, 661),
    (6, 3):  (4, 1306, 1059, 1243, 1035, 85, 311, 604),
}


def length(s):
    unseen = set(s)
    cycles = 0
    while unseen:
        i = next(iter(unseen))
        cycles += 1
        while i in unseen:
            unseen.remove(i)
            i = s[i]
    return len(s)-cycles


@lru_cache(None)
def row_counts(m):
    labels = bytes(range(2*m))
    lengths = {bytes(t): length(t) for t in permutations(labels)}
    states = [t for t in lengths if all(t[i] != i or t[i+1] != i+1 for i in range(0, 2*m, 2))]
    if m == 2:
        reps = states
        indices = list(range(len(states)))
    else:
        transforms = [bytes(2*a[i]+(j^f[i]) for i in range(m) for j in range(2))
                      for a in permutations(range(m)) for f in product(range(2), repeat=m)]
        inverse = [(h, bytes(h.index(i) for i in labels)) for h in transforms]
        orbit_id = {}
        reps = []
        for t in states:
            if t in orbit_id:
                continue
            orbit = {bytes(h[t[g[i]]] for i in labels) for h, g in inverse}
            assert min(orbit) == t and orbit_id.keys().isdisjoint(orbit)
            orbit_id.update(dict.fromkeys(orbit, len(reps)))
            reps.append(t)
        indices = [orbit_id[t] for t in states]
    assert (len(states), len(reps)) == ((21, 21) if m == 2 else (37577, 148))
    rows = []
    for t in reps:
        multiply = bytes.maketrans(labels, bytes(t.index(i) for i in labels))
        counts = [[0]*(2*m) for _ in reps]
        for x, j in zip(states, indices):
            counts[j][lengths[x.translate(multiply)]] += 1
        rows.append(counts)
    return [lengths[t] for t in reps], rows


def check_spin(d, p, m, h1, h2):
    lengths, rows = row_counts(m)
    high = 2*m-1
    scale = 10000*d**(high-m//2)
    w = [max(scale//(d**(ell-m//2)), z*(scale//10000))
         for ell, z in zip(lengths, GAUGES[d,p])]
    assert len(w) == len(rows) and max(w) <= scale
    for i, h in enumerate((h1, h2), 1):
        coef = [p**(high-ell)*v**(4-i) for ell,v in zip(lengths,w)]
        edge = [d**(i*(high-j)) for j in range(high+1)]
        for index, row in enumerate(rows):
            lhs = sum(a*sum(n*z for n,z in zip(counts,edge)) for a,counts in zip(coef,row))
            denom = p**(high-m//2)*d**(i*high)*scale**(4-2*i)*w[index]**i
            assert lhs*h.denominator <= denom*h.numerator, (d,p,i,index)


def integer_moment(n, j):
    return F(n**j, prod(n-i for i in range(1,j+1)))


def check_inverse(n, m, cap):
    if m == 2:
        assert integer_moment(n, 4) <= cap**2
        return
    # Shift the shape to 4096; log convexity at orders 2 and 3 bounds the residual.
    h = 4096
    gain = F(prod(3*j for j in range(n,h)), prod(3*j-8 for j in range(n,h)))
    assert F(n,h)**8*gain**3*integer_moment(h,2)*integer_moment(h,3)**2 <= cap**4


@lru_cache(None)
def upper_log(x):
    # log x = 2 atanh((x-1)/(x+1)); the absolute residual is bounded geometrically.
    x = F(x)
    y = (x-1)/(x+1)
    count = 125
    term = y
    val = F(0)
    for k in range(count):
        val += 2*term/(2*k+1)
        term *= y*y
    return val+2*abs(term)/((2*count+1)*(1-y*y))


def check_base(d, p, m, h1, h2, c1, c2, weights):
    lam, mu, nu = weights
    assert lam+mu+nu == 1
    alpha, a = (F(9,20), F(23,40)) if d == 6 else (F(2,5), F(21,40))
    c = alpha*(1-a)/(1-alpha)
    A, B, C = a/alpha, (1-c)/(1-alpha), c/alpha
    assert 0 < a-c < F(1,4)
    v1,v2 = (integer_moment(p*d**i,2) for i in (1,2))
    # The logarithm of the interpolated bound is affine in b/n and (b-beta)/n.
    for b,k in ((0,0),(2,0),(2,F(3,2))):
        b,k = F(b),F(k)
        factors = [(h2,F(1,m)),(p,-F(1,2)),(c2,1),(d,-b/2),
                   (h1/h2,b/(2*m)),(c1/c2,b/2)]
        factors += ([(v2,b),(v1/v2**2,k)] if m == 2 else [(c2,b-k)])
        if d == 6:
            factors += [(F(1035118,10**6),lam),(F(739,2000),-lam*b)]
        else:
            factors += [(F(4526,1000),lam)]
        factors += [(F(105,100),mu),(F(47,100),-mu*b),(F(5,8),-2*mu*k),
                    (a,-nu),(1-alpha,-b*nu),(A,b*nu/4),(C,-b*nu/2),
                    (B,-b*nu/2),((1-alpha)*B,k*nu),(F(99,100),-1)]
        lhs = sum(abs(e)*upper_log(F(x) if e>=0 else 1/F(x)) for x,e in factors)
        assert lhs < 0, (d,p,b,k,float(lhs))


def main():
    for (d,p), (m,c1,c2,j1,j2,lam,mu,nu) in CASES.items():
        h1,h2,v1,v2 = (F(i,1000) for i in (c1,c2,j1,j2))
        check_spin(d,p,m,h1,h2)
        for i,v in enumerate((v1,v2),1):
            check_inverse(p*d**i,m,v)
        check_base(d,p,m,h1,h2,v1,v2,[F(i,1000) for i in (lam,mu,nu)])
        print(f'D>={d}, p>={p}: {2*m} copies, all three extreme bases below 99/100')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to check all inequalities.')
    main()
