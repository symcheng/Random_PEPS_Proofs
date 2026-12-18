"""Two additive color weights for the actual D=6 weighted checkerboard recursion."""
from fractions import Fraction as F
from math import isqrt

D = 6
TYPES = [(o,c) for o in range(1,5) for c in range(5-o)]
WHITE, BLACK = 0, 1
CENTRAL = [
    7466411, 999720, 152175, 23164, 5831699, 887687, 135122, 5178173, 788209, 4597884,
    8778281, 1528139, 266021, 46310, 8914147, 1551792, 270139, 9052117, 1575810, 9192224,
]
LOW = F(1008,1000)
LIMIT = F(995,1000)


def root(x):
    scale = 10**15
    y = x*scale**2
    n = isqrt(y.numerator // y.denominator)
    return F(n+int(n*n < y),scale)


def beta(q,s,c):
    if not s:
        return F(1)
    a = (2-q)*D**c
    return F(a*35**s,(a*D**s)**2-1)


def w(which,q,s,c):
    if not s:
        return F(1)
    if which == 0:
        return F(CENTRAL[10*q+TYPES.index((s,c))],10**7)
    return (2 if q else LOW)*beta(q,s,c)


def charges(q,o,c):
    a = (2-q)*D**c
    k, full = a*D**o, 2*D**(o+c)
    inv = lambda z: F(z**2,(z-1)*(z-2))
    matrix = root(inv(k)*inv(full))*F(35,36)**o/a
    scalar = root(inv(k)*inv(full)*(1+F(2,k))*(1+F(2,full)))*beta(q,o,c)/k
    if (q,o,c) == (BLACK,1,0):
        g = F(276,1000)
        def centered(z):
            return 1+(inv(z)-1)*(1+F(2,z))*g+F(2,z)*root(g)
        matrix = F(35,36)*root((1+(inv(k)-1)*g)*(1+(inv(full)-1)*g))
        scalar = beta(q,o,c)*root(centered(k)*centered(full))/k
    return matrix, scalar


def matrix_rate(which,q,o,c):
    i = 4-o-c
    if i == 0:
        # A common local output factors off, with a pure Haar direction
        # on the full selected physical-row space.
        k = (2-q)*D**(o+c)
        return beta(q,o,c)*(1-F(1,k))/w(which,q,o,c)
    # Allow every type of adjacent spectator, independent of the choice of endpoint.
    worst = max((w(which,1-q,s,t+1)/D+w(which,1-q,s+1,t))/w(which,1-q,s,t)
                for s in range(4) for t in range(4-s))
    return charges(q,o,c)[0]*worst**i/w(which,q,o,c)


def verify():
    assert len(CENTRAL) == 20
    active = [(o,c) for o,c in TYPES if o+c < 4]
    heavy = F(109,100)
    for q in (WHITE, BLACK):
        for o,c in TYPES:
            assert matrix_rate(0,q,o,c) < F(972,1000)
            assert w(1,q,o,c) >= beta(q,o,c)
            if o+c == 4:
                assert matrix_rate(1,q,o,c) < LIMIT
                continue
            if q == BLACK:
                assert matrix_rate(1,q,o,c) < F(972,1000)
            else:
                assert matrix_rate(1,q,o,c) < 80
            # W>=Wc^.73 Wh^.27, and the fixed endpoint is included in both products.
            assert (w(0,q,o,c)/beta(q,o,c))**73 * (w(1,q,o,c)/beta(q,o,c))**27 >= heavy**100
    white = min(w(0,WHITE,o,c)/beta(WHITE,o,c) for o,c in active)
    assert white > F(1126,1000)
    threshold = 100
    for q in (WHITE, BLACK):
        for o,c in active:
            i = 4-o-c
            signal = sum((F(1,D)+w(which,1-q,1,0))**i-F(1,D)**i for which in range(2))
            # A J-only child lies on i distinct sites of the opposite color.
            assert all(w(which,1-q,1,t) <= w(which,1-q,1,0) for which in range(2) for t in range(4))
            sc = charges(q,o,c)[1]*signal/beta(q,o,c)
            if q == BLACK:
                a = F(972,1000)
                b = sc/heavy**threshold
            else:
                # Only white sites remain and every one was assumed non-detached.
                a = F(972,1000)+80*(LOW/white)**threshold
                b = sc/white**threshold
            assert (root(a)+root(b))**2 < LIMIT, (q,o,c)
    print("All rows pass: at least 100 occupied endpoints, squared update rate < 199/200.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Verification requires assertions.")
    verify()
