"""Verify the D=6 dimer deletion and the periodic shape inequality using rationals."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
local = run_path(str(HERE / "torus_six_local_check.py"))
log_bounds = run_path(str(HERE / "torus_six_weights.py"))["log_bounds"]
witness = run_path(str(HERE / "propagated_six_data.py"))
K, J, LEAF = F(10546, 10000), F(1025, 1000), F(131, 100)
S = F(999, 1000)
GAMMA = S/4
Z, G = F(739, 2000), F(35118, 10**6)
V, LAM = F(witness["HOLE_WEIGHT"], 1000), F(witness["CONTOUR_SHARE"], 1000)

@lru_cache(None)
def small_log(x):
    """Outward rounding bounds the size of rational sums in the window check."""
    lo, hi = log_bounds(x)
    scale = 10**10
    return F(lo*scale//1, scale), F(-((-hi*scale)//1), scale)

def upper_log(x, factor):
    lo, hi = small_log(x)
    return max(lo*factor, hi*factor)

def rotations(flat, h, w):
    """Dihedral symmetry preserving the dimensions of the given rectangle."""
    a = tuple(tuple(flat[i*w:(i+1)*w]) for i in range(h))
    arrays = [a]
    if h == w:
        arrays.append(tuple(zip(*a)))
    return {sum((tuple(row) for row in rows), ())
            for base in arrays for dir1 in (1,-1) for dir2 in (1,-1)
            for rows in [tuple(row[::dir2] for row in base[::dir1])]}

def tile_marginals(h, w, masses):
    words = list(product(range(2), repeat=h*w))
    orbit = {b:min(rotations(b,h,w)) for b in words}
    multiplicity = Counter(orbit.values())
    reps = sorted(multiplicity)
    assert len(masses) == len(reps) and min(masses) > 0
    atom = {key:F(m, sum(masses)*multiplicity[key]) for key,m in zip(reps,masses)}
    assert sum(atom[orbit[b]] for b in words) == 1
    @lru_cache(None)
    def prob(word):
        return sum(atom[orbit[b]] for b in words
                   if all(x==2 or x==y for x,y in zip(word,b)))
    return prob

def local_cost():
    for i in (2,3,4):
        mom = [local["radial"](2*6**i,t) for t in (2,3)]
        assert local["rounded_cost"](mom) <= K*J**(2-i)
    for i in (1,2,3):
        for j in range(i,4):
            mom = [local["pair_upper"](2*6**i,2*6**j,t) for t in (2,3)]
            assert local["rounded_cost"](mom) <= K*K*J**(3-i-j)
    assert upper_log(local["radial"](12,2), S) < small_log(LEAF)[0]

def finite_size():
    assert sum((upper_log(F(68980,10**7),-4*GAMMA),
                upper_log(F(1335,1042),2*GAMMA))) < small_log(F(2**9))[0]
    assert upper_log(Z**-4*V**-2,LAM) < small_log(F(2**6))[0]
    assert F(10*208+15*385,1000) < 8
    assert G/V < 1
    prefactor = (upper_log(F(14,10),3) + upper_log(F(2304),GAMMA)
                 + upper_log(F(8),2*(1-GAMMA))
                 + 8*F(witness["EULER_MULTIPLIER"],10**7))
    assert prefactor < small_log(F(16*1005**2))[0]
    assert upper_log(F(991,1000),1) + upper_log(F(2),F(23,5000)) < small_log(F(998,1000))[0]


def check_windows():
    theta, delta = F(99,100), F(1,10**6)
    potential = {tuple(map(int,word)): F(a,10**7)
                 for word,a in witness["POTENTIAL"].items()}
    mu = F(witness["EULER_MULTIPLIER"],10**7)
    assert mu >= 0
    tiles = [(h,w,F(weight,1000),tile_marginals(h,w,masses))
             for (h,w),(weight,masses) in witness["TILES"].items()]
    assert LAM + sum(weight for _,_,weight,_ in tiles) == 1
    assert 0 < V < 1 and all(weight>0 for _,_,weight,_ in tiles)
    sides = (1,3,5,7)
    bonds = [(i,i+1) for i in range(9) if i%3<2]
    bonds += [(i,i+3) for i in range(6)]
    @lru_cache(None)
    def face_score(face):
        return sum(upper_log(prob(tuple(face[3*i+j] for i in range(h) for j in range(w))),
                             -weight/(h*w)) for h,w,weight,prob in tiles)
    seen = set()
    count = 0
    for word in product(range(3), repeat=9):
        if word in seen or all(x==2 for x in word):
            continue
        orbit = rotations(word,3,3)
        seen.update(orbit)
        if any({word[i],word[j]} == {1,2} for i,j in bonds):
            continue
        ns = [word[i] for i in sides]
        one = ns.count(1)
        if word[4] != 2 and one == 0:
            continue
        occ, outside = int(word[4]==1), int(word[4]==0)
        boundary = outside*one
        isolated_hole = outside*(one==4)
        leaf = outside*(ns.count(2)==3)
        # Per-face quantities are averaged over D4. Summation over all
        # positions then gives the global edge count, Euler characteristic,
        # translation coboundary and the two geometric tile probabilities.
        score = (upper_log(F(1042,4000),GAMMA*occ)
                 + upper_log(F(1335,1042),GAMMA*boundary/2)
                 + upper_log(F(6),-S*boundary/2)
                 + upper_log(K,occ+outside)
                 + upper_log(J,F(4*outside-boundary,2))
                 + upper_log(LEAF/(K*J),leaf)
                 + upper_log(1+V*G,LAM*occ)
                 + upper_log(Z,-LAM*boundary)
                 - mu*4*isolated_hole
                 + upper_log(theta,-occ))
        face_sum = F()
        for face in orbit:
            square = tuple(face[i] for i in (0,1,3,4))
            n1 = square.count(1)
            turn = int(n1==3) - int(n1==1)
            turn += 2*int(square in ((1,0,0,1),(0,1,1,0)))
            edges = F(sum(square[i]==square[j]==0 for i,j in ((0,1),(2,3),(0,2),(1,3))),2)
            left = tuple(face[i] for i in (0,1,3,4,6,7))
            right = tuple(face[i] for i in (1,2,4,5,7,8))
            face_sum += (upper_log(J,-edges) + upper_log(V,-LAM*turn/4)
                         + mu*turn + face_score(face)
                         - potential.get(left,0) + potential.get(right,0))
        score += face_sum/len(orbit)
        assert score <= delta, (word, float(score))
        count += 1
    assert count == 261
    assert small_log(theta)[1] + 25*delta < small_log(F(991,1000))[0]
    print(f"{count} nonempty ternary window orbits; per-area factor < .991")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to verify the inequalities.")
    local_cost()
    print("All nine singleton/dimer inverse costs and the leaf bound passed.")
    check_windows()
    finite_size()
    print("Explicit finite-size mixing estimate passed.")
