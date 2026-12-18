"""Exact spin, cavity and colored-window bounds for the checkerboard sampler."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "theory_2026-12-02"
prior = run_path(str(BASE / "direct_born_profiles_check.py"))
log_up = prior["log_up"]
radial = prior["radial"]
pair = prior["pair"]
scale = 10**7
z_polygon, hole_sum = Q(739, 2000), Q(35118, 10**6)
neighbors = (1, 3, 5, 7)
bonds = [(i, i+1) for i in range(9) if i%3 < 2]
bonds += [(i, i+3) for i in range(6)]


def near_upper(x):
    return Q(-(-x.numerator*scale // x.denominator), scale)


def spin_columns(row):
    dim = row["D"]
    length = prior["length"]
    perms = list(permutations(range(4)))
    states = [p for p in perms if p[:2] != (0, 1) and p[2:] != (2, 3)]
    group = [p for p in perms if p[0]//2 == p[1]//2 and p[2]//2 == p[3]//2]
    def orbit(x):
        return min(tuple(p[x[p.index(i)]] for i in range(4)) for p in group)
    keys = sorted(set(map(orbit, states)), key=lambda x: (length(x), x))
    assert len(states) == 21 and len(keys) == 6
    g = [[Q(i, scale) for i in line] for line in row["g"]]
    assert len(g) == (2 if row["profile"] == "checker" else 1)
    for line in g:
        assert len(line) == 6 and all(Q(dim)**(1-length(x)) <= v <= 1 for x,v in zip(keys,line))
    for c, degree in product(range(2), range(1,5)):
        own, parent = (c, 1-c) if len(g) == 2 else (0,0)
        vals = {y: g[own][keys.index(orbit(y))] for y in states}
        for i in range(1,min(degree,2)+1):
            worst = Q()
            for x in states:
                numerator = sum(Q(1+c)**(-length(y)) * vals[y]**(degree-i)
                                * Q(dim)**((1-length(y))*(4-degree)
                                           -i*length(tuple(x.index(e) for e in y)))
                                for y in states)
                worst = max(worst, numerator/g[parent][keys.index(orbit(x))]**i)
            # All boundary factors retained above come from the degree of the active set S.
            feats = {f"sp{c}{degree}": 1, "one": int(i==1)}
            yield ("spin", c, degree, i), feats, log_up(near_upper(worst),Q(1,2))


def operation_columns(row):
    d = row["D"]
    direct = row["direct"]
    def upper(full, mixed):
        raw = full*mixed if direct else mixed**2
        return log_up(near_upper(raw),Q(1,4))
    def features(parts):
        out = Counter()
        out["edges"] = len(parts)-1
        for c, i in parts:
            out[f"core{c}"] += 1
            out["edges"] += i
            for k in (3,4):
                out[f"deg{c}{k}"] += int(i+len(parts)-1 >= k)
        return out
    for c,i in product(range(2), (2,3,4)):
        parts = ((c,i),)
        yield ("single",c,i), features(parts), upper(radial(2*d**i,4),radial((1+c)*d**i,4))
    pairs = [(0,1)] if row["profile"] == "checker" else [(0,1),(1,1)]
    for a,b in pairs:
        for i,j in product((1,2,3),repeat=2):
            parts = ((a,i),(b,j))
            full = pair(d,2*d**i,2*d**j,4)
            mixed = pair(d,(1+a)*d**i,(1+b)*d**j,4)
            yield ("pair",a,b,i,j), features(parts), upper(full,mixed)


def faces(word, y, x):
    grid = [word[:3],word[3:6],word[6:]]
    for flip in range(2):
        b = [r[::-1] for r in grid] if flip else grid
        cy,cx = y,-x if flip else x
        for _ in range(4):
            yield tuple(e for r in b for e in r),cy%2,cx%2
            b = list(zip(*(r[::-1] for r in b)))
            cy,cx = -cx,cy


@lru_cache(None)
def windows(profile):
    shifts = ((0,0),(1,1)) if profile == "checker" else ((0,0),)
    marked = (lambda y,x: (x+y)%2==0) if profile == "checker" else (lambda y,x: x%2==0 and y%2==0)
    seen, rows = set(), []
    for w in product(range(3), repeat=9):
        if all(a==2 for a in w) or any({w[i],w[j]}=={1,2} for i,j in bonds):
            continue
        degree = sum(w[i]==1 for i in neighbors)
        if w[4]!=2 and degree==0:
            continue
        for y,x in product(range(2),repeat=2):
            if (w,y,x) in seen:
                continue
            orb = {(s,(yy+dy)%2,(xx+dx)%2) for s,yy,xx in faces(w,y,x) for dy,dx in shifts}
            seen.update(orb)
            f = Counter()
            for s,yy,xx in orb:
                # Faces under the joint action on the phase and the 3 by 3 window.
                square = tuple(s[k] for k in (0,1,3,4))
                num = square.count(1)
                f["turn"] += int(num==3) - int(num==1) + 2*int(square in ((1,0,0,1),(0,1,1,0)))
                f["ext"] += Q(sum(square[i]==square[j]==0 for i,j in ((0,1),(2,3),(0,2),(1,3))),2)
                for axis, (left,right) in enumerate((((0,1,3,4,6,7),(1,2,4,5,7,8)),
                                                     ((0,1,2,3,4,5),(3,4,5,6,7,8)))):
                    for side,idx in enumerate((left,right)):
                        strip = ''.join(str(s[k]) for k in idx)
                        if strip!="222222":
                            py,px=(yy+side*(axis==1))%2,(xx+side*(axis==0))%2
                            f[f"shift{axis}{py}{px}-{strip}"] += 1-2*side
            rows.append((w,int(not marked(y,x)),{k:Q(v,len(orb)) for k,v in f.items() if v}))
    assert len(rows)==(522 if profile=="checker" else 975)
    return rows


@lru_cache(None)
def lowlog(x):
    """Lower enclosure for a log probability entering the dual constraints."""
    return -log_up(x,-1)


def window_columns(row):
    d = row["D"]
    for w,c,raw in windows(row["profile"]):
        f = {k:v for k,v in raw.items() if k.startswith("shift")}
        deg = sum(w[j]==1 for j in neighbors)
        dw = sum(w[j]!=2 for j in neighbors)
        occ,out = int(w[4]==1),int(w[4]==0)
        tip = out*int(dw==1)
        b = out*deg
        ex,turn = raw.get("ext",0),raw.get("turn",0)
        f["area"],f["one"] = occ, -Q(b,2)
        if occ:
            f[f"sp{c}{deg}"] = -1
        f[f"core{c}"] = -(occ+out-tip)
        f["edges"] = -(2*occ+Q(b,2)+ex-tip)
        for k in (3,4):
            f[f"deg{c}{k}"] = -(occ+out)*int(dw>=k)
        f["euler"] = 4*out*int(deg==4)-turn
        f["outer"] = 2*out-b-ex
        f["perimeter"] = b-2*occ
        for key, spec in row["laws"].items():
            if spec[0] == "polygon":
                v = Q(spec[1],1000)
                assert 0<v<=1
                f[key] = -log_up(1+v*hole_sum,occ)-log_up(z_polygon,-b)-log_up(v,-Q(turn,4))
            else:
                assert spec[0] == "bernoulli"
                q = Q(spec[1+c],1000)
                assert 0<q<1
                f[key] = occ*lowlog(q)+out*lowlog(1-q)
        left = log_up(Q(d),-Q(b,2))
        if tip:
            pure, mixed = radial(2*d,2),radial((1+c)*d,2)
            left += log_up(pure*mixed if row["direct"] else mixed**2,Q(1,2))
        yield ("window",w,c),f,left


def verify(row):
    dual = {k:Q(v,scale) for k,v in row["dual"].items()}
    inequalities = [k for k in dual if k in ("euler","outer","perimeter") or k.startswith("deg")]
    assert all(dual[k]>=0 for k in inequalities)
    assert all(dual.get(k,0)>=0 for k in row["laws"])
    assert sum(dual.get(k,0) for k in row["laws"])==1
    err = Q(1,10**6)
    for generate in (spin_columns,operation_columns,window_columns):
        for name,f,cost in generate(row):
            rhs=sum(dual.get(k,0)*v for k,v in f.items())
            assert cost <= rhs+err,(name,float(cost-rhs))
    # At most 25n nontrivial windows, n spin vertices and 5n core operations.
    assert dual["area"] + 31*err + log_up(Q(row["base"],1000),-1)<0

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O to verify the certificate.")
    for row in run_path(str(HERE/"checkerboard_eight_data.py"))["ROWS"]:
        verify(row)
        print(f'D={row["D"]}: {row["profile"]}, {"Born" if row["direct"] else "prescribed"}, {len(windows(row["profile"]))} colored windows, base {row["base"]}/1000.')
