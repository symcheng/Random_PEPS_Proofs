"""Rational certificate for true joint sampling on the complete D=7 checkerboard."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
fixed = run_path(str(HERE/'checkerboard_quarter_fixed_check.py'))
angles = run_path(str(HERE/'checkerboard_seven_angles.py'))
shape = fixed['shape']
SCALE = shape['scale']
STENCILS = (((0,1,3,4,6,7), (1,2,4,5,7,8)), ((0,1,2,3,4,5), (3,4,5,6,7,8)))


def spin_columns(row, dim=7, white=2):
    lengths, kernels = fixed['kernel'](dim)
    assert len(row['g']) == 2 and all(len(line) == 148 and min(line) > 0 for line in row['g'])
    for c, degree in product(range(2), range(1, 5)):
        own, incoming = row['g'][c], row['g'][1-c]
        physical = white if c else 1
        for i in range(1, min(degree, 2)+1):
            weights = [physical**(7-s)*g**(degree-i)*dim**((7-s)*(4-degree))
                       for s,g in zip(lengths, own)]
            factor = Q(SCALE)**(2*i-degree)/(physical**7*dim**(5*(4-degree)+14*i))
            cost = max(factor*sum(x*y for x,y in zip(line, weights))/g**i
                       for line, g in zip(kernels[i-1], incoming))
            yield ('spin',c,degree,i), {f'sp{c}{degree}':1, 'one': int(i==1)}, shape['log_up'](shape['near_upper'](cost), Q(1,4))


def operation_features():
    operations = [((c,i),) for c,i in product(range(2), (2,3,4))]
    operations.extend(((0,i),(1,j)) for i,j in product((1,2,3), repeat=2))
    for parts in operations:
        c,i = parts[0]
        pair = len(parts)-1
        for h in range(5-i-pair if c == 0 else 1):
            f = Counter()
            f['gifts'] = h
            f['edgefloor'] = -pair
            for color, old in parts:
                f[f'core{color}'] += 1
                f['edgefloor'] -= old
                for k in (3,4):
                    f[f'deg{color}{k}'] += int(old+pair >= k)
                if color == 0:
                    for k in (2,3,4):
                        f[f'cap{k}'] += int(old+pair+h >= k)
            yield parts, h, f


def operation_columns(row):
    for parts, h, features in operation_features():
        c,i = parts[0]
        columns = 2*7**parts[1][1] if len(parts)>1 else 0
        mixed = angles['dimer_inverse'](7,(1+c)*7**i,columns,h,angles['ORDER'])
        traced = angles['dimer_inverse'](7,2*7**i,columns,h,angles['ORDER'])
        val = shape['log_up'](shape['near_upper'](mixed*traced),Q(3,8))
        yield ('block',parts,h), features, val


def anti(word):
    return tuple(word[3*(2-j)+(2-i)] for i,j in product(range(3),repeat=2))


def face(word, i, j):
    a,b,c,d = (word[3*(i+y)+j+x] == 1 for y,x in product(range(2),repeat=2))
    return (c and d) or (a and c) or (a and b and d)


@lru_cache(None)
def compatible(col):
    return tuple(i for i,w in enumerate(product(range(2),repeat=len(col)))
                 if all(u==2 or u==v for u,v in zip(col,w)))


@lru_cache(None)
def strip(lower, upper, word, h):
    sets = [compatible(tuple(word[3*i+j] for i in range(h))) for j in range(3)]
    left, mid, right = sets
    if len(right)==2**h:
        return Q(0)
    next_prob = {j: Q(sum(upper[j][v] for v in right),sum(upper[j])) for j in mid}
    prob = min(sum(lower[i][j]*next_prob[j] for j in mid)/sum(lower[i][j] for j in mid) for i in left)
    approx = Q(prob.numerator*SCALE//prob.denominator,SCALE)
    assert 0<approx<=prob<=1
    return shape['lowlog'](approx)/h


@lru_cache(None)
def windows():
    seen, rows = set(), []
    for w in product(range(3),repeat=9):
        if w in seen or all(a==2 for a in w) or any({w[i],w[j]}=={1,2} for i,j in shape['bonds']):
            continue
        deg = sum(w[j]==1 for j in shape['neighbors'])
        if w[4]!=2 and not deg:
            continue
        group = tuple(sorted({w,anti(w)}))
        seen.update(group)
        full = {v for v,_,_ in shape['faces'](w,0,0)}
        for c in range(2):
            f = Counter()
            for v in group:
                for axis, stems in enumerate(STENCILS):
                    for side, idx in enumerate(stems):
                        key = ''.join(str(v[k]) for k in idx)
                        if key != '222222':
                            f[f'drift{axis}{c^side}-{key}'] += Q(1-2*side,len(group))
            turn, ext = Q(0), Q(0)
            for v in full:
                sq = tuple(v[k] for k in (0,1,3,4))
                turn += Q(int(sq.count(1)==3)-int(sq.count(1)==1)+2*int(sq in ((0,1,1,0),(1,0,0,1))),len(full))
                ext += Q(sum(sq[i]==sq[j]==0 for i,j in ((0,1),(2,3),(0,2),(1,3))),2*len(full))
            fs = [face(w,y,x) for y,x in product(range(2),repeat=2)]
            core = int(any(fs))
            f['edgefloor'] = Q(sum(fs[k] or fs[l] for k,l in ((0,1),(2,3),(0,2),(1,3))),2)
            occ, outer = int(w[4]==1),int(w[4]==0)
            bound = outer*deg
            dw = sum(w[j]!=2 for j in shape['neighbors'])
            f['area'],f['one'] = occ,-Q(bound,2)
            if occ:
                f[f'sp{c}{deg}'] = -1
            f[f'core{c}'], f['gifts'] = -core,-c*core
            for k in (3,4):
                f[f'deg{c}{k}'] = -core*int(dw>=k)
            if c==0:
                for k in (2,3,4):
                    f[f'cap{k}'] = -core*int(dw>=k)
            f['euler'] = 4*outer*int(deg==4)-turn
            f['outer'] = 2*outer-bound-ext
            f['perimeter'] = bound-2*occ
            rows.append((w,c,group,f,turn,bound))
    assert len(rows)==1636
    return rows


def window_columns(row):
    laws = {}
    for k,sp in row['laws'].items():
        if sp[0]=='strip':
            h = sp[1]
            kernels = tuple(tuple(map(tuple, matrix)) for matrix in sp[3])
            assert h in (1,2,3) and len(kernels)==2
            assert all(len(m)==2**h and all(len(r)==2**h and min(r)>0 for r in m) for m in kernels)
            laws[k] = (h,kernels)
    for w,c,group,features,turn,bound in windows():
        f = features.copy()
        for k,sp in row['laws'].items():
            if sp[0]=='strip':
                h,ks = laws[k]
                f[k] = sum(strip(ks[c],ks[1-c],v,h) for v in group)/len(group)
            else:
                assert sp[0]=='polygon'
                v = Q(sp[1],1000)
                assert 0<v<=1
                f[k] = (-shape['log_up'](1+v*shape['hole_sum'], int(w[4]==1))
                        -shape['log_up'](shape['z_polygon'],-bound)-shape['log_up'](v,-Q(turn,4)))
        yield ('window',w,c),f,shape['log_up'](Q(7),-Q(bound,2))


def inequality(key):
    return key in ('euler','outer','perimeter','edgefloor') or key.startswith(('deg','cap','law'))


def verify(row):
    dual = {k:Q(v,SCALE) for k,v in row['dual'].items()}
    assert all(v>=0 for k,v in dual.items() if inequality(k))
    assert all(k.startswith('law') for k in row['laws'])
    assert sum(dual.get(k,0) for k in row['laws'])==1
    eps = Q(1,10**6)
    counts = []
    for method in (spin_columns,operation_columns,window_columns):
        count = 0
        for name,f,cost in method(row):
            assert cost <= eps+sum(dual.get(k,0)*v for k,v in f.items()),name
            count += 1
        counts.append(count)
    assert counts == [14,27,1636]
    assert dual['area']+31*eps+shape['log_up'](Q(row['base'],10000),-1)<0


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to verify the certificate.')
    witness = run_path(str(HERE/'checkerboard_seven_data.py'))['ROW']
    verify(witness)
    print(f"D=7: full checkerboard Born, 148 spin orbits, 27 conditional block prices, "
          f"1636 oriented color windows, base {witness['base']}/10000.")
