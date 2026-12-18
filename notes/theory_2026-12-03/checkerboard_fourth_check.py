"""Boundary spin rows and paired inverse moments for the prescribed checkerboard."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
shape = run_path(str(HERE/"checkerboard_eight_check.py"))
former = shape["prior"]["blocks"]
SCALE = shape["scale"]


def spin_columns(row):
    d = row["D"]
    lengths, tables = former["physical"]["row_counts"](4)
    msgs = row["g"]
    assert len(lengths)==148 and len(msgs) in (1,2)
    assert all(len(q)==148 and all(0<x<=SCALE and x*d**(s-2)>=SCALE for x,s in zip(q,lengths)) for q in msgs)
    for i in (1,2):
        powers = [d**(i*(7-r)) for r in range(8)]
        kernel = [[sum(n*z for n,z in zip(entries,powers)) for entries in parent] for parent in tables]
        for c,deg in product(range(2),range(i,5)):
            own,target = (c,1-c) if len(msgs)==2 else (0,0)
            coef = [(1+c)**(7-ell)*m**(deg-i)*d**((7-ell)*(4-deg)) for ell,m in zip(lengths,msgs[own])]
            factor = Q(SCALE)**(2*i-deg)/((1+c)**7*d**(5*(4-deg)+7*i))
            val = max(factor*sum(x*y for x,y in zip(coeff,coef))/m**i for coeff,m in zip(kernel,msgs[target]))
            feats = {f"sp{c}{deg}":1,"one":int(i==1)}
            yield ("spin",c,deg,i),feats,shape["log_up"](shape["near_upper"](val),Q(1,4))


def operation_columns(row):
    d = row["D"]
    mixed = row["direct"]
    radial, pair = shape["radial"], shape["pair"]
    for name,feats,_ in shape["operation_columns"](row):
        if name[0]=="single":
            _,c,i = name
            def moments(q):
                return radial(2*d**i,q),radial((1+c)*d**i,q)
        else:
            _,a,b,i,j = name
            def moments(q):
                return pair(d,2*d**i,2*d**j,q),pair(d,(1+a)*d**i,(1+b)*d**j,q)
        u2,m2 = moments(2)
        u3,m3 = moments(3)
        # Log-convex interpolation at 8/3. The cavity has Holder weight 3/4.
        val=(u2*u3**2)*(m2*m3**2) if mixed else (m2*m3**2)**2
        yield name,feats,shape["log_up"](shape["near_upper"](val),Q(1,8))


def verify(row):
    dual = {k:Q(v,SCALE) for k,v in row["dual"].items()}
    assert all(v>=0 for k,v in dual.items() if k in ("euler","outer","perimeter") or k.startswith("deg"))
    assert all(dual.get(k,0)>=0 for k in row["laws"])
    assert sum(dual.get(k,0) for k in row["laws"])==1
    eps=Q(1,10**6)
    for generate in (spin_columns, operation_columns, shape["window_columns"]):
        for name,features,charge in generate(row):
            assert charge <= sum(dual.get(k,0)*v for k,v in features.items())+eps, name
    assert dual["area"]+31*eps+shape["log_up"](Q(row["base"],1000),-1)<0


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O to verify the certificate.")
    for row in run_path(str(HERE/"checkerboard_fourth_data.py"))["ROWS"]:
        verify(row)
        print(f'D={row["D"]}: {row["profile"]}, {"Born" if row["direct"] else "prescribed"}, 148 spin orbits, {len(shape["windows"](row["profile"]))} colored windows, base {row["base"]}/1000.')
