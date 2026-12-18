"""Exact local charges and periodic window inequalities for mixed Gaussian dimers."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
witness = run_path(str(HERE / "born_dimer_data.py"))
shapes = run_path(str(HERE / "propagated_six_check.py"))
local = run_path(str(HERE / "torus_six_local_check.py"))
physical = run_path(str(HERE / "physical_dimension_check.py"))
spin = run_path(str(HERE / "torus_fourth_check.py"))
radial, rising = local["radial"], local["rising"]
upper_log = shapes["upper_log"]
Z, G = shapes["Z"], shapes["G"]


@lru_cache(None)
def angular(d, a, b):
    """Mean (Tr rho_a rho_b)^n from independent normalized Wisharts."""
    denom = prod(factorial(i) for i in range(d))
    moments = []
    for n in range(21):
        total = 0
        for part in local["partitions"](n,min(a,b,d),n):
            lam = part + (0,)*(d-len(part))
            shifts = [j+d-i-1 for i,j in enumerate(lam)]
            vand = prod(x-y for i,x in enumerate(shifts) for y in shifts[i+1:])
            ud = vand//denom
            sd = factorial(n)*vand//prod(factorial(x) for x in shifts)
            total += ud*sd*prod(rising(a-i,j)*rising(b-i,j) for i,j in enumerate(lam))
        moments.append(F(total, rising(a*d,n)*rising(b*d,n)))
    return [sum(comb(n,j)*(-d)**j*moments[j] for j in range(n+1))
            for n in range(21)]


@lru_cache(None)
def inverse_pair(d, x, y, t):
    a,b = sorted((x,y))
    moments = angular(d,a,b)
    partial = sum(comb(t+j-1,j)*moments[j] for j in range(10))
    tail = F(0)
    for j in range(t):
        k = 2*(t-j)
        assert b>k
        beta = F(prod(d*b-i for i in range(1,k+1)),
                 d**k*prod(b-i for i in range(1,k+1)))
        tail += comb(9+j,j)*local["sqrt_upper"](moments[20]*beta)
    return radial(a*d,t)*radial(b*d,t)*(partial+tail)


def check_charges(mode, d, data):
    h1,h2 = [F(z,10000) for z in data["h"]]
    K,J,leaf = [F(z,10000) for z in data["KJ"]]
    core,spin_cap = [F(z,10000) for z in data["fees"][:2]]
    inside,outside = [F(z,1000) for z in data["fees"][2:]]
    lengths,rows = physical["row_counts"](4)
    nums,scale = spin["GAUGE_NUMERATORS"],spin["DENOMINATOR"]
    assert len(lengths)==len(rows)==len(nums)==148
    for i,h in enumerate((h1,h2),1):
        edge = [d**(i*(7-t)) for t in range(8)]
        normal = [2**(7-ell)*w**(4-i) for ell,w in zip(lengths,nums)]
        marked = [128*w**(4-i) for w in nums]
        for parent,row in enumerate(rows):
            kernel = [sum(x*y for x,y in zip(entries,edge)) for entries in row]
            den = 32*scale**(4-2*i)*d**(7*i)*nums[parent]**i
            assert sum(x*y for x,y in zip(normal,kernel)) <= den*h
            assert sum(x*y for x,y in zip(marked,kernel)) <= den*h*spin_cap**4
    assert 1<=h2<=h1 and min(J,K,core,outside,spin_cap)>=1
    assert core*spin_cap<=inside and core<=outside
    for p in (1,2):
        fee=core if p==1 else 1
        for i in (2,3,4):
            a,pd=p*d**i,2*d**i
            if mode=="born":
                c4=(1+F(1,a))*radial(a,4)**2*radial(pd,4)
            else:
                c4=radial(a,2)*radial(a,3)**2
            assert c4 <= (fee*K*J**(2-i))**4
        for i,j in product((1,2,3),repeat=2):
            a,b = p*d**i,2*d**j
            if mode=="born":
                plus=1+F(1,a*d)+F(1,a*b)+F(1,b*d)
                c4=plus*inverse_pair(d,a,b,4)**2*inverse_pair(d,2*d**i,b,4)
            else:
                c4=inverse_pair(d,a,b,2)*inverse_pair(d,a,b,3)**2
            assert c4 <= (fee*K**2*J**(3-i-j))**4
        fee=outside if p==1 else 1
        if mode=="born":
            assert radial(p*d,3)**2*radial(2*d,3) <= (leaf*fee)**3
        else:
            assert radial(p*d,2)<=leaf*fee


def verify_windows(mode, d, data):
    contour,hole,masses = witness["TILES"][7 if d==7 else 8]
    lam,v = F(contour,1000),F(hole,1000)
    assert 0<lam<1 and 0<v<1
    tile_prob=shapes["tile_marginals"](2,3,masses)
    h1,h2=[F(z,10000) for z in data["h"]]
    K,J,leaf=[F(z,10000) for z in data["KJ"]]
    MI,MO=[F(z,1000) for z in data["fees"][2:]]
    assert MI>=MO>=1
    mu,nu=[F(z,10**7) for z in data["dual"]]
    assert min(mu,nu)>=0
    pot={tuple(map(int,k)):F(a,10**7) for k,a in data["potential"].items()}
    r=data["r"]
    theta=F(data["base"],10000)
    if data["packing"]=="steiner":
        assert upper_log(MO,1)+upper_log(MI,F(3,2*r)-1)<=0
    else:
        assert data["packing"]=="diamond" and r>=3
    delta=F(1,10**6)
    assert upper_log(theta,1)+25*delta<0
    j=(r-1)//2
    area=2*(j+1)**2 if r%2==0 else 1+2*j*(j+1)
    radius=j+(F(1,4) if r%2==0 else F(0))
    bonds=[(k,k+1) for k in range(9) if k%3<2]+[(k,k+3) for k in range(6)]
    seen=set()
    count=0
    for word in product(range(3),repeat=9):
        if word in seen or all(x==2 for x in word):continue
        orbit=shapes["rotations"](word,3,3)
        seen.update(orbit)
        if any({word[i],word[j]}=={1,2} for i,j in bonds):continue
        neighbors=[word[x] for x in (1,3,5,7)]
        one=neighbors.count(1)
        if word[4]!=2 and one==0:continue
        occ,outer=int(word[4]==1),int(word[4]==0)
        b=outer*one
        k=b-outer
        tip=outer*(neighbors.count(2)==3)
        hole4=outer*(one==4)
        value=(upper_log(h2/4,F(occ,4))+upper_log(h1/h2,F(b,8))
               +upper_log(d,-F(b,2))+upper_log(K,occ+outer)
               +upper_log(J,F(4*outer-b,2))+upper_log(leaf/(K*J),tip)
               +upper_log(1+v*G,lam*occ)+upper_log(Z,-lam*b)
               -4*mu*hole4-nu*(b-2*k)+upper_log(theta,-occ))
        if data["packing"]=="steiner":
            value+=upper_log(MI,F(3*occ,2*r))
        else:
            value+=upper_log(MI,(occ-k+radius*b)/area)+upper_log(MO,F(b,area))
        faces=F()
        for face in orbit:
            square=tuple(face[x] for x in (0,1,3,4))
            n1=square.count(1)
            turn=int(n1==3)-int(n1==1)+2*(square in ((1,0,0,1),(0,1,1,0)))
            edges=F(sum(square[i]==square[j]==0 for i,j in ((0,1),(2,3),(0,2),(1,3))),2)
            left=tuple(face[x] for x in (0,1,3,4,6,7))
            right=tuple(face[x] for x in (1,2,4,5,7,8))
            faces+=(upper_log(J,-edges)+upper_log(v,-lam*turn/4)+mu*turn+nu*edges
                    +upper_log(tile_prob(face[:6]),(lam-1)/6)
                    -pot.get(left,0)+pot.get(right,0))
        assert value+faces/len(orbit)<=delta, (mode,d,word,float(value+faces/len(orbit)))
        count+=1
    assert count==261
    print(f"{mode}: D >= {d}, r >= {r}, 261 windows and all mixed moments passed")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O to verify the comparisons.")
    for (mode,d),data in witness["CASES"].items():
        check_charges(mode,d,data)
        verify_windows(mode,d,data)
