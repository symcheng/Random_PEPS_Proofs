"""Exact four-copy, dimer and polygon checks for four dense measurement profiles."""
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
rows = run_path(str(HERE/'direct_born_profiles_data.py'))['ROWS']
blocks = run_path(str(HERE/'born_dimer_check.py'))
shapes = blocks['shapes']
log_up = shapes['upper_log']
radial = blocks['radial']
pair = blocks['inverse_pair']


def length(p):
    unseen, cycles = set(range(4)), 0
    while unseen:
        x = next(iter(unseen))
        cycles += 1
        while x in unseen:
            unseen.remove(x)
            x = p[x]
    return 4-cycles


def tariffs(row):
    d=row['d']
    h1,h2,a,K,J,L,f,o=[F(x,10**6) for x in row['charges']]
    assert min(h1,h2)>=1 and J>=1 and 0<a<1 and o>=f>=1
    g=[None,F(1)]+[F(x,10**5) for x in row['g']]
    states=[p for p in permutations(range(4)) if p[:2]!=(0,1) and p[2:]!=(2,3)]
    assert len(states)==21 and all(d**(k-1)*g[k]>=1 and g[k]<=1 for k in (1,2,3))
    for x in states:
        for i,h in ((1,h1),(2,h2)):
            for rank in (1,2):
                total=sum(g[length(y)]**(4-i)*F(rank)**(-length(y))*
                          F(d)**(-i*length(tuple(x.index(z) for z in y))) for y in states)
                assert total <= g[length(x)]**i*h*(a*a if rank==2 else 1)
    direct=row['direct']
    def raised(pure,mixed):
        return pure*mixed if direct else mixed**2
    for i in (2,3,4):
        n=d**i
        for m in (0,1):
            assert raised(radial(2*n,4),radial(n if m else 2*n,4)) <= (K*J**(2-i)*f**m)**4
    for i,j in product((1,2,3),repeat=2):
        for m,n in product((0,1),repeat=2):
            if row['independent'] and m+n==2:continue
            x,y=d**i,d**j
            raw=raised(pair(d,2*x,2*y,4),pair(d,(2-m)*x,(2-n)*y,4))
            assert raw <= (K*K*J**(3-i-j)*f**(m+n))**4
    assert radial(2*d,2)<=L and raised(radial(2*d,2),radial(d,2))<=(L*o)**2


def window(row):
    d=row['d']
    h1,h2,a,K,J,L,f,o=[F(x,10**6) for x in row['charges']]
    mu,nu,per=[F(x,10**7) for x in row['dual']]
    assert min(mu,nu,per)>=0
    pot={tuple(map(int,k)):F(v,10**7) for k,v in row['potential'].items()}
    v=F(row['v'],10**5); base=F(row['base'],1000)
    assert 0<v<=1 and base/(1-F(25,10**6))<1
    bonds=[(i,i+1) for i in range(9) if i%3<2]+[(i,i+3) for i in range(6)]
    seen=set()
    count=0
    for word in product(range(3),repeat=9):
        if word in seen or all(x==2 for x in word):continue
        orbit=shapes['rotations'](word,3,3)
        seen.update(orbit)
        if any({word[i],word[j]}=={1,2} for i,j in bonds):continue
        neighbors=[word[i] for i in (1,3,5,7)]
        degree=neighbors.count(1)
        if word[4]!=2 and degree==0:continue
        occ,out=int(word[4]==1),int(word[4]==0)
        b=out*degree;tip=out*int(neighbors.count(2)==3)
        score=(log_up(h2,F(occ,2))+log_up(h1/h2,F(b,4))+log_up(d,-F(b,2))
               +log_up(K,occ+out)+log_up(J,F(4*out-b,2))+log_up(L/(K*J),tip)
               +log_up(f,occ+out)+log_up(o/f,tip)+log_up(1+v*F(35118,10**6),occ)
               +log_up(F(3695,10000),-b)-4*mu*(out and degree==4)-nu*(2*out-b)
               -per*(b-2*occ)+log_up(base,-occ))
        if row['independent']:
            score+=(log_up(a,F(occ,2)-F(b,8))
                    +log_up(f,-F(occ+out,2)+F(4*out-b,8)))
        extra=F(0)
        for face in orbit:
            sq=tuple(face[i] for i in (0,1,3,4))
            oc=sq.count(1)
            turn=int(oc==3)-int(oc==1)+2*int(sq in ((1,0,0,1),(0,1,1,0)))
            outer=F(sum(sq[i]==sq[j]==0 for i,j in ((0,1),(0,2),(1,3),(2,3))),2)
            left=tuple(face[i] for i in (0,1,3,4,6,7))
            right=tuple(face[i] for i in (1,2,4,5,7,8))
            extra+=(log_up(J,-outer)+log_up(v,-F(turn,4))+mu*turn+nu*outer
                    -pot.get(left,0)+pot.get(right,0))
            if row['independent']:
                extra+=log_up(f,-outer/4)
            else:
                extra+=log_up(a,F(int(oc==4),4))+log_up(f,-F(int(2 not in sq),4))
        assert score+extra/len(orbit) <= F(1,10**6),(d,word,float(score+extra/len(orbit)))
        count+=1
    assert count==261


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to verify the certificate.')
    for row in rows:
        tariffs(row)
        window(row)
        print(row['d'],'independent' if row['independent'] else 'bath per square',
              'Born' if row['direct'] else 'prescribed', '261 windows passed.')
