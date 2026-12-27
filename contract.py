"""Replay the two prices independently by contracting one coordinate at a time.
Also test the clique by enumerating its 32 actual centres. Python 3.10+.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import factorial as fac,prod
from pathlib import Path
import json

def require(c):
    if not c:raise ArithmeticError("Invalid input or exact inequality")

def counts(seq):return tuple(seq.count(i) for i in range(4))
def distance(x,y):return sum(min((a-b)%6,(b-a)%6)**2 for a,b in zip(x,y))
centres=[tuple(3+s*(i==j) for j in range(16)) for s in [1,-1] for i in range(16)]
def hits(x):return sum(distance(x,y)<=5 for y in centres)
def orbit(t):return (1<<(t[1]+t[2]))*fac(16)//prod(fac(q) for q in t)
def features(k,t):
    i=k*t%6
    return (2,1,-1,-2,-1,1)[i],(0,1,1,0,-1,-1)[i]
def gram(x,y,k):
    a,b=features(k,x)
    c,d=features(k,y)
    q=a*c+3*b*d
    return q//(4 if k in [0,3] else 2)
M=[[gram(i,0,j) for j in range(4)] for i in range(4)]
for x,y,k in product(range(6),range(6),range(4)):
    require(gram(x,y,k)==M[min(abs(x-y),6-abs(x-y))][k])
for x,y,z in product(range(6),repeat=3):
    require(distance([x],[y])<=2*(distance([x],[z])+distance([y],[z])))

def main():
    data=Path(__file__).with_name("odd27.json").read_bytes()
    require(sha256(data).hexdigest()=="abedc9ec7822f12c7b40f0ae9563df14fcfeffb8d84838b6665e52269c96bd74")
    q=json.loads(data)
    require(q["scale"]==10**24 and q["chord"]==39480 and q["cutoff"]==27)
    pay=q["clique32"]
    words={counts(seq):seq for seq in combinations_with_replacement(range(4),16)}
    require(len(words)==969 and sum(map(orbit,words))==6**16)
    n=104977
    o,p=(16,0,0,0),(0,0,0,16)
    sigma,z,rho=1106996575839590754984,999999999870243484623538,64246968294663755827434
    allowed={t for t,seq in words.items() if distance(seq,words[o]) in [0,24,36]+list(range(27,47,2)) or distance(seq,words[o])>=47}
    require(len(allowed)==720)
    clique={t:hits(seq) for t,seq in words.items()}
    for row in range(2):
        h={tuple(k):v for *k,v in q["rows"][row]}
        require(h.keys()<=words.keys() and len(h)==len(q["rows"][row]))
        require(min(h.values())>0 and pay[row]>=0)
        @cache
        def backward(t,u):
            if not t:return h.get(u,0)
            i=t[-1]
            return sum(M[i][j]*backward(t[:-1],u[:j]+(u[j]+1,)+u[j+1:]) for j in range(4))
        raw={t:backward(seq,(0,0,0,0)) for t,seq in words.items()}
        backward.cache_clear()
        require(raw[o]==sum(orbit(t)*v for t,v in h.items()))
        require(sum(orbit(t)*v**2 for t,v in raw.items())==6**16*sum(orbit(t)*v**2 for t,v in h.items()))
        c=pay[row]
        K={t:raw[t]-c*clique[t] for t in allowed}
        if not row:
            require(all(K[t]+sigma<=10**24*(t==p) for t in allowed-{o}))
            require(n*(K[o]+10**24+32*c-(n-1)*sigma)<=39480*10**24)
            require(39480<=q["chord"])
        else:
            F={t:K[t]+z-(K[o]+z)*(t==o)-(K[p]+z)*(t==p) for t in allowed}
            require(max(F.values())<=rho and 0<=rho)
            require(all(F[t]+F[t[::-1]]<=0 for t in allowed if t[::-1] in allowed))
            require(K[p]+z>=rho*39480)
            require(z*(n-2)-K[p]-K[o]-32*c==999986376916934607095854>0)
        print('PASS contraction, norm, all clique centres and price',row,flush=True)
        K[o]+=10**40
        require((n*(K[o]+10**24+32*c-(n-1)*sigma)>39480*10**24 if not row else z*(n-2)-K[p]-K[o]-32*c<0))
    print("REJECT corrupted diagonal in both prices")
    require(104976*16==6**8)
    print("PASS bound 104976 on the restricted code")
if __name__=="__main__":main()
