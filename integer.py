"""Independent exact proof arithmetic for the paired-code bound.
The transform below uses polynomial multiplication in four formal variables.
Input coefficients are integers only. No floating point or optimizer is used.
"""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from math import prod, factorial
import copy,json,sys
from pathlib import Path

SIZE=104977
BASE=(16,0,0,0)
HALF=(0,0,0,16)
SHAPES=tuple((a,b,c,16-a-b-c) for a in range(17) for b in range(17-a) for c in range(17-a-b))
# Entries indexed by wrapped coordinate class, then the four generating kernels.
M=((1,2,2,1),(1,1,-1,-1),(1,-1,-1,1),(1,-2,2,-1))
def cost(w):return w[1]+4*w[2]+9*w[3]
def ok(q):
    if not q:raise ValueError("certificate failed")
def size(w):
    return factorial(16)*2**(w[1]+w[2])//prod(factorial(t) for t in w)
def hits(w):
    d=cost(w[::-1])
    return (2*w[0]*(d<=10)+w[1]*((d<=8)+(d<=0))+
             w[2]*((d<=6)+(d<=2))+2*w[3]*(d<=4))
@lru_cache(None)
def four(w):
    if sum(w)==0:return {(0,0,0,0):1}
    i=next(j for j,x in enumerate(w) if x)
    a=list(w)
    a[i]-=1
    z=defaultdict(int)
    for t,u in four(tuple(a)).items():
        for j,r in enumerate(M[i]):
            s=list(t)
            s[j]+=1
            z[tuple(s)]+=u*r
    return dict(z)
def read(words):
    ok(type(words)==list and all(type(t)==list and len(t)==5 and all(type(i)==int for i in t) for t in words))
    d={}
    for a,b,c,j,u in words:
        t=(a,b,c,j)
        ok(t in SHAPES and t not in d and type(u)==int and u>0)
        d[t]=u
    return d
def audit(obj,prints=True):
    ok(type(obj)==dict and set(obj)=={'scale','cutoff','rows','clique32','chord'})
    ok(all(type(obj[k])==list and len(obj[k])==2 for k in ('rows','clique32')))
    cut=obj["cutoff"]
    scale=obj["scale"]
    h=obj["chord"]
    W=[s for s in SHAPES if cost(s)>46 or cost(s) in (0,24,36) or (cost(s)>=cut and cost(s)%2==1)]
    U=[s for s in W if s not in (BASE,HALF)]
    n=SIZE
    d=scale
    ok(type(cut)==int and cut==27 and type(d)==int and d>0 and type(h)==int and 1<h<n)
    Q0,Q1=[read(w) for w in obj['rows']]
    b0,b1=obj['clique32']
    ok(all(type(x)==int and x>=0 for x in [b0,b1]))
    K0={};K1={}
    for t in W:
        r=four(t)
        K0[t]=sum(r[j]*z for j,z in Q0.items())-b0*hits(t)
        K1[t]=sum(r[j]*z for j,z in Q1.items())-b1*hits(t)
    # Every allowed nonidentity entry in K0 is <= -a + d·1_{g}
    a=min([d-K0[HALF]]+[-K0[t] for t in U])
    lower=a*(n-1)-K0[BASE]-32*b0
    if prints:
        print('stage 1: sigma',a,'r upper',Q(d-lower,d),'ceil(n*r)',-((-n*(d-lower))//d),flush=True)
    ok(a>0 and n*(d-lower)<=h*d)
    # Take slope z slightly below d rather than trusting numerical optimization.
    z=min(d,min(-(K1[t]+K1[t[::-1]])//2 for t in U if t[::-1] in K1))
    rho=max(0,max(z+K1[t] for t in U))
    spare=K1[HALF]+z-rho*h
    lhs=z*(n-2)-K1[BASE]-K1[HALF]-32*b1
    if prints:
        print('stage 2: z',z,'rho',rho,'spare',spare,'strict margin',Q(lhs,d),flush=True)
    ok(z>0 and spare>=0 and lhs>0)
    if prints:print("K0(0), K0(g), K1(0), K1(g)", K0[BASE],K0[HALF],K1[BASE],K1[HALF])
    return len(W),a,z,rho

def unique(kv):
    ok(len(kv)==len(dict(kv)))
    return dict(kv)
def main():
    o=json.loads(Path(__file__).with_name('odd27.json').read_bytes(),object_pairs_hook=unique)
    m,*_=audit(o)
    ok(len(SHAPES)==969 and m==720)
    print('PASS',len(SHAPES),'shapes,',m,'admitted')
    for k in range(15):
        v=copy.deepcopy(o)
        if k in (0,1):v['clique32'][k]=0
        if k in (2,3):v['rows'][k-2]=[]
        if k in (4,5):v['rows'][k-4][0][-1]*=-1
        if k==6:v['chord']=0
        if k==7:v['chord']=1
        if k==8:v['rows'][0][0][:4]=[1,1,1,1]
        if k==9:v['rows'][0][0][0]=False
        if k==10:v['rows'][1].append(v['rows'][1][0])
        if k==11:v['chord']=39479
        if k==12:v['chord']=104976
        if k==13:v['scale']=1
        if k==14:v['rows'][1][0][-1]*=1000000000000000000000000
        try:audit(v,False)
        except ValueError:continue
        raise ArithmeticError(f'mutation {k} was not caught')
    print('REJECT 15 alterations')
if __name__=='__main__':main()
