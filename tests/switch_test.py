"""Exact brute-force test of the switching lemma on ALL labelled partial orders with n points (n = 4, 5; n = 6 optional).
P is a tuple up[i] = bitmask of elements above i. K = 1 + largest interval size used by the action. Integers only."""
import sys,itertools
from collections import defaultdict
def orders(n):                                   # all labelled strict partial orders: add a new maximal element to natural ones is awkward for labels, so grow by point n-1
    if n==0: return {()}
    out=set()
    for P in orders(n-1):
        m=n-1
        for D in range(1<<m):                    # D = down set of the new point, U = up set, D below U
            if any(P[i]&(1<<j) and D>>j&1 and not D>>i&1 for i in range(m) for j in range(m)): continue
            for U in range(1<<m):
                if U&D or any(U>>i&1 and P[i]&~U for i in range(m)): continue
                if any(D>>i&1 and U&~P[i] for i in range(m)): continue
                out.add(tuple(P[i]|((1<<m) if D>>i&1 else 0) for i in range(m))+(U,))
    return out
def isorder(P,n): return all(not P[i]>>i&1 and all(not P[i]>>j&1 or not P[j]&~P[i] for j in range(n)) for i in range(n))
def down(P,n): return [sum(1<<i for i in range(n) if P[i]>>j&1) for j in range(n)]
def N(P,n):
    D=down(P,n); c=[0]*n
    for i in range(n):
        for j in range(n):
            if P[i]>>j&1: c[bin(P[i]&D[j]).count('1')]+=1
    return c
bits=lambda S,n:[i for i in range(n) if S>>i&1]
def T(P,n,K,broken=False):
    D=down(P,n); Max=[i for i in range(n) if not P[i]]; non=[i for i in range(n) if P[i]]
    E1=set(non[:(len(non)+1)//2]); E0=sum(1<<i for i in non if i not in E1); E2=set(Max[:(len(Max)+1)//2]); e1=sum(1<<i for i in E1); e2=sum(1<<i for i in E2); r=[]
    for x in E1:
        for m in E2:
            if P[x]&D[m]: continue                                                     # (d) nothing between
            if not D[m]&~e1 or not P[x]&~e2: continue                                  # (e),(f) keep Min and Max
            if not broken and any(bin(P[u]&D[m]&E0).count('1')<K for u in bits(D[x],n)): continue    # (b)
            r.append((x,m))
    return r
def flip(P,S):
    P=list(P)
    for x,m in S: P[x]^=1<<m
    return tuple(P)
def run(n,K,broken=False):
    A=orders(n); bad=0; dims=defaultdict(int); mm=lambda P:(sum(1<<i for i in range(n) if not P[i]),sum(1<<i for i,d in enumerate(down(P,n)) if not d))
    for P in A:
        t=T(P,n,K,broken); dims[len(t)]+=1; c=N(P,n)
        for k in range(1,len(t)+1):
            for S in itertools.combinations(t,k):
                Q=flip(P,S); d=sum(1 if Q[x]>>m&1 else -1 for x,m in S)
                if Q not in A or not isorder(Q,n): bad+=1; continue
                q=N(Q,n)
                if T(Q,n,K,broken)!=t or mm(Q)!=mm(P) or q[0]-c[0]!=d or q[1:K]!=c[1:K]: bad+=1
    return len(A),bad,dict(sorted(dims.items()))
if __name__=='__main__':
    for n in range(4,int(sys.argv[1])+1):
        for K in (1,2,3): print('n',n,'K',K,'orders, violations, cube dimensions:',run(n,K),flush=True)
    print('CONTROL without condition (b), K=1:',run(5,1,True))
