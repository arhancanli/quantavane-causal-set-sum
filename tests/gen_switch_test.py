"""Brute force for the GENERAL switching lemma (paper, Lemma 2): switched pairs (x,m) with x in E1 (not necessarily below-max),
m in E2 (not necessarily maximal), all other elements E0. Integers only. Uses the order generator of switch_test.py.
Part 1: constant splits by sizes. Part 2: the threshold rule Top = {|U|<=s}. Part 3: the two ensembles 'natural' and 'pi-invariant'.
Part 4: exact |Z_n| against the bound sum |cos|^t, and orders with a unique top (t <= n-1 for the old version)."""
import sys,itertools,cmath,math
sys.path.insert(0,'.')
from switch_test import orders,isorder,down,N,flip
pc=lambda v:bin(v).count('1')
def T(P,n,K,E1,E2,s=None,drop=''):
    D=down(P,n); E0=((1<<n)-1)&~E1&~E2; r=[]
    for x in range(n):
        if not E1>>x&1: continue
        for m in range(n):
            if not E2>>m&1: continue
            if P[x]&D[m]: continue
            if 'b1' not in drop and any(D[x]>>u&1 and pc(P[u]&D[m]&E0)<K for u in range(n)): continue
            if 'b2' not in drop and any(P[m]>>v&1 and pc(P[x]&D[v]&E0)<K for v in range(n)): continue
            if P[m]>>x&1: 
                if not drop: raise SystemExit('m<x inside T')
                continue
            if s is not None and (pc(D[m]&E0)<=s or pc(P[x]&E0)<=s): continue
            r.append((x,m))
    return r
def check(P,n,K,rule,Aset,c,s=None,drop=''):
    E1,E2=rule(P); t=T(P,n,K,E1,E2,s,drop); bad=0
    for k in range(1,min(len(t),3)+1):
        for S in itertools.combinations(t,k):
            Q=flip(P,S); d=sum(1 if Q[x]>>m&1 else -1 for x,m in S)
            if Q not in Aset: bad+=1; continue
            q=N(Q,n)
            if rule(Q)!=(E1,E2) or T(Q,n,K,E1,E2,s,drop)!=t or q[0]-c[0]!=d or q[1:K]!=c[1:K] or sum(q)-sum(c)!=d: bad+=1
    return len(t),bad
def thr(n,s):
    def rule(P):
        Top=[i for i in range(n) if pc(P[i])<=s]; Bot=[i for i in range(n) if pc(P[i])>s]
        return sum(1<<i for i in Bot[:(len(Bot)+1)//2]),sum(1<<i for i in Top[:(len(Top)+1)//2])
    return rule
if __name__=='__main__':                                   # argument: n; for n = 6 only every STEP-th order is a starting point (each cube through it is checked)
    n=int(sys.argv[1]); step=int(sys.argv[2]); A=orders(n); L=sorted(A)[::step]; print('n',n,'orders',len(A),'starting points',len(L),flush=True)
    for K,sizes in ((1,[(1,1),(2,1),(1,2),(2,2)]),(2,[(1,1)])):
        tot=nz=viol=ctl=0
        for a,b in sizes:
            E1=(1<<a)-1; E2=((1<<b)-1)<<a; r=lambda P:(E1,E2)
            for P in L:
                tot+=1
                if T(P,n,K,E1,E2): t,v=check(P,n,K,r,A,N(P,n)); nz+=1; viol+=v
                if n<6 and T(P,n,K,E1,E2,None,'b2'): ctl+=check(P,n,K,r,A,N(P,n),None,'b2')[1]
        print('constant split n',n,'K',K,'cases',tot,'with t>0',nz,'VIOLATIONS',viol,'| control without (b2):',ctl if n<6 else 'not run',flush=True)
    for s in (0,1):
        nz=viol=0; r=thr(n,s) if s==0 else (lambda P,q=thr(n,s): tuple(v&-v for v in q(P)))   # s = 1: one element in E1 and in E2, otherwise vacuous for n <= 6
        for P in L:
            if T(P,n,1,*r(P),s): t,v=check(P,n,1,r,A,N(P,n),s); nz+=1; viol+=v
        print('threshold rule n',n,'s',s,'with t>0',nz,'VIOLATIONS',viol,flush=True)
    if n<6:
        for bc in (math.pi,2.0,0.7):
            z=cmath.exp(1j*bc); NN={P:N(P,n) for P in A}; Z=abs(sum(z**NN[P][0] for P in A)); r=thr(n,0)
            b=sum(abs(math.cos(bc/2))**len(T(P,n,1,*r(P),0)) for P in A)
            z2=abs(sum(z**c[0] for c in NN.values() if c[0]==sum(c))); ex=abs(sum(math.comb(n,k)*((1+z)**(n-k)-1)**k for k in range(n+1)))
            print('n',n,'b c0 %.2f |Z| %.4f <= bound %.1f <= %d ; height<=2 part %.6f formula %.6f'%(bc,Z,b,len(A),z2,ex))
