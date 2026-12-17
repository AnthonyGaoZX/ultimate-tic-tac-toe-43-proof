"""Differential checks against the Python rules and plain minimax."""
import random
import subprocess
import sys
import checker as ck
from reference import costs as local_costs, delay
from rules import State, X, LINES, SYMMETRIES, transform_cell, replay

def can_x(s,h):
    # Deliberately no pruning, symmetry, or TT. X existential, O universal.
    if s.winner or s.turn>=h: return s.winner==X
    ms=s.legal_moves()
    return bool(ms) and (any if s.to_move==X else all)(can_x(s.play(m),h) for m in ms)

def reference(s):
    f=s.active_field()
    values=[(s.owner[i]<<18)+(s.om[i]<<9)+s.xm[i] for i in range(9)]
    candidates=[]
    for p in SYMMETRIES:
        board=[0]*9
        for m in range(81):
            a,b=divmod(transform_cell(p,m),9)
            player=s.at(*divmod(m,9))
            if player: board[a]+=1<<(b+(player-1)*9)
        for i in range(9): board[p[i]]+=s.owner[i]<<18
        candidates.append((p[f] if f is not None else 9,*board))
    return min(candidates), tuple(values)

def check(binary):
    rng=random.Random(3482088)
    tests=[]
    def collect(ms,h=0):
        tests.append((list(ms),h))
    for m in range(81): collect([m])
    collect([])
    for _ in range(200):
        s=State.initial()
        ms=[]
        while not s.is_over():
            opts=s.legal_moves()
            m=rng.choice(opts)
            ms.append(m)
            s=s.play(m)
            if s.turn%9==0 or s.is_over() or s.active_field() is None: collect(ms)
        for cut in [1,2,3,4,5]:
            t=len(ms)-cut
            if t>=0: collect(ms[:t],len(ms)-(len(ms)%2==0))
    # Full field/free-choice states and actual forced X mates in the paper strategy.
    import upper
    for _ in range(40):
        ms=[]
        s=State.initial()
        while not s.is_over():
            m=upper.x_policy(s) if s.to_move==X else rng.choice(s.legal_moves())
            ms.append(m)
            s=s.play(m)
            if s.active_field() is None: collect(ms)
        collect(ms[:-5],len(ms))
        collect(ms[:-2],len(ms)-2)
    rows=[' '.join(map(str,[h,len(ms),*ms])) for ms,h in tests]
    out=subprocess.run([binary],input='\n'.join(rows)+'\n',text=True,
                       capture_output=True,check=True).stdout.splitlines()
    if len(out)!=len(rows): raise ValueError("missing cross-check rows")
    counts=[0,0]
    free=ties=0
    for case,((ms,h),line) in enumerate(zip(tests,out)):
        s=replay(ms)
        b,f,w=(0,)*9,9,0
        for t,m in enumerate(ms):
            i,j=divmod(m,9)
            if f not in (i,9) or w: raise ValueError('Python legality mismatch')
            b,f,w=ck.play(b,i,j,1+t%2)
        k,v=reference(s)
        if b!=v or k!=ck.canonical(b,f)[0] or f!=k_active(s) or w!=s.winner:
            raise ValueError((case,'independent rules mismatch'))
        free+=f==9
        ties+=sum(x.bit_count()+o.bit_count()==9 and owner==0
                  for x,o,owner in zip(s.xm,s.om,s.owner))
        costs=tuple(ck.local(z)[1] for z in b)
        deficits=local_costs(s)
        need=min(40,min(sum(deficits[i] for i in ln) for ln in LINES))
        route=next((n for n in range(40) if not ck.impossible(costs,f,s.to_move==X,n)),40)
        exp=[f,w,need,route,*k,*v]
        if h:
            val=int(can_x(s,h))
            slow,_=delay(s,h,(3,-1,-1))
            if int(not slow)!=val: raise ValueError(('Python bound mismatch',ms,h))
            exp.append(val)
            counts[val]+=1
        got=list(map(int,line.split()))
        if exp!=got: raise ValueError((case,ms,h,exp,got))
    if not all(counts) or not free or not ties: raise ValueError('test coverage failure')
    print('positions',len(tests),'free',free,'drawn local field occurrences',ties,
          'minimax X no/yes',counts)
    print('PASS rules.py vs checker.py vs C++ rules, canonical states, costs and bounded minimax')

def k_active(s):
    a=s.active_field()
    return a if a is not None else 9
if __name__=='__main__': check(sys.argv[1])
