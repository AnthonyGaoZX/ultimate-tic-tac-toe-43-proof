"""Readable Python twin of the open-rule binary search and move ordering.

Use small horizons or a late root. This is for differential tests. The
certificates themselves require only checker.py, not this searcher.
"""
import argparse
from functools import cache
from upper import canonical
from rules import State, X, O, LINES, LINE_MASKS, cell

@cache
def lack(x,o,owner):
    if owner==X: return 0
    if owner==O: return 40
    return min((3-(x&m).bit_count() for m in LINE_MASKS if not m&o),default=40)

def costs(s):
    return [lack(x,o,u) for x,o,u in zip(s.xm,s.om,s.owner)]

def need(s):
    n=costs(s)
    f=s.active_field()
    return min(sum(n[i] for i in ln)+int(s.to_move==X and f is not None and
               (f not in ln or n[f]==0)) for ln in LINES)

def score(s,m):
    f,j=divmod(m,9)
    u=s.play(m)
    if u.winner==O: return 10000000
    if u.active_field() is None: return -1000000
    n=costs(u)
    vals=[sum(n[i] for i in ln) for ln in LINES]
    low=min(40,min(vals))
    danger=sum(6000//(1<<v) for ln,v in zip(LINES,vals) if j in ln and n[j] and v<40)
    return (10000*low-25*vals.count(low)-3*danger+20*(u.owner[f]==O)
            +u.om[f].bit_count()+17*(f==j)+100*(not s.xm[j])
            +220*bool(s.owner[j])+7*s.om[j].bit_count())

def after_x(s,m,plan):
    phase,p,q=plan
    f,j=divmod(m,9)
    if s.turn==1: p=f
    if phase<=1 and j!=p: return (2,j,p)
    return phase,p,q

def prefer(s,plan,leftover=None):
    phase,p,q=plan
    if phase<=1:
        avoid=(0 if p==4 else 4) if phase==0 else q
        if phase==0 and leftover not in (None,p) and not s.at(p,leftover):
            avoid=leftover
        for j in (8,7,6,2,5,3,1,0,4):
            if j!=avoid and not s.at(p,j): return cell(p,j)
        return cell(p,avoid)
    f=s.active_field()
    if f is None:
        best=-1000
        move=None
        for i in range(9):
            if not s.at(i,i) and all(bool(s.at(i,k))==bool(s.at(k,i)) for k in range(9)):
                rank=100*(9-(s.xm[i] | s.om[i]).bit_count())-sum(
                    i in ln and all(s.owner[k]!=O for k in ln) for ln in LINES)
                if rank>best: move,best=cell(i,i),rank
        return move
    if phase==2:
        for j in (p,q):
            if not s.at(f,j): return cell(f,j)
    return None

def after_o(s,m,plan,first):
    phase,p,q=plan
    f,j=divmod(m,9)
    if f==j and s.turn>16 and m==first and phase>=2 and s.is_full(j if q<0 else q):
        return 2,j,j
    if m!=first and phase<=1: return (3,-1,-1)
    if phase==0 and s.is_full(p): return 1,j,p
    if phase==1 and s.is_full(p) or phase==2 and s.is_full(p) and s.is_full(q):
        return 3,-1,-1
    return plan

def delay(root,h,plan=(0,-1,-1),leftover=None):
    table={}
    def rec(s,plan):
        if s.winner==X: return False
        if s.winner==O or s.turn>=h or s.turn+2*need(s)-(s.to_move==X)>h: return True
        k,_=canonical(s)
        if k in table: return table[k]
        ms=s.legal_moves()
        if s.to_move==X:
            def child(m):
                u=s.play(m)
                return rec(u,after_x(u,m,plan))
            ans=all(map(child,ms))
        else:
            first=prefer(s,plan,leftover)
            if first not in ms: first=None
            def child(m):
                u=s.play(m)
                return rec(u,after_o(u,m,plan,first))
            ans=not ms or (first is not None and child(first)) or any(
                child(m) for m in sorted((m for m in ms if m!=first),key=lambda m:-score(s,m)))
        table[k]=ans
        return ans
    ok=rec(root,plan)
    return ok,len(table)

if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('h',type=int)
    args.add_argument('path',nargs='*')
    a=args.parse_args()
    s=State.initial()
    plan=(0,-1,-1)
    for digits in a.path:
        m=cell(*map(int,digits))
        u=s.play(m)
        plan=after_x(u,m,plan) if s.to_move==X else after_o(u,m,plan,prefer(s,plan))
        s=u
    print('O can delay, expanded',delay(s,a.h,plan))
