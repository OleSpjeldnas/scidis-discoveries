"""Standalone checker for geometric adversaries. Python standard library only.

A row [id, word, slot, extra, replies] describes an ordered window, flanked
by two excluded points (walls). Edge [i,j,k] means x[j] - x[i] < k.
For each reply [-1,i] proves a conflict at i in the *new* list. [ref,a]
uses the earlier row ref on the subword starting after a colored points.
All variable indices including the insertion slot are one-based, with the
left wall at zero. The last row is the conclusion.
"""
import json,sys
from collections import Counter

def demand(test,what):
    if not test:raise ValueError(what)

def canonical(s):
    used=[]
    for c in s:
        if c not in used:used.append(c)
    return ''.join(chr(97+used.index(c)) for c in s)

def basic(word):
    # Strict spatial order of all points, including the two exterior walls.
    m=len(word)+2
    e=[(i+1,i,0) for i in range(m-1)]
    # No five points are in a closed unit interval.
    e.extend((i+4,i,-1) for i in range(m-4))
    for i,c in enumerate(word,1):
        for j in range(i+1,m-1):
            if c==word[j-1]:e.append((j,i,-1))
    return e

def close(m,edges):
    # Every nonempty path encodes a strict inequality, even at zero.
    # Empty paths are left out so that a zero-weight cycle is rejected.
    dist=[[float('inf')]*m for _ in range(m)]
    for i,j,d in edges:
        demand(all(type(x) is int for x in (i,j,d)) and 0<=i<m and 0<=j<m,'bad bound')
        dist[i][j]=min(dist[i][j],d)
    for h in range(m):
        for i in range(m):
            for j in range(m):
                dist[i][j]=min(dist[i][j],dist[i][h]+dist[h][j])
    demand(all(dist[i][i]>0 for i in range(m)),'inconsistent strict bounds')
    return dist

def verify(path,need_root=True):
    proved={};counts=Counter()
    with open(path) as f:
        for number,line in enumerate(f,1):
            idx,word,g,extra,replies=json.loads(line)
            demand(type(idx) is int and idx>=0 and idx not in proved,'bad row id')
            demand(type(word) is str and word==canonical(word) and set(word)<=set('abcdef'),'bad word')
            n=len(word)
            demand(type(g) is int and 1<=g<=n+1,'bad insertion')
            demand(len(replies)==min(6,1+len(set(word))),'palette coverage')
            prior=basic(word)+extra
            before=close(n+2,prior)
            def lift(i):return i+(i>=g)
            formula=[(lift(i),lift(j),d) for i,j,d in prior]
            # Add an uncolored new point. It must be more than a unit from
            # both walls, and satisfy the full order and clique constraints.
            formula+=basic(word[:g-1]+'*'+word[g-1:])
            formula.extend([(g,0,-1),(n+2,g,-1)])
            height=1; size=1; leaves=0
            for c,(ref,a) in enumerate(replies):
                demand(type(ref) is int and type(a) is int,'bad reply')
                played=word[:g-1]+chr(97+c)+word[g-1:]
                if ref==-1:
                    demand(1<=a<=n+1 and a!=g and played[a-1]==played[g-1],'wrong conflict')
                    formula.extend([(a,g,1),(g,a,1)])
                    counts['conflicts']+=1
                    continue
                demand(ref in proved,'missing or non-earlier dependency')
                sub,edges,h,b,l=proved[ref]
                demand(0<=a<g<=a+len(sub)<=n+1,'invalid child window')
                demand(canonical(played[a:a+len(sub)])==sub,'child colors')
                # basic(sub) follows from order, clique bound and legality
                # of this reply. Only the additional inequalities are new.
                formula.extend((a+i,a+j,d) for i,j,d in edges)
                height=max(height,1+h)
                mult=6-len(set(word)) if c==len(set(word)) else 1
                size+=mult*b; leaves+=mult*l
                counts['continuations']+=1
            after=close(n+3,formula)
            # Project away g. Any given prior allocation satisfying "before"
            # admits a common y strictly between all lower and upper bounds.
            for i in range(n+2):
                for j in range(n+2):
                    if i!=j:
                        demand(before[i][j]<=after[lift(i)][lift(j)],('unsupported restriction',idx,i,j))
            proved[idx]=word,extra,height,size,max(1,leaves)
    demand(proved,'empty file')
    if need_root:
        demand(word=='','opening assumes precolored intervals')
        demand(all(64*(j-i)<d for i,j,d in extra),'root does not fit walls at -32 and 32')
    counts.update(rules=len(proved),height=height,nominal_nodes=size,nominal_leaves=max(1,leaves))
    return word,extra,dict(counts)
if __name__=='__main__':
    for path in sys.argv[1:]:
        if path!='--conditional':print(path,verify(path,'--conditional' not in sys.argv))
