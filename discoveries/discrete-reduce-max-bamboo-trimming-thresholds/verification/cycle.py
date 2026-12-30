"""Exact witness for an infinite greedy trajectory with a stationary tie rule."""
from collections import Counter

rates = (1820,780,520,208,144,88,61,18)
start = (1,)*len(rates)
peak = (4,1,2,3,5,6,9,15)
prefix = "001020102010301204010201030102010502104010230106021040102010301020105012040103201060210301020104010201030510201040102031020106010201030410201050102010301020104010201030102010701020610540321"
loop = "0010201030120401020103012050102010401023010602104010203105021040102010302106010201040102301050210701020310402106010201030102010504102010302106010201040120301020105012030104021060102031020104010201030510201040102031020106010201030410201050102010301020104010201030102010701020610540321"

def check(initial,word,final,policy):
    ties = Counter()
    peaks=[]
    a=initial
    for t,j in enumerate(map(int,word)):
        x = [u*v for u,v in zip(rates,a)]
        m = max(x)
        if x[j]!=m: raise ValueError(("non-greedy",t,a,j,x))
        if policy.setdefault(a,j)!=j: raise ValueError(("conflict",t,a,j,policy[a]))
        if m>2*sum(rates): peaks.append((t,m))
        if x.count(m)>1: ties[tuple(i for i,v in enumerate(x) if v==m),j]+=1
        a=tuple(1 if k==j else u+1 for k,u in enumerate(a))
    if a!=final: raise ValueError(("end state",a,final))
    print("length",len(word),"ties",sum(ties.values()),"peaks",peaks,"end",a)
    print(ties)
    return peaks

if __name__=="__main__":
    policy={}
    if check(start,prefix,peak,policy): raise ValueError("unexpected peak in prefix")
    if check(peak,loop,peak,policy)!=[(0,7280)]: raise ValueError("wrong peak")
    print("states",len(policy),"total",sum(rates))
