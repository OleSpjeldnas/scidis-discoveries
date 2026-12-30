"""Translate the simplified gzip certificates to the Lean verifier's input.
The positive-rate term singled out by the checker occurs once at unit weight.
This conversion has no role in the soundness argument.
"""
import gzip
import sys

def convert(n):
    with gzip.open(f"minimal-{n}.gz","rt") as f, open(f"tree-{n}.txt","w") as out:
        for line in f:
            if line.strip()==".":
                print(".",file=out)
                continue
            l = list(map(int,line.split()))
            i = next(j for j in range(0,len(l),2) if l[j]<n and l[j+1]>0)
            j = l[i]
            l[i+1] -= 1
            if not l[i+1]: del l[i:i+2]
            print(j,*l,file=out)

if __name__=="__main__":
    for n in map(int,sys.argv[1:]): convert(n)
