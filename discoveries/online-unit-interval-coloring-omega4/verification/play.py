"""Follow a branch of starts.txt.gz. Supply a prefix of labels from abcdef.
Use the least legal label thereafter, unless --interactive was requested.
"""
import argparse
import gzip
from pathlib import Path

PALETTE="abcdef"

def choices(x,board,used):
    ban={c for p,c in board if abs(x-p)<=1000}
    return [c for c in range(min(6,used+1)) if c not in ban]

def skip(data,board,used):
    x=int(next(data))
    for c in choices(x,board,used):
        skip(data,board+[(x,c)],max(used,c+1))

def play(data,prefix,interactive):
    board=[]
    names=""
    for i in range(27):
        x=int(next(data))
        allowed=choices(x,board,len(names))
        label=lambda t: f"{t//1000}.{t%1000:03d}"
        print(f"{i+1:2}  [{label(x)}, {label(x+1000)}]",end="   ")
        available="".join(c for c in PALETTE if c not in names or names.index(c) in allowed)
        if not available:
            print("all six colors blocked")
            if len(prefix)>i: raise ValueError("prefix extends beyond the game")
            return
        if i<len(prefix): chosen=prefix[i]
        elif interactive: chosen=input(f"Choose from {available} > ").strip()
        else: chosen=available[0]
        if len(chosen)!=1 or chosen not in available:
            raise ValueError(f"illegal label {chosen!r}, expected one of {available}")
        print(f"{chosen}   (legal {available})")
        index=names.index(chosen) if chosen in names else len(names)
        for other in allowed:
            if other==index:break
            skip(data,board+[(x,other)],max(len(names),other+1))
        if chosen not in names:names+=chosen
        board.append((x,index))
    raise RuntimeError("depth limit")

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix",nargs="?",default="")
    parser.add_argument("--interactive",action="store_true")
    args=parser.parse_args()
    with gzip.open(Path(__file__).with_name("starts.txt.gz"),"rb") as data:
        play(data,args.prefix,args.interactive)
