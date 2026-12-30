"""Independent exact checker. Only Python's standard library is needed."""
from collections import Counter
import gzip

def require(condition, message):
    if not condition: raise ValueError(message)

def refute(n, minimal, word, line, initial):
    # Inequalities are numbered as in README. Variables are h and p, where
    # p is the post-cut vector just BEFORE the oldest growth in the word.
    data = list(map(int,line.split()))
    require(len(data)>0 and len(data)%2==0, "malformed leaf")
    h, p, c = [0]*n, [0]*n, 0
    days = len(word)
    end = n + days*(2*n+1) + 1
    for r,a in zip(data[::2], data[1::2]):
        require(0<=r<end+initial and a>0,"bad index or weight")
        if r<n:                         # h_i - 1
            h[r] += a
            c -= a
            continue
        if r==end:                      # first day only, -sum(p)
            for i in range(n): p[i] -= a
            continue
        if r==n+2*n+1:                  # p_0 on peak day minus 2 h_0
            d, q = 0, 2*n+1
        else:
            d,q = divmod(r-n-int(r>n+2*n+1),2*n+1)
        k = word[d]
        def height(i, factor, grow):
            # Nearest cut strictly earlier in chronological time.
            try: s = word.index(i,d+1)
            except ValueError:
                p[i] += factor
                s = days
            h[i] += (s-d-1+grow)*factor
        if q<n:                         # nonnegative height before growth
            height(q,a,0)
        elif q<2*n-1:                   # greedy
            j = q-n
            if j>=k: j+=1
            height(k,a,1)
            height(j,-a,1)
        elif q==2*n-1:                  # total volume before growth
            require(not minimal, 'unexpected volume constraint')
            for i in range(n):
                h[i] += (n-1)*a
                height(i,-a,0)
        elif q==2*n:                    # first crossing
            b = -a if d else a
            height(k,b,1)
            for i in range(n): h[i] -= 2*b
        else:
            require(not minimal, 'unexpected age constraint')
            height(0,a,0)
            h[0] -= 2*a
    require(not any(h+p) and c<0, ("invalid combination",word,h,p,c))

def verify(n,minimal,stream):
    stats = Counter()
    def tree(word):
        line = stream.readline()
        stats["nodes"] += 1
        if line!=".\n":
            refute(n,minimal,word,line,False)
            return
        stats["deepest"] = max(stats["deepest"],len(word))
        stats["internal"] += 1
        refute(n,minimal,word,stream.readline(),True)
        # Each old label separately, then one representative of all new ones.
        for j in range(min(n,max(word)+2)):
            tree(word+[j])
    tree([0])
    require(stream.read(1)=="","trailing proof data")
    print("verified n",n,"minimal" if minimal else "with volume and age",dict(stats),flush=True)

if __name__=="__main__":
    for minimal in (False,True):
        for n in range(1 if minimal else 2,8):
            name=("minimal-" if minimal else "proof-")+str(n)+".gz"
            with gzip.open(name,"rt",encoding="ascii") as f:
                verify(n,minimal,f)
