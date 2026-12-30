"""Produce Farkas trees by integer dual simplex. The verifier is standalone."""
from collections import Counter
import gzip
import sys

class Tableau:
    # Each slack = (row[0] + sum(row[j]*nonbasic[j], j>=1)) / det.
    def __init__(self, n):
        self.n = n
        self.det = 1
        self.basis = [None] + list(range(2*n))
        self.rows = [[0] + [int(i==j) for j in range(2*n)] for i in range(2*n)]
        self.p = list(range(n,2*n))

    def copy(self):
        t = object.__new__(Tableau)
        t.n, t.det, t.basis, t.rows, t.p = self.n, self.det, self.basis[:], self.rows[:], self.p
        return t

    def pivot(self, r, j):
        a = self.rows[r]
        e = a[j]
        sign = 1 if e>0 else -1
        d = self.det * sign
        # Fraction-free pivot. The new column j stands for row r itself.
        def update(b):
            c = b[j]
            if c:
                u = [(v*e - w*c)//d for v,w in zip(b,a)]
                u[j] = sign*c
                return u
            if e==d:
                return b
            return [v*e//d for v in b]
        self.rows = [update(b) for b in self.rows]
        self.det = abs(e)
        self.basis[j] = r

    def refutation(self):
        for _ in range(10000):
            for i,b in enumerate(self.rows):
                if b[0]<0: break
            else:
                return None
            j = min((k for k in range(1,len(b)) if b[k]>0),
                    key=self.basis.__getitem__, default=None)
            if j is None:
                return [(i,self.det)] + [(self.basis[k],-b[k]) for k in range(1,len(b)) if b[k]<0]
            self.pivot(i,j)
        raise RuntimeError("pivot limit")

    def height(self,i):
        b = self.rows[i][:]
        b[0] += self.det
        return b

    def back(self,j):
        # Old post-height j vanishes. Introduce a free post-height one day earlier.
        r = self.p[j]
        if r not in self.basis:
            b = self.rows[r]
            self.pivot(r,next(k for k in range(1,len(b)) if b[k]))
        k = self.basis.index(r)
        self.rows = [b[:k]+[0]+b[k+1:] for b in self.rows]
        L = len(self.rows)
        self.basis[k] = L+j
        for i in range(self.n):
            if i==j:
                b = [0]*len(self.basis)
                b[k] = self.det
                self.rows.append(b)
            else:
                self.rows.append([u-v for u,v in zip(self.rows[self.p[i]],self.height(i))])
        self.p = list(range(L,L+self.n))

    def day(self,w,root,minimal):
        h = [self.height(i) for i in range(self.n)]
        total = list(map(sum,zip(*h)))
        p = [self.rows[i] for i in self.p]
        m = [a+b for a,b in zip(p[w],h[w])]
        for i in range(self.n):
            if i!=w:
                b = [u-v-x for u,v,x in zip(m,p[i],h[i])]
                self.rows.append(b)
        self.rows.append([0]*len(self.basis) if minimal else
                         [(self.n-1)*u-sum(v) for u,v in zip(total,zip(*p))])
        if root:
            b = [v-2*u for u,v in zip(total,m)]
            self.rows.append(b)
            self.rows.append([0]*len(self.basis) if minimal else
                             [u-2*v for u,v in zip(p[0],h[0])])
        else:
            self.rows.append([2*u-v for u,v in zip(total,m)])

def generate(n,minimal,out):
    stats = Counter()
    def leaf(proof):
        if not proof:
            raise ValueError("missing refutation")
        print(" ".join(f"{k} {a}" for k,a in proof),file=out)
    def walk(t,word):
        if len(word)>180:
            raise RuntimeError(("unresolved",word))
        stats["nodes"]+=1
        t.day(word[-1],len(word)==1,minimal)
        proof = t.refutation()
        if proof:
            leaf(proof)
            return
        stats["deepest"] = max(stats["deepest"],len(word))
        stats["internal"]+=1
        print(".",file=out)
        initial = t.copy()
        initial.rows.append([-sum(v) for v in zip(*(t.rows[i] for i in t.p))])
        proof = initial.refutation()
        if not proof: raise ValueError(("reachable",word))
        leaf(proof)
        for j in range(min(n, max(word)+2)):
            child = t.copy()
            child.back(j)
            walk(child,word+[j])
    walk(Tableau(n),[0])
    print("n",n,"minimal",minimal,dict(stats),flush=True)

if __name__=="__main__":
    import io
    minimal = "--minimal" in sys.argv
    for arg in sys.argv[1:]:
        if arg=="--minimal": continue
        n = int(arg)
        name = ("minimal-" if minimal else "proof-")+arg+".gz"
        with gzip.GzipFile(name,"wb",mtime=0) as f:
            with io.TextIOWrapper(f,encoding="ascii") as out:
                generate(n,minimal,out)
