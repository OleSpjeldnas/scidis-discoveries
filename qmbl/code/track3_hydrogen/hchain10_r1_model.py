"""Open continuum H10 at one bohr. FP64 sigma Slater product with backflow."""
import itertools
import numpy as np
import jax.numpy as jnp


def build(instance):
    if (instance["instance_id"] != "Hchain/chain_10_O_R1_none" or
            instance["params"] != {"R": 1, "N_up": 5, "N_dn": 5, "basis": "none"}):
        raise ValueError("Requires H10 open, R=1, continuum")
    i, j = np.triu_indices(10, 1)
    spin = (i//5 == j//5).astype(int)
    incidence = np.eye(10)[i] - np.eye(10)[j]
    # Laplace expansion grouped into two 2x2 minors and one middle entry.
    pairs = list(itertools.combinations(range(5), 2))
    left, right = np.array(pairs).T
    terms = []
    for perm in itertools.permutations(range(5)):
        if perm[:2] in pairs and perm[3:] in pairs:
            sign = (-1)**sum(perm[a]>perm[b] for a,b in pairs)
            terms.append((pairs.index(perm[:2]), perm[2], pairs.index(perm[3:]), sign))
    first, middle, last, signs = np.array(terms).T

    jl,jr = np.array([(j,k) for j in range(7) for k in range(j,5 if j<5 else 7)]).T
    extra = np.array([0,2,5])

    def det(m):
        def minors(a,b):
            return a[...,left]*b[...,right]-a[...,right]*b[...,left]
        a,b,c,d,e = jnp.moveaxis(m,-2,0)
        return (minors(a,b)[...,first]*c[...,middle]*minors(d,e)[...,last]*signs).sum(-1)

    def apply(params, x):
        p = params["p"]
        r = x.reshape((-1,10,3))
        z = r[:,:,2]
        rho = jnp.sum(r[:,:,:2]**2,axis=2)
        w = 1/jnp.sqrt(1+rho)
        h = w*w-.5
        l, g = 1/jnp.sqrt(1+(z-9)**2), 1/jnp.sqrt(1+z*z)
        e,a = l+g-.6,l-g
        dz = z[...,None]-jnp.arange(10)
        d2 = rho[...,None]+dz*dz
        d,s = jnp.sqrt(d2),jnp.sqrt(d2+.25)
        rec = 1/(1+2*d)
        f = jnp.exp(1.1*(.5-s))
        fz = f*dz/s
        u = (f**4).sum(-1)-.35
        k = np.arange(10)
        c = p[:20].reshape(5,4)[np.minimum(k,9-k)]
        jas = (-d*rec+c[:,0]*(1-rec)**2*rec+c[:,1]*f**4+c[:,2]*f+
               c[:,3]*fz*np.where(k<5,1.,-1.)).sum((1,2))
        dist2 = ((r[:,i]-r[:,j])**2).sum(-1)
        dist = jnp.sqrt(dist2)
        t = 1/(1+.8*dist)
        v = 1/(1+.65*(jnp.sqrt(dist2+.16)-.4))
        D = z[:,i]-z[:,j]
        Z = (D*v)**2
        R = (r[:,i,:2]*r[:,j,:2]).sum(-1)*w[:,i]*w[:,j]
        H,E,A = h[:,i]+h[:,j],e[:,i]+e[:,j],D*(a[:,i]-a[:,j])*v
        pair = jnp.stack([H,h[:,i]*h[:,j],E,e[:,i]*e[:,j],a[:,i]*a[:,j],A,Z,R,
                          R*H,R*E,R*R,H*E,u[:,i]+u[:,j],u[:,i]*u[:,j],Z*H,Z*E,
                          R*Z,R*h[:,i]*h[:,j],h[:,i]*e[:,j]+h[:,j]*e[:,i],H*H,
                          E*E,Z*Z,R*A],-1)
        coeff = p[20:124].reshape(2,52)[spin]
        poly = coeff[:,5]
        for m in reversed(range(5)):
            poly = coeff[:,m]+t*poly
        jas += ((.5-.25*spin)*dist*t+(1-t)**2*poly+
                v*(pair*(coeff[:,6::2]+v[...,None]**2*coeff[:,7::2])).sum(-1)).sum(1)
        gv = D*v**3
        bf = jnp.stack([gv @ (incidence*(spin==m)[:,None]) if n==0 else
                        (gv*v*v) @ (incidence*(spin==m)[:,None])
                        for m in range(2) for n in range(2)],-1)
        agg = []
        for sp in range(2):
            signed = incidence*(spin==sp)[:,None]
            m = np.abs(signed)
            b = v*v
            agg.append(jnp.stack([b@m-(.54 if sp else .78), (b*b)@m-(.09 if sp else .19),
                                  (R*b)@m,(b*h[:,j])@np.maximum(signed,0)+(b*h[:,i])@np.maximum(-signed,0),
                                  (b*Z)@m-.25, gv@signed, (D*b)@signed],-1))
        for idx,(l,rgt) in enumerate([(0,0),(0,1),(1,1)]):
            q,y = agg[l],agg[rgt]
            gram = .5*(q[...,jl]*y[...,jr]+q[...,jr]*y[...,jl])
            more = h[...,None]*q[...,extra]*y[...,extra]
            jas += jnp.concatenate([gram,more],-1).sum(1) @ p[449+21*idx:470+21*idx]
        bf = jnp.concatenate([bf,bf[...,::2]*h[...,None]],-1)
        scalar = jnp.stack([row[...,0] for row in agg],-1)
        phi = jnp.stack([f,f*f,fz,rho[...,None]*f/s,jnp.exp(.65*(.5-s))],2)
        basis = jnp.concatenate([phi,bf[...,None]*fz[:,:,None,:],scalar[...,None]*f[:,:,None,:]],axis=2)
        co = p[124:449].reshape(13,5,5)
        parity = np.where(np.arange(13)==2,-1.,1.)[:,None,None]
        full = jnp.concatenate([co,parity*co[:,::-1,::-1]],axis=1)
        rows = basis.reshape((-1,10,130)) @ full.reshape(130,5)
        parts = det(rows.reshape((-1,2,5,5)))
        psi = parts[:,0]*parts[:,1]
        return jas + jnp.log(jnp.abs(psi)) + 1j*jnp.where(psi<0,jnp.pi,0.)
    return apply
