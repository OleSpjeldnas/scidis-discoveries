"""Continuum square H4. Two antisymmetrized bond coverings with conditional correlation."""
import numpy as np
import jax.numpy as jnp


def build(instance):
    if (instance["instance_id"] != "Hsheet/square_4_O_R2.4_none" or
        instance["params"] != {"R": 2.4, "basis": "none", "N_up": 2, "N_dn": 2}):
        raise ValueError("This wavefunction is specific to open 2x2 H4 at R=2.4")
    nuclei = np.array([[i * 2.4, j * 2.4, 0.] for i in range(2) for j in range(2)])
    I, J = np.triu_indices(4, 1)
    same = (I//2 == J//2).astype(int)
    signs, index, category = [], [], []
    for axis in range(2):
        for p in range(4):
            side = np.array([p//2, 1-p//2, p%2, 1-p%2])
            signs.append((-1.)**(axis ^ (p//2) ^ (p%2)))
            index.append(side + axis*2)
            category.append(np.where(same, 0, np.where(side[I] == side[J], 1, 2)))
    index = np.asarray(index)
    # Four possible bond frames, ordered near / far and then by transverse index.
    frames = np.array([[0,1,2,3],[2,3,0,1],[0,2,1,3],[1,3,0,2]])
    category = np.asarray(category)
    lpairs, rpairs, offset = [], [], []
    for i in range(11):
        for j in range(i,11):
            if (i<8)!=(j<8) or (4<=i<8 and j>=4) or i==j==10 or i==j==0:
                continue
            for k in range(4 if j<=3 or j==8 else 2):
                lpairs.append(i)
                rpairs.append(j)
                offset.append(k)
    # The four coefficient matrices contract against orbital responses before
    # any expansion into the six pairs or the eight signed terms.
    lookup = np.full((11,11,4,3),274)
    for m,(i,j,k) in enumerate(zip(lpairs,rpairs,offset)):
        lookup[i,j,k] = lookup[j,i,k] = 34+3*m+np.arange(3)
    assert 34+3*len(offset)==274

    extra = [(0,22),(0,25),(0,26),(0,27),(0,28),(1,22),(1,26),(1,27),(2,22),
             (3,22),(4,22),(8,23),(8,29),(8,30),(9,23),(22,22),(22,26),
             (23,23),(23,29),(23,30),(24,24),(24,31),(27,27),(29,29),(30,30),(31,31)]
    # Sparse pair coupling, as matrices acting on the 21 distinct orbital channels.
    ix = np.full((21,21,4,3),519)
    ix[:11,:11] = np.where(lookup==274,519,lookup)
    for k, (i,j) in enumerate(extra):
        a,b = i if i<11 else i-11, j-11
        ix[a,b,:2] = ix[b,a,:2] = 279 + k*6 + np.arange(6).reshape(2,3)
    # The new terms use (v-.45), so move their constant parts into degree zero.
    shift = np.zeros_like(ix,dtype=float)
    shift[:,:,0] = ix[:,:,0] >= 279
    incident = np.zeros((8,4,3),int)
    partners = np.zeros((8,4,3),int)
    for k in range(8):
        for l,(i,j) in enumerate(zip(I,J)):
            c = category[k,l]
            incident[k,i,c] = incident[k,j,c] = l
            partners[k,i,c], partners[k,j,c] = j,i
    Q,P = np.where(~np.eye(3,dtype=bool))

    def apply(params, x):
        p = params['p']
        r = x.reshape((-1,4,3))
        d2 = jnp.sum((r[:,:,None,:]-jnp.asarray(nuclei))**2, axis=-1)
        d = jnp.sqrt(d2)
        s = jnp.sqrt(d2+.25)-.5
        z = 1/(1+1.5*d)
        c = (-d/(1+1.6*d) + p[0]*(1-z)**2*z + p[1]*(1-z)**4*z +
             p[2]*jnp.exp(-.3*s) + p[3]*jnp.exp(-2.5*s)).sum((1,2))
        q2 = jnp.sum((r[:,I]-r[:,J])**2,axis=-1)
        q = jnp.sqrt(q2)
        t = .65*q/(1+.65*q)
        v = 1/(1+.5*(jnp.sqrt(q2+.09)-.3))
        u = p[4:16].reshape(2,6)[same]
        corr = u[None,:,5]
        for k in range(4,-1,-1):
            corr = u[None,:,k] + t*corr
        c += ((.5-.25*same)*q/(1+.65*q) + t*t*corr).sum(1)
        a,b,f,g = jnp.moveaxis(jnp.exp(-.65*s)[:,:,frames], -1,0)
        anchor = jnp.log(jnp.exp(-.93*s)[:,:,frames[:,:2]].sum(-1))
        n, d, e, h = a+b, a-b, f+g, f-g
        l,m,w = n-.6,e-.3,d*d-.15
        even = [l,m,w,l*l,d*h,l*m,m*m]
        one = even + [h*h,n*w,n**3,e*w,n*e*e,n*n*e,n*d*h,e*d*h,w*w,e**3,n*h*h]
        sa,sb,sc,sd = jnp.moveaxis(s[:,:,frames],-1,0)
        X,Y = .35*(sc+sd-sa-sb),.55*(sb-sa)
        Z = jnp.broadcast_to((r[:,:,2]/jnp.sqrt(1+r[:,:,2]**2))[:,:,None],X.shape)
        extra_one = [X,X*X,Y*Y,Z*Z,X*l]
        single = jnp.stack(extra_one,-1) @ p[274:279]
        single += anchor + jnp.stack(one,-1) @ p[16:34]
        exponent = jnp.sum(single[:,np.arange(4),index],-1)
        basis = jnp.stack([jnp.ones_like(n),*even,d,h,d*l,X,Y,Z,X*X,Y*Y,Z*Z,X*l,Y*l,X*Y,Z*l],-1)
        coeff = jnp.concatenate([p,jnp.zeros(1)])[ix]
        coeff -= .45*shift*coeff[:,:,1:2,:]
        left = (basis @ coeff.reshape(21,-1)).reshape((*basis.shape[:3],21,4,3))
        right = basis[:,J[None,:],index[:,J]]
        mixed = left[:,I[None,:],index[:,I],:,:,category]
        # Advanced indices separated by slices put (term,pair) before batch.
        mixed = jnp.moveaxis(mixed,2,0)
        poly = jnp.sum(mixed*right[...,None],axis=-2)
        exponent += jnp.sum(((poly[...,3]*v[:,None]+poly[...,2])*v[:,None]+
                              poly[...,1])*v[:,None]+poly[...,0],axis=-1)
        links = v[:,incident]-.45
        L,R = links[...,Q], links[...,P]
        def triples(field):
            a = field[:,np.arange(4),index]
            b = a[:,np.arange(8)[:,None,None],partners]
            return a[...,None], b[...,Q], b[...,P]
        a,b,f = triples(l)
        g,h,k = triples(d)
        u,w,z = triples(X)
        _,t1,t2 = triples(Y)
        _,s1,s2 = triples(Z)
        trip = [L*R,a*L*R,b*L*R,L*h*k,L*g*k,L*b*f,L*w*z,L*t1*t2,L*s1*s2,
                a*h*k,u*h*k,b*g*k,w*g*k,a*b*f]
        exponent += (jnp.stack(trip,-1).sum(2)*p[435:].reshape(6,14)).sum((2,3))
        psi = jnp.exp(exponent) @ jnp.asarray(signs)
        return c + jnp.log(jnp.abs(psi)) + 1j*jnp.where(psi<0,jnp.pi,0.)
    return apply
