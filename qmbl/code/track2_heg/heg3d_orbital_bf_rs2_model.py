"""Cubic orbital backflow and momentum-conserving double replacements, HEG14 at rs=2 in reduced coordinates."""
from functools import lru_cache
import itertools
import numpy as np
import jax.numpy as jnp
import flax.linen as nn


@lru_cache(None)
def basis(n, dim, ev=5):
    # Integer frequencies in units of 2 pi / L.
    norm = lambda a: sum(x*x for x in a)
    grid = sorted(itertools.product(range(-5, 6), repeat=dim), key=norm)
    occ = grid[:n//2]
    ef = norm(occ[-1])
    if ef == norm(grid[len(occ)]):
        raise ValueError("Need closed shells")
    virt = [v for v in grid if ef < norm(v) <= ev]
    stars = sorted(set(map(norm, grid)))[1:9]
    g = [x for x in grid if norm(x) in stars and x > (0,)*dim]
    labels = [stars.index(norm(x)) for x in g]
    # Invariants are constant on every signed-axis permutation orbit.
    # Merge spin-reversed processes and retain just one of q and -q via Re.
    direct, exchange = [], []
    for i, h in enumerate(occ):
        for a, p in enumerate(virt):
            q = tuple(x-y for x,y in zip(p,h))
            if q < (0,)*dim:
                continue
            for j, k in enumerate(occ):
                r = tuple(x-y for x,y in zip(k,q))
                if r not in virt:
                    continue
                b = virt.index(r)
                gap = norm(p)+norm(r)-norm(h)-norm(k)
                if gap > 8:
                    continue
                pair = tuple(sorted([(norm(h),norm(p)),(norm(k),norm(r))]))
                com = norm(tuple(x+y for x,y in zip(h,k)))
                key = (pair, com, norm(q))
                direct.append((key, (i,a,j,b)))
                # The crossed process gives minus the same antisymmetric minor.
                # Its transfer therefore has to be strictly larger for this basis.
                if norm(q) < norm(tuple(x-y for x,y in zip(p,k))):
                    exchange.append((key, (i,a,j,b)))

    def pack(processes):
        keys = sorted(set(key for key, _ in processes))
        groups = np.array([keys.index(key) for key,_ in processes], np.int32)
        idx = np.array([row for _,row in processes], np.int32).reshape(-1,4).T
        return idx, groups, np.sqrt(np.bincount(groups))
    return np.array(occ), np.array(virt), np.array(g), np.array(labels), pack(direct), pack(exchange)


def pair_fields(r, p, k, d):
    n = r.shape[1]
    opp = (np.arange(n)[:, None] < n//2) != (np.arange(n) < n//2)
    phase = (r[:, :, None] - r[:, None, :]) * k
    v = jnp.sin(phase)/k
    chord = (2*jnp.sin(phase/2)/k)**2
    s = jnp.sum(chord, -1)
    u = 1/(1+s/(1.1**2))
    def field(weights):
        return jnp.sum(weights[..., None]*v, axis=2)
    a,b,c = p['bf'][:,opp.astype(int)]
    shift = field(u*(a+u*(b+u*c)))
    # The second displacement propagates differences of local forces.
    f = field(u**2)
    t = field(u**2 * opp)
    gram = jnp.stack([jnp.sum(h, (1,2)) for h in (f*f, f*t, t*t, shift*shift)])
    strength = p['transport'][opp.astype(int)] * u**2
    shift += jnp.sum(strength[...,None]*(f[:,:,None]-f[:,None,:]), axis=2)
    # Periodic even amplitudes distinguish orbitals by squared axial momentum.
    # Separate scalar and traceless components, with two spin channels.
    def radial(name):
        a,b,c = p[name][:,opp.astype(int)]
        return u*(a+u*(b+u*c))
    traceless = chord-s[...,None]/d
    amp = jnp.sum(radial('axial')[...,None]*traceless,axis=2)
    amp += jnp.sum(radial('scalar'),axis=2,keepdims=True)
    amp += p['force2'][0]*f*f+p['force2'][1]*f*t+p['force2'][2]*t*t
    shift += jnp.sum(radial('angular')[...,None]*traceless*v,axis=2)
    # A relative displacement proportional to |r| r affects the l=1 cusp
    # without changing the s-wave slope. Mask self pairs before sqrt.
    distance = jnp.sqrt(s + np.eye(n))
    shift += field(opp*distance*u**3*(p['pwave'][0]+p['pwave'][1]*u**2))
    h = field(u**3)
    z = field(u**3*opp)
    extra = jnp.stack([jnp.sum(q,(1,2)) for q in (f*h,f*z,t*h,t*z,h*h,h*z,z*z)])
    # Only off-diagonal distances enter the nonanalytic cusp.
    i,j = np.triu_indices(n, 1)
    sp = opp[i,j].astype(int)
    b = p['range'][sp]
    s = s[:,i,j]
    cusp = 2/(d+1-2*sp)
    y = s/(b*b+s)
    a0,a1,a2 = p['poly'][:,sp]
    short = -cusp*b*b/(b+jnp.sqrt(s)) + y*(a0+y*(a1+y*a2))
    return r+shift, amp, jnp.sum(short, 1) + p['gram'] @ gram + p['extra'] @ extra


def response(R, packed, weights, same):
    (i,a,j,b), group, mult = packed
    if not len(group):
        return 0.
    if same:
        terms = R[:,:,i,a]*R[:,:,j,b]-R[:,:,i,b]*R[:,:,j,a]
        values = jnp.sum(terms, axis=1)
    else:
        values = R[:,0,i,a]*R[:,1,j,b]
    return jnp.real(values) @ (weights/mult)[group]


class Continuum(nn.Module):
    n: int
    dim: int = 3
    rs: float = 1.
    md: bool = True

    @nn.compact
    def __call__(self, x):
        n,d = self.n,self.dim
        volume = n*(np.pi if d==2 else 4*np.pi/3)*self.rs**d
        k = 2*np.pi*self.rs/volume**(1/d)
        occ,virt,g,labels,ud,ss = basis(n,d)
        def param(name, shape, val=0.):
            return self.param(name,lambda key, size: jnp.full(size,val,jnp.float64),shape)
        p = {key:param(key, shape) for key,shape in
             [('bf',(3,2)),('poly',(3,2)),('gram',(4,)),('transport',(2,)),
              ('axial',(3,2)),('scalar',(3,2)),('angular',(3,2)),('force2',(3,)),
              ('extra',(7,)),('pwave',(2,))]}
        p['range'] = param('range',(2,),1.05)
        r = x.reshape(x.shape[0],n,d)/self.rs
        z, amp, jastrow = pair_fields(r,p,k,d)
        rho = jnp.exp(1j*(r @ (k*g.T))).reshape(x.shape[0],2,n//2,len(g)).sum(2)
        w = param('shell',(2,8))[:,labels]/n
        up,dn = rho[:,0],rho[:,1]
        jastrow += (up.real**2+up.imag**2+dn.real**2+dn.imag**2) @ w[0]
        jastrow += 2*jnp.real(up*jnp.conj(dn)) @ w[1]
        z = z.reshape(x.shape[0],2,n//2,d)
        amp = amp.reshape(x.shape[0],2,n//2,d)
        def orbitals(freq):
            return jnp.exp(1j*(z @ (k*freq.T))) * (1+amp @ (freq.T**2))
        M = orbitals(occ)
        sign, log = jnp.linalg.slogdet(M)
        # A closed shell has a constant phase, removed by taking the real
        # part of the spin product. Log phase is piecewise constant.
        signed = jnp.real(sign[:,0]*sign[:,1])
        if self.md:
            V = orbitals(virt)
            R = jnp.linalg.solve(M,V)
            corr = 1 + response(R,ud,param('direct',ud[2].shape),False)
            corr += response(R,ss,param('exchange',ss[2].shape),True)
            signed *= corr
        return (log.sum(1)+jastrow+jnp.log(jnp.abs(signed))
                + 1j*jnp.where(signed<0,np.pi,0.))


def build(inst):
    p = inst["params"]
    if (inst['model'] != 'HEG3D' or inst['lattice'] != 'sc' or inst['boundary'] != 'P'
            or p['N_up'] != 7 or p['N_dn'] != 7 or p['twist'] != 'Gamma' or p['rs'] != 2):
        raise ValueError('Requires HEG3D sc Γ, 7+7, rs 2')
    return Continuum(14,3,float(p['rs']))
