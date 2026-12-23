"""Square H4 at one bohr. A2g triplet at Sz=0, core/open orbital assignments."""
import numpy as np
import jax.numpy as jnp


def build(instance):
    if (instance['instance_id'] != 'Hsheet/square_4_O_R1_none' or
        instance['params'] != dict(R=1, basis='none', N_up=2, N_dn=2)):
        raise ValueError('Expected the open H4 square, R=1 bohr, continuum')
    nuclei = np.array([[x,y,0.] for x in (-.5,.5) for y in (-.5,.5)])
    I,J = np.triu_indices(4,1)
    same = (I//2 == J//2).astype(int)
    lookup = np.zeros((4,4),int)
    lookup[I,J] = lookup[J,I] = np.arange(6)
    # Open, opposite open, core, opposite core. Spin reversal swaps columns in pairs.
    role = np.array([[[o,d,o^1,d^1],[d,o,d^1,o^1]] for o in (0,1) for d in (2,3)])
    i,j,k,l = np.moveaxis(role,-1,0)
    first,second = np.r_[I,J],np.r_[J,I]
    ordered = np.zeros((4,4),int)
    ordered[first,second] = np.arange(12)
    pairs = ordered[np.stack([i,k,i,i],-1),np.stack([j,l,k,l],-1)]
    ix = np.full((30,5),66)
    n = 0
    for row in range(30):
        for col in range(5 if row<3 else 3 if row<13 else 2):
            if col or row in (7,29) or 10<=row<25:
                ix[row,col] = n
                n += 1
    assert n == 66
    triples = [(a,b,c) for a in (0,2) for b in range(4) for c in range(b+1,4) if a not in (b,c)]
    aa,bb,cc = np.moveaxis(role[...,np.array(triples)],-1,0)

    def apply(params,x):
        p = params['p']
        r = x.reshape((-1,4,3))-jnp.array([.5,.5,0.])
        # Physical symmetric factor, then the dipole correction on the remainder.
        d2=((r[:,:,None,:]-jnp.asarray(nuclei))**2).sum(-1)
        d=jnp.sqrt(d2)
        h=r[:,I]-r[:,J]
        q2=(h*h).sum(-1)
        q=jnp.sqrt(q2)
        shared=(-d/(1+1.6*d)).sum((1,2))+(.5*q/(1+.65*q)).sum(-1)
        dninv=(1/jnp.where(d2==0,1e-80,d2)).sum(-1)
        qinv=1/jnp.where(q2==0,1e-80,q2)
        # Disjoint pairs can contract independently.
        adjacent=((I[:,None]==I)|(I[:,None]==J)|(J[:,None]==I)|(J[:,None]==J)) & ~np.eye(6,dtype=bool)
        other=dninv[:,I]+dninv[:,J]+qinv @ adjacent.astype(float)
        switch=(1-same)*q/(1+12.*q)**4/(1+.20*q2*other)**2
        incidence=np.eye(4)[J]-np.eye(4)[I]
        r=r+.125*jnp.einsum('bik,ij->bjk',h*switch[...,None],incidence)
        dr = r[:,:,None,:]-jnp.asarray(nuclei)
        d2 = jnp.sum(dr*dr,-1)
        d = jnp.sqrt(d2)
        u = 1/(1+1.7*d)
        t = 1/(1+1.3*d)
        soft = 1/(1+d2)
        f = 1/(1+jnp.sqrt(d2+.04))
        shared += ((1-u)**2*u*(p[0]+p[1]*(1-u)**2+p[2]*u**2+p[3]*u**4)).sum((1,2))
        q2 = ((r[:,I]-r[:,J])**2).sum(-1)
        q = jnp.sqrt(q2)
        v = 1/(1+.6*(jnp.sqrt(q2+.04)-.2))-.45
        w = 1-1/(1+.65*q)
        coeff = p[4:16].reshape(2,6)[same]
        poly = coeff[None,:,5]
        for m in range(4,-1,-1):
            poly = coeff[None,:,m]+w*poly
        shared += ((-.25*same)*q/(1+.65*q)+w*w*poly).sum(-1)

        z = 1/jnp.sqrt(1+(r*r).sum(-1))
        s = z-.55
        X,Y,Z = jnp.moveaxis(r*z[...,None],-1,0)
        Z2,xy = Z*Z,(X*Y)**2
        def total(x):
            return x.sum(-1)
        F,H = total(f),total(f*f)
        dx = (dr[...,:2]*r[:,:,None,:2]).sum(-1)
        orbital = jnp.stack([s,s*s,Z2,s**3,s*Z2,Z2*Z2,xy,xy*s,s**4,
            F-1.4,H-.55,total(f**3),F*s,total((1-u)**2*u),total((1-u)**2*u**3),
            H*s,F*Z2,F*xy,F*F,total(soft),total(soft**2),total(soft**3),total(soft**4),
            total(dx*t*t),total(dx*t**4),r[:,:,2]**2*total(t**4),
            total((dr[...,:2]**2).sum(-1)*t**4)],-1)
        one = orbital @ jnp.concatenate([p[16:54],p[318:334]]).reshape(27,2)
        one -= jnp.sqrt(d2+.09).mean(-1)[...,None]*jnp.array([1.02,1.45])
        exp_part = one[:,i,0]+one[:,k,1]

        planar = X[:,I]*X[:,J]+Y[:,I]*Y[:,J]
        vertical = Z[:,I]*Z[:,J]
        centers = total((f[:,I]-.35)*(f[:,J]-.35))
        def both(x):
            return x[:,first],x[:,second]
        A,B = both(s)
        C,D = both(Z2)
        E,G = both(F-1.4)
        M,N = both(H-.55)
        P,Q = both(xy)
        repeat = np.tile(np.arange(6),2)
        U,V = planar[:,repeat],vertical[:,repeat]
        g = jnp.stack([jnp.ones_like(A),A,B,A*A,B*B,C,D,A*B,E,G,U,V,centers[:,repeat],
            A*B*B,A*A*B,A*D,C*B,A*A*B*B,C*D,U*A,U*B,V*A,V*B,U*U,V*U,M,N,P,Q,E*G],-1)
        mat = jnp.pad(p[54:318].reshape(4,66),((0,0),(0,1)))[:,ix]
        values = (g @ mat.transpose(1,0,2).reshape(30,20)).reshape((-1,12,4,5))
        poly = values[...,4]
        for m in range(3,-1,-1):
            poly = values[...,m]+v[:,repeat,None]*poly
        exp_part += poly[:,pairs,np.arange(4)].sum(-1)

        # All six centered three-electron shapes per spin orientation.
        def edges(field):
            return (field[:,lookup[aa,bb]],field[:,lookup[aa,cc]],field[:,lookup[bb,cc]])
        w,q,h = edges(v)
        D,E,G = edges(planar)
        S,U,V = edges(vertical)
        A,B,C = s[:,aa],s[:,bb],s[:,cc]
        features = jnp.stack([w*q,w*q*A,w*q*B,w*q*C,w*q*h,w*q*w,w*q*q,w*q*G,w*q*V,
            D*E,S*U,D*U,S*E,w*E,q*D,w*U,q*S,w*G,q*G,w*V,q*V,
            A*B*C,w*B*C,q*B*C,w*C*C,q*B*B,w*C*A,q*B*A,w*C*D,q*B*E],-1)
        exp_part += (features*p[334:514].reshape(6,30)).sum((-2,-1))

        def cross(a,b):
            return X[:,a]*Y[:,b]-Y[:,a]*X[:,b]
        def edge(a,b):
            return v[:,lookup[a,b]]
        basis = jnp.stack([jnp.ones_like(s[:,i]),s[:,i],s[:,j],s[:,k],s[:,l],
            edge(i,j),edge(k,l),edge(i,k),edge(j,l),edge(i,l),edge(j,k)],-1)
        other = jnp.stack([cross(i,k),cross(i,l),cross(k,l)],-1)
        correction = ((basis @ p[658:691].reshape(3,11).T)*other).sum(-1)
        # Vector orbitals pointing along nuclear positions or local displacement.
        def vec(weights,field):
            return (weights[...,None]*field).sum(-2)
        nuc = jnp.asarray(nuclei[:,:2])
        disp = dr[...,:2]
        vectors = jnp.stack([vec(f,nuc),vec(f**3,nuc),vec(t*t,disp),vec(t**4,disp),
            vec(soft,disp),vec(soft**3,disp),vec((1-t)**2*t,nuc),vec(t,disp)],-2)
        # A displacement near a proton can couple to the partner's direction.
        planar_vec = vectors[:,first][:,:,[0,2,3,4]]
        pv = (planar_vec*r[:,second,None,:2]).sum(-1)*z[:,second,None]
        zv = r[...,2][:,first,None]*jnp.stack([total(t*t),total(t**4)],-1)[:,first]*Z[:,second,None]
        A,B = both(s)
        w = v[:,repeat]
        D = planar[:,repeat]
        L = (f[:,first]-.35)*(f[:,second]-.35)
        H,K = total(L*(f[:,first]-.35)),total(L*L)
        a14,a20,a25,a7 = [orbital[...,m-1][:,first] for m in (14,20,25,7)]
        extended = jnp.concatenate([jnp.stack([pv,pv*w[...,None],pv*B[...,None],pv*D[...,None]],-1).reshape((-1,12,16)),
            jnp.stack([zv,zv*w[...,None],zv*B[...,None]],-1).reshape((-1,12,6)),
            jnp.stack([H,H*w,K,K*w,a14*B,a14*w,a20*B,a20*w,a25*B,a25*w,
                       a7*B,a7*D,A*B*D,A*B*vertical[:,repeat]],-1)],-1)
        values = extended @ p[514:658].reshape(4,36).T
        exp_part += values[:,pairs,np.arange(4)].sum(-1)
        def rotated(a):
            return vectors[...,0][:,a]*Y[:,j,None]-vectors[...,1][:,a]*X[:,j,None]
        Q,P = rotated(i),rotated(k)
        W = jnp.stack([jnp.ones_like(s[:,i]),s[:,i],Z2[:,i],edge(i,k),edge(i,j),
                       edge(i,l),F[:,i]-1.4,jnp.ones_like(s[:,i]),edge(i,k),edge(k,j)],-1)
        mat = p[691:771].reshape(8,10)
        correction += ((W[...,:7] @ mat[:,:7].T)*Q+(W[...,7:] @ mat[:,7:].T)*P).sum(-1)
        # Shared-center electron-pair features, all 12 ordered pairs.
        ni,nj = d2[:,first],d2[:,second]
        ci,cj = t[:,first],t[:,second]
        ui,uj = soft[:,first],soft[:,second]
        ri,rj = ((1-ci)*ci)**2,((1-cj)*cj)**2
        bd = .5*(ni+nj-q2[:,repeat,None])
        vz = (r[:,first,2]*r[:,second,2])[...,None]
        hx,gx = (ci*cj)**2,(ui*uj)**2
        en = jnp.stack([total(y) for y in (
            ri*uj,ri*uj**2,ri*rj,(bd-vz)*hx,vz*hx,(bd-vz)*gx,vz*gx,bd*ci**2*uj**2,
            bd*hx*ci*cj,bd**2*gx,bd*jnp.log(ni+nj+1.e-100)*gx**2,gx*uj)],-1)
        u1,v1 = X*X-Y*Y,X*Y
        v2 = u1*v1
        C,E = both(Z2)
        N = vertical[:,repeat]
        angular = jnp.stack([u1[:,first]*u1[:,second],v1[:,first]*v1[:,second],D*N,N*N,C*D,C*N,
             C*B,A*A*B**3,(F[:,first]-1.4)*B,a14*B,a7*B,a7*N],-1)
        tail = jnp.stack([A,B,D,N,C,A*B,D*A,N*A],-1)
        def couple(x,fields):
            return (x[...,None]*jnp.stack(fields,-1)[...,None,:]).reshape((-1,12,x.shape[-1]*len(fields)))
        ones=jnp.ones_like(w)
        pairfeats=jnp.concatenate([couple(en,[ones,w,B]),couple(angular,[ones,w]),couple(tail,[w**3,w**4])],-1)
        values = pairfeats @ p[771:1075].reshape(4,76).T
        exp_part += values[:,pairs,np.arange(4)].sum(-1)
        ij,kl,ik,jl,il,jk = (edge(a,b) for a,b in [(i,j),(k,l),(i,k),(j,l),(i,l),(j,k)])
        y4=jnp.stack([ij*kl,ik*jl,il*jk,ik*il,ik*kl,il*kl,ij*ik,ij*il,ik*jk,ik*jl*kl],-1)
        exp_part += ((basis[..., [0,1,2,3,4,5,7,9,10,8,6]] @ p[1075:1185].reshape(10,11).T)*y4).sum(-1)

        # Signed backflow responses on all four assigned electrons.
        left,right=np.triu_indices(10)
        gather=basis[...,1:]
        lone=jnp.stack([Z2,F-1.4,xy],-1)[:,role].reshape((-1,4,2,12))
        combs=np.array([[0,1],[2,3],[0,2],[1,3],[0,3],[1,2]])
        pair_ids=lookup[role[...,combs[:,0]],role[...,combs[:,1]]]
        together=jnp.stack([planar,vertical,v**3],-1)[:,pair_ids].reshape((-1,4,2,18))
        mods=jnp.concatenate([gather[...,left]*gather[...,right],lone,together],-1)
        correction += ((mods @ p[1185:1440].reshape(3,85).T)*other).sum(-1)
        zl=jnp.stack([u1[:,i]*v1[:,j],u1[:,i]*v1[:,k],u1[:,i]*v1[:,l],u1[:,k]*v1[:,l],
              v2[:,i],v2[:,k],Z[:,i]*Z[:,j]*cross(i,j),Z[:,k]*Z[:,l]*cross(i,j)],-1)
        correction += ((basis @ p[1440:1528].reshape(8,11).T)*zl).sum(-1)
        fields=vectors[:,:,[0,2,3,4]]
        def wedge(b,others):
            T=fields[:,b]
            return T[...,0,None]*Y[:,others][...,None,:]-T[...,1,None]*X[:,others][...,None,:]
        ci_n = ci
        ci,ck=wedge(i,role[...,[1,2,3]]),wedge(k,role[...,[1,3]])
        disps=jnp.concatenate([ci.reshape((-1,4,2,12)),ck.reshape((-1,4,2,8))],-1)
        correction += ((basis @ p[1528:1748].reshape(20,11).T)*disps).sum(-1)
        lhs,rhs=fields[:,i],fields[:,j]
        outer=(lhs[...,0,None]*rhs[...,None,:,1]-lhs[...,1,None]*rhs[...,None,:,0])
        correction += (outer*(p[1748:1780:2].reshape(4,4)+ij[...,None,None]*p[1749:1780:2].reshape(4,4))).sum((-2,-1))
        # Higher angular response of the smooth part at each nucleus.
        rad=(disp*nuc).sum(-1)
        rz2=r[...,2,None]**2
        extra=jnp.stack([total(y) for y in (rad*t**2,rad*t**4,rz2*t**2,rad**2*t**4,
             rad*soft,rad*soft**2,rad*t**6,rad**2*soft**2)],-1)
        more=couple(extra[:,first],[ones,B,w,w*w,D,N,B*w,E])
        values=more @ p[1780:2036].reshape(4,64).T
        exp_part += values[:,pairs,np.arange(4)].sum(-1)
        wa,wb,wc=edges(v)
        dd,ss=edges(planar)[2],edges(vertical)[2]
        ta,tb,tc=s[:,aa],s[:,bb],s[:,cc]
        t1=jnp.stack([wa*wb,wa*dd,wb*dd,wa*ss,wb*ss],-1)
        t2=jnp.stack([wa,wb,wc,ta,tb,tc,ta*ta,tb*tc],-1)
        feat=(t1[...,None]*t2[...,None,:]).reshape((-1,4,2,6,40))
        exp_part += (feat*p[2036:2276].reshape(6,40)).sum((-2,-1))

        # Odd relative motion at unlike-spin contacts, no linear s-wave slope.
        eta=jnp.sqrt(q2)/(1+1.25*jnp.sqrt(q2))**4-jnp.sqrt(q2)/(1+12.*jnp.sqrt(q2))**4
        b,m,a1,a2=np.moveaxis(role[...,np.array([[0,1,2,3],[0,3,1,2],[2,3,0,1]])],-1,0)
        area=cross(i,j)[...,None]
        partials=jnp.stack([cross(b,m),cross(b,a1)-cross(m,a1),cross(b,a2)-cross(m,a2),
              (s[:,b]-s[:,m])*area,(edge(b,a1)-edge(m,a1))*area,(edge(b,a2)-edge(m,a2))*area],-1)
        partials=(partials*eta[:,lookup[b,m],None]).reshape((-1,4,2,18))
        correction += ((basis @ p[2276:2474].reshape(18,11).T)*partials).sum(-1)
        # Proton-centered vector response conditioned on a second electron.
        def lobe(ds,wt):
            return (ds*wt[...,None]).sum(-2)
        fields2=jnp.stack([lobe(disp[:,first],ci_n**2*uj),lobe(disp[:,first],ci_n**4*uj**2),
            lobe(disp[:,second],cj**2*ui**2),lobe(nuc,gx)],-2)
        perms=np.array([[0,1,1],[0,2,1],[0,3,1],[2,0,1],[2,1,1],[2,3,1],[0,1,2],[0,1,3]])
        b,m,rp=np.moveaxis(role[...,perms],-1,0)
        local=fields2[:,ordered[b,m]]
        turn=local[...,0]*Y[:,rp,None]-local[...,1]*X[:,rp,None]
        cond=jnp.stack([jnp.ones_like(s[:,b]),s[:,b],s[:,m],edge(b,m),
                       *[jnp.broadcast_to(y[...,None],s[:,b].shape) for y in (ij,ik,il,kl)]],-1)
        correction += (((turn[...,None]*p[2474:2730].reshape(8,4,8)).sum(-2))*cond).sum((-2,-1))
        proj=jnp.stack([Z2[:,i],Z2[:,j],Z2[:,k],Z2[:,l],F[:,i]-1.4,F[:,k]-1.4,
            planar[:,lookup[i,j]],vertical[:,lookup[i,j]]],-1)
        coupled=(basis[...,5:,None]*proj[...,None,:]).reshape((-1,4,2,48))
        correction += ((coupled @ p[2730:2874].reshape(3,48).T)*other).sum(-1)
        # Condition shared-proton response on both spectator roles.
        a0,b0,c0,d0=np.moveaxis(role[...,np.array([[0,1,2,3],[2,3,0,1],[0,2,1,3],[0,3,2,1]])],-1,0)
        w0=edge(a0,b0)
        A0,B0=s[:,a0],s[:,b0]
        D0,N0=planar[:,lookup[a0,b0]],vertical[:,lookup[a0,b0]]
        cmods=jnp.stack([A0,D0,N0,w0*w0,A0*w0,B0*w0,edge(a0,c0),edge(a0,d0),edge(b0,c0),edge(b0,d0)],-1)
        mtx=p[2874:3514].reshape(4,160)
        exp_part += ((en[:,pairs,...,None]*mtx[:,:120].reshape(4,12,10)).sum(-2)*cmods).sum((-2,-1))
        u0=1/(1+jnp.sqrt(q2[:,lookup[a0,b0]]))
        q0=(1-u0)**2
        r0=q0*u0**2
        qmods=jnp.stack([r0,r0*u0*u0,q0*q0,u0*u0*q0*q0,q0**3],-1)
        y0=jnp.stack([jnp.ones_like(w0),D0,N0,A0,B0,Z2[:,a0],F[:,a0]-1.4,A0*B0],-1)
        exp_part += ((y0[...,None]*mtx[:,120:].reshape(4,8,5)).sum(-2)*qmods).sum((-2,-1))
        D1,E1,_=edges(planar)
        S1,U1,_=edges(vertical)
        t1=jnp.stack([D1*E1,S1*U1,D1*U1,S1*E1,wa*E1,wb*D1,wa*U1,wb*S1],-1)
        t2=jnp.stack([wa,wb,wc,ta,tb,tc,Z2[:,aa],wa*wb],-1)
        exp_part += ((t1[...,None]*p[3514:3898].reshape(6,8,8)).sum(-2)*t2).sum((-2,-1))
        # Symmetric third powers of all radial and edge fields on each signed wedge.
        from itertools import combinations_with_replacement
        ia,ib,ic=np.array(list(combinations_with_replacement(range(10),3))).T
        cubic=gather[...,ia]*gather[...,ib]*gather[...,ic]
        correction += ((cubic @ p[3898:4558].reshape(3,220).T)*other).sum(-1)
        # Shared-nucleus hyperradii, anisotropic contact terms and spectator edges.
        U,W=both(rad)
        qr=q2[:,repeat,None]
        nr=ni+nj
        contact=jnp.stack([total(field) for field in (
            bd*jnp.sqrt(nr+1e-60)*gx**2,bd/jnp.sqrt(nr+qr+1e-60)*gx*qr,
            bd*gx*ni,bd*gx*vz,vz*gx*ni,U*W*gx,U*ci_n**2*uj**2,
            U*ci_n**4*uj,bd*hx*U,bd*gx*U)],-1)
        upair=1/(1+jnp.sqrt(q2))
        rp=q2*upair**4
        r2p=rp*upair**4
        features=jnp.concatenate([contact,pv[...,[2,1]],zv[...,[1,0]],
            jnp.stack([rp,r2p,rp*planar,rp*vertical],-1)[:,repeat]],-1)
        emod=jnp.stack([jnp.ones_like(w0),w0,A0,B0,D0,N0,edge(a0,c0),edge(a0,d0),
                        edge(b0,c0),edge(b0,d0)],-1)
        exp_part += ((features[:,pairs,...,None]*p[4558:5278].reshape(4,18,10)).sum(-2)*emod).sum((-2,-1))
        # Smooth pair-scale modulation and proton displacement on signed wedges.
        pf=jnp.stack([rp,r2p,planar*v,vertical*v],-1)[:,pair_ids].reshape((-1,4,2,24))
        co=(basis @ p[5278:6070].reshape(72,11).T).reshape((-1,4,2,3,24))
        correction += ((co*pf[...,None,:]).sum(-1)*other).sum(-1)
        turns=jnp.concatenate([rotated(i)[...,[2,3]],rotated(k)[...,[2,3]]],-1)
        correction += ((mods[...,:55] @ p[6070:6290].reshape(4,55).T)*turns).sum(-1)
        # Shared-proton angular, logarithmic and compact radial responses.
        g3=1/(1+3*jnp.sqrt(q2))
        R3=q2*g3**4
        ex=jnp.stack([total(t0) for t0 in (
            bd*gx**2*jnp.log(nr+qr+1.e-60),bd*gx*hx*qr,bd*gx*ci_n**4,
            U*ci_n**6*gx,U**2*ci_n**4*gx)],-1)
        ex=jnp.concatenate([ex,jnp.stack([R3,R3*g3**2,R3*v],-1)[:,repeat]],-1)
        exp_part += ((ex[:,pairs,...,None]*p[6290:6610].reshape(4,8,10)).sum(-2)*emod).sum((-2,-1))
        # Signed areas conditioned on shared-proton features.
        loc=en[..., [0,3,4,5,10]][:,pairs].reshape((-1,4,2,20))
        ce=(basis @ p[6610:7270].reshape(60,11).T).reshape((-1,4,2,3,20))
        correction += ((ce*loc[...,None,:]).sum(-1)*other).sum(-1)
        # Wedges of two local proton displacement fields across all six role pairs.
        qv=vectors[:,:,[2,3]]
        lx=qv[:,role[...,combs[:,0]]]
        rx=qv[:,role[...,combs[:,1]]]
        wedge2=lx[...,0,None]*rx[...,None,:,1]-lx[...,1,None]*rx[...,None,:,0]
        correction += ((basis @ p[7270:7534].reshape(24,11).T)*wedge2.reshape((-1,4,2,24))).sum(-1)
        weight = cross(i,j)[...,0]+correction[...,0]-correction[...,1]
        psi = (jnp.exp(exp_part.sum(-1))*weight) @ jnp.array([1.,-1.,-1.,1.])
        return shared+jnp.log(jnp.abs(psi))+1j*jnp.where(psi<0,jnp.pi,0.)
    return apply
