import NoisyGmeThm1.DecodeNoise
open scoped Matrix ComplexOrder BigOperators
open Matrix
namespace NoisyGmeThm1
set_option maxHeartbeats 2000000 in
/-- **Lemma 5.1 (main theorem):** For every `ρ : ℕ`, `a ≠ b : V`, and `q ∈ [0, 1]`, there is a
trace-preserving one-way LOCC channel `Δ_ρ` from `distInSpace a b ρ` to `pairSpace a b` that maps
`ρ(q, 2)^{⊗ 5^ρ}` to `∑_P λ_P β_P` with `λ_I = 1 - ε_ρ`, `λ_P ≥ 0`, `∑_P λ_P = 1`, and
`10 ε_ρ ≤ (10 · 3(1 - q)/4)^{2^ρ}`. -/
theorem lemma_5_1 {V : Type} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (ρ : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ Δ : Matrix (∀ v, distInSpace a b ρ v) (∀ v, distInSpace a b ρ v) ℂ →ₗ[ℂ]
            Matrix (∀ v, pairSpace a b v) (∀ v, pairSpace a b v) ℂ,
      IsLOCC Δ ∧
      pairOut hab (Δ (reindexLin (distInEquiv hab ρ).symm
        (piTensor (fun _ : CodeIdx ρ => isoState q 2)))) =
      ∑ P : Pauli, (bellWeight q ρ P : ℂ) • bellState P := by
  let α := CodeIdx ρ
  let sType (s : Finset α) (v : V) : Type :=
    if v = a then Fin 2 × ({t : α // t ∉ s} → Fin 2) × ({t : α // t ∉ s} → Fin 2)
    else if v = b then ({t : α // t ∈ s} → Fin 2) × ({t : α // t ∉ s} → Fin 2)
    else Unit
  haveI : ∀ s v, Fintype (sType s v) := fun s v => by unfold sType; split_ifs <;> infer_instance
  haveI : ∀ s v, DecidableEq (sType s v) := fun s v => by unfold sType; split_ifs <;> infer_instance
  let mergeQ (s : Finset α) :
      ({t : α // t ∈ s} → Fin 2) × ({t : α // t ∉ s} → Fin 2) ≃ (α → Fin 2) :=
    { toFun := fun ⟨f, g⟩ t => if h : t ∈ s then f ⟨t, h⟩ else g ⟨t, h⟩
      invFun := fun h => (fun t => h t.1, fun t => h t.1)
      left_inv := fun ⟨f, g⟩ => Prod.ext
        (funext fun ⟨t, ht⟩ => by simp [ht])
        (funext fun ⟨t, ht⟩ => by simp [ht])
      right_inv := fun h => funext fun t => by by_cases ht : t ∈ s <;> simp [ht] }
  let eSType (s : Finset α) :
      (∀ v, sType s v) ≃
      (Fin 2 × (α → Fin 2)) × ({t : α // t ∉ s} → Fin 2 × Fin 2) :=
    { toFun := fun f =>
        let fa : Fin 2 × ({t : α // t ∉ s} → Fin 2) × ({t : α // t ∉ s} → Fin 2) :=
          cast (by simp [sType]) (f a)
        let fb : ({t : α // t ∈ s} → Fin 2) × ({t : α // t ∉ s} → Fin 2) :=
          cast (by simp [sType, hab.symm]) (f b)
        ((fa.1, mergeQ s (fb.1, fa.2.1)), fun t => (fa.2.2 t, fb.2 t))
      invFun := fun ⟨⟨r, qall⟩, rest⟩ v =>
        if ha : v = a then
          cast (by simp [sType, ha]) (r, (fun (t : {t : α // t ∉ s}) => qall t.1, fun (t : {t : α // t ∉ s}) => (rest t).1))
        else if hb : v = b then
          cast (by simp [sType, hb, hab.symm]) (fun (t : {t : α // t ∈ s}) => qall t.1, fun (t : {t : α // t ∉ s}) => (rest t).2)
        else
          cast (by simp [sType, ha, hb]) ()
      left_inv := fun f => funext fun v => by
        by_cases ha : v = a
        · subst v
          simp only [dite_true, mergeQ, Equiv.coe_fn_mk]
          apply eq_of_heq; refine (cast_heq _ _).trans ?_
          have h := cast_heq (by simp [sType] : sType s a =
            (Fin 2 × ({t : α // t ∉ s} → Fin 2) × ({t : α // t ∉ s} → Fin 2))) (f a)
          refine (heq_of_eq ?_).trans h
          exact Prod.ext rfl (Prod.ext (funext fun t => by simp [t.2]) rfl)
        · by_cases hb : v = b
          · subst v
            simp only [dite_eq_right hab.symm, dite_true, mergeQ, Equiv.coe_fn_mk]
            apply eq_of_heq; refine (cast_heq _ _).trans ?_
            have h := cast_heq (by simp [sType, hab.symm] : sType s b =
              (({t : α // t ∈ s} → Fin 2) × ({t : α // t ∉ s} → Fin 2))) (f b)
            refine (heq_of_eq ?_).trans h
            exact Prod.ext (funext fun t => by simp [t.2]) rfl
          · simp only [dite_eq_right ha, dite_eq_right hb]
            have : Subsingleton (sType s v) := by simp [sType, ha, hb]; infer_instance
            exact Subsingleton.elim _ _
      right_inv := fun ⟨⟨r, qall⟩, rest⟩ => by
        ext <;> simp [hab.symm, mergeQ] }
  let applyDepolAt (t : α) :
      Matrix (Fin 2 × (α → Fin 2)) (Fin 2 × (α → Fin 2)) ℂ →ₗ[ℂ]
      Matrix (Fin 2 × (α → Fin 2)) (Fin 2 × (α → Fin 2)) ℂ :=
    let e : (α → Fin 2) ≃ ({u // u ≠ t} → Fin 2) × Fin 2 :=
      { toFun := fun f => (fun u => f u.1, f t)
        invFun := fun p u => if h : u = t then p.2 else p.1 ⟨u, h⟩
        left_inv := fun f => funext fun u => by by_cases h : u = t <;> simp [h]
        right_inv := fun ⟨g, c⟩ => Prod.ext (funext fun ⟨u, hu⟩ => by simp [hu]) (by simp) }
    (reindexLin ((Equiv.refl (Fin 2)).prodCongr e.symm)).comp
      (((reindexLin (Equiv.prodAssoc _ _ _)).comp
        ((onRight (depol q 2)).comp
          (reindexLin (Equiv.prodAssoc _ _ _).symm))).comp
        (reindexLin ((Equiv.refl (Fin 2)).prodCongr e)))
  have htele_step : ∀ (s : Finset α) (t₀ : α) (ht₀ : t₀ ∉ s),
      ∃ Φ : Matrix (∀ v, sType s v) (∀ v, sType s v) ℂ →ₗ[ℂ]
              Matrix (∀ v, sType (insert t₀ s) v) (∀ v, sType (insert t₀ s) v) ℂ,
        IsLOCC Φ ∧
        ∀ (ψ : Matrix (Fin 2 × (α → Fin 2)) (Fin 2 × (α → Fin 2)) ℂ),
          reindexLin (eSType (insert t₀ s))
            (Φ (reindexLin (eSType s).symm
              (Matrix.of fun (r₁, rest₁) (r₂, rest₂) =>
                ψ r₁ r₂ * ∏ t : {t // t ∉ s}, isoState q 2 (rest₁ t) (rest₂ t)))) =
          Matrix.of fun (r₁, rest₁) (r₂, rest₂) =>
            applyDepolAt t₀ ψ r₁ r₂ *
              ∏ t : {t // t ∉ insert t₀ s}, isoState q 2 (rest₁ t) (rest₂ t) := by
    intro s t₀ ht₀
    let s' := insert t₀ s
    let B (v : V) : Type :=
      if v = a then Fin 2 × ({t : α // t ∉ s'} → Fin 2) × ({t : α // t ∉ s'} → Fin 2)
      else if v = b then ({t : α // t ∈ s} → Fin 2) × ({t : α // t ∉ s'} → Fin 2)
      else Unit
    haveI : ∀ v, Fintype (B v) := fun v => by unfold B; split_ifs <;> infer_instance
    haveI : ∀ v, DecidableEq (B v) := fun v => by unfold B; split_ifs <;> infer_instance
    let eIn (v : V) : sType s v ≃ teleInSpace a b 2 v × B v :=
      if ha : v = a then
        { toFun := fun x =>
            let xv : Fin 2 × ({t : α // t ∉ s} → Fin 2) × ({t : α // t ∉ s} → Fin 2) :=
              cast (by simp [sType, ha]) x
            (cast (by simp [teleInSpace, ha]) (xv.2.1 ⟨t₀, ht₀⟩, xv.2.2 ⟨t₀, ht₀⟩),
             cast (by simp [B, ha]) (xv.1, (fun (t : {t : α // t ∉ s'}) => xv.2.1 ⟨t.1, fun h => t.2 (Finset.mem_insert_of_mem h)⟩,
                                            fun (t : {t : α // t ∉ s'}) => xv.2.2 ⟨t.1, fun h => t.2 (Finset.mem_insert_of_mem h)⟩)))
          invFun := fun ⟨ct, br⟩ =>
            let ctv : Fin 2 × Fin 2 := cast (by simp [teleInSpace, ha]) ct
            let brv : Fin 2 × ({t : α // t ∉ s'} → Fin 2) × ({t : α // t ∉ s'} → Fin 2) :=
              cast (by simp [B, ha]) br
            cast (by simp [sType, ha])
              (brv.1, (fun (t : {t : α // t ∉ s}) => if h : t.1 = t₀ then ctv.1 else brv.2.1 ⟨t.1, fun hi =>
                     (Finset.mem_insert.mp hi).elim h t.2⟩,
                   fun (t : {t : α // t ∉ s}) => if h : t.1 = t₀ then ctv.2 else brv.2.2 ⟨t.1, fun hi =>
                     (Finset.mem_insert.mp hi).elim h t.2⟩))
          left_inv := fun x => by
            subst v; simp only [dite_true, cast_cast, cast_eq]
            apply eq_of_heq; refine (cast_heq _ _).trans ?_
            refine (heq_of_eq ?_).trans (cast_heq (by simp [sType] : sType s a =
              (Fin 2 × ({t : α // t ∉ s} → Fin 2) × ({t : α // t ∉ s} → Fin 2))) x)
            exact Prod.ext rfl (Prod.ext
              (funext fun ⟨t, ht⟩ => by by_cases h : t = t₀ <;> simp [h])
              (funext fun ⟨t, ht⟩ => by by_cases h : t = t₀ <;> simp [h]))
          right_inv := fun ⟨ct, br⟩ => by
            subst v; simp only [dite_true, cast_cast, cast_eq]
            refine Prod.ext ?_ ?_
            · apply eq_of_heq; refine (cast_heq _ _).trans ?_
              refine (heq_of_eq ?_).trans (cast_heq (by simp [teleInSpace] :
                teleInSpace a b 2 a = (Fin 2 × Fin 2)) ct)
              simp
            · apply eq_of_heq; refine (cast_heq _ _).trans ?_
              refine (heq_of_eq ?_).trans (cast_heq (by simp [B] :
                B a = (Fin 2 × ({t : α // t ∉ s'} → Fin 2) × ({t : α // t ∉ s'} → Fin 2))) br)
              refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
                funext ⟨t, ht⟩ <;>
                have hne : t ≠ t₀ := fun h => ht (h ▸ Finset.mem_insert_self t₀ s) <;>
                simp [hne] }
      else if hb : v = b then
        { toFun := fun x =>
            let xv : ({t : α // t ∈ s} → Fin 2) × ({t : α // t ∉ s} → Fin 2) :=
              cast (by simp [sType, hb, hab.symm]) x
            (cast (by simp [teleInSpace, hb, hab.symm]) (xv.2 ⟨t₀, ht₀⟩),
             cast (by simp [B, hb, hab.symm]) (xv.1, fun (t : {t : α // t ∉ s'}) => xv.2 ⟨t.1, fun h => t.2 (Finset.mem_insert_of_mem h)⟩))
          invFun := fun ⟨bt, br⟩ =>
            let bt₀ : Fin 2 := cast (by simp [teleInSpace, hb, hab.symm]) bt
            let brv : ({t : α // t ∈ s} → Fin 2) × ({t : α // t ∉ s'} → Fin 2) :=
              cast (by simp [B, hb, hab.symm]) br
            cast (by simp [sType, hb, hab.symm])
              (brv.1, fun (t : {t : α // t ∉ s}) => if h : t.1 = t₀ then bt₀ else brv.2 ⟨t.1, fun hi =>
                     (Finset.mem_insert.mp hi).elim h t.2⟩)
          left_inv := fun x => by
            subst v; simp only [dite_eq_right hab.symm, dite_true, cast_cast, cast_eq]
            apply eq_of_heq; refine (cast_heq _ _).trans ?_
            refine (heq_of_eq ?_).trans (cast_heq (by simp [sType, hab.symm] : sType s b =
              (({t : α // t ∈ s} → Fin 2) × ({t : α // t ∉ s} → Fin 2))) x)
            exact Prod.ext rfl (funext fun ⟨t, ht⟩ => by by_cases h : t = t₀ <;> simp [h])
          right_inv := fun ⟨bt, br⟩ => by
            subst v; simp only [dite_eq_right hab.symm, dite_true, cast_cast, cast_eq]
            refine Prod.ext rfl ?_
            apply eq_of_heq; refine (cast_heq _ _).trans ?_
            refine (heq_of_eq ?_).trans (cast_heq (by simp [B, hab.symm] :
              B b = (({t : α // t ∈ s} → Fin 2) × ({t : α // t ∉ s'} → Fin 2))) br)
            refine Prod.ext rfl (funext fun ⟨t, ht⟩ => ?_)
            have hne : t ≠ t₀ := fun h => ht (h ▸ Finset.mem_insert_self t₀ s)
            simp [hne] }
      else
        { toFun := fun _ => (cast (by simp [teleInSpace, ha, hb]) (), cast (by simp [B, ha, hb]) ())
          invFun := fun _ => cast (by simp [sType, ha, hb]) ()
          left_inv := fun x => by
            have : Subsingleton (sType s v) := by simp [sType, ha, hb]; infer_instance
            exact Subsingleton.elim _ _
          right_inv := fun ⟨x, y⟩ => Prod.ext
            (by have : Subsingleton (teleInSpace a b 2 v) := by simp [teleInSpace, ha, hb]; infer_instance
                exact Subsingleton.elim _ _)
            (by have : Subsingleton (B v) := by simp [B, ha, hb]; infer_instance
                exact Subsingleton.elim _ _) }
    let eOut (v : V) : teleOutSpace b 2 v × B v ≃ sType s' v :=
      if hb : v = b then
        { toFun := fun ⟨bt, br⟩ =>
            let bt₀ : Fin 2 := cast (by simp [teleOutSpace, hb]) bt
            let brv : ({t : α // t ∈ s} → Fin 2) × ({t : α // t ∉ s'} → Fin 2) :=
              cast (by simp [B, hb, hab.symm]) br
            cast (by simp [sType, hb, hab.symm])
              (fun (t : {t : α // t ∈ s'}) => if h : t.1 = t₀ then bt₀ else brv.1 ⟨t.1, (Finset.mem_insert.mp t.2).resolve_left h⟩,
               brv.2)
          invFun := fun x =>
            let xv : ({t : α // t ∈ s'} → Fin 2) × ({t : α // t ∉ s'} → Fin 2) :=
              cast (by simp [sType, hb, hab.symm]) x
            (cast (by simp [teleOutSpace, hb]) (xv.1 ⟨t₀, Finset.mem_insert_self t₀ s⟩),
             cast (by simp [B, hb, hab.symm]) (fun (t : {t : α // t ∈ s}) => xv.1 ⟨t.1, Finset.mem_insert_of_mem t.2⟩, xv.2))
          left_inv := fun ⟨bt, br⟩ => by
            subst v; simp only [dite_true, cast_cast, cast_eq]
            refine Prod.ext rfl ?_
            apply eq_of_heq; refine (cast_heq _ _).trans ?_
            refine (heq_of_eq ?_).trans (cast_heq (by simp [B, hab.symm] :
              B b = (({t : α // t ∈ s} → Fin 2) × ({t : α // t ∉ s'} → Fin 2))) br)
            refine Prod.ext (funext fun ⟨t, ht⟩ => ?_) rfl
            have hne : t ≠ t₀ := fun h => ht₀ (h ▸ ht)
            simp [hne]
          right_inv := fun x => by
            subst v; simp only [dite_true, cast_cast, cast_eq]
            apply eq_of_heq; refine (cast_heq _ _).trans ?_
            refine (heq_of_eq ?_).trans (cast_heq (by simp [sType, hab.symm] : sType s' b =
              (({t : α // t ∈ s'} → Fin 2) × ({t : α // t ∉ s'} → Fin 2))) x)
            exact Prod.ext (funext fun ⟨t, ht⟩ => by by_cases h : t = t₀ <;> simp [h]) rfl }
      else if ha : v = a then
        { toFun := fun ⟨_, br⟩ =>
            cast (by simp [sType, B, ha]) br
          invFun := fun x =>
            (cast (by simp [teleOutSpace, hb]) (), cast (by simp [B, sType, ha]) x)
          left_inv := fun ⟨u, br⟩ => by
            subst v; refine Prod.ext ?_ (by apply eq_of_heq; simp)
            have : Subsingleton (teleOutSpace b 2 a) := by simp [teleOutSpace, hab]; infer_instance
            exact Subsingleton.elim _ _
          right_inv := fun x => by subst v; apply eq_of_heq; simp }
      else
        { toFun := fun _ => cast (by simp [sType, ha, hb]) ()
          invFun := fun _ => (cast (by simp [teleOutSpace, hb]) (), cast (by simp [B, ha, hb]) ())
          left_inv := fun ⟨u, br⟩ => Prod.ext
            (by have : Subsingleton (teleOutSpace b 2 v) := by simp [teleOutSpace, hb]; infer_instance
                exact Subsingleton.elim _ _)
            (by have : Subsingleton (B v) := by simp [B, ha, hb]; infer_instance
                exact Subsingleton.elim _ _)
          right_inv := fun x => by
            have : Subsingleton (sType s' v) := by simp [sType, ha, hb]; infer_instance
            exact Subsingleton.elim _ _ }
    let Φ := (reindexLin (Equiv.piCongrRight eOut)).comp
      ((liftProd (B := B) (teleportLOCC a b hab 2 (by omega))).comp
        (reindexLin (Equiv.piCongrRight eIn)))
    refine ⟨Φ,
      IsLOCC.congrEquiv eIn eOut (teleportLOCC_isLOCC a b hab 2 (by omega)).liftProd,
      fun ψ => ?_⟩
    -- Define the extended ψ including the passive remaining Bell pairs!
    let eBEquiv : (∀ v, B v) ≃ (Fin 2 × ({u : α // u ≠ t₀} → Fin 2)) × ({t : α // t ∉ s'} → Fin 2 × Fin 2) :=
      { toFun := fun g =>
          let ga : Fin 2 × ({t : α // t ∉ s'} → Fin 2) × ({t : α // t ∉ s'} → Fin 2) :=
            cast (by simp [B]) (g a)
          let gb : ({t : α // t ∈ s} → Fin 2) × ({t : α // t ∉ s'} → Fin 2) :=
            cast (by simp [B, hab.symm]) (g b)
          ((ga.1, fun (u : {u : α // u ≠ t₀}) => if h : u.1 ∈ s then gb.1 ⟨u.1, h⟩
                           else ga.2.1 ⟨u.1, fun hi => (Finset.mem_insert.mp hi).elim u.2 h⟩),
           fun (t : {t : α // t ∉ s'}) => (ga.2.2 t, gb.2 t))
        invFun := fun ⟨⟨r, fne⟩, rest⟩ v =>
          if ha : v = a then
            cast (by simp [B, ha]) (r, (fun (t : {t : α // t ∉ s'}) => fne ⟨t.1, fun h => t.2 (h ▸ Finset.mem_insert_self t₀ s)⟩,
                                        fun (t : {t : α // t ∉ s'}) => (rest t).1))
          else if hb : v = b then
            cast (by simp [B, hb, hab.symm]) (fun (t : {t : α // t ∈ s}) => fne ⟨t.1, fun h => ht₀ (h ▸ t.2)⟩,
                                        fun (t : {t : α // t ∉ s'}) => (rest t).2)
          else cast (by simp [B, ha, hb]) ()
        left_inv := fun g => funext fun v => by
          by_cases ha : v = a
          · subst v; simp only [dite_true, cast_cast, cast_eq]
            apply eq_of_heq; refine (cast_heq _ _).trans ?_
            refine (heq_of_eq ?_).trans (cast_heq (by simp [B] :
              B a = (Fin 2 × ({t : α // t ∉ s'} → Fin 2) × ({t : α // t ∉ s'} → Fin 2))) (g a))
            refine Prod.ext rfl (Prod.ext (funext fun ⟨t, ht⟩ => ?_) rfl)
            have hns : t ∉ s := fun h => ht (Finset.mem_insert_of_mem h)
            simp [hns]
          · by_cases hb : v = b
            · subst v; simp only [dite_eq_right hab.symm, dite_true, cast_cast, cast_eq]
              apply eq_of_heq; refine (cast_heq _ _).trans ?_
              refine (heq_of_eq ?_).trans (cast_heq (by simp [B, hab.symm] :
                B b = (({t : α // t ∈ s} → Fin 2) × ({t : α // t ∉ s'} → Fin 2))) (g b))
              exact Prod.ext (funext fun ⟨t, ht⟩ => by simp [ht]) rfl
            · have : Subsingleton (B v) := by simp [B, ha, hb]; infer_instance
              exact Subsingleton.elim _ _
        right_inv := fun ⟨⟨r, fne⟩, rest⟩ => by
          refine Prod.ext (Prod.ext (by simp) (funext fun ⟨u, hu⟩ => by
            by_cases hs : u ∈ s <;> simp [hs, hab.symm]))
            (funext fun ⟨t, ht⟩ => by ext <;> simp [hab.symm]) }
    let eQ : ({u : α // u ≠ t₀} → Fin 2) × Fin 2 ≃ (α → Fin 2) :=
      { toFun := fun ⟨g, c⟩ u => if h : u = t₀ then c else g ⟨u, h⟩
        invFun := fun f => (fun u => f u.1, f t₀)
        left_inv := fun ⟨g, c⟩ => Prod.ext (funext fun ⟨u, hu⟩ => by simp [hu]) (by simp)
        right_inv := fun f => funext fun u => by by_cases h : u = t₀ <;> simp [h] }
    let ψExt : Matrix ((∀ v, B v) × Fin 2) ((∀ v, B v) × Fin 2) ℂ :=
      Matrix.of fun (g₁, c₁) (g₂, c₂) =>
        let ((r₁, f₁), rest₁) := eBEquiv g₁
        let ((r₂, f₂), rest₂) := eBEquiv g₂
        ψ (r₁, eQ (f₁, c₁)) (r₂, eQ (f₂, c₂)) *
          ∏ t : {t : α // t ∉ s'}, isoState q 2 (rest₁ t) (rest₂ t)
    have htele := teleportLOCC_liftProd_action a b hab 2 (by omega) q ψExt
    ext ⟨⟨r₁, q₁⟩, rest₁⟩ ⟨⟨r₂, q₂⟩, rest₂⟩
    have hprod_split : ∀ (f₁ f₂ : {t : α // t ∉ s} → Fin 2 × Fin 2),
        (∏ t : {t : α // t ∉ s}, isoState q 2 (f₁ t) (f₂ t)) =
        isoState q 2 (f₁ ⟨t₀, ht₀⟩) (f₂ ⟨t₀, ht₀⟩) *
        ∏ t : {t : α // t ∉ s'}, isoState q 2
          (f₁ ⟨t.1, fun h => t.2 (Finset.mem_insert_of_mem h)⟩)
          (f₂ ⟨t.1, fun h => t.2 (Finset.mem_insert_of_mem h)⟩) := by
      intro f₁ f₂
      let eSub : {t : α // t ∉ s} ≃ Option {t : α // t ∉ s'} :=
        { toFun := fun t => if h : t.1 = t₀ then none
                            else some ⟨t.1, fun hi => (Finset.mem_insert.mp hi).elim h t.2⟩
          invFun := fun o => match o with
            | none => ⟨t₀, ht₀⟩
            | some t => ⟨t.1, fun h => t.2 (Finset.mem_insert_of_mem h)⟩
          left_inv := fun ⟨t, ht⟩ => by by_cases h : t = t₀ <;> simp [h]
          right_inv := fun o => by
            cases o with
            | none => simp
            | some t => have hne : t.1 ≠ t₀ := fun h => t.2 (h ▸ Finset.mem_insert_self t₀ s); simp [hne] }
      rw [← eSub.symm.prod_comp, Fintype.prod_option]; rfl
    have hLHS_in :
        reindexLin (Equiv.piCongrRight eIn) (reindexLin (eSType s).symm
          (Matrix.of fun (r₁, rest₁) (r₂, rest₂) =>
            ψ r₁ r₂ * ∏ t : {t // t ∉ s}, isoState q 2 (rest₁ t) (rest₂ t))) =
        reindexLin ((piProdEquiv (teleInSpace a b 2) B).trans
            (((teleInEquiv hab 2).prodCongr (Equiv.refl (∀ v, B v))).trans
              (Equiv.prodComm _ _))).symm
          (Matrix.of fun (g₁, (c₁, a₁), b₁) (g₂, (c₂, a₂), b₂) =>
            ψExt (g₁, c₁) (g₂, c₂) * isoState q 2 (a₁, b₁) (a₂, b₂)) := by
      ext p₁ p₂
      simp only [reindexLin_apply, of_apply, ψExt, Equiv.symm_symm, Equiv.trans_apply,
        Equiv.prodComm_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
        piProdEquiv, Equiv.arrowProdEquivProdArrow_apply, Prod.swap_prod_mk, hprod_split]
      have hq_eq : ∀ p : ∀ v, teleInSpace a b 2 v × B v,
          eQ ((eBEquiv (fun v => (p v).2)).1.2, (teleInEquiv hab 2 (fun v => (p v).1)).1.1) =
          (eSType s ((Equiv.piCongrRight eIn).symm p)).1.2 := by
        intro p; funext u
        by_cases hu : u = t₀
        · subst hu; simp [eQ, eSType, mergeQ, ht₀, eIn, teleInEquiv, Equiv.piCongrRight]
        · by_cases hs : u ∈ s
          · simp [eQ, hu, eBEquiv, eSType, mergeQ, hs, eIn, hab.symm, Equiv.piCongrRight]
          · simp [eQ, hu, eBEquiv, eSType, mergeQ, hs, eIn, Equiv.piCongrRight]
      have hr_eq : ∀ p : ∀ v, teleInSpace a b 2 v × B v,
          (eBEquiv (fun v => (p v).2)).1.1 =
          (eSType s ((Equiv.piCongrRight eIn).symm p)).1.1 := by
        intro p; simp [eBEquiv, eSType, eIn, Equiv.piCongrRight]
      have hrest_eq' : ∀ p : ∀ v, teleInSpace a b 2 v × B v,
          (eBEquiv (fun v => (p v).2)).2 =
          fun t : {t : α // t ∉ s'} =>
            (eSType s ((Equiv.piCongrRight eIn).symm p)).2 ⟨t.1, fun h => t.2 (Finset.mem_insert_of_mem h)⟩ := by
        intro p; funext t
        have hne : t.1 ≠ t₀ := fun h => t.2 (h ▸ Finset.mem_insert_self t₀ s)
        simp [eBEquiv, eSType, eIn, hab.symm, Equiv.piCongrRight, hne]
      have hbell_eq : ∀ p : ∀ v, teleInSpace a b 2 v × B v,
          ((teleInEquiv hab 2 (fun v => (p v).1)).1.2, (teleInEquiv hab 2 (fun v => (p v).1)).2) =
          (eSType s ((Equiv.piCongrRight eIn).symm p)).2 ⟨t₀, ht₀⟩ := by
        intro p; simp [teleInEquiv, eSType, eIn, hab.symm, Equiv.piCongrRight]
      have hp1 : ((eBEquiv (fun v => (p₁ v).2)).1.1,
            eQ ((eBEquiv (fun v => (p₁ v).2)).1.2, (teleInEquiv hab 2 (fun v => (p₁ v).1)).1.1)) =
          (eSType s ((Equiv.piCongrRight eIn).symm p₁)).1 := Prod.ext (hr_eq p₁) (hq_eq p₁)
      have hp2 : ((eBEquiv (fun v => (p₂ v).2)).1.1,
            eQ ((eBEquiv (fun v => (p₂ v).2)).1.2, (teleInEquiv hab 2 (fun v => (p₂ v).1)).1.1)) =
          (eSType s ((Equiv.piCongrRight eIn).symm p₂)).1 := Prod.ext (hr_eq p₂) (hq_eq p₂)
      rw [hp1, hp2, hrest_eq' p₁, hrest_eq' p₂, hbell_eq p₁, hbell_eq p₂]
      ring
    have hpt := congr_fun (congr_fun htele
      (eBEquiv.symm ((r₁, fun u => q₁ u.1), rest₁), q₁ t₀))
      (eBEquiv.symm ((r₂, fun u => q₂ u.1), rest₂), q₂ t₀)
    simp only [Φ, LinearMap.comp_apply, reindexLin_apply, hLHS_in] at hpt ⊢
    have heOut_eq : ∀ (x : (Fin 2 × (α → Fin 2)) × ({t : α // t ∉ s'} → Fin 2 × Fin 2)),
        (Equiv.piCongrRight eOut).symm ((eSType s').symm x) =
        ((piProdEquiv (teleOutSpace b 2) B).trans
          (((teleOutEquiv b 2).prodCongr (Equiv.refl (∀ v, B v))).trans
            (Equiv.prodComm _ _))).symm
          (eBEquiv.symm ((x.1.1, fun u => x.1.2 u.1), x.2), x.1.2 t₀) := by
      intro ⟨⟨r, qx⟩, rx⟩
      funext v
      simp only [Equiv.piCongrRight_symm_apply, Equiv.symm_trans_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
        Equiv.refl_apply, Equiv.symm_symm, Prod.map_apply, Prod.swap_prod_mk, piProdEquiv,
        Equiv.arrowProdEquivProdArrow_symm_apply]
      by_cases hb : v = b
      · subst v
        simp only [eOut, dite_true, eSType, dite_eq_right hab.symm, eBEquiv, teleOutEquiv,
          Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, cast_cast, cast_eq, Pi.map_apply]
      · by_cases ha : v = a
        · subst v
          simp only [eOut, dite_eq_right hb, dite_true, eSType, eBEquiv,
            Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, cast_cast, cast_eq, Pi.map_apply]
          refine Prod.ext ?_ ?_
          · have : Subsingleton (teleOutSpace b 2 a) := by simp [teleOutSpace, hab]; infer_instance
            exact Subsingleton.elim _ _
          · apply eq_of_heq; refine (cast_heq _ _).trans ?_
            exact (cast_heq _ _).symm
        · exact Prod.ext
            (by have : Subsingleton (teleOutSpace b 2 v) := by simp [teleOutSpace, hb]; infer_instance
                exact Subsingleton.elim _ _)
            (by have : Subsingleton (B v) := by simp [B, ha, hb]; infer_instance
                exact Subsingleton.elim _ _)
    rw [heOut_eq ((r₁, q₁), rest₁), heOut_eq ((r₂, q₂), rest₂)]
    rw [hpt]
    simp only [onRight_depol_eq, ψExt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      of_apply, applyDepolAt, LinearMap.comp_apply, reindexLin_apply,
      Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_symm, Equiv.prodCongr_apply,
      Prod.map_def, Equiv.refl_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
      Equiv.apply_symm_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Matrix.one_apply]
    have heq_q1 : eQ (fun u => q₁ u.1, q₁ t₀) = q₁ := eQ.apply_symm_apply q₁
    have heq_q2 : eQ (fun u => q₂ u.1, q₂ t₀) = q₂ := eQ.apply_symm_apply q₂
    rw [heq_q1, heq_q2]
    have hsum_eq :
        ∑ c : Fin 2, ψ (r₁, eQ (fun u => q₁ u.1, c)) (r₂, eQ (fun u => q₂ u.1, c)) *
          (∏ t : {t : α // t ∉ s'}, isoState q 2 (rest₁ t) (rest₂ t)) =
        (∑ c : Fin 2, ψ (r₁, eQ (fun u => q₁ u.1, c)) (r₂, eQ (fun u => q₂ u.1, c))) *
          (∏ t : {t : α // t ∉ s'}, isoState q 2 (rest₁ t) (rest₂ t)) :=
      (Finset.sum_mul _ _ _).symm
    rw [hsum_eq]
    have hq1_id : (fun u => if h : u = t₀ then q₁ t₀ else q₁ u) = q₁ :=
      funext fun u => by by_cases h : u = t₀ <;> simp [h]
    have hq2_id : (fun u => if h : u = t₀ then q₂ t₀ else q₂ u) = q₂ :=
      funext fun u => by by_cases h : u = t₀ <;> simp [h]
    rw [hq1_id, hq2_id]
    have heq_e : ∀ (f : α → Fin 2) (c : Fin 2),
        (fun u => if h : u = t₀ then c else f u) = eQ (fun u => f u.1, c) :=
      fun f c => funext fun u => by by_cases h : u = t₀ <;> simp [h, eQ]
    rw [show (∑ c : Fin 2, ψ (r₁, eQ (fun u => q₁ u.1, c)) (r₂, eQ (fun u => q₂ u.1, c))) =
        ∑ c : Fin 2, ψ (r₁, fun u => if h : u = t₀ then c else q₁ u)
                       (r₂, fun u => if h : u = t₀ then c else q₂ u) from
      Finset.sum_congr rfl fun c _ => by rw [heq_e q₁ c, heq_e q₂ c]]
    ring
  -- Compose htele_step along Finset.univ.toList!
  let applyOne (t : α) := applyDepolAt t
  have htele_list : ∀ (l : List α), l.Nodup →
      ∃ Ψ : Matrix (∀ v, sType ∅ v) (∀ v, sType ∅ v) ℂ →ₗ[ℂ]
            Matrix (∀ v, sType l.toFinset v) (∀ v, sType l.toFinset v) ℂ,
        IsLOCC Ψ ∧
        ∀ (ψ : Matrix (Fin 2 × (α → Fin 2)) (Fin 2 × (α → Fin 2)) ℂ),
          reindexLin (eSType l.toFinset)
            (Ψ (reindexLin (eSType ∅).symm
              (Matrix.of fun (r₁, rest₁) (r₂, rest₂) =>
                ψ r₁ r₂ * ∏ t : {t // t ∉ (∅ : Finset α)}, isoState q 2 (rest₁ t) (rest₂ t)))) =
          Matrix.of fun (r₁, rest₁) (r₂, rest₂) =>
            (l.foldl (fun acc t => (applyOne t).comp acc) LinearMap.id) ψ r₁ r₂ *
              ∏ t : {t // t ∉ l.toFinset}, isoState q 2 (rest₁ t) (rest₂ t) := by
    intro l hnd
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨LinearMap.id, IsLOCC.id, fun ψ => ?_⟩
      change reindexLin (eSType ∅) (reindexLin (eSType ∅).symm _) = _
      rw [← LinearMap.comp_apply, reindexLin_comp, Equiv.symm_trans_self, reindexLin_id]
      rfl
    | append_singleton l t₀ ih =>
      rw [List.nodup_append] at hnd
      have hnotmem : t₀ ∉ l.toFinset := by
        simpa using fun h => hnd.2.2 t₀ h t₀ (List.mem_singleton_self t₀) rfl
      obtain ⟨Ψl, hΨl_locc, hΨl_act⟩ := ih hnd.1
      obtain ⟨Φstep, hΦstep_locc, hΦstep_act⟩ := htele_step l.toFinset t₀ hnotmem
      have hfin_eq : (l ++ [t₀]).toFinset = insert t₀ l.toFinset := by
        ext x; simp [or_comm]
      let eCast : ∀ v, sType (insert t₀ l.toFinset) v ≃ sType (l ++ [t₀]).toFinset v :=
        fun v => Equiv.cast (by rw [hfin_eq])
      refine ⟨(reindexLin (Equiv.piCongrRight eCast)).comp (Φstep.comp Ψl),
        IsLOCC.comp (IsLOCC.comp hΨl_locc hΦstep_locc) (IsLOCC.reindex eCast), fun ψ => ?_⟩
      simp only [LinearMap.comp_apply, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 := hΨl_act ψ
      have h2 := hΦstep_act ((l.foldl (fun acc t => (applyOne t).comp acc) LinearMap.id) ψ)
      rw [show Ψl (reindexLin (eSType ∅).symm _) =
          reindexLin (eSType l.toFinset).symm (Matrix.of fun (r₁, rest₁) (r₂, rest₂) =>
            (l.foldl (fun acc t => (applyOne t).comp acc) LinearMap.id) ψ r₁ r₂ *
              ∏ t : {t // t ∉ l.toFinset}, isoState q 2 (rest₁ t) (rest₂ t)) from by
        have h1' := congr_arg (reindexLin (eSType l.toFinset).symm) h1
        rw [← LinearMap.comp_apply, reindexLin_comp, Equiv.self_trans_symm, reindexLin_id] at h1'
        exact h1']
      have hcast_eq : ∀ (s₁ s₂ : Finset α) (hs : s₁ = s₂)
          (N : Matrix (∀ v, sType s₁ v) (∀ v, sType s₁ v) ℂ) x y,
          reindexLin (eSType s₂)
            (reindexLin (Equiv.piCongrRight (fun v => Equiv.cast (by rw [hs]))) N) x y =
          reindexLin (eSType s₁) N
            (x.1, fun t => x.2 ⟨t.1, hs.symm ▸ t.2⟩)
            (y.1, fun t => y.2 ⟨t.1, hs.symm ▸ t.2⟩) := by
        intro s₁ s₂ hs N x y; subst hs; rfl
      ext ⟨r₁, rest₁⟩ ⟨r₂, rest₂⟩
      rw [hcast_eq (insert t₀ l.toFinset) (l ++ [t₀]).toFinset hfin_eq.symm]
      rw [h2]
      dsimp only [of_apply]
      congr 1
      refine Finset.prod_bij (fun t _ => ⟨t.1, fun h => t.2 (by rw [hfin_eq] at h; exact h)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun ⟨a₁, _⟩ _ ⟨a₂, _⟩ _ h => Subtype.ext (by injection h))
        (fun ⟨a, ha⟩ _ => ⟨⟨a, fun h => ha (by rw [← hfin_eq] at h; exact h)⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
  obtain ⟨Ψall, hΨall_locc, hΨall_act⟩ := htele_list (Finset.univ : Finset α).toList
    (Finset.univ : Finset α).nodup_toList
  have htofin : (Finset.univ : Finset α).toList.toFinset = Finset.univ := by ext x; simp
  -- Step 0: Alice prepares |Φ₂⟩_{A' R} and encodes R with encV ρ!
  let prepIsom : Matrix (Fin 2 × (α → Fin 2) × (α → Fin 2)) (α → Fin 2) ℂ :=
    Matrix.of fun (r, qvec, f') f =>
      if f' = f then ((Real.sqrt 2)⁻¹ : ℂ) * encV ρ qvec r else 0
  have hprep_isom : prepIsomᴴ * prepIsom = 1 := by
    have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; rfl
    ext f₁ f₂
    simp only [Matrix.mul_apply, conjTranspose_apply, prepIsom, of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    by_cases hf : f₁ = f₂
    · subst hf
      rw [if_pos rfl]
      have hinner : ∀ r : Fin 2,
          ∑ qvec : α → Fin 2, ∑ f' : α → Fin 2,
            star (if f' = f₁ then ((Real.sqrt 2)⁻¹ : ℂ) * encV ρ qvec r else 0) *
            (if f' = f₁ then ((Real.sqrt 2)⁻¹ : ℂ) * encV ρ qvec r else 0) = (2 : ℂ)⁻¹ := by
        intro r
        have hs1 : ∀ qvec : α → Fin 2,
            ∑ f' : α → Fin 2,
              star (if f' = f₁ then ((Real.sqrt 2)⁻¹ : ℂ) * encV ρ qvec r else 0) *
              (if f' = f₁ then ((Real.sqrt 2)⁻¹ : ℂ) * encV ρ qvec r else 0) =
            (2 : ℂ)⁻¹ * (star (encV ρ qvec r) * encV ρ qvec r) := by
          intro qvec
          rw [Finset.sum_eq_single f₁]
          · simp only [↓reduceIte, star_mul', Complex.star_def,
              show starRingEnd ℂ ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) by
                simp [← Complex.ofReal_inv]]
            linear_combination (starRingEnd ℂ (encV ρ qvec r) * encV ρ qvec r) * hsq
          · intro f' _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hs1, ← Finset.mul_sum]
        have hi := congr_fun (congr_fun (encV_isometry ρ) r) r
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hi
        rw [hi, mul_one]
      rw [Fin.sum_univ_two, hinner 0, hinner 1]; norm_num
    · rw [if_neg hf]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun qvec _ =>
        Finset.sum_eq_zero fun f' _ => ?_
      by_cases h1 : f' = f₁
      · subst h1; simp [hf]
      · simp [h1]
  let eEmpty : ∀ v, updType (distInSpace a b ρ) a (Fin 2 × (α → Fin 2) × (α → Fin 2)) v ≃
      sType ∅ v := fun v =>
    if ha : v = a then
      (Equiv.cast (by simp [updType, ha])).trans
        (({ toFun := fun ⟨r, fq, fa⟩ => (r, (fun t => fq t.1, fun t => fa t.1))
            invFun := fun ⟨r, fq, fa⟩ => (r, (fun t => fq ⟨t, Finset.notMem_empty t⟩,
                                              fun t => fa ⟨t, Finset.notMem_empty t⟩))
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl } :
            (Fin 2 × (α → Fin 2) × (α → Fin 2)) ≃
              (Fin 2 × ({t : α // t ∉ (∅ : Finset α)} → Fin 2) ×
                ({t : α // t ∉ (∅ : Finset α)} → Fin 2))).trans
          (Equiv.cast (by simp [sType, ha])))
    else if hb : v = b then
      (Equiv.cast (by simp [updType, hb, hab.symm, distInSpace]; rfl)).trans
        (({ toFun := fun fb => (fun t => (Finset.notMem_empty t.1 t.2).elim, fun t => fb t.1)
            invFun := fun ⟨_, fb⟩ t => fb ⟨t, Finset.notMem_empty t⟩
            left_inv := fun _ => rfl
            right_inv := fun ⟨f0, _⟩ => Prod.ext
              (funext fun t => (Finset.notMem_empty t.1 t.2).elim) rfl } :
            (α → Fin 2) ≃ (↥(∅ : Finset α) → Fin 2) × ({t : α // t ∉ (∅ : Finset α)} → Fin 2)).trans
        (Equiv.cast (by simp [sType, hb, hab.symm])))
    else
      Equiv.cast (by simp [updType, ha, hb, distInSpace, sType])
  let eToDec : ∀ v, sType (Finset.univ : Finset α).toList.toFinset v ≃
      (if v = a then Fin 2 else if v = b then α → Fin 2 else Unit) := fun v =>
    if ha : v = a then
      (Equiv.cast (by simp [sType, htofin, ha])).trans
        (({ toFun := fun ⟨r, _, _⟩ => r
            invFun := fun r => (r, (fun t => (t.2 (by simp)).elim,
                                    fun t => (t.2 (by simp)).elim))
            left_inv := fun ⟨r, f1, f2⟩ => Prod.ext rfl (Prod.ext
              (funext fun t => (t.2 (by simp)).elim)
              (funext fun t => (t.2 (by simp)).elim))
            right_inv := fun _ => rfl } :
            (Fin 2 × ({t : α // t ∉ (Finset.univ : Finset α).toList.toFinset} → Fin 2) ×
              ({t : α // t ∉ (Finset.univ : Finset α).toList.toFinset} → Fin 2)) ≃ Fin 2).trans
        (Equiv.cast (by simp [ha])))
    else if hb : v = b then
      (Equiv.cast (by simp [sType, htofin, hb, hab.symm])).trans
        (({ toFun := fun ⟨fr, _⟩ t => fr ⟨t, by simp⟩
            invFun := fun f => (fun t => f t.1, fun t => (t.2 (by simp)).elim)
            left_inv := fun ⟨f1, f2⟩ => Prod.ext rfl
              (funext fun t => (t.2 (by simp)).elim)
            right_inv := fun _ => rfl } :
            ((↥(Finset.univ : Finset α).toList.toFinset → Fin 2) ×
              ({t : α // t ∉ (Finset.univ : Finset α).toList.toFinset} → Fin 2)) ≃ (α → Fin 2)).trans
        (Equiv.cast (by simp [hb, hab.symm])))
    else
      Equiv.cast (by simp [sType, ha, hb])
  let preDecSpace (v : V) : Type := if v = a then Fin 2 else if v = b then α → Fin 2 else Unit
  haveI : ∀ v, Fintype (preDecSpace v) := fun v => by unfold preDecSpace; split_ifs <;> infer_instance
  haveI : ∀ v, DecidableEq (preDecSpace v) := fun v => by unfold preDecSpace; split_ifs <;> infer_instance
  let eDecOut : ∀ v, updType preDecSpace b (Fin 2) v ≃ pairSpace a b v := fun v =>
    if hb : v = b then Equiv.cast (by
      show updType preDecSpace b (Fin 2) v = pairSpace a b v
      unfold updType pairSpace; simp [hb])
    else if ha : v = a then Equiv.cast (by
      show updType preDecSpace b (Fin 2) v = pairSpace a b v
      unfold updType preDecSpace pairSpace; simp [ha, hb])
    else Equiv.cast (by
      show updType preDecSpace b (Fin 2) v = pairSpace a b v
      unfold updType preDecSpace pairSpace; simp [ha, hb])
  let Δ :=
    (reindexLin (Equiv.piCongrRight eDecOut)).comp <|
    (localCPTP (H := preDecSpace) b (fun k : DecKrausIdx ρ =>
      Matrix.of fun (r : Fin 2) (s : preDecSpace b) =>
        decKraus ρ k r (cast (by simp [preDecSpace, hab.symm]; rfl) s))).comp <|
    (reindexLin (Equiv.piCongrRight eToDec)).comp <|
    Ψall.comp <|
    (reindexLin (Equiv.piCongrRight eEmpty)).comp <|
    localCPTP (H := distInSpace a b ρ) a (fun (_ : Unit) =>
      Matrix.of fun (r : Fin 2 × (α → Fin 2) × (α → Fin 2)) (s : distInSpace a b ρ a) =>
        prepIsom r (cast (by simp [distInSpace]; rfl) s))
  have hΔ_locc : IsLOCC Δ := by
    have h1 : IsLOCC (localCPTP (H := distInSpace a b ρ) a (fun (_ : Unit) =>
      Matrix.of fun (r : Fin 2 × (α → Fin 2) × (α → Fin 2)) (s : distInSpace a b ρ a) =>
        prepIsom r (cast (by simp [distInSpace]; rfl) s))) := by
      refine IsLOCC.localCPTP_isLOCC a _ ?_
      rw [Fintype.sum_unique]
      ext x₁ x₂
      have := congr_fun (congr_fun hprep_isom (cast (by simp [distInSpace]; rfl) x₁))
        (cast (by simp [distInSpace]; rfl) x₂)
      simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply] at this ⊢
      convert this using 1; simp [cast_inj]
    have h2 : IsLOCC (localCPTP (H := preDecSpace) b (fun k : DecKrausIdx ρ =>
      Matrix.of fun (r : Fin 2) (s : preDecSpace b) =>
        decKraus ρ k r (cast (by simp [preDecSpace, hab.symm]; rfl) s))) := by
      refine IsLOCC.localCPTP_isLOCC b _ ?_
      ext x₁ x₂
      have := congr_fun (congr_fun (decKraus_TP ρ) (cast (by simp [preDecSpace, hab.symm]; rfl) x₁))
        (cast (by simp [preDecSpace, hab.symm]; rfl) x₂)
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
        Matrix.one_apply] at this ⊢
      convert this using 1; simp [cast_inj]
    exact ((((h1.comp (IsLOCC.reindex eEmpty)).comp hΨall_locc).comp
      (IsLOCC.reindex eToDec)).comp h2).comp (IsLOCC.reindex eDecOut)
  refine ⟨Δ, hΔ_locc, ?_⟩
  let ψ0 : Matrix (Fin 2 × (α → Fin 2)) (Fin 2 × (α → Fin 2)) ℂ :=
    tensor (1 : Matrix (Fin 2) (Fin 2) ℂ) (encV ρ) * phi2Proj *
      (tensor (1 : Matrix (Fin 2) (Fin 2) ℂ) (encV ρ))ᴴ
  have hprep_act :
      reindexLin (Equiv.piCongrRight eEmpty)
        (localCPTP (H := distInSpace a b ρ) a (fun (_ : Unit) =>
          Matrix.of fun (r : Fin 2 × (α → Fin 2) × (α → Fin 2)) (s : distInSpace a b ρ a) =>
            prepIsom r (cast (by simp [distInSpace]; rfl) s))
          (reindexLin (distInEquiv hab ρ).symm
            (piTensor (fun _ : α => isoState q 2)))) =
      reindexLin (eSType ∅).symm
        (Matrix.of fun (r₁, rest₁) (r₂, rest₂) =>
          ψ0 r₁ r₂ * ∏ t : {t // t ∉ (∅ : Finset α)}, isoState q 2 (rest₁ t) (rest₂ t)) := by
    have hψ0_eq : ∀ (r₁ r₂ : Fin 2) (q₁ q₂ : α → Fin 2),
        ψ0 (r₁, q₁) (r₂, q₂) =
        ((Real.sqrt 2)⁻¹ : ℂ) * encV ρ q₁ r₁ * star (((Real.sqrt 2)⁻¹ : ℂ) * encV ρ q₂ r₂) := by
      intro r₁ r₂ q₁ q₂
      simp only [ψ0, Matrix.mul_apply, tensor_apply, conjTranspose_apply, Fintype.sum_prod_type,
        phi2Proj, ketBra_apply, phi2Vec, Matrix.one_apply]
      rw [Finset.sum_eq_single r₂]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single r₂]
        · rw [Finset.sum_eq_single r₁]
          · rw [Finset.sum_eq_single r₁]
            · simp; ring
            · intro b _ hb; simp [hb.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro g _ hg; simp [hg.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b _ hb; simp [hb.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro g _ hg; simp [hg.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    ext p₁ p₂
    simp only [reindexLin_apply, localCPTP, loccBind, Fintype.sum_unique, LinearMap.comp_apply,
      LinearMap.id_apply, localConjLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
      piTensorRect_apply, conjTranspose_apply, of_apply, Equiv.symm_symm]
    let Kprep : Matrix (Fin 2 × (α → Fin 2) × (α → Fin 2)) (distInSpace a b ρ a) ℂ :=
      Matrix.of fun r s => prepIsom r (cast (by simp [distInSpace]; rfl) s)
    let zOf (p : ∀ v, sType ∅ v) : ∀ v, distInSpace a b ρ v := (distInEquiv hab ρ).symm (fun t =>
      ((eSType ∅ p).2 ⟨t, Finset.notMem_empty t⟩))
    have hrow_prep : ∀ (p : ∀ v, sType ∅ v) (w : ∀ v, distInSpace a b ρ v),
        (∏ v, localKrausTuple a Kprep v ((Equiv.piCongrRight eEmpty).symm p v) (w v)) =
        if w = zOf p then
          ((Real.sqrt 2)⁻¹ : ℂ) * encV ρ (eSType ∅ p).1.2 (eSType ∅ p).1.1
        else 0 := by
      intro p w
      let pa : Fin 2 × ({t : α // t ∉ (∅ : Finset α)} → Fin 2) × ({t : α // t ∉ (∅ : Finset α)} → Fin 2) :=
        cast (by simp [sType] : sType ∅ a = (Fin 2 × ({t : α // t ∉ (∅ : Finset α)} → Fin 2) × ({t : α // t ∉ (∅ : Finset α)} → Fin 2))) (p a)
      let pb : (↥(∅ : Finset α) → Fin 2) × ({t : α // t ∉ (∅ : Finset α)} → Fin 2) :=
        cast (by simp [sType, hab.symm] : sType ∅ b = ((↥(∅ : Finset α) → Fin 2) × ({t : α // t ∉ (∅ : Finset α)} → Fin 2))) (p b)
      have hwa : cast (by simp [distInSpace]; rfl) (zOf p a) =
          fun t : α => pa.2.2 ⟨t, Finset.notMem_empty t⟩ := by
        simp [zOf, distInEquiv, eSType, pa]; rfl
      have hwb : cast (by simp [distInSpace, hab.symm]; rfl) (zOf p b) =
          fun t : α => pb.2 ⟨t, Finset.notMem_empty t⟩ := by
        simp [zOf, distInEquiv, eSType, pb, hab.symm]; rfl
      have hp_a : ((Equiv.piCongrRight eEmpty).symm p a) =
          cast (by simp [updType] : (Fin 2 × (α → Fin 2) × (α → Fin 2)) =
            updType (distInSpace a b ρ) a (Fin 2 × (α → Fin 2) × (α → Fin 2)) a)
            (pa.1, (fun t : α => pa.2.1 ⟨t, Finset.notMem_empty t⟩,
                    fun t : α => pa.2.2 ⟨t, Finset.notMem_empty t⟩)) := by
        simp only [Equiv.piCongrRight_symm_apply, Pi.map, eEmpty, dite_true, Equiv.symm_trans_apply,
          Equiv.cast_symm, Equiv.cast_apply, Equiv.coe_fn_symm_mk, pa, cast_cast, cast_eq] <;> rfl
      have hp_b : ((Equiv.piCongrRight eEmpty).symm p b) =
          cast (by simp [updType, distInSpace, hab.symm]; rfl : (α → Fin 2) =
            updType (distInSpace a b ρ) a (Fin 2 × (α → Fin 2) × (α → Fin 2)) b)
            (fun t : α => pb.2 ⟨t, Finset.notMem_empty t⟩) := by
        simp only [Equiv.piCongrRight_symm_apply, Pi.map, eEmpty, dite_eq_right hab.symm, dite_true,
          Equiv.symm_trans_apply, Equiv.cast_symm, Equiv.cast_apply, Equiv.coe_fn_symm_mk,
          pb, cast_cast, cast_eq] <;> rfl
      by_cases hw : w = zOf p
      · rw [ite_eq_left hw, hw, Finset.prod_eq_single a]
        · have hq : (eSType ∅ p).1.2 = fun t : α => pa.2.1 ⟨t, Finset.notMem_empty t⟩ := by
            funext t; simp [eSType, mergeQ, pa]
          have hr : (eSType ∅ p).1.1 = pa.1 := by simp [eSType, pa]
          rw [hq, hr]
          simp only [localKrausTuple, dite_true, updGetT, Kprep, of_apply, prepIsom,
            hp_a, hwa, cast_cast, cast_eq, ↓reduceIte]
        · intro v _ hv
          by_cases hb : v = b
          · subst v
            simp only [localKrausTuple, dite_eq_right hab.symm, updGetH, of_apply, hp_b]
            simp only [cast_cast, ← hwb, cast_eq, ↓reduceIte]
          · simp only [localKrausTuple, dite_eq_right hv, updGetH, of_apply]
            have : Subsingleton (distInSpace a b ρ v) := by simp [distInSpace, hv, hb]; infer_instance
            exact ite_eq_left (Subsingleton.elim _ _)
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right hw]
        have ⟨v, hv⟩ : ∃ v, w v ≠ zOf p v := by
          by_contra hall; push Not at hall; exact hw (funext hall)
        refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
        by_cases ha : v = a
        · subst v
          simp only [localKrausTuple, dite_true, updGetT, Kprep, of_apply, prepIsom,
            hp_a, cast_cast, cast_eq]
          have hne : cast (by simp [distInSpace]; rfl) (w a) ≠
              fun t : α => pa.2.2 ⟨t, Finset.notMem_empty t⟩ := by
            intro h; apply hv
            apply eq_of_heq
            exact (cast_heq (by simp [distInSpace]; rfl : distInSpace a b ρ a = (α → Fin 2)) (w a)).symm.trans
              ((heq_of_eq (h.trans hwa.symm)).trans
                (cast_heq (by simp [distInSpace]; rfl : distInSpace a b ρ a = (α → Fin 2)) (zOf p a)))
          exact ite_eq_right hne.symm
        · by_cases hb : v = b
          · subst v
            simp only [localKrausTuple, dite_eq_right hab.symm, updGetH, of_apply, hp_b,
              cast_cast, cast_eq]
            have hne : cast (by simp [distInSpace, hab.symm]; rfl : (α → Fin 2) = distInSpace a b ρ b)
                (fun t : α => pb.2 ⟨t, Finset.notMem_empty t⟩) ≠ w b := by
              intro h; apply hv
              apply eq_of_heq
              have hz : (fun t : α => pb.2 ⟨t, Finset.notMem_empty t⟩) ≍ zOf p b :=
                (heq_of_eq hwb.symm).trans (cast_heq _ _)
              exact (heq_of_eq h.symm).trans ((cast_heq _ _).trans hz)
            exact ite_eq_right hne
          · exfalso; apply hv
            have : Subsingleton (distInSpace a b ρ v) := by simp [distInSpace, ha, hb]; infer_instance
            exact Subsingleton.elim _ _
    conv_lhs =>
      enter [2, w₂]
      rw [hrow_prep p₂ w₂]
      enter [1, 2, w₁]
      rw [hrow_prep p₁ w₁]
    rw [Finset.sum_eq_single (zOf p₂)]
    · rw [Finset.sum_eq_single (zOf p₁)]
      · simp only [↓reduceIte]
        have hz1 := (distInEquiv hab ρ).apply_symm_apply
          (fun t => (eSType ∅ p₁).2 ⟨t, Finset.notMem_empty t⟩)
        have hz2 := (distInEquiv hab ρ).apply_symm_apply
          (fun t => (eSType ∅ p₂).2 ⟨t, Finset.notMem_empty t⟩)
        change _ = ψ0 _ _ * _
        dsimp only [zOf]
        simp_rw [hz1, hz2]
        have hpeq : (∏ t : α, isoState q 2
            ((eSType ∅ p₁).2 ⟨t, Finset.notMem_empty t⟩)
            ((eSType ∅ p₂).2 ⟨t, Finset.notMem_empty t⟩)) =
          ∏ t : {t : α // t ∉ (∅ : Finset α)}, isoState q 2
            ((eSType ∅ p₁).2 t)
            ((eSType ∅ p₂).2 t) :=
          (Finset.prod_bij (fun t _ => ⟨t, Finset.notMem_empty t⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
            (fun ⟨t, _⟩ _ => ⟨t, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl))
        rw [hpeq, hψ0_eq]; ring
      · intro w₁ _ hw₁; simp [hw₁]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro w₂ _ hw₂; simp [hw₂]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- After teleportAll, apply depol_two_pi_eq_pauli_sum and decConc_pauli_encV!
  have hnoise := depol_two_pi_eq_pauli_sum (α := α) (γ := Fin 2) q ψ0 Finset.univ
  have hdec_step :
      pairOut hab (Δ (reindexLin (distInEquiv hab ρ).symm
        (piTensor (fun _ : α => isoState q 2)))) =
      onRight (decConc ρ)
        (((Finset.univ : Finset α).toList.foldl (fun acc t => (applyOne t).comp acc) LinearMap.id) ψ0) := by
    simp only [Δ, LinearMap.comp_apply, hprep_act]
    have htele := hΨall_act ψ0
    have hrest1 : ∀ (x y : {t : α // t ∉ (Finset.univ : Finset α).toList.toFinset} → Fin 2 × Fin 2),
        (∏ t : {t : α // t ∉ (Finset.univ : Finset α).toList.toFinset}, isoState q 2 (x t) (y t)) = 1 :=
      fun _ _ => Finset.prod_eq_one fun t _ => (t.2 (by simp)).elim
    ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
    simp only [pairOut, reindexLin_apply, localCPTP, loccBind, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.id_apply, localConjLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
      Matrix.mul_apply, piTensorRect_apply, conjTranspose_apply, onRight_apply, decConc, of_apply]
    let Kdec (k : DecKrausIdx ρ) : Matrix (Fin 2) (preDecSpace b) ℂ :=
      Matrix.of fun r s => decKraus ρ k r (cast (by simp [preDecSpace, hab.symm]; rfl) s)
    refine Finset.sum_congr rfl fun k _ => ?_
    have hrow : ∀ (y : ∀ v, pairSpace a b v) (w : ∀ v, preDecSpace v),
        (∏ v, localKrausTuple b (Kdec k) v ((Equiv.piCongrRight eDecOut).symm y v) (w v)) =
        if cast (by simp [preDecSpace]) (w a) = (pairSpaceEquiv hab y).1 then
          decKraus ρ k (pairSpaceEquiv hab y).2 (cast (by simp [preDecSpace, hab.symm]; rfl) (w b))
        else 0 := by
      intro y w
      by_cases hr : cast (by simp [preDecSpace]) (w a) = (pairSpaceEquiv hab y).1
      · rw [ite_eq_left hr, Finset.prod_eq_single b]
        · simp only [localKrausTuple, dite_true, updGetT, Kdec, of_apply,
            Equiv.piCongrRight_symm_apply, Pi.map, eDecOut, Equiv.cast_symm, Equiv.cast_apply,
            pairSpaceEquiv, Equiv.coe_fn_mk, cast_cast, cast_eq]
          simp [Equiv.cast]
        · intro v _ hv
          by_cases ha : v = a
          · subst v
            simp only [localKrausTuple, dite_eq_right hab, updGetH, of_apply,
              Equiv.piCongrRight_symm_apply, Pi.map, eDecOut, dite_eq_right hab, dite_true, Equiv.cast_symm, Equiv.cast_apply,
              cast_cast, cast_eq]
            simp only [pairSpaceEquiv, Equiv.coe_fn_mk] at hr
            simp [Equiv.cast]
            exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).symm.trans
              ((heq_of_eq hr.symm).trans (cast_heq _ _))))
          · simp only [localKrausTuple, dite_eq_right hv, updGetH, of_apply]
            have : Subsingleton (preDecSpace v) := by simp [preDecSpace, ha, hv]; infer_instance
            exact ite_eq_left (Subsingleton.elim _ _)
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right hr]
        refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
        simp only [localKrausTuple, dite_eq_right hab, updGetH, of_apply,
          Equiv.piCongrRight_symm_apply, Pi.map, eDecOut, dite_eq_right hab, dite_true, Equiv.cast_symm, Equiv.cast_apply,
          cast_cast, cast_eq]
        have hne : cast (by simp [preDecSpace, pairSpace, hab] : pairSpace a b a = preDecSpace a) (y a) ≠ w a := by
          intro h; apply hr
          rw [← h]; simp [pairSpaceEquiv]
        simp [Equiv.cast, hne]
    conv_lhs =>
      enter [2, w₂]
      rw [hrow _ w₂]
      enter [1, 2, w₁]
      rw [hrow _ w₁]
    simp only [Equiv.apply_symm_apply]
    let ePre : (∀ v, preDecSpace v) ≃ Fin 2 × (α → Fin 2) :=
      { toFun := fun f => (cast (by simp [preDecSpace]) (f a),
                           cast (by simp [preDecSpace, hab.symm]) (f b))
        invFun := fun ⟨r, qvec⟩ v =>
          if ha : v = a then cast (by simp [preDecSpace, ha]) r
          else if hb : v = b then cast (by simp [preDecSpace, ha, hb, hab.symm]) qvec
          else cast (by simp [preDecSpace, ha, hb]) ()
        left_inv := fun f => funext fun v => by
          by_cases ha : v = a
          · subst ha; simp
          · by_cases hb : v = b
            · subst hb; simp [hab.symm]
            · have : Subsingleton (preDecSpace v) := by simp [preDecSpace, ha, hb]; infer_instance
              exact Subsingleton.elim _ _
        right_inv := fun ⟨_, _⟩ => by ext <;> simp [hab.symm] }
    have hend (r : Fin 2) (w : α → Fin 2) :
        (Equiv.piCongrRight eToDec).symm (ePre.symm (r,w)) =
        (eSType (Finset.univ : Finset α).toList.toFinset).symm
          ((r,w), fun t => (t.2 (by simp)).elim) := by
      apply (Equiv.piCongrRight eToDec).injective
      rw [Equiv.apply_symm_apply]
      funext v
      change _ = eToDec v _
      by_cases ha : v = a
      · subst v; simp [eToDec, ePre, eSType]
      · by_cases hb : v = b
        · subst v; simp [eToDec, ePre, eSType, hab.symm]
        · haveI : Subsingleton (preDecSpace v) := by
            simp [preDecSpace, ha, hb]; infer_instance
          exact Subsingleton.elim _ _
    rw [← ePre.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
    · refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [← ePre.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · have hpreA (r : Fin 2) (w : α → Fin 2) :
            cast (by simp [preDecSpace] : preDecSpace a = Fin 2) (ePre.symm (r,w) a) = r := by
          simp [ePre]
        have hpreB (r : Fin 2) (w : α → Fin 2) :
            cast (by simp [preDecSpace, hab.symm] : preDecSpace b = (α → Fin 2)) (ePre.symm (r,w) b) = w := by
          simp [ePre,hab.symm]
        simp only [hpreA,hpreB,↓reduceIte]
        congr 1; refine Finset.sum_congr rfl fun q₁ _ => ?_
        have hpt := congr_fun (congr_fun htele
          ((r₁, q₁), fun t => (t.2 (by simp)).elim))
          ((r₂, q₂), fun t => (t.2 (by simp)).elim)
        simp only [reindexLin_apply, of_apply, hrest1, mul_one] at hpt
        rw [hend, hend, hpt]
      · intro r _ hr; simp [ePre, hr]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r _ hr; simp [ePre, hr]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hdec_step]
  rw [show (Finset.univ : Finset α).toList.foldl (fun acc t => (applyOne t).comp acc) LinearMap.id ψ0 =
    (Finset.univ : Finset α).toList.foldl (fun acc t => (applyDepolAt t).comp acc) LinearMap.id ψ0 from rfl]
  rw [hnoise, map_sum]
  exact decodeNoise ρ q

end NoisyGmeThm1
