import ScalarMpc.ScanBinaryTM
namespace ScalarMpc.Register
noncomputable section

lemma binary_value (k : ℕ) : (binary k).reverse.foldr Nat.bit 0 = k := by
  have h (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases he : n = 0
      · simp [he]
      rw [Binary.bits_cons n he,List.foldr_cons,ih _ (Nat.binaryRec_decreasing he),
        Nat.bit_bodd_div2]
  by_cases e : k = 0
  · subst k; rfl
  simp [binary,e,h]

theorem binary_injective : Function.Injective binary :=
  by
    intro k l h
    rw [← binary_value k,h,binary_value]

theorem has_presentation (D : MPCInstance) : ∃ k, Presents k D := by
  have existsList (l : List ℚ) : ∃ q : List Numeral, (∀ r ∈ q, proper r) ∧ q.map value = l := by
    induction l with
    | nil => exact ⟨[],by simp⟩
    | cons a l ih =>
      obtain ⟨x,_,hx⟩ := (Effective.const a).numeral
      obtain ⟨u,hu,he⟩ := ih
      exact ⟨x 0 :: u, List.forall_mem_cons.mpr ⟨(hx 0).1,hu⟩,
        by rw [List.map_cons,(hx 0).2,he]⟩
  obtain ⟨q,h⟩ := existsList (entries D)
  exact ⟨_,q,rfl,h⟩

private def rows {m : ℕ} (C : Matrix (Fin m) (Fin 3) ℚ) (d h : Fin m → ℚ) :=
  (List.ofFn (fun i => rowList (C i) ++ [d i,h i])).flatten

private lemma rows_inj {m : ℕ} {C C' : Matrix (Fin m) (Fin 3) ℚ} {d d' h h' : Fin m → ℚ}
    (eq : rows C d h = rows C' d' h') : C = C' ∧ d = d' ∧ h = h' := by
  induction m with
  | zero =>
    exact ⟨by ext i; exact Fin.elim0 i,funext fun i => Fin.elim0 i, funext fun i => Fin.elim0 i⟩
  | succ m ih =>
    simp only [rows,List.ofFn_succ,List.flatten_cons,rowList,List.cons_append,List.nil_append,
      List.cons.injEq] at eq
    obtain ⟨e₀,e₁,e₂,ed,eh,et⟩ := eq
    obtain ⟨ec,ed',eh'⟩ := ih (C := Matrix.of fun i => C i.succ)
      (C' := Matrix.of fun i => C' i.succ) (d := fun i => d i.succ) (d' := fun i => d' i.succ)
      (h := fun i => h i.succ) (h' := fun i => h' i.succ) et
    refine ⟨?_,funext fun i => Fin.cases ed (fun j => congrFun ed' j) i,
      funext fun i => Fin.cases eh (fun j => congrFun eh' j) i⟩
    ext i j
    cases i using Fin.cases with
    | zero => fin_cases j <;> assumption
    | succ k => exact congrArg (fun z => z k j) ec

theorem Presents.unique {k : ℕ} {D E : MPCInstance} (hd : Presents k D) (he : Presents k E) :
    D = E := by
  obtain ⟨x,rfl,_,hx⟩ := hd
  obtain ⟨y,e,_,hy⟩ := he
  obtain ⟨hm,rfl⟩ := Prod.mk.inj (Encodable.encode_injective e)
  have eq := hx.symm.trans hy
  cases D with
  | mk m _ A b _ C d h _ _ =>
    cases E with
    | mk n _ A' b' _ C' d' h' _ _ =>
      change m = n at hm
      subst n
      simp only [entries,rowList,List.cons_append,List.nil_append,List.cons.injEq] at eq
      obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,e₁₀,e₁₁,er⟩ := eq
      obtain ⟨rfl,rfl,rfl⟩ := rows_inj (C := C) (C' := C') (d := d) (d' := d') (h := h) (h' := h') er
      have : A = A' := by ext i j; fin_cases i <;> fin_cases j <;> assumption
      have : b = b' := by funext i; fin_cases i <;> assumption
      subst A' b'
      rfl

/-- Two valid presentations by the same bit string determine one system
and one actual optimizer-induced map on the entire real state space. -/
theorem unique_closed_loop {k l : ℕ} {D E : MPCInstance} {T U : Vec3 → Vec3}
    (e : binary k = binary l) (hd : Presents k D) (he : Presents l E)
    (ht : D.Realizes T) (hu : E.Realizes U) : D = E ∧ T = U := by
  obtain rfl := binary_injective e
  obtain rfl := hd.unique he
  obtain ⟨x,hx,et⟩ := ht
  obtain ⟨y,hy,eu⟩ := hu
  refine ⟨rfl,funext fun v => ?_⟩
  rw [et,eu,D.unique_minimizer_unique v (hx v) (hy v)]

end
end ScalarMpc.Register
#print axioms ScalarMpc.Register.has_presentation
#print axioms ScalarMpc.Register.unique_closed_loop
