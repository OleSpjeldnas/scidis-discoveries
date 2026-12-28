import ScalarMpc.Hull
namespace ScalarMpc.Register
open GuardedSystem
noncomputable section

def Segment (x y z : Row3) := ∃ v, Weight v ∧ ∀ i, z i = avg v (x i) (y i)
variable {v : ℚ} {x y z : Aff2} {s : ℚ}
lemma Same.A (h : Same x z) (g : Aff2) : rowA 0 x g = rowA 0 z g := by
  simp [rowA,h.1,h.2]
lemma Same.B (h : Same x z) (g : Aff2) : rowB 0 x g = rowB 0 z g := by
  simp [rowB,h.1,h.2]
lemma Blend.A (h : Blend v x y z) (hv : Weight v) (s : ℚ) (g : Aff2) :
    Segment (rowA s x g) (rowA s y g) (rowA s z g) := by
  refine ⟨v,hv,fun i => ?_⟩
  fin_cases i <;> simp [rowA,avg,h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2] <;> ring

def denom (s : ℚ) (x g : Aff2) := 1+s*g.c+s*x.c*(1+g.b)
lemma Blend.D (h : Blend v x y z) (s : ℚ) (g : Aff2) :
    denom s z g = avg v (denom s x g) (denom s y g) := by
  unfold denom avg; rw [h.2.2]; ring
lemma Blend.pos (h : Blend v x y z) (hv : Weight v) {g : Aff2}
    (hx : 0 < denom s x g) (hy : 0 < denom s y g) : 0 < denom s z g := by
  rw [h.D,← avg_same v 0]; exact avg_lt hv hx hy

lemma quotient {a b c X Y Z : ℚ} (hc : c = avg v a b) (hz : Z = avg v X Y)
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < c) :
    Z/c = avg (v*b/c) (X/a) (Y/b) := by
  have h : 1-v*b/c = (1-v)*a/c := by
    field_simp; rw [hc]; unfold avg; ring
  unfold avg
  rw [h,hz]; unfold avg; field_simp

lemma Blend.B (h : Blend v x y z) (hv : Weight v) {g : Aff2}
    (hx : 0 < denom s x g) (hy : 0 < denom s y g) :
    Segment (rowB s x g) (rowB s y g) (rowB s z g) := by
  have hz := h.pos hv hx hy
  refine ⟨v*denom s y g/denom s z g,⟨div_nonneg (mul_nonneg hv.1 hy.le) hz.le,?_⟩,?_⟩
  · rw [div_le_one hz,h.D]; exact le_add_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr hv.2) hx.le)
  · intro i
    fin_cases i <;> simp [rowB] <;> apply quotient (h.D s g) _ hx hy hz <;>
      simp only [avg,h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2] <;> ring

variable {r t u : Row3}
lemma Segment.norm_le (h : Segment r t u) :
    ∃ w, Weight w ∧ (∀ i, u i = avg w (r i) (t i)) ∧
      rowL1 u ≤ avg w (rowL1 r) (rowL1 t) := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨w,hw,he,?_⟩
  simp only [rowL1,he,avg]
  have ha (i : Fin 3) := avg_abs hw (r i) (t i)
  unfold avg at ha
  linarith [ha 0,ha 1,ha 2]

lemma Segment.sub (h : Segment r t u) (a : Row3) : Segment (r-a) (t-a) (u-a) := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw,fun i => by simp only [Pi.sub_apply,he,avg]; ring⟩
lemma Segment.left (h : Segment r t u) (a : Row3) : Segment (a-r) (a-t) (a-u) := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw,fun i => by simp only [Pi.sub_apply,he,avg]; ring⟩
lemma Segment.dev (h : Segment r t u) {a : ℚ} (hr : rowL1 r < a)
    (ht : rowL1 t < a) : rowL1 u < a := by
  obtain ⟨w,hw,_,hn⟩ := h.norm_le
  exact hn.trans_lt ((avg_lt hw hr ht).trans_eq (avg_same w _))
lemma Segment.margin (h : Segment r t u) {a : ℚ} (ha : 0 ≤ a) {i : Fin 3}
    (hr : a * rowL1 r < r i) (ht : a * rowL1 t < t i) : a * rowL1 u < u i := by
  obtain ⟨w,hw,he,hn⟩ := h.norm_le
  rw [he]
  apply (mul_le_mul_of_nonneg_left hn ha).trans_lt
  have heq : a * avg w (rowL1 r) (rowL1 t) = avg w (a * rowL1 r) (a * rowL1 t) := by
    unfold avg; ring
  rw [heq]
  exact avg_lt hw hr ht

end
end ScalarMpc.Register
