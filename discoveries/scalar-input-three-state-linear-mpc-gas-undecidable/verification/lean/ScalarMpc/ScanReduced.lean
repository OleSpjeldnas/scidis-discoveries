import Mathlib.Data.Nat.Cast.Field
import ScalarMpc.ScanFinal
namespace ScalarMpc.Register
noncomputable section

/-- In addition to the sign convention of proper, require a numerator
and denominator in lowest terms. This forces zero to have denominator one. -/
def Reduced (k : ℕ) : Prop :=
  ∃ (m : ℕ) (q : List Numeral), k = Encodable.encode (m,q) ∧
    ∀ x ∈ q, (x.1+x.2.1).Coprime x.2.2

namespace Lowest
open Primrec

def factor (x : Numeral) :=
  Nat.findGreatest (fun g => (x.1+x.2.1) % g = 0 ∧ x.2.2 % g = 0) x.2.2

lemma factor_prim : Primrec factor := by
  have h : PrimrecRel (fun (x : Numeral) (g : ℕ) =>
      (x.1+x.2.1) % g = 0 ∧ x.2.2 % g = 0) :=
    PrimrecPred.and
      (Primrec.eq.comp (nat_mod.comp (nat_add.comp (fst.comp fst) (fst.comp (snd.comp fst)))
        snd) (const 0))
      (Primrec.eq.comp (nat_mod.comp (snd.comp (snd.comp fst)) snd) (const 0))
  exact nat_findGreatest (snd.comp snd) h

lemma factor_eq (x : Numeral) (hx : 0 < x.2.2) : factor x = Nat.gcd (x.1+x.2.1) x.2.2 := by
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨Nat.gcd_le_right _ hx,fun _ =>
    ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left ..),Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)⟩,?_⟩
  rintro g hg _ ⟨ha,hb⟩
  exact (Nat.not_le.mpr hg) (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hx)
    (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)))

def reduce (x : Numeral) := (x.1 / factor x,x.2.1 / factor x,x.2.2 / factor x)

lemma reduce_prim : Primrec reduce :=
  (nat_div.comp fst factor_prim).pair ((nat_div.comp (fst.comp snd) factor_prim).pair
    (nat_div.comp (snd.comp snd) factor_prim))

lemma quotient (a d : ℕ) (hd : 0 < d) :
    ((a / Nat.gcd a d : ℕ) : ℚ) / (↑(d / Nat.gcd a d : ℕ) : ℚ) = (a : ℚ) / d := by
  have h : (Nat.gcd a d : ℚ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_right a hd).ne'
  rw [Nat.cast_div (Nat.gcd_dvd_left a d) h,Nat.cast_div (Nat.gcd_dvd_right a d) h]
  exact div_div_div_cancel_right₀ h _ _

lemma reduced (x : Numeral) (hx : proper x) :
    proper (reduce x) ∧ value (reduce x) = value x ∧
      ((reduce x).1 + (reduce x).2.1).Coprime (reduce x).2.2 := by
  obtain ⟨a,b,d⟩ := x
  change (a = 0 ∨ b = 0) ∧ 0 < d at hx
  have he := factor_eq (a,b,d) hx.2
  have hd := hx.2
  have hp := Nat.div_pos (Nat.gcd_le_right (a+b) hd) (Nat.gcd_pos_of_pos_right (a+b) hd)
  have hc := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right (a+b) hd)
  rcases hx.1 with rfl|rfl
  · simp only [reduce,proper,value,he,Nat.zero_div,zero_add,Nat.cast_zero,zero_sub,
      neg_div,quotient _ _ hd] at hp hc ⊢
    exact ⟨⟨.inl trivial,hp⟩,trivial,hc⟩
  · simp only [reduce,proper,value,he,Nat.zero_div,add_zero,Nat.cast_zero,sub_zero,
      quotient _ _ hd] at hp hc ⊢
    exact ⟨⟨.inr trivial,hp⟩,trivial,hc⟩

def split (k : ℕ) : ℕ × List Numeral := (Encodable.decode (α := ℕ × List Numeral) k).getD (0,[])
def recode (k : ℕ) := Encodable.encode ((split k).1,(split k).2.map reduce)

lemma recode_prim : Primrec recode := by
  have h : Primrec split := option_getD.comp Primrec.decode (const (0,[]))
  exact Primrec.encode.comp ((fst.comp h).pair (list_map (snd.comp h) (reduce_prim.comp snd).to₂))

lemma recode_spec {k : ℕ} {D : MPCInstance} (h : Presents k D) :
    Presents (recode k) D ∧ Reduced (recode k) := by
  obtain ⟨q,rfl,hq,he⟩ := h
  simp only [recode,split,Encodable.encodek,Option.getD_some]
  refine ⟨⟨q.map reduce,rfl,?_,?_⟩,D.m,q.map reduce,rfl,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (reduced y (hq y hy)).1
  · rw [List.map_map,← he]
    exact List.map_congr_left fun x hx => (reduced x (hq x hx)).2.1
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (reduced y (hq y hy)).2.2

end Lowest

theorem scalar_mpc_reduced :
    ∃ (g : ℕ → ℕ) (m : ℕ), Primrec g ∧ ∀ e,
      ∃ (D : MPCInstance) (T : Vec3 → Vec3), Presents (g e) D ∧ Reduced (g e) ∧ D.m = m ∧
        D.Realizes T ∧ (∀ i, D.h i = 0) ∧ (∀ i, D.d i = -1) ∧ D.b = ![0,0,1] ∧
        (IsGAS T ↔ Source.Reports e) := by
  obtain ⟨g,m,hg,h⟩ := scalar_mpc_reduction
  refine ⟨_,m,Lowest.recode_prim.comp hg,fun e => ?_⟩
  obtain ⟨D,T,hp,hs⟩ := h e
  obtain ⟨hr,hk⟩ := Lowest.recode_spec hp
  exact ⟨D,T,hr,hk,hs⟩

end
end ScalarMpc.Register
#print axioms ScalarMpc.Register.scalar_mpc_reduced
