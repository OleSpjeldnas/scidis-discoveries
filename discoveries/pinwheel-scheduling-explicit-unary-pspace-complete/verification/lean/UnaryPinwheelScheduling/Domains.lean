import UnaryPinwheelScheduling.Bounds
open UnaryPinwheel
namespace PolyBridge
open Win Cal Free
open scoped Classical
set_option maxHeartbeats 1000000

lemma job_card (c : PrescribedCalendar) : Fintype.card (Job c) ≤ W c * cap c := by
  have h : (Fintype.card (Job c) : ℚ) ≤ (W c : ℚ) * (cap c : ℚ) := by
    have s : ∑ j, (1:ℚ) / (daily c).b j = W c := by
      simpa only [Name,Fintype.card_fin] using
        (show ∑ j, (1:ℚ) / (daily c).b j = Fintype.card (Name c) from sat c)
    rw [← s,Finset.sum_mul]
    calc
      _ = ∑ _ : Job c, (1:ℚ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        have hp : (0:ℚ) < (daily c).b j := by exact_mod_cast (daily c).hb j
        rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hp,one_mul]
        exact_mod_cast cap_b c j
  exact_mod_cast h

def candidates (c : PrescribedCalendar) :=
  Fintype.card (Job c) * (Fintype.card (Code c) * cap c)

lemma piece_card (c : PrescribedCalendar) : Fintype.card (Piece c) ≤ candidates c := by
  let f (u : Piece c) : Job c × Code c × Fin (cap c) :=
    (u.1.val,u.2.1,⟨u.2.2.val.val,u.2.2.val.isLt.trans_le (cap_f c u)⟩)
  have hi : Function.Injective f := by
    rintro ⟨⟨i,hi⟩,k,v⟩ ⟨⟨j,hj⟩,l,w⟩ he
    simp only [f,Prod.mk.injEq,Fin.mk.injEq] at he
    obtain ⟨rfl,rfl,e⟩ := he
    rw [show v = w from Subtype.ext (Fin.ext e)]
  simpa only [Fintype.card_prod,Fintype.card_fin,candidates] using Fintype.card_le_of_injective _ hi

lemma small_jobs : Small size (fun c => Fintype.card (Job c)) :=
  (domains.names.mul domains.strideBound).mono job_card
lemma small_codes : Small size (fun c => Fintype.card (Code c)) := by
  apply ((domains.oldLinks.add domains.newLinks).add (Small.const 1)).mono
  intro c
  unfold Code
  rw [Fintype.card_option,Fintype.card_sum]
lemma small_candidates : Small size candidates :=
  small_jobs.mul (small_codes.mul domains.strideBound)
lemma small_pieces : Small size (fun c => Fintype.card (Piece c)) :=
  small_candidates.mono piece_card
lemma small_all : Small size (fun c => Fintype.card (All c)) :=
  (domains.names.mul domains.spanBound).mono (fun c => job_bound (ordinary c))

/-- The product here includes domains tested *before* filtering for a name, a
    congruence, or a vacancy. These bounds do not count predicate evaluation. -/
def scans (c : PrescribedCalendar) :=
  let p := lastPrime c
  let j := Fintype.card (Job c)
  W c * U c + j + candidates c +
    W c * p * (p + j + p * candidates c) + Fintype.card (All c)

theorem scans_small : Small size scans := by
  have w := domains.names
  have p := domains.finalPrimes
  have j := small_jobs
  have f := small_candidates
  exact ((((w.mul domains.layers).add j).add f).add
    ((w.mul p).mul ((p.add j).add (p.mul f)))).add small_all
end PolyBridge
#print axioms PolyBridge.scans_small
#print axioms PolyBridge.small_pieces
