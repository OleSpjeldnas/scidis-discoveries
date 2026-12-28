import UnaryPinwheelScheduling.Leaf
open UnaryPinwheel
namespace Scan

def Path (v : Word) : ℕ → Word → Word → Prop
  | 0,x,y => Leaf v x y
  | h+1,x,y => ∃ z : Word, z.length = v.length ∧ Path v h x z ∧ Path v h z y

theorem path_iff (v : Word) (h : ℕ) (a b : Word) :
    Path v h a b ↔ ∃ ds, decodeUnary v = some ds ∧ ∃ x y : Vec ds,
      code ds x = a ∧ code ds y = b ∧ savitchReach ds.get h x y := by
  induction h generalizing a b with
  | zero => exact leaf_iff v a b
  | succ h ih =>
    rw [Path]
    constructor
    · rintro ⟨m,_,l,r⟩
      obtain ⟨d,hd,x,z,hx,hz,hl⟩ := (ih ..).mp l
      obtain ⟨e,he,t,y,ht,hy,hr⟩ := (ih ..).mp r
      obtain rfl := Option.some.inj (hd.symm.trans he)
      obtain rfl := inj d (hz.trans ht.symm)
      exact ⟨d,hd,x,y,hx,hy,z,hl,hr⟩
    · rintro ⟨d,hd,x,y,rfl,rfl,g⟩
      rw [savitchReach] at g
      obtain ⟨z,l,r⟩ := g
      refine ⟨code d z,?_,(ih ..).mpr ⟨d,hd,x,z,rfl,rfl,l⟩,(ih ..).mpr ⟨d,hd,z,y,rfl,rfl,r⟩⟩
      rw [code_len,(decodeUnary_sound v d hd).2.2]

def Search (v : Word) := ∃ a : Word, a.length = v.length ∧
    ∃ b : Word, b.length = v.length ∧ Path v v.length a b

theorem search_iff (v : Word) : Search v ↔ PW v := by
  have h {d} (hd : decodeUnary v = some d) :=
    pinwheel_iff_exists_savitch d.get
      (fun i => (decodeUnary_sound v d hd).2.1 _ (List.get_mem _ i)) v.length
      (by rw [← (decodeUnary_sound v d hd).2.2];exact card_ageSpace_le_two_pow_encodeLen _)
  constructor
  · rintro ⟨a,_,b,_,g⟩
    obtain ⟨d,hd,x,y,_,_,e⟩ := (path_iff ..).mp g
    exact ⟨d,hd,(h hd).mpr ⟨x,y,e⟩⟩
  · rintro ⟨d,hd,g⟩
    obtain ⟨x,y,e⟩ := (h hd).mp g
    have le (z : Vec d) : (code d z).length = v.length := by
      rw [code_len,(decodeUnary_sound v d hd).2.2]
    exact ⟨_,le x,_,le y,(path_iff ..).mpr ⟨d,hd,x,y,rfl,rfl,e⟩⟩
end Scan
#print axioms Scan.search_iff
