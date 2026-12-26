import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The memory reallocation problem

Objects have positive integer sizes and occupy pairwise disjoint contiguous intervals of the
memory `[0, M)`.  An update inserts or deletes one object.  An allocator may move other objects
in response, and pays for the volume it moves.
-/

namespace TinyRealloc

open Finset MeasureTheory

/-- One update of the sequence. -/
inductive Update where
  /-- Insert a new object with identifier `id` and size `size`. -/
  | insert (id size : ℕ)
  /-- Delete the live object with identifier `id`. -/
  | delete (id : ℕ)

/-- The live objects with their sizes.  Size `0` means that the identifier is not live. -/
abbrev Live := ℕ →₀ ℕ

/-- The live objects after one more update. -/
noncomputable def Live.apply (F : Live) : Update → Live
  | .insert i x => F.update i x
  | .delete i => F.erase i

/-- The live objects after a sequence of updates that starts from the empty memory. -/
noncomputable def live (us : List Update) : Live := us.foldl Live.apply 0

/-- Total size of the live objects. -/
def volume (F : Live) : ℕ := ∑ i ∈ F.support, F i

/-- Size of the object that an update inserts or deletes. -/
def updatedSize (F : Live) : Update → ℕ
  | .insert _ x => x
  | .delete i => F i

/-- An update allowed at load factor `1 - ε` with all objects of size at most `ε ^ 4 * M`. -/
def Legal (M : ℕ) (ε : ℝ) (F : Live) : Update → Prop
  | .insert i x =>
      F i = 0 ∧ 0 < x ∧ (x : ℝ) ≤ ε ^ 4 * M ∧ ((volume F + x : ℕ) : ℝ) ≤ (1 - ε) * M
  | .delete i => F i ≠ 0

/-- A sequence, fixed in advance, in which every update is allowed. -/
def Admissible (M : ℕ) (ε : ℝ) (us : List Update) : Prop :=
  ∀ s, ∀ h : s < us.length, Legal M ε (live (us.take s)) us[s]

/-- `p` stores the live objects in pairwise disjoint intervals inside `[0, M)`. -/
def ValidPlacement (M : ℕ) (F : Live) (p : ℕ → ℕ) : Prop :=
  (∀ i ∈ F.support, p i + F i ≤ M) ∧
    (F.support : Set ℕ).PairwiseDisjoint fun i => Set.Ico (p i) (p i + F i)

/-- A randomized online allocator.  The random seed `ω` is drawn once.  The address of every
object is a function of the seed and of the updates seen so far. -/
structure RandomizedAllocator where
  Ω : Type
  [measurableSpace : MeasurableSpace Ω]
  μ : Measure Ω
  [isProbabilityMeasure : IsProbabilityMeasure μ]
  place : Ω → List Update → ℕ → ℕ
  measurable_place : ∀ us i, Measurable fun ω => place ω us i

attribute [instance] RandomizedAllocator.measurableSpace
  RandomizedAllocator.isProbabilityMeasure

/-- Total size of the objects that survive a change from `F` to `F'` and change address. -/
def movedVolume (F F' : Live) (p p' : ℕ → ℕ) : ℕ :=
  ∑ i ∈ F.support ∩ F'.support with p i ≠ p' i, F i

/-- Overhead of update number `s` of the sequence `us` under the seed `ω`: the volume of the
updated object and of all moved objects divided by the size of the updated object. -/
noncomputable def RandomizedAllocator.overhead (A : RandomizedAllocator) (ω : A.Ω)
    (us : List Update) (s : ℕ) (hs : s < us.length) : ℝ :=
  ((updatedSize (live (us.take s)) us[s] +
      movedVolume (live (us.take s)) (live (us.take (s + 1)))
        (A.place ω (us.take s)) (A.place ω (us.take (s + 1))) : ℕ) : ℝ) /
    updatedSize (live (us.take s)) us[s]

end TinyRealloc
