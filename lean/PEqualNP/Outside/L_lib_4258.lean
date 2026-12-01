import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace PEqualNP.Outside.L_lib_4258
private def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 10, 11, 14, 15, 17, 19, 21, 23, 26, 27, 30, 31, 33, 37, 42, 46, 48, 49, 51, 52, 53, 55, 58, 62, 65, 69, 72, 74, 75, 76, 78, 79, 81, 85, 90, 94, 96, 97, 100, 101, 104, 106, 108, 110, 112, 113, 116, 117, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
private def bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
private def InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
private noncomputable def hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ

private def pt (n : Nat) (i : Fin 7) : Bool := n.testBit i.val

-- The excluded mask 1 is the affine combination 0 - 2 + 3.
private def coeff (p : Fin 7 → Bool) : ZMod 3 :=
  (if pt 0 = p then 1 else 0) - (if pt 2 = p then 1 else 0) +
  (if pt 3 = p then 1 else 0)

end PEqualNP.Outside.L_lib_4258

open PEqualNP.Outside.L_lib_4258 in
theorem PEqualNP.Outside.L_lib_4258 : ¬ (
    let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 10, 11, 14, 15, 17, 19, 21, 23, 26, 27, 30, 31, 33, 37, 42, 46, 48, 49, 51, 52, 53, 55, 58, 62, 65, 69, 72, 74, 75, 76, 78, 79, 81, 85, 90, 94, 96, 97, 100, 101, 104, 106, 108, 110, 112, 113, 116, 117, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 3 rel = rel) := by
  change hull 3 rel ≠ rel
  intro eq
  have h0 : pt 0 ∈ rel := by simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  have h2 : pt 2 ∈ rel := by simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  have h3 : pt 3 ∈ rel := by simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  have h1 : pt 1 ∉ rel := by simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  apply h1
  rw [← eq]
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, coeff, ?_, ?_⟩
  · simp [coeff, Finset.sum_add_distrib, Finset.sum_sub_distrib, h0, h2, h3]
  · intro i
    simp [coeff, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ite_mul, h0, h2, h3]
    revert i
    decide
