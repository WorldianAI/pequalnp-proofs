import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace PEqualNP.Outside.L_lib_5218
private def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 58, 60, 67, 69, 74, 76, 83, 85, 90, 92, 99, 101, 106, 108, 115, 117, 122, 124} : Finset Nat) ↔ (0 : Nat) = 1))
private def bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
private def InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
private noncomputable def hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ

private def pt (n : Nat) (i : Fin 7) : Bool := n.testBit i.val

-- Mask 10 is the affine combination of 0, 1 and 11 with coefficients 1, -1 and 1.
private def coeff (p : Fin 7 → Bool) : ZMod 4 :=
  (if pt 0 = p then 1 else 0) - (if pt 1 = p then 1 else 0) +
  (if pt 11 = p then 1 else 0)

end PEqualNP.Outside.L_lib_5218

open PEqualNP.Outside.L_lib_5218 in
theorem PEqualNP.Outside.L_lib_5218 : ¬ (
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 58, 60, 67, 69, 74, 76, 83, 85, 90, 92, 99, 101, 106, 108, 115, 117, 122, 124} : Finset Nat) ↔ (0 : Nat) = 1))
    rel = hull 4 rel) := by
  change rel ≠ hull 4 rel
  intro eq
  have h0 : pt 0 ∈ rel := by simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  have h2 : pt 1 ∈ rel := by simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  have h3 : pt 11 ∈ rel := by simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  have h1 : pt 10 ∉ rel := by simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  apply h1
  rw [eq]
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, coeff, ?_, ?_⟩
  · simp [coeff, Finset.sum_add_distrib, Finset.sum_sub_distrib, h0, h2, h3]
  · intro i
    simp [coeff, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ite_mul, h0, h2, h3]
    revert i
    decide
