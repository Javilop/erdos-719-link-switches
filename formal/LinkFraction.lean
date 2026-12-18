import Packing
import Mathlib.Combinatorics.Hall.Finite

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

variable {β : Type*} [DecidableEq β] {I : Type*} [DecidableEq I]

/-- Common-denominator form of fractional Hall. The weight function may
    be zero on additional admissible edges. -/
theorem fractional {D : ℕ} (d : 0 < D) (A : Finset I) (B : Finset β)
    (w : I → β → ℕ) (rows : ∀ i ∈ A, D ≤ ∑ j ∈ B, w i j)
    (cols : ∀ j ∈ B, (∑ i ∈ A, w i j) ≤ D) :
    ∃ f : A → β, Function.Injective f ∧ ∀ i : A, f i ∈ B ∧ 0 < w i (f i) := by
  let T (i : A) := B.filter fun j => 0 < w i j
  suffices E : ∃ f : A → β, Function.Injective f ∧ ∀ i, f i ∈ T i by
    obtain ⟨f,a,b⟩ := E
    exact ⟨f,a,fun i => mem_filter.mp (b i)⟩
  apply (all_card_le_biUnion_card_iff_existsInjective' T).mp
  intro s
  let t := s.biUnion T
  have sub : t ⊆ B := by
    intro j h
    obtain ⟨_,_,p⟩ := mem_biUnion.mp h
    exact (mem_filter.mp p).1
  have row : ∀ i ∈ s, D ≤ ∑ j ∈ t, w (i : I) j := by
    intro i hi
    have e : ∑ j ∈ t, w i j = ∑ j ∈ B, w i j := by
      apply sum_subset sub
      intro j hj nj
      by_contra v
      exact nj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,Nat.pos_of_ne_zero v⟩⟩)
    rw [e]
    exact rows i i.property
  have col : ∀ j ∈ t, (∑ i ∈ s, w i j) ≤ D := by
    intro j hj
    have h : s.image Subtype.val ⊆ A := by
      intro i hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hi
      exact v.property
    have e : (∑ i ∈ s.image Subtype.val, w i j) = ∑ i ∈ s, w i j :=
      sum_image (fun _ _ _ _ e => Subtype.ext e)
    rw [← e]
    exact (sum_le_sum_of_subset h).trans (cols j (sub hj))
  have g : s.card * D ≤ t.card * D := calc
    _ = ∑ _i ∈ s, D := by simp
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, w i j := sum_le_sum row
    _ = ∑ j ∈ t, ∑ i ∈ s, w i j := sum_comm
    _ ≤ ∑ _j ∈ t, D := sum_le_sum col
    _ = _ := by simp
  exact Nat.le_of_mul_le_mul_right g d

end Sauer.Switches
