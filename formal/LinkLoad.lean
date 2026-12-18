import LinkAssign

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

variable {k : ℕ} {F P Q : Family α} {b : Finset α → Finset α} {T U V W : Finset α}

variable {w : Finset α → Finset α → ℕ} {D : ℕ}

structure Load (k : ℕ) (F : Family α) (D : ℕ) (w : Finset α → Finset α → ℕ) : Prop where
  pos : 0 < D
  edge : ∀ U ∈ F, ∀ T ∈ F, 0 < w U T → ∃ A, Gate k F U T A
  supply : ∀ U ∈ F, D ≤ ∑ T ∈ F, w U T
  own : ∀ T ∈ F, w T T ≤ D
  rooms : ∀ T ∈ F, ∃ h : Finset α → ℕ,
    (∑ z ∈ F.image (fun U => U \ T), h z) ≤ D ∧
    ∀ U ∈ F, U ≠ T → w U T ≤ h (U \ T)

theorem at_one_tip (c : Touch U T) (d : Touch V T)
    (e : U \ T = V \ T) : Touch U V := by
  constructor
  · have s : U \ V ⊆ T \ V := by
      intro x hx
      obtain ⟨xu,n⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨?_,n⟩
      by_contra x'
      have z := mem_sdiff.mpr (show x ∈ U ∧ x ∉ T from ⟨xu,x'⟩)
      rw [e] at z
      exact n (mem_sdiff.mp z).1
    exact (card_le_card s).trans d.2
  · have s : V \ U ⊆ T \ U := by
      intro x hx
      obtain ⟨xv,n⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨?_,n⟩
      by_contra x'
      have z := mem_sdiff.mpr (show x ∈ V ∧ x ∉ T from ⟨xv,x'⟩)
      rw [← e] at z
      exact n (mem_sdiff.mp z).1
    exact (card_le_card s).trans c.2

theorem Load.capacity (h : Load k F D w) (sz : Uniform (k+1) F)
    (i : P ⊆ F) (p : Packed P) (t : T ∈ F) : (∑ U ∈ P, w U T) ≤ D := by
  have touched (U : Finset α) (u : U ∈ P) (z : 0 < w U T) : Touch U T := by
    obtain ⟨_,g⟩ := h.edge U (i u) T t z
    exact g.touch sz (i u) t
  by_cases y : T ∈ P
  · rw [sum_eq_single_of_mem T y (fun U u n =>
      Nat.eq_zero_of_not_pos (fun z => n (p U u T y (touched U u z))))]
    exact h.own T t
  let R := P.filter fun U => 0 < w U T
  let a := fun U : Finset α => U \ T
  have j : R ⊆ P := filter_subset _ _
  have sub : R.image a ⊆ F.image a := image_mono a (j.trans i)
  have it : Set.InjOn a R := by
    intro U u V v e
    exact p U (j u) V (j v) (at_one_tip (touched U (j u) (mem_filter.mp u).2)
      (touched V (j v) (mem_filter.mp v).2) e)
  obtain ⟨c,bd,s⟩ := h.rooms T t
  calc
    _ = ∑ U ∈ R, w U T := by
      symm
      apply sum_subset j
      intro U u n
      exact Nat.eq_zero_of_not_pos (fun z => n (mem_filter.mpr ⟨u,z⟩))
    _ ≤ ∑ U ∈ R, c (a U) :=
      sum_le_sum fun U u => s U (i (j u)) (fun e => y (e ▸ j u))
    _ = ∑ x ∈ R.image a, c x := (sum_image it).symm
    _ ≤ D := (sum_le_sum_of_subset sub).trans bd

theorem Load.hereditary (h : Load k F D w) (sz : Uniform (k+1) F)
    (sub : Q ⊆ F) (i : P ⊆ Q) (p : Packed P) : ∃ b, Marking k Q P b := by
  obtain ⟨f,inj,hf⟩ := fractional h.pos P F w
    (fun U u => h.supply U (sub (i u))) (fun _ => h.capacity sz (i.trans sub) p)
  obtain ⟨b,hb⟩ := assign sz (i.trans sub) p f inj
    (fun U => ⟨(hf U).1,h.edge U (sub (i U.property)) (f U) (hf U).1 (hf U).2⟩)
  exact ⟨b,hb.restrict sub⟩

end Sauer.Switches
