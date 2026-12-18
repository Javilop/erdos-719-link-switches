import LinkCore

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

open Small
variable {r k : ℕ} {F H P C : Family α} {A U V T : Finset α}

def bases (A : Finset α) (P : Family α) :=
  P.biUnion (fun U => A.image fun a => (A ∪ U).erase a)

def payments (A : Finset α) (P C : Family α) :=
  liftRows A (C.filter (Disjoint A)) ∪ bases A P

theorem payment_size (sz : Uniform (r+1) F) (e : A.card + k = r)
    (j : P ⊆ core A F) (s : Uniform k C) : Uniform r (payments A P C) := by
  intro X x
  rcases mem_union.mp x with l|m
  · obtain ⟨B,h,rfl⟩ := mem_image.mp l
    obtain ⟨c,d⟩ := mem_filter.mp h
    rw [card_union_of_disjoint d,s _ c,e]
  · obtain ⟨U,u,g⟩ := mem_biUnion.mp m
    obtain ⟨a,y,rfl⟩ := mem_image.mp g
    rw [card_erase_of_mem (mem_union_left U y),sz _ (at_core.mp (j u)).2]
    omega

theorem payment_cost (e : A.card + k = r) (s : C.card ≤ k * P.card) :
    (payments A P C).card ≤ r * P.card := by
  have b : (bases A P).card ≤ P.card * A.card := by
    refine card_biUnion_le.trans ?_
    have h : (∑ U ∈ P, (A.image (fun a => (A ∪ U).erase a)).card) ≤
        ∑ _U ∈ P, A.card := sum_le_sum fun _ _ => card_image_le
    simpa using h
  have l : (liftRows A (C.filter (Disjoint A))).card ≤ C.card :=
    card_image_le.trans (card_filter_le _ _)
  apply (card_union_le _ _).trans
  refine (Nat.add_le_add (l.trans s) b).trans ?_
  rw [← e]
  exact le_of_eq (by ring)

def unpaid (F B : Family α) := F.filter fun T => ¬∃ X ∈ B, X ⊆ T

theorem not_paid {B : Family α} (z : T ∈ unpaid F B) (X : Finset α)
    (m : X ∈ B) (s : X ⊆ T) : False := (mem_filter.mp z).2 ⟨X,m,s⟩

theorem miss_core (n : A.Nonempty) (cov : Covers (core A F \ P) C)
    (u : T ∈ unpaid F (payments A P C)) : ¬ A ⊆ T := by
  intro s
  have t := (mem_filter.mp u).1
  by_cases q : T \ A ∈ P
  · obtain ⟨a,y⟩ := n
    refine not_paid u _ (mem_union_right _ (mem_biUnion.mpr
      ⟨_,q,mem_image_of_mem (fun a => (A ∪ (T \ A)).erase a) y⟩)) ?_
    rw [union_sdiff_of_subset s]
    exact erase_subset _ _
  · have m : T \ A ∈ core A F := mem_image.mpr ⟨T,mem_filter.mpr ⟨t,s⟩,rfl⟩
    obtain ⟨X,x,r⟩ := cov _ (mem_sdiff.mpr ⟨m,q⟩)
    have d : Disjoint A X := Disjoint.mono_right r disjoint_sdiff
    have z := mem_image_of_mem (fun U => A ∪ U) (mem_filter.mpr ⟨x,d⟩)
    exact not_paid u _ (mem_union_left _ z) (union_subset s (r.trans sdiff_subset))

theorem untouched (n : A.Nonempty) (cov : Covers (core A F \ P) C) :
    Apart (liftRows A P) (unpaid F (payments A P C)) := by
  intro X x T t touch
  obtain ⟨U,u,rfl⟩ := mem_image.mp x
  obtain ⟨a,y,w⟩ := not_subset.mp (miss_core n cov t)
  exact not_paid t _ (mem_union_right _ (mem_biUnion.mpr
    ⟨_,u,mem_image_of_mem (fun a => (A ∪ U).erase a) y⟩))
    (touch.side (mem_union_left U y) w)

end Sauer.Switches
