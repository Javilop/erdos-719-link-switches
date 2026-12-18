import LinkLoad
import Divisions

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

open Small
variable {r k : ℕ} {F H P C : Family α} {A U V T : Finset α}

def core (A : Finset α) (F : Family α) :=
  (F.filter fun T => A ⊆ T).image (fun T => T \ A)

theorem at_core : U ∈ core A F ↔ Disjoint A U ∧ A ∪ U ∈ F := by
  constructor
  · intro h
    obtain ⟨X,x,rfl⟩ := mem_image.mp h
    obtain ⟨m,s⟩ := mem_filter.mp x
    exact ⟨disjoint_sdiff,by rwa [union_sdiff_of_subset s]⟩
  · rintro ⟨d,u⟩
    refine mem_image.mpr ⟨A ∪ U,mem_filter.mpr ⟨u,subset_union_left⟩,?_⟩
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun m => ⟨Or.inr m,disjoint_right.mp d m⟩⟩

theorem core_mono (e : H ⊆ F) : core A H ⊆ core A F :=
  fun _ h => at_core.mpr ⟨(at_core.mp h).1,e (at_core.mp h).2⟩

theorem core_size (sz : Uniform (r+1) F) (e : A.card + k = r) :
    Uniform (k+1) (core A F) := by
  intro V v
  obtain ⟨d,h⟩ := at_core.mp v
  have g := sz _ h
  rw [card_union_of_disjoint d] at g
  omega

def liftRows (A : Finset α) (P : Family α) := P.image (fun U => A ∪ U)

theorem lift_sub (j : P ⊆ core A F) : liftRows A P ⊆ F :=
  image_subset_iff.mpr fun _ h => (at_core.mp (j h)).2

theorem lift_touch (d : Disjoint A U) (e : Disjoint A V)
    (b : Touch (A ∪ U) (A ∪ V)) : Touch U V := by
  constructor
  · refine (card_le_card ?_).trans b.1
    intro x h
    obtain ⟨u,n⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_union_right _ u,fun m =>
      n ((mem_union.mp m).resolve_left (disjoint_right.mp d u))⟩
  · refine (card_le_card ?_).trans b.2
    intro x h
    obtain ⟨v,n⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_union_right _ v,fun m =>
      n ((mem_union.mp m).resolve_left (disjoint_right.mp e v))⟩

theorem lift_pack (j : P ⊆ core A F) (p : Packed P) :
    Packed (liftRows A P) ∧ (liftRows A P).card = P.card := by
  have ht (U) (u : U ∈ P) (V) (v : V ∈ P) (s : Touch (A ∪ U) (A ∪ V)) : U = V :=
    p U u V v (lift_touch (at_core.mp (j u)).1 (at_core.mp (j v)).1 s)
  constructor
  · intro X x Y y s
    obtain ⟨U,u,rfl⟩ := mem_image.mp x
    obtain ⟨V,v,rfl⟩ := mem_image.mp y
    rw [ht _ u _ v s]
  · apply card_image_of_injOn
    intro U u V v e
    change A ∪ U = A ∪ V at e
    exact ht _ u _ v (by rw [e];exact self_touch _)

end Sauer.Switches
