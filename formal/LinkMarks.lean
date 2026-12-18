import Packing

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

/-- k is the size of a face. Rows have size k+1. -/
structure Marking (k : ℕ) (F P : Family α) (b : Finset α → Finset α) : Prop where
  face : ∀ U ∈ P, b U ∈ U.powersetCard k
  degree : ∀ U ∈ P, (F.filter fun T => b U ⊆ T).card ≤ 2
  separate : ∀ U ∈ P, ∀ V ∈ P, ∀ T ∈ F, b U ⊆ T → b V ⊆ T → U = V

/-- Only use rows with some marked face. -/
def Allowed (P : Family α) (b : Finset α → Finset α) (Q : Family α) : Prop :=
  ∀ V ∈ Q, ∃ U ∈ P, b U ⊆ V

def bill (k : ℕ) (P : Family α) (b : Finset α → Finset α) (V : Finset α) : Family α :=
  V.powersetCard k \ P.image b

variable {k : ℕ} {F P Q : Family α} {b : Finset α → Finset α} {T U V W : Finset α}

theorem Marking.start (h : Marking k F P b) : Allowed P b P :=
  fun U u => ⟨U,u,(mem_powersetCard.mp (h.face U u)).1⟩

theorem Marking.cost (h : Marking k F P b) (sz : Uniform (k+1) F)
    (u : U ∈ P) (v : V ∈ F) (sub : b U ⊆ V) :
    (bill k P b V).card = k := by
  have hh : bill k P b V = (V.powersetCard k).erase (b U) := by
    ext A
    constructor
    · intro ha
      obtain ⟨s,e⟩ := mem_sdiff.mp ha
      exact mem_erase.mpr ⟨fun z => e (mem_image.mpr ⟨U,u,z.symm⟩),s⟩
    · intro ha
      obtain ⟨n,s⟩ := mem_erase.mp ha
      refine mem_sdiff.mpr ⟨s,?_⟩
      intro hx
      obtain ⟨W,w,eq⟩ := mem_image.mp hx
      subst A
      exact n (congrArg b (h.separate W w U u V v (mem_powersetCard.mp s).1 sub))
  have inV : b U ∈ V.powersetCard k :=
    mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp (h.face U u)).2⟩
  rw [hh,card_erase_of_mem inV,card_powersetCard,sz V v,Nat.choose_succ_self_right]
  omega

theorem Marking.unique_alt (h : Marking k F P b) (i : P ⊆ F)
    (u : U ∈ P) (v : V ∈ F) (t : T ∈ F) (nt : T ∉ P)
    (s : b U ⊆ V) (r : b U ⊆ T) (n : T ≠ V) : V = U := by
  by_contra he
  let L := F.filter fun X => b U ⊆ X
  have l : ({U,V,T} : Family α) ⊆ L := by
    refine insert_subset (mem_filter.mpr ⟨i u,(mem_powersetCard.mp (h.face U u)).1⟩) ?_
    exact insert_subset (mem_filter.mpr ⟨v,s⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨t,r⟩))
  have atMost := (card_le_card l).trans (h.degree U u)
  have hu : U ≠ T := by intro e; exact nt (e ▸ u)
  simp [Ne.symm he,hu,Ne.symm n] at atMost

end Sauer.Switches
