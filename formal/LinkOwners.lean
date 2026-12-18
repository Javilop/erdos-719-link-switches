import LinkPrices

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

open Small
noncomputable section
open Classical
variable {k : ℕ} {F C S M X Y : Family α} {U T V : Finset α}

def owners (M S : Family α) := M.filter fun U => ∃ T ∈ S, Touch U T

theorem owner : U ∈ owners M S ↔ U ∈ M ∧ ∃ T ∈ S, Touch U T := mem_filter

theorem mono (sub : X ⊆ Y) : owners M X ⊆ owners M Y := by
  intro U u
  obtain ⟨m,T,t,z⟩ := owner.mp u
  exact owner.mpr ⟨m,T,sub t,z⟩

theorem enough (h : MaximalSize F M) (s : X ⊆ F) (p : Packed X) :
    X.card ≤ (owners M X).card := by
  let L := M \ owners M X
  have j : L ⊆ M := sdiff_subset
  have a : Apart L X := by
    intro V v T t e
    exact (mem_sdiff.mp v).2 (owner.mpr ⟨j v,T,t,e⟩)
  have pl : Packed L := fun U u V v => h.2.1 U (j u) V (j v)
  have c := h.2.2 _ (union_subset (j.trans h.1) s) (a.combine pl p)
  rw [card_union_of_disjoint a.disjoint] at c
  have b : L.card + (owners M X).card = M.card :=
    card_sdiff_add_card_eq_card (filter_subset _ M)
  omega

structure Short (M X : Family α) : Prop where
  miss : (owners M X).card < X.card
  each : ∀ Z ⊆ X, Z ≠ X → Z.card ≤ (owners M Z).card

theorem smallest (bad : (owners M S).card < S.card) :
    ∃ X ⊆ S, Short M X := by
  let L := S.powerset.filter fun Z => (owners M Z).card < Z.card
  have m : S ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩
  obtain ⟨X,x,h⟩ := exists_min_image L Finset.card ⟨S,m⟩
  obtain ⟨y,z⟩ := mem_filter.mp x
  have s := mem_powerset.mp y
  refine ⟨X,s,z,?_⟩
  intro Z e ne
  by_contra! less
  exact ne (eq_of_subset_of_card_le e (h _ (mem_filter.mpr
    ⟨mem_powerset.mpr (e.trans s),less⟩)))

theorem Short.step (h : Short M X) (t : T ∈ X) :
    X.card - 1 ≤ (owners M X).card ∧ owners M (X.erase T) = owners M X := by
  have v := h.each _ (erase_subset T X) (ne_of_lt (erase_ssubset t))
  rw [card_erase_of_mem t] at v
  have e : owners M (X.erase T) ⊆ owners M X := mono (erase_subset _ _)
  have b := h.miss
  exact ⟨v.trans (card_le_card e),eq_of_subset_of_card_le e (by omega)⟩

def Sparse (M S : Family α) : Prop :=
  ∀ U ∈ M, ∀ T ∈ S, Touch U T → ∀ V ∈ S, Touch U V →
    ∀ W ∈ S, Touch U W → T ≠ V → W = T ∨ W = V

theorem Short.separate (h : Short M X) (s : X ⊆ S) (d : Sparse M S) :
    Disjoint (owners M X) (owners M (S \ X)) := by
  apply disjoint_left.mpr
  intro U u g
  obtain ⟨m,T,t,c⟩ := owner.mp u
  have i : U ∈ owners M (X.erase T) := (h.step t).2.symm ▸ u
  obtain ⟨_,V,v,b⟩ := owner.mp i
  obtain ⟨_,W,w,f⟩ := owner.mp g
  obtain ⟨n,y⟩ := mem_erase.mp v
  obtain ⟨o,l⟩ := mem_sdiff.mp w
  rcases d _ m _ (s t) c _ (s y) b _ o f n.symm with e|e
  · exact l (e.symm ▸ t)
  · exact l (e.symm ▸ y)

end

end Sauer.Switches
