import LinkBargain

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

open Small
noncomputable section
open Classical
variable {k : ℕ} {F C S M X Y : Family α} {U T V : Finset α}

def Light (F : Family α) (B : Finset α) :=
  (F.filter fun T => B ⊆ T).card ≤ 2

def Twin (k : ℕ) (F : Family α) (U B D : Finset α) :=
  B ∈ U.powersetCard k ∧ D ∈ U.powersetCard k ∧ B ≠ D ∧ Light F B ∧ Light F D

def spare (k : ℕ) (U B D : Finset α) := ((U.powersetCard k).erase B).erase D

variable {B D Z W : Finset α}

theorem Twin.count (sz : U.card = k+1) (g : Twin k F U B D) :
    (spare k U B D).card = k-1 := by
  obtain ⟨b,d,n,_⟩ := g
  rw [spare,card_erase_of_mem (mem_erase.mpr ⟨n.symm,d⟩),card_erase_of_mem b,
    card_powersetCard,sz,Nat.choose_succ_self_right]
  omega

theorem Light.one (l : Light F B) (u : U ∈ F) (s : B ⊆ U)
    (t : T ∈ F) (v : V ∈ F) (m : B ⊆ T) (n : B ⊆ V)
    (a : T ≠ U) (b : V ≠ U) : T = V := by
  by_contra e
  have i : ({U,T,V} : Family α) ⊆ F.filter (fun Y => B ⊆ Y) :=
    insert_subset (mem_filter.mpr ⟨u,s⟩) (insert_subset (mem_filter.mpr ⟨t,m⟩)
       (singleton_subset_iff.mpr (mem_filter.mpr ⟨v,n⟩)))
  have c := (card_le_card i).trans l
  simp [Ne.symm a,Ne.symm b,e] at c

theorem Twin.escape (sz : U.card = k+1) (hk : 2 ≤ k) (g : Twin k F U B D)
    (s : spare k U B D ⊆ C) (t : T ∈ unpaid F C) (c : Touch U T) :
    T ≠ U ∧ (B ⊆ T ∨ D ⊆ T) := by
  constructor
  · intro e
    obtain ⟨A,a⟩ := card_pos.mp (show 0 < (spare k U B D).card by rw [g.count sz];omega)
    apply not_paid t A (s a)
    rw [e]
    exact (mem_powersetCard.mp (mem_of_mem_erase (mem_of_mem_erase a))).1
  · obtain ⟨A,h,i,j⟩ := c.common sz
    by_cases b : A = B
    · exact Or.inl (b ▸ j)
    by_cases d : A = D
    · exact Or.inr (d ▸ j)
    exact False.elim (not_paid t _ (s (mem_erase.mpr ⟨d,
      mem_erase.mpr ⟨b,mem_powersetCard.mpr ⟨i,h⟩⟩⟩)) j)

theorem sparse_of_twin (sz : Uniform (k+1) F) (hk : 2 ≤ k) (i : M ⊆ F)
    (g : ∀ U ∈ M, ∃ B D, Twin k F U B D ∧ spare k U B D ⊆ C) :
    Sparse M (unpaid F C) := by
  intro U u T t a V v b W w c n
  obtain ⟨B,D,h,s⟩ := g U u
  have z {T : Finset α} := h.escape (T := T) (sz U (i u)) hk s
  have r {T V : Finset α} := h.2.2.2.1.one (T := T) (V := V) (i u) (mem_powersetCard.mp h.1).1
  have l {T V : Finset α} := h.2.2.2.2.one (T := T) (V := V) (i u) (mem_powersetCard.mp h.2.1).1
  obtain ⟨tu,at'⟩ := z t a
  obtain ⟨vu,av⟩ := z v b
  obtain ⟨wu,aw⟩ := z w c
  have ft := (mem_filter.mp t).1
  have fv := (mem_filter.mp v).1
  have fw := (mem_filter.mp w).1
  rcases at' with y|y <;> rcases av with q|q
  · exact False.elim (n (r ft fv y q tu vu))
  · exact aw.imp (fun x => r fw ft x y wu tu) (fun x => l fw fv x q wu vu)
  · exact aw.symm.imp (fun x => l fw ft x y wu tu) (fun x => r fw fv x q wu vu)
  · exact False.elim (n (l ft fv y q tu vu))

end

end Sauer.Switches
