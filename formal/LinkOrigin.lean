import LinkMarks

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

variable {k : ℕ} {F P Q : Family α} {b : Finset α → Finset α} {T U V W : Finset α}

def Unpaid (k : ℕ) (P : Family α) (b : Finset α → Finset α) (Q : Family α)
    (T : Finset α) : Prop :=
  ∀ A ∈ Q.biUnion (bill k P b), ¬ A ⊆ T

theorem Marking.pays_self (h : Marking k F P b) (sz : Uniform (k+1) F)
    (hk : 0 < k) (s : Q ⊆ F) (a : Allowed P b Q) (t : T ∈ Q)
    (un : Unpaid k P b Q T) : False := by
  obtain ⟨U,u,e⟩ := a T t
  obtain ⟨A,m⟩ := card_pos.mp (show 0 < (bill k P b T).card by rw [h.cost sz u (s t) e];exact hk)
  exact un A (mem_biUnion.mpr ⟨T,t,m⟩) (mem_powersetCard.mp (mem_sdiff.mp m).1).1

theorem Marking.origin (h : Marking k F P b) (sz : Uniform (k+1) F)
    (hk : 0 < k) (i : P ⊆ F) (s : Q ⊆ F) (a : Allowed P b Q)
    (t : T ∈ F) (n : T ∉ P) (un : Unpaid k P b Q T) (v : V ∈ Q)
    (c : Touch V T) : V ∈ P ∧ b V ⊆ T := by
  obtain ⟨B,hB,e,r⟩ := c.common (sz V (s v))
  have j : B ∈ P.image b := by
    by_contra x
    exact un B (mem_biUnion.mpr ⟨V,v,mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨e,hB⟩,x⟩⟩) r
  obtain ⟨U,u,g⟩ := mem_image.mp j
  subst B
  have ne : T ≠ V := by
    intro eq
    exact h.pays_self sz hk s a (eq.symm ▸ v) un
  have eq := h.unique_alt i u (s v) t n e r ne
  exact eq.symm ▸ And.intro u r

/-- Swap out a touched reference row, gaining one row outside P. -/
theorem Marking.move (h : Marking k F P b) (sz : Uniform (k+1) F)
    (hk : 0 < k) (i : P ⊆ F) (s : Q ⊆ F) (a : Allowed P b Q) (pq : Packed Q)
    (t : T ∈ F) (n : T ∉ P) (un : Unpaid k P b Q T) (v : V ∈ Q)
    (c : Touch V T) :
    ∃ R : Family α, R ⊆ F ∧ Packed R ∧ Allowed P b R ∧ R.card = Q.card ∧
      (R \ P).card > (Q \ P).card := by
  obtain ⟨vp,mt⟩ := h.origin sz hk i s a t n un v c
  have nt : T ∉ Q := fun tq => h.pays_self sz hk s a tq un
  have sub : Q.erase V ⊆ Q := erase_subset _ _
  have pack : Packed (Q.erase V) := fun X x Y y => pq _ (sub x) _ (sub y)
  have no : ∀ W ∈ Q.erase V, ¬ Touch W T := by
    intro W w e
    obtain ⟨wp,r⟩ := h.origin sz hk i s a t n un (sub w) e
    exact (mem_erase.mp w).1 (h.separate W wp V vp T t r mt)
  refine ⟨insert T (Q.erase V),insert_subset t (sub.trans s),pack.add no,?_,?_,?_⟩
  · intro W w
    rcases mem_insert.mp w with rfl|w'
    · exact ⟨V,vp,mt⟩
    · exact a W (sub w')
  · rw [card_insert_of_notMem (fun x => nt (sub x)),card_erase_of_mem v]
    have := card_pos.mpr (show Q.Nonempty from ⟨V,v⟩)
    omega
  · apply card_lt_card
    refine ⟨?_,?_⟩
    · intro W w
      obtain ⟨wq,wn⟩ := mem_sdiff.mp w
      have ne : W ≠ V := fun e => wn (e.symm ▸ vp)
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne,wq⟩),wn⟩
    · intro sub'
      exact nt (mem_sdiff.mp (sub' (mem_sdiff.mpr ⟨mem_insert_self _ _,n⟩))).1

end Sauer.Switches
