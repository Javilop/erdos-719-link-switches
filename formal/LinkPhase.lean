import LinkOrigin

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

variable {k : ℕ} {F P Q : Family α} {b : Finset α → Finset α} {T U V W : Finset α}

def ExceptCover (k : ℕ) (F P : Family α) : Prop :=
  ∃ C : Family α, Uniform k C ∧ Covers (F \ P) C ∧ C.card ≤ k * P.card

theorem Marking.total (h : Marking k F P b) (sz : Uniform (k+1) F)
    (s : Q ⊆ F) (a : Allowed P b Q) :
    (Q.biUnion (bill k P b)).card ≤ k * Q.card := by
  apply card_biUnion_le.trans
  calc
    _ = ∑ _V ∈ Q, k := by
      apply sum_congr rfl
      intro V v
      obtain ⟨U,u,r⟩ := a V v
      exact h.cost sz u (s v) r
    _ ≤ k * Q.card := by simp [Nat.mul_comm]

theorem Marking.phase (h : Marking k F P b) (sz : Uniform (k+1) F)
    (hk : 0 < k) (i : P ⊆ F) (p : Packed P) :
    ExceptCover k F P ∨ ∃ R ⊆ F, Packed R ∧ R.card = P.card + 1 := by
  classical
  let c : Family α → Prop := fun R => Packed R ∧ Allowed P b R ∧ R.card = P.card
  let L := F.powerset.filter c
  have hn : L.Nonempty := ⟨P,mem_filter.mpr ⟨mem_powerset.mpr i,p,h.start,rfl⟩⟩
  obtain ⟨Q,hq,best⟩ := exists_max_image L (fun R => (R \ P).card) hn
  obtain ⟨u,pq,a,eq⟩ := mem_filter.mp hq
  have s := mem_powerset.mp u
  let C := Q.biUnion (bill k P b)
  by_cases paid : Covers (F \ P) C
  · left
    refine ⟨C,?_,paid,eq ▸ h.total sz s a⟩
    intro A y
    obtain ⟨V,_,j⟩ := mem_biUnion.mp y
    exact (mem_powersetCard.mp (mem_sdiff.mp j).1).2
  right
  unfold Covers at paid
  push Not at paid
  obtain ⟨T,ts,miss⟩ := paid
  obtain ⟨t,n⟩ := mem_sdiff.mp ts
  have no : ∀ V ∈ Q, ¬ Touch V T := by
    intro V v hit
    obtain ⟨R,j,pr,ar,e,g⟩ := h.move sz hk i s a pq t n miss v hit
    exact g.not_ge (best R (mem_filter.mpr ⟨mem_powerset.mpr j,pr,ar,e.trans eq⟩))
  have ne : T ∉ Q := fun tq => no _ tq (self_touch T)
  exact ⟨insert T Q,insert_subset t s,pq.add no,by rw [card_insert_of_notMem ne,eq]⟩

/-- The switch theorem for a marked maximum packing. -/
theorem switch_cover (sz : Uniform (k+1) F) (hk : 0 < k)
    (maxP : MaximalSize F P) (h : Marking k F P b) :
    ∃ C : Family α, Uniform k C ∧ Covers (F \ P) C ∧ C.card ≤ k * P.card := by
  rcases h.phase sz hk maxP.1 maxP.2.1 with h'|⟨R,r,pq,e⟩
  · exact h'
  · have := maxP.2.2 R r pq
    omega

end Sauer.Switches
