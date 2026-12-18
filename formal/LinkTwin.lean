import LinkReserve

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

open Small
noncomputable section
open Classical
variable {k : ℕ} {F C S M X Y : Family α} {U T V : Finset α}

/-- A stronger intermediate form. The incidence condition is imposed
    on the rows not already paid for. -/
theorem sparse_conclusion (sz : Uniform (k+1) F) (hk : 2 ≤ k)
    (maxM : MaximalSize F M) (s : Uniform k C) (c : C.card ≤ M.card * (k-1))
    (d : Sparse M (unpaid F C)) : Desired F M k := by
  have within : unpaid F C ⊆ F := filter_subset _ _
  obtain ⟨B,h,p,z⟩ := sparse_price sz maxM within d
  have b := z.trans (card_le_card (show owners M (unpaid F C) ⊆ M from filter_subset _ _))
  refine ⟨C ∪ B,?_,?_,?_⟩
  · intro U u
    exact (mem_union.mp u).elim (s U) (h U)
  · intro T t
    by_cases q : ∃ A ∈ C, A ⊆ T
    · obtain ⟨A,a,e⟩ := q
      exact ⟨_,mem_union_left _ a,e⟩
    · obtain ⟨A,a,e⟩ := p _ (mem_filter.mpr ⟨t,q⟩)
      exact ⟨_,mem_union_right _ a,e⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add c b).trans ?_)
    rw [← Nat.mul_succ,show (k-1).succ = k by omega,Nat.mul_comm]

/-- Two low-degree faces on each row of a single maximum packing. -/
theorem twin_cover (sz : Uniform (k+1) F) (hk : 2 ≤ k) (maxM : MaximalSize F M)
    (light : ∀ U ∈ M, ∃ B D, Twin k F U B D) : Desired F M k := by
  choose! b d h using light
  let L := fun U => spare k U (b U) (d U)
  let C := M.biUnion L
  have s : Uniform k C := by
    intro A a
    obtain ⟨_,_,p⟩ := mem_biUnion.mp a
    exact (mem_powersetCard.mp (mem_of_mem_erase (mem_of_mem_erase p))).2
  have c : C.card ≤ M.card * (k-1) := by
    apply card_biUnion_le.trans
    have e : (∑ U ∈ M, (L U).card) = ∑ _U ∈ M, (k-1) :=
      sum_congr rfl fun U u => (h U u).count (sz U (maxM.1 u))
    rw [e]
    simp
  apply sparse_conclusion sz hk maxM s c
  apply sparse_of_twin sz hk maxM.1
  intro U u
  exact ⟨b U,d U,h U u,fun _ x => mem_biUnion.mpr ⟨U,u,x⟩⟩

end

end Sauer.Switches
