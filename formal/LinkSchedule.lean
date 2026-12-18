import LinkPrices

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

open Small
variable {r k : ℕ} {F H P C : Family α} {A U V T : Finset α}

/-- Reinsert the whole core at once. The exceptional set is the original P. -/
theorem combine (sz : Uniform (r+1) F) (e : A.card + k = r)
    (n : A.Nonempty) (j : P ⊆ core A F) (p : Packed P)
    (s : Uniform k C) (cov : Covers (core A F \ P) C) (cost : C.card ≤ k * P.card)
    (remains : Paid r (unpaid F (payments A P C))) : Paid r F := by
  obtain ⟨N,ns,pn,B,bs,bc,bn⟩ := remains
  obtain ⟨pm,eq⟩ := lift_pack j p
  have within : N ⊆ F := fun _ x => (mem_filter.mp (ns x)).1
  apply pack_glue (lift_sub j) within ((untouched n cov).mono Subset.rfl ns) pm pn
  let L := payments A P C
  refine ⟨L ∪ B,?_,?_,?_⟩
  · intro X x
    exact (mem_union.mp x).elim (payment_size sz e j s X) (bs X)
  · intro T t
    by_cases h : ∃ X ∈ L, X ⊆ T
    · obtain ⟨X,x,z⟩ := h
      exact ⟨X,mem_union_left _ x,z⟩
    · obtain ⟨X,x,z⟩ := bc _ (mem_filter.mpr ⟨t,h⟩)
      exact ⟨X,mem_union_right _ x,z⟩
  · rw [eq,Nat.mul_add]
    exact (card_union_le _ _).trans (Nat.add_le_add (payment_cost e cost) bn)

/-- Finite deletion schedule using the pressure test, written with
    integer capacities after clearing denominators. -/
inductive Schedule (r : ℕ) : Family α → Prop
  | empty : Schedule r ∅
  | step {H : Family α} {A : Finset α} {k D : ℕ} {w : Finset α → Finset α → ℕ}
      (n : A.Nonempty) (pos : 0 < k) (e : A.card + k = r)
      (load : Load k (core A H) D w)
      (tail : Schedule r (H.filter (fun T => ¬ A ⊆ T))) : Schedule r H

/-- Deleting all paid members may shorten the original schedule. -/
theorem Schedule.pay (q : Schedule r H) (sz : Uniform (r+1) H)
    (sub : F ⊆ H) : Paid r F := by
  induction q generalizing F with
  | empty =>
    have : F = ∅ := Subset.antisymm sub (empty_subset _)
    subst F
    exact ⟨∅,Subset.rfl,by simp [Packed],∅,by simp [Uniform],by simp [Covers],by simp⟩
  | @step H A k D w n pos e load _ ih =>
    obtain ⟨P,mp⟩ := pack_exists (core A F)
    obtain ⟨b,hb⟩ := load.hereditary (core_size sz e) (core_mono sub) mp.1 mp.2.1
    have uf : Uniform (r+1) F := fun T t => sz T (sub t)
    obtain ⟨B,bs,bc,bn⟩ := switch_cover (core_size uf e) pos mp hb
    apply combine uf e n mp.1 mp.2.1 bs bc bn
    apply ih (fun T t => sz T (mem_filter.mp t).1)
    exact fun T t => mem_filter.mpr ⟨sub (mem_filter.mp t).1,miss_core n bc t⟩

theorem schedule_cover (q : Schedule r H) (sz : Uniform (r+1) H) :
    ∃ M ⊆ H, Packed M ∧ ∃ B, Uniform r B ∧ Covers H B ∧ B.card ≤ r * M.card :=
  q.pay sz Subset.rfl

end Sauer.Switches
