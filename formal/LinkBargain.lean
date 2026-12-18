import LinkOwners

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

open Small
noncomputable section
open Classical
variable {k : ℕ} {F C S M X Y : Family α} {U T V : Finset α}

def Price (k : ℕ) (X : Family α) (c : ℕ) :=
  ∃ B, Uniform k B ∧ Covers X B ∧ B.card ≤ c

theorem Price.buy {i j : ℕ} (a : Price k X i) (b : Price k Y j) :
    Price k (X ∪ Y) (i+j) := by
  obtain ⟨B,hb,cb,pb⟩ := a
  obtain ⟨D,hd,cd,pd⟩ := b
  refine ⟨B ∪ D,?_,?_,(card_union_le _ _).trans (Nat.add_le_add pb pd)⟩
  · intro U u
    exact (mem_union.mp u).elim (hb U) (hd U)
  · intro U u
    rcases mem_union.mp u with m|m
    · obtain ⟨A,r,p⟩ := cb U m
      exact ⟨A,mem_union_left _ r,p⟩
    · obtain ⟨A,r,p⟩ := cd U m
      exact ⟨A,mem_union_right _ r,p⟩

omit [DecidableEq α] in
theorem Price.le {i j : ℕ} (a : Price k X i) (e : i ≤ j) :
    Price k X j := by
  obtain ⟨B,h,c,p⟩ := a
  exact ⟨B,h,c,p.trans e⟩

theorem individual (sz : Uniform (k+1) X) : Price k X X.card := by
  have t : ∀ U ∈ X, ∃ A : Finset α, A.card = k ∧ A ⊆ U := by
    intro U u
    obtain ⟨A,e,p,_⟩ := (self_touch U).common (sz U u)
    exact ⟨A,e,p⟩
  choose! a ha using t
  refine ⟨X.image a,?_,?_,card_image_le⟩
  · intro A h
    obtain ⟨U,u,rfl⟩ := mem_image.mp h
    exact (ha U u).1
  · intro U u
    exact ⟨_,mem_image_of_mem a u,(ha U u).2⟩

theorem discount (sz : Uniform (k+1) X) (n : ¬Packed X) : Price k X (X.card-1) := by
  unfold Packed at n
  push Not at n
  obtain ⟨U,u,V,v,c,e⟩ := n
  obtain ⟨A,g,i,j⟩ := c.common (sz U u)
  have pay : Price k {U,V} 1 := by
    refine ⟨{A},by simpa [Uniform] using g,?_,by simp⟩
    intro Z z
    refine ⟨A,mem_singleton_self _,?_⟩
    rcases mem_insert.mp z with rfl|z'
    · exact i
    · rw [mem_singleton.mp z']
      exact j
  have sub : ({U,V} : Family α) ⊆ X := insert_subset u (singleton_subset_iff.mpr v)
  have d : Uniform (k+1) (X \ {U,V}) := fun W w => sz W (mem_sdiff.mp w).1
  have h := pay.buy (individual d)
  rw [union_sdiff_of_subset sub] at h
  have l := card_sdiff_add_card_eq_card sub
  rw [card_insert_of_notMem (by simpa using e),card_singleton] at l
  exact h.le (by omega)

theorem sparse_price (sz : Uniform (k+1) F) (maxM : MaximalSize F M)
    (s : S ⊆ F) (d : Sparse M S) : Price k S (owners M S).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases b : S.card ≤ (owners M S).card
    · exact (individual (fun T t => sz T (s t))).le b
    obtain ⟨X,x,h⟩ := smallest (lt_of_not_ge b)
    have n : ¬ Packed X := fun p => h.miss.not_ge (enough maxM (x.trans s) p)
    have nx : X.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt h.miss)
    have c := discount (fun T t => sz T (s (x t))) n
    obtain ⟨T,t⟩ := nx
    have q : S \ X ⊂ S := ⟨sdiff_subset,fun b' => (mem_sdiff.mp (b' (x t))).2 t⟩
    have rest := ih _ q (sdiff_subset.trans s) (fun U u V v a W w f Z z =>
      d U u V (mem_sdiff.mp v).1 a W (mem_sdiff.mp w).1 f Z (mem_sdiff.mp z).1)
    have join := (c.le (h.step t).1).buy rest
    rw [union_sdiff_of_subset x] at join
    apply join.le
    rw [← card_union_of_disjoint (h.separate x d)]
    exact card_le_card (union_subset (mono x) (mono sdiff_subset))

end

end Sauer.Switches
