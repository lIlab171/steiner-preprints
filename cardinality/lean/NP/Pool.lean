import ST

/-! Finiteness is needed before taking the infimum over network costs. -/
noncomputable section
open scoped Classical
open Finset CG CG.Tree ST
namespace NP
variable {α : Type} {d : ℕ} {P : Finset (Point d)} {a : ℝ}

def pool (V : Finset α) : ℕ → Finset (CG.Tree α)
  | 0 => ∅
  | m+1 => V.image leaf ∪ (pool V m ×ˢ pool V m).image (fun p => fork p.1 p.2)

theorem contains (V : Finset α) {n : ℕ} {u : CG.Tree α}
    (hs : u.tips ⊆ V) (hn : u.num ≤ n) : u ∈ pool V n := by
  induction n generalizing u with
  | zero => have := num_pos u; omega
  | succ m ih =>
    rw [pool]
    cases u with
    | leaf x =>
      exact mem_union_left _ (mem_image_of_mem _ (singleton_subset_iff.mp hs))
    | fork u v =>
      have hu := num_pos u
      have hv := num_pos v
      rw [num] at hn
      rw [tips,union_subset_iff] at hs
      exact mem_union_right _ (mem_image.mpr ⟨(u,v),mem_product.mpr
        ⟨ih (u := u) hs.1 (by omega),ih (u := v) hs.2 (by omega)⟩,rfl⟩)

theorem finite_gap (s : Finset α) (F : α → ℝ → Prop)
    (h : ∀ i ∈ s, ∃ b, a < b ∧ ∀ c, F i c → b ≤ c) :
    ∃ b, a < b ∧ ∀ i ∈ s, ∀ c, F i c → b ≤ c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨a+1,by linarith,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨b,hb,hi⟩ := h i (mem_insert_self _ _)
    obtain ⟨r,hr,hs⟩ := ih fun k hk => h k (mem_insert_of_mem hk)
    refine ⟨min b r,lt_min hb hr,?_⟩
    intro k hk c hc
    rcases mem_insert.mp hk with rfl|hk'
    · exact (min_le_left ..).trans (hi c hc)
    exact (min_le_right ..).trans (hs k hk' c hc)

theorem strict_inf (hn : 2 ≤ P.card)
    (h : ∀ (u v : CG.Tree (Point d)), (fork u v).tips = P →
      ∃ b, a < b ∧ ∀ c, Realized P u v c → b ≤ c) :
    a < S P := by
  letI : DecidableEq (Point d) := fun _ _ => Classical.propDecidable _
  let s := pool P P.card
  obtain ⟨b,hb,h'⟩ := finite_gap (a := a) (s ×ˢ s)
    (fun p c => Realized P p.1 p.2 c) (by
      intro p _
      by_cases he : (fork p.1 p.2).tips = P
      · exact h p.1 p.2 he
      exact ⟨a+1,by linarith,fun _ hr => (he hr.all).elim⟩)
  apply hb.trans_le
  apply (lower_iff hn).mpr
  intro u v c hr
  have hu := unique_iff.mp hr.unique
  rw [hr.all,num] at hu
  have hall : u.tips ⊆ P ∧ v.tips ⊆ P :=
    union_subset_iff.mp (subset_of_eq hr.all)
  exact h' (u,v) (mem_product.mpr ⟨contains (u := u) P hall.1 (by omega),
    contains (u := v) P hall.2 (by omega)⟩) c hr

#print axioms strict_inf
end NP
end
