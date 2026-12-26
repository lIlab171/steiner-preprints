import ST

/-! Simultaneous splitting. The ambient space grows by one orthogonal
coordinate per split. No symmetry of the input factor is required. -/
noncomputable section
open scoped Classical
open Finset CG CG.Tree CG.Pairing ST
namespace NP

variable {ι κ ν : Type}
theorem graft_id (u : CG.Tree ι) : graft leaf u = u := by
  induction u <;> simp [graft, *]

theorem graft_comp (f : ι → CG.Tree κ) (g : κ → CG.Tree ν) (u : CG.Tree ι) :
    graft (fun i => graft g (f i)) u = graft g (graft f u) := by
  induction u <;> simp [graft, *]

open ST.Split in
theorem split_work [Fintype ι] (i : ι) (F : ι → ι → ℝ) :
    ρ * tr (lifted i F) = ρ * tr F + (R - (1-ρ)*(ρ*F i i)) := by
  let f (x : Option ι) := ρ * lifted i F x x
  have hi : f none + f (some i) = ρ*(ρ*F i i) + R := by
    simp only [f,lifted,extend,weight,parent,Option.getD_some,Option.getD_none,if_true,
      sign,atom_self]
    linear_combination (2*R)*rho_sq
  have he : ∑ k ∈ univ.erase i, f (some k) = ∑ k ∈ univ.erase i, ρ * F k k := by
    apply sum_congr rfl
    intro k hk
    simp [f,lifted,extend,weight,parent,(mem_erase.mp hk).1]
  rw [tr,tr,mul_sum,mul_sum]
  change ∑ k, f k = _
  rw [Fintype.sum_option,← sum_erase_add _ (fun k => f (some k)) (mem_univ i),
    ← sum_erase_add _ (fun k => ρ * F k k) (mem_univ i),he]
  linear_combination hi

def Pattern (s : Finset ι) (f : ι → CG.Tree κ) : Prop :=
  (∀ i ∈ s, ∃ x y, f i = fork (leaf x) (leaf y)) ∧
  (∀ i ∉ s, ∃ x, f i = leaf x)

theorem many [Fintype ι] {u v : CG.Tree ι} {F : ι → ι → ℝ}
    (hf : Full u v) (hs : Square (gram u v) F) (s : Finset ι) :
    ∃ (κ : Type) (_ : Fintype κ) (f : ι → CG.Tree κ) (G : κ → κ → ℝ),
      Fintype.card κ = Fintype.card ι + s.card ∧
      Full (graft f u) (graft f v) ∧ Square (gram (graft f u) (graft f v)) G ∧
      ρ * tr G = ρ * tr F + ∑ i ∈ s, (R - (1-ρ)*(ρ*F i i)) ∧
      (∀ i ∈ s, ∃ x y, f i = fork (leaf x) (leaf y)) ∧
      (∀ i ∉ s, ∃ k, f i = leaf k ∧ G k k = F i i ∧
        ∀ j, j ≠ i → k ∉ (f j).tips) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨ι,inferInstance,leaf,F,by simp,by simpa [graft_id] using hf,
      by simpa [graft_id] using hs,by simp,by simp,?_⟩
    intro i _
    exact ⟨i,rfl,rfl,fun j h => by simp [Ne.symm h]⟩
  | @insert i s hi ih =>
    obtain ⟨κ,inst,f,G,hc,ht,hg,hw,hp,hl⟩ := ih
    obtain ⟨k,hk,hd,hn⟩ := hl i hi
    refine ⟨Option κ,inferInstance,fun j => graft (oneSplit k) (f j),
      Split.lifted k G,?_,?_,?_,?_,?_,?_⟩
    · rw [Fintype.card_option,card_insert_of_not_mem hi,hc,add_assoc]
    · rw [graft_comp,graft_comp]
      exact ht.split k
    · rw [graft_comp,graft_comp]
      exact Split.square k ht hg
    · rw [split_work,hd,hw,sum_insert hi]
      ring
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact ⟨some k,none,by simp [hk,graft,oneSplit]⟩
      · obtain ⟨x,y,he⟩ := hp j h
        have hn' := hn j (by rintro rfl; contradiction)
        simp [he] at hn'
        exact ⟨some x,some y,by simp [he,graft,oneSplit,Ne.symm hn'.1,Ne.symm hn'.2]⟩
    · intro j hj
      simp only [mem_insert,not_or] at hj
      obtain ⟨l,he,hd',ha⟩ := hl j hj.2
      have hne : l ≠ k := by
        have hb := hn j hj.1
        exact Ne.symm (by simpa [he] using hb)
      refine ⟨some l,by simp [he,graft,oneSplit,hne],?_,?_⟩
      · simp [Split.lifted,Split.weight,Split.parent,Split.extend,hne,hd']
      · intro p hpl hh
        obtain ⟨t,ht',htl⟩ := (Graft.mem _ _ _).mp hh
        have hlt : l = t := by
          by_cases ht : t = k <;> simpa [oneSplit,ht] using htl
        exact ha p hpl (hlt.symm ▸ ht')

#print axioms many
end NP
end
