import CG.Variance

/-! Finite Kirszbraun extension between real inner product spaces of
independent dimensions. Only the domain set needs to be finite. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace CG.Ext

variable {ι H G : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

private theorem direction {a d r : ℝ} (ha : a ≤ 0) (hr : 0 ≤ r)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → (1-t)*a - t*r + t*(1-t)*d ≤ a) : d ≤ r := by
  by_contra! he
  have hd : 0 < d := hr.trans_lt he
  let t := (d-r)/(2*d)
  have ht : 0 < t := div_pos (sub_pos.mpr he) (by positivity)
  have ht' : t ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < 2*d)).mpr (by linarith)
  have ht'' : t * (2*d) = d-r := div_mul_cancel₀ _ (by positivity)
  have hh : t * (d - r - t*d - a) ≤ 0 := by linarith [h t ht ht']
  exact (not_lt.mpr hh) (mul_pos ht (by linarith))

theorem one_point {p : ι → H} {q : ι → G}
    (hc : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) (x : H) :
    ∃ y : G, ∀ i, dist (q i) y ≤ dist (p i) x := by
  cases isEmpty_or_nonempty ι with
  | inl hem => exact ⟨0,fun i => isEmptyElim i⟩
  | inr hne =>
    obtain ⟨i₀⟩ := hne
    let r := fun i => dist (p i) x ^ 2
    obtain ⟨w, hw, hmax⟩ := (isCompact_stdSimplex ι).exists_isMaxOn
      ⟨_, single_mem_stdSimplex ℝ i₀⟩ (gain_continuous q r).continuousOn
    refine ⟨avg q w, fun i => ?_⟩
    rw [dist_comm (q i)]
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    apply direction (gain_nonpos hw hc x) (sq_nonneg _)
    intro t ht ht'
    have h := isMaxOn_iff.mp hmax _ (convex_stdSimplex ℝ ι hw
      (single_mem_stdSimplex ℝ i) (sub_nonneg.mpr ht') ht.le (sub_add_cancel _ _))
    rw [gain_mix] at h
    exact h

def Short (P : Finset H) (q : H → G) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, dist (q x) (q y) ≤ dist x y

theorem extend_insert {P : Finset H} {q : H → G} (h : Short P q) (x : H) :
    ∃ f : H → G, (∀ z ∈ P, f z = q z) ∧ Short (insert x P) f := by
  by_cases hx : x ∈ P
  · rw [insert_eq_of_mem hx]
    exact ⟨q,fun _ _ => rfl,h⟩
  obtain ⟨y,hy⟩ := one_point (p := fun i : P => (i : H))
    (q := fun i : P => q i) (fun i j => h _ i.2 _ j.2) x
  let f := Function.update q x y
  have hf : ∀ z ∈ P, f z = q z := fun z hz =>
    Function.update_of_ne (show z ≠ x from fun he => hx (he ▸ hz)) _ _
  have he : f x = y := Function.update_self x y q
  refine ⟨f,hf,?_⟩
  intro u hu v hv
  rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
  · simp
  · rw [he,hf _ hv,dist_comm,dist_comm _ v]
    exact hy ⟨_,hv⟩
  · rw [hf _ (by assumption),he]
    exact hy ⟨_,by assumption⟩
  · rw [hf _ hu,hf _ hv]
    exact h _ hu _ hv

theorem extend {P : Finset H} {q : H → G} (h : Short P q) (V : Finset H) :
    ∃ f : H → G, (∀ x ∈ P, f x = q x) ∧ Short (V ∪ P) f := by
  induction V using Finset.induction_on with
  | empty => rw [empty_union]; exact ⟨q,fun _ _ => rfl,h⟩
  | @insert x V _ ih =>
    obtain ⟨f,hf,hs⟩ := ih
    obtain ⟨g,hg,hs'⟩ := extend_insert hs x
    rw [insert_union]
    exact ⟨g,fun z hz => (hg z (mem_union_right _ hz)).trans (hf z hz),hs'⟩

end CG.Ext
