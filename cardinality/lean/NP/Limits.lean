import NP.Continuity
import NP.Plateau

/-! Compactness after normalization, allowing collisions of labels. -/
noncomputable section
open scoped Classical Topology
open Finset CG CG.Pairing ST Filter
namespace NP
variable {d n t : ℕ} {P : Finset (Point d)} {x y : Point d} {c : ℝ}
  {ι : Type} [Fintype ι]

theorem pos_card (h : 0 < M P) : 2 ≤ P.card := by
  by_contra! hh
  have hc : Connects P ∅ := by
    intro a ha b hb
    rw [Finset.card_le_one.mp (show P.card ≤ 1 by omega) a ha b hb]
  have he := M_le (show Internal P ∅ by simp [Internal]) hc
  simp [cost] at he
  exact (not_lt.mpr he) h

theorem dist_le_mst (hx : x ∈ P) (hy : y ∈ P) : dist x y ≤ M P := by
  apply le_trans _ (S_le_M _)
  by_cases he : x = y
  · rw [he,dist_self]
    exact le_S fun _ _ => cost_nonneg _
  let V : Finset (Point d) := {x,y}
  have hc : V.card = 2 := by simp [V,he]
  have hd (u : Point d) (hu : u ∈ V) (v : Point d) (hv : v ∈ V) (hn : u ≠ v) :
      dist u v = dist x y := by
    simp only [V,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | contradiction | rfl | exact dist_comm ..
  have hm := equilateral_M (many_nonempty (by omega : 2 ≤ V.card)) hd
  have hs := equidistant_min (by decide) (show Eligible 2 from Or.inl ⟨1,rfl⟩) hc ⟨_,dist_pos.mpr he,hd⟩
  rw [div_eq_iff (M_pos (show 2 ≤ V.card by omega)).ne',
    exact_eligible (by decide) (show Eligible 2 from Or.inl ⟨1,rfl⟩),rate,Built.two.value,hm,hc] at hs
  norm_num at hs
  rw [← hs]
  have hv : V ⊆ P := insert_subset hx (singleton_subset_iff.mpr hy)
  apply le_S
  intro A hA
  exact S_le (fun a ha b hb => hA a (hv ha) b (hv hb))

theorem compact_normalized (p : ℕ → ι → Point d) (i : ι)
    (hz : ∀ m, p m i = 0) (hm : ∀ m, M (pts (p m)) = 1)
    (hs : Tendsto (fun m => S (pts (p m)) / M (pts (p m))) atTop (𝓝 c)) :
    ∃ (q : ι → Point d) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 q) ∧
      q i = 0 ∧ M (pts q) = 1 ∧ S (pts q) / M (pts q) = c := by
  letI : Nonempty ι := ⟨i⟩
  have hb (m : ℕ) : p m ∈ Metric.closedBall (0 : ι → Point d) 1 := by
    rw [Metric.mem_closedBall,dist_pi_le_iff zero_le_one]
    intro j
    have h := dist_le_mst (mem_pts (p m) j) (mem_pts (p m) i)
    rw [hz,hm] at h
    exact h
  obtain ⟨q,_,φ,hφ,hq⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have hM : M (pts q) = 1 := by
    apply tendsto_nhds_unique ((continuous_M.tendsto q).comp hq)
    simpa only [Function.comp_def,hm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  refine ⟨q,φ,hφ,hq,?_,hM,?_⟩
  · apply tendsto_nhds_unique (((continuous_apply i).tendsto q).comp hq)
    simpa only [Function.comp_def,hz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Point d)) atTop (𝓝 0))
  · have h₁ := (continuous_S.tendsto q).comp hq
    have h₂ := (continuous_M.tendsto q).comp hq
    exact tendsto_nhds_unique (h₁.div h₂ (by rw [hM]; norm_num)) (hs.comp hφ.tendsto_atTop)

theorem plateau_limit (hn : 2 ≤ n) (he : Eligible n) (hw : Window n t)
    (p : ℕ → Fin (n+t) → Point d) (i : Fin (n+t))
    (hz : ∀ m, p m i = 0) (hm : ∀ m, M (pts (p m)) = 1)
    (hs : Tendsto (fun m => S (pts (p m)) / M (pts (p m))) atTop (𝓝 (rn (n+t)))) :
    ∃ (q : Fin (n+t) → Point d) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 q) ∧
      q i = 0 ∧ M (pts q) = 1 ∧ (pts q).card = n ∧
      ∀ x ∈ pts q, ∀ y ∈ pts q, x ≠ y → dist x y = 1 / ((n:ℝ)-1) := by
  obtain ⟨q,φ,hφ,hq,hz',hM,hr⟩ := compact_normalized p i hz hm hs
  have h₂ := pos_card (P := pts q) (by rw [hM]; norm_num)
  obtain ⟨hc,a,ha,hd⟩ := limit_support hn he hw h₂ (by simpa using pts_card q) hr
  have h := equilateral_M (many_nonempty h₂) hd
  rw [hc,hM] at h
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨q,φ,hφ,hq,hz',hM,hc,?_⟩
  intro x hx y hy hne
  rw [hd _ hx _ hy hne,eq_div_iff (by linarith : (n:ℝ)-1 ≠ 0),mul_comm]
  exact h.symm

theorem one_pair (q : Fin (n+1) → Point d) (hc : (pts q).card = n) :
    ∃ i j, i ≠ j ∧ q i = q j ∧ ∀ k l, k ≠ l → q k = q l →
      (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  have h : ¬ Function.Injective q := by
    intro hi
    rw [pts_exact hi,Fintype.card_fin] at hc
    omega
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨i,j,he,hne⟩ := h
  have him : (univ.erase i).image q = pts q := by
    apply Subset.antisymm (image_mono q (erase_subset _ _))
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    by_cases hk : k = i
    · rw [hk,he]; exact mem_image_of_mem _ (mem_erase.mpr ⟨hne.symm,mem_univ _⟩)
    exact mem_image_of_mem _ (mem_erase.mpr ⟨hk,mem_univ _⟩)
  have hi : Set.InjOn q ↑(univ.erase i) := card_image_iff.mp (by rw [him,hc]; simp)
  have hu (k l : Fin (n+1)) (hk : k ≠ i) (hl : l ≠ i) (he' : q k = q l) : k = l :=
    hi (by simp [hk]) (by simp [hl]) he'
  refine ⟨i,j,hne,he,?_⟩
  intro k l hkl hq
  by_cases hk : k = i
  · subst k; exact Or.inl ⟨rfl,hu l j (Ne.symm hkl) hne.symm (hq.symm.trans he)⟩
  by_cases hl : l = i
  · subst l; exact Or.inr ⟨hu k j hk hne.symm (hq.trans he),rfl⟩
  exact (hkl (hu k l hk hl hq)).elim

#print axioms plateau_limit
#print axioms one_pair
end NP
end
