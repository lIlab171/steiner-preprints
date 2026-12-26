import NP.Optimum

/-! In an optimizer of least cardinality in its dimension, a terminal
cannot separate two nontrivial parts of a shortest network. -/
noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d n : ℕ} {P Q U : Finset (Point d)} {x : Point d}
  {T A B : Finset (Edge d)}

theorem mst_merge (hx : x ∈ Q) (hy : x ∈ U) : M (Q ∪ U) ≤ M Q + M U := by
  obtain ⟨A,hA⟩ := exists_mst Q
  obtain ⟨B,hB⟩ := exists_mst U
  obtain ⟨ia,ha,ca⟩ := hA.opt ⟨x,hx⟩
  obtain ⟨ib,hb,cb⟩ := hB.opt ⟨x,hy⟩
  rw [← ca,← cb]
  refine (M_le ?_ ?_).trans (cost_union A B)
  · intro e he
    rcases mem_union.mp he with h|h
    · exact ⟨mem_union_left _ (ia e h).1,mem_union_left _ (ia e h).2⟩
    exact ⟨mem_union_right _ (ib e h).1,mem_union_right _ (ib e h).2⟩
  apply Net.connects_of_root (r := x)
  intro y h
  rcases mem_union.mp h with h|h
  · exact (ha x hx y h).mono (Net.graph_mono subset_union_left)
  exact (hb x hy y h).mono (Net.graph_mono subset_union_right)

theorem no_split (hp : MinimalAt P n) (hx : x ∈ Q) (hy : x ∈ U)
    (he : P = Q ∪ U) (ha : Connects Q A) (hb : Connects U B)
    (hc : cost A + cost B = S P) (ha' : 0 < cost A) (hb' : 0 < cost B) : False := by
  obtain ⟨h₂,hc',hr,hs⟩ := hp
  have hq : Q ⊂ P := by
    refine ⟨he ▸ subset_union_left,fun hh => ?_⟩
    have hh' := S_le (P := P) (E := A) (fun i hi j hj => ha i (hh hi) j (hh hj))
    linarith only [hh',hc,hb']
  have hu : U ⊂ P := by
    refine ⟨he ▸ subset_union_right,fun hh => ?_⟩
    have hh' := S_le (P := P) (E := B) (fun i hi j hj => hb i (hh hi) j (hh hj))
    linarith only [hh',hc,ha']
  have hQ : 2 ≤ Q.card := by
    by_contra! h
    apply hu.2
    rw [he,union_subset_iff]
    exact ⟨fun i hi => (card_le_one.mp (by omega : Q.card ≤ 1) i hi x hx).symm ▸ hy,subset_rfl⟩
  have hU : 2 ≤ U.card := by
    by_contra! h
    apply hq.2
    rw [he,union_subset_iff]
    exact ⟨subset_rfl,fun i hi => (card_le_one.mp (by omega : U.card ≤ 1) i hi x hy).symm ▸ hx⟩
  have h₁ := (lt_div_iff₀ (M_pos hQ)).mp (hs Q hQ (card_lt_card hq))
  have h₃ := (lt_div_iff₀ (M_pos hU)).mp (hs U hU (card_lt_card hu))
  have h₄ : M P ≤ M Q + M U := he ▸ mst_merge hx hy
  have h₅ := mul_le_mul_of_nonneg_left h₄ (C_pos.le.trans (C_le_rn (show 2 ≤ n by omega)))
  rw [div_eq_iff (M_pos h₂).ne'] at hr
  linarith only [h₁,h₃,h₅,hr,hc,S_le ha,S_le hb]

theorem map_inside (f : Point d → Point d) (hc : Connects P T) (hq : Q ⊆ P)
    (he : ∀ x ∈ Q, f x = x)
    (ha : ∀ e ∈ T, (f e.1,f e.2) ∈ A ∨ f e.1 = f e.2) : Connects Q A := by
  apply spans_iff_conn.mp
  intro x hx y hy
  have h := (spans_iff_conn.mpr hc x (hq hx) y (hq hy)).lift (g := id) (T := A) f
  rw [← he x hx,← he y hy]
  apply h
  intro e he'
  rcases ha e he' with h|h
  · exact direct (f := id) h
  simp only [id,h]
  exact J.refl _ _ _

theorem cut_terminal (hp : MinimalAt P n) (hx : x ∈ P) (hc : Connects P T)
    (ht : cost T = S P) (R : Point d → Prop) [DecidablePred R] (hr : ¬R x)
    (hcross : ∀ e ∈ T, ¬ (R e.1 ↔ R e.2) → e.1 = x ∨ e.2 = x)
    (ha : 0 < cost (T.filter fun e => R e.1 ∨ R e.2))
    (hb : 0 < cost (T.filter fun e => ¬(R e.1 ∨ R e.2))) : False := by
  let Q := insert x (P.filter R)
  let U := P.filter fun z => ¬R z
  have he : P = Q ∪ U := by
    ext z
    by_cases hz : z = x
    · simp [hz,Q,hx]
    by_cases h : R z <;> simp [Q,U,h,hz]
  apply no_split hp (mem_insert_self x (P.filter R)) (mem_filter.mpr ⟨hx,hr⟩) he _ _ _ ha hb
  · apply map_inside (fun z => if R z then z else x) hc (insert_subset hx (filter_subset _ _))
    · intro z hz
      rcases mem_insert.mp hz with rfl|h
      · simp
      simp [(mem_filter.mp h).2]
    intro e h
    by_cases h₁ : R e.1 <;> by_cases h₂ : R e.2
    · simp [h₁,h₂,h]
    · have hh := (hcross e h (by simp [h₁,h₂])).resolve_left (by rintro he'; exact hr (he' ▸ h₁))
      simp [h₁,h₂,← hh,h]
    · have hh := (hcross e h (by simp [h₁,h₂])).resolve_right (by rintro he'; exact hr (he' ▸ h₂))
      simp [h₁,h₂,← hh,h]
    simp [h₁,h₂]
  · apply map_inside (fun z => if R z then x else z) hc (filter_subset _ _)
    · intro z hz
      simp [(mem_filter.mp hz).2]
    intro e h
    by_cases h₁ : R e.1 <;> by_cases h₂ : R e.2
    · simp [h₁,h₂]
    · have hh := (hcross e h (by simp [h₁,h₂])).resolve_left (by rintro he'; exact hr (he' ▸ h₁))
      simp [h₁,h₂,hh]
    · have hh := (hcross e h (by simp [h₁,h₂])).resolve_right (by rintro he'; exact hr (he' ▸ h₂))
      simp [h₁,h₂,hh]
    simp [h₁,h₂,h]
  unfold cost
  rw [sum_filter_add_sum_filter_not]
  exact ht

#print axioms cut_terminal
end NP
end
