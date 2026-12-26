import NP.Separation

/-! All minimizers on the two families, without normalizing the side. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST
namespace NP
variable {d n : ℕ} {P : Finset (Point d)} {a : ℝ}

theorem cost_scale (ha : 0 < a) (T : Finset (Edge d)) :
    cost (T.image (Prod.map (a • ·) (a • ·))) ≤ a * cost T := by
  unfold cost
  rw [mul_sum]
  apply (sum_image_le_of_nonneg (fun _ _ => dist_nonneg)).trans
  apply le_of_eq
  exact sum_congr rfl fun e _ => scale_dist ha.le e.1 e.2

theorem equidistant_min (hn : 2 ≤ n) (he : Eligible n) (hc : P.card = n)
    (h : Equidistant P) : S P / M P = rn n := by
  obtain ⟨a,ha,hd⟩ := h
  let f (x : Point d) := a⁻¹ • x
  have hu : UnitSimplex n (P.image f) := by
    constructor
    · rw [card_image_of_injective _ (smul_right_injective _ (inv_ne_zero ha.ne')),hc]
    intro x hx y hy hh
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    rw [show dist (f p) (f q) = a⁻¹ * dist p q from scale_dist (inv_pos.mpr ha).le p q,
      hd _ hp _ hq (fun h' => hh (congrArg f h')),inv_mul_cancel₀ ha.ne']
  obtain ⟨_,hL⟩ := Built.eligible hn he
  obtain ⟨T,hT,hcost⟩ := hL.witness hu
  have hz := map_network (a • ·) hT
  have hid : (a • ·) ∘ f = id := by
    ext x
    simp [f,smul_smul,ha.ne']
  rw [image_image,hid,image_id] at hz
  apply le_antisymm _ (rn_le hn hc)
  rw [div_le_iff₀ (M_pos (show 2 ≤ P.card by omega))]
  apply (S_le hz).trans
  apply (cost_scale ha T).trans
  rw [hcost,← hL.value,exact_eligible hn he,
    equilateral_M (many_nonempty (by omega)) hd,hc]
  exact le_of_eq (by rw [← rate_mul hn]; ring)

theorem min_iff (hn : 2 ≤ n) (he : Eligible n) (hc : P.card = n) :
    S P / M P = rn n ↔ Equidistant P :=
  ⟨unique_min hn he hc,equidistant_min hn he hc⟩

theorem dyadic_min {j : ℕ} (hj : 1 ≤ j) :
    rn (2^j) = (C * (2:ℝ)^j - (2*C-1) * Real.sqrt (2 / (2:ℝ)^j)) / ((2:ℝ)^j-1) := by
  have h := Built.dyadic j hj
  rw [exact_eligible h.design.card (Or.inl ⟨j,rfl⟩),rate,h.value,saving]
  push_cast
  rfl

theorem triple_min (j : ℕ) :
    rn (3*2^j) = (C * (3*(2:ℝ)^j) - (3*C-Real.sqrt 3) *
      Real.sqrt (3 / (3*(2:ℝ)^j))) / (3*(2:ℝ)^j-1) := by
  have h := Built.triple j
  rw [exact_eligible h.design.card (Or.inr ⟨j,rfl⟩),rate,h.value,reciprocal]
  push_cast
  rw [show (3:ℝ) / (3*2^j) = 1/2^j by field_simp,Real.sqrt_div (by norm_num),Real.sqrt_one]
  ring

#print axioms min_iff
#print axioms dyadic_min
#print axioms triple_min
end NP
end
