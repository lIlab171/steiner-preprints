import NP.Sharp

/-! N001(3) as asymptotic statements in the standard real powers. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST Filter Asymptotics
namespace NP

def remainder (n : ℕ) := rn n - C - C / (n:ℝ)
def unitError (n : ℕ) := (n:ℝ) ^ (-(4:ℝ)/3)
def scale (n : ℕ) := (n:ℝ) ^ ((2:ℝ)/3)

theorem scale_eq_sq (n : ℕ) : scale n = cube n ^ 2 := by
  rw [scale,cube,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem error_identity {n : ℕ} (hn : 0 < n) :
    ‖remainder n‖ = |excess n * cube n| * ‖unitError n‖ := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hx : 0 < cube n := by unfold cube; positivity
  have hu : unitError n = ((n:ℝ)*cube n)⁻¹ := by
    rw [unitError,show -(4:ℝ)/3 = -(1+1/3) by norm_num, Real.rpow_neg hn'.le,
      Real.rpow_add hn',Real.rpow_one,cube]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,← abs_mul,hu,← div_eq_mul_inv]
  congr 1
  rw [remainder,excess,eq_div_iff (mul_pos hn' hx).ne']
  field_simp
  ring

theorem order_upper : remainder =O[atTop] unitError := by
  apply IsBigO.of_bound 12
  filter_upwards [eventually_ge_atTop 512] with n hn
  rw [error_identity (by omega)]
  exact mul_le_mul_of_nonneg_right (asym_bound hn) (norm_nonneg _)

theorem order_sharp : ¬ remainder =o[atTop] unitError := by
  intro h
  obtain ⟨n,hn,hb,hv⟩ := (sharp_often.and_eventually
    ((h.bound (by norm_num : (0:ℝ) < 1/4000)).and (eventually_ge_atTop 1))).exists
  rw [error_identity (by omega)] at hb
  have hu : 0 < ‖unitError n‖ := by rw [Real.norm_eq_abs,unitError]; positivity
  have hh := le_of_mul_le_mul_right hb hu
  linarith only [hh,hn,le_abs_self (excess n * cube n)]

theorem duration_order :
    (fun m : ℕ => (duration m : ℝ)) =Θ[atTop ⊓ principal {m | Eligible m}] scale := by
  have he : ∀ᶠ m : ℕ in atTop ⊓ principal {m | Eligible m},
      cube m ^ 2 / 200 ≤ (duration m : ℝ) ∧ (duration m : ℝ) ≤ 200 * cube m ^ 2 := by
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 8000] with m hm
    exact duration_bounds hm
  constructor
  · apply IsBigO.of_bound 200
    filter_upwards [he] with m hm
    simpa only [Real.norm_eq_abs,scale_eq_sq,abs_of_nonneg (sq_nonneg (cube m)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (duration m))] using hm.2
  apply IsBigO.of_bound 200
  filter_upwards [he] with m hm
  simp only [Real.norm_eq_abs,scale_eq_sq,abs_of_nonneg (sq_nonneg (cube m)),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (duration m))]
  linarith only [hm.1]

#print axioms order_upper
#print axioms order_sharp
#print axioms duration_order
end NP
end
