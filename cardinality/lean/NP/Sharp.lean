import NP.Duration

/-! A family of intervals where the rescaled remainder stays strictly positive. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST Filter
namespace NP
variable {m n t : ℕ}

def width (m : ℕ) := ⌊cube m ^ 2 / 100⌋₊

theorem width_lower (hm : 8000 ≤ m) : cube m ^ 2 / 200 ≤ (width m : ℝ) := by
  have hx := cube_mono (by norm_num : (0:ℝ) ≤ 20)
    (n := m) (by norm_num; exact_mod_cast hm)
  unfold width
  nlinarith [Nat.lt_floor_add_one (cube m ^ 2 / 100)]

theorem width_window (hm : 2 ≤ m) : Window m (width m) := by
  have hx := cube_nonneg m
  have hu : (width m : ℝ) ≤ cube m ^ 2 / 100 := Nat.floor_le (by positivity)
  have hv : Real.sqrt (width m) ≤ cube m / 10 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [hu]⟩
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hh := mul_le_mul hu hv (Real.sqrt_nonneg _) (by positivity)
  unfold Window
  linarith only [hh,cube_eq m,hm']

theorem duration_bounds (hm : 8000 ≤ m) (he : Eligible m) :
    cube m ^ 2 / 200 ≤ (duration m : ℝ) ∧ (duration m : ℝ) ≤ 200 * cube m ^ 2 := by
  have h₂ : 2 ≤ m := by omega
  exact ⟨(width_lower hm).trans (Nat.cast_le.mpr
    (le_duration h₂ (plateau h₂ he (width_window h₂)))),duration_upper (by omega)⟩

theorem small_negative (hm : 10^24 ≤ m) :
    -(1/10000) ≤ excess m * cube m := by
  have hx := cube_nonneg m
  have hh := cube_mono (by norm_num : (0:ℝ) ≤ 10^8)
    (n := m) (by exact_mod_cast (show ((10:ℕ)^8)^3 ≤ m by rw [← pow_mul]; exact hm))
  have hv : 10000 * cube m ≤ Real.sqrt m := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg m)).mpr
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (cube m)),cube_eq m]
  rcases le_total (excess m) 0 with h|h
  · linarith only [mul_le_mul_of_nonpos_left hv h,(excess_lower (by omega : 2 ≤ m)).2]
  linarith only [mul_nonneg h hx]

theorem sharp_width (hm : 10^24 ≤ m) (he : Eligible m) :
    1 / 2000 ≤ excess (m+width m) * cube (m+width m) := by
  have h₂ : 2 ≤ m := by omega
  have hx := cube_nonneg m
  have hm' : 0 < (m:ℝ) := by positivity
  have ht : (m:ℝ) / 200 ≤ (width m : ℝ) * cube m := by
    linarith only [mul_le_mul_of_nonneg_right (width_lower (by omega : 8000 ≤ m)) hx,cube_eq m]
  have hu := mul_le_mul ht (excess_lower h₂).1 (by norm_num)
    (mul_nonneg (Nat.cast_nonneg _) hx)
  have hv : 0.00075 ≤ (width m : ℝ) * (rn m - C) * cube m := by
    apply le_of_mul_le_mul_right _ hm'
    linarith only [hu]
  have hw : 1 / 2000 ≤ excess (m+width m) * cube m := by
    have hl := small_negative hm
    unfold excess at hl ⊢
    rw [plateau h₂ he (width_window h₂),Nat.cast_add]
    linarith only [hv,hl]
  apply hw.trans
  exact mul_le_mul_of_nonneg_left (cube_le (Nat.le_add_right _ _))
    (pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hw) hx).le

theorem sharp_often : ∃ᶠ n : ℕ in atTop, 1 / 2000 ≤ excess n * cube n := by
  rw [frequently_atTop]
  intro a
  let j := a+10^24
  have hm : j < 2^j := Nat.lt_two_pow_self
  have hl : 10^24 ≤ 2^j := le_trans (Nat.le_add_left _ _) hm.le
  exact ⟨_,(Nat.le_add_right a _).trans (hm.le.trans (Nat.le_add_right _ _)),
    sharp_width hl (Or.inl ⟨j,rfl⟩)⟩

#print axioms duration_bounds
#print axioms sharp_often
end NP
end
