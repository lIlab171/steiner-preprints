import NP.Odd

/-! Descent by simultaneous division by two, without selecting a valuation. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST
namespace NP
variable {n t : ℕ}

theorem gain (hn : 2 ≤ n) (he : Eligible n) : ∀ t : ℕ, 0 < t → 6*t < n →
    E n + C*t + 0.0014 / Real.sqrt t < E (n+t) := by
  refine grow (P := fun m => ∀ t : ℕ, 0 < t → 6*t < m →
    E m + C*t + 0.0014 / Real.sqrt t < E (m+t)) (by omega) (by omega) ?_ hn he
  intro m hm hel ih k hk hkm
  rcases Nat.even_or_odd k with h|h
  · obtain ⟨j,rfl⟩ := h
    have hj : 0 < j := by omega
    have hj' : 6*j < m := by omega
    have hh := mul_lt_mul_of_pos_left (ih j hj hj') rho_pos
    rw [show 2*m + (j+j) = 2*(m+j) by omega,E_double hm,E_double (n := m+j) (by omega)]
    have heq : 0.0014 / Real.sqrt ((j:ℝ)+j) = ρ * (0.0014 / Real.sqrt j) := by
      rw [← two_mul,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      have he' := reciprocal 1
      rw [pow_one,pow_one] at he'
      rw [he']
      ring
    push_cast
    rw [heq]
    linarith only [hh,congrArg (fun x : ℝ => (j:ℝ)*x) ST.balance]
  · have hu : 1 ≤ Real.sqrt k := by
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      simpa using Real.sqrt_le_sqrt hk'
    apply lt_of_le_of_lt _ (odd_gain hm hel (by omega) h)
    exact add_le_add_left (div_le_self (show (0:ℝ) ≤ 0.0014 by norm_num) hu) _

/-- Equivalent to t ≤ ((n-1)/480)^(2/3) for nonnegative integral t and n ≥ 1. -/
def Window (n t : ℕ) := 480 * (t:ℝ) * Real.sqrt t ≤ (n:ℝ)-1

theorem window_sq (hn : 1 ≤ n) :
    Window n t ↔ 480^2 * t^3 ≤ (n-1)^2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h : (480 * (t:ℝ) * Real.sqrt t)^2 = 480^2 * (t:ℝ)^3 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  unfold Window
  rw [← sq_le_sq₀ (by positivity) (sub_nonneg.mpr hn'),h]
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub hn]
  exact_mod_cast Iff.rfl

theorem Window.mono {j : ℕ} (hw : Window n t) (hj : j ≤ t) : Window n j :=
  le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by norm_num))
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hj)) (by positivity) (by positivity)) hw

theorem Window.small (hw : Window n t) (ht : 0 < t) : 6*t < n := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hu : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht'
  unfold Window at hw
  have h : (6:ℝ)*t < n := by
    linarith only [hw,ht',mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) t)]
  exact_mod_cast h

theorem window_bump (hn : 2 ≤ n) (he : Eligible n) (ht : 0 < t) (hw : Window n t) :
    rate n * (((n+t:ℕ):ℝ)-1) < E (n+t) := by
  have ht' : (0:ℝ) < t := by positivity
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hne : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hs : 0 < Real.sqrt t := by positivity
  have h : (rate n-C)*((n:ℝ)-1) < 0.67 := by
    have hd := (deficit_bounds hn he).1
    unfold deficit at hd
    linarith only [hd,rate_mul hn,Split.C_bound]
  have hi : (rate n-C)*t < 0.0014 / Real.sqrt t := by
    rw [lt_div_iff₀ hs]
    apply lt_of_mul_lt_mul_right _ hne.le
    have h₂ := mul_lt_mul_of_pos_right h (mul_pos ht' hs)
    unfold Window at hw
    linarith only [h₂,hw,mul_pos ht' hs]
  apply lt_trans _ (gain hn he t ht (hw.small ht))
  push_cast
  linarith only [rate_mul hn,hi]

#print axioms gain
#print axioms window_sq
#print axioms window_bump
end NP
end
