import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A primitive on the positive half-line. With t = s² its derivative
is the log-determinant integrand for a square-root eigenvalue x. No
interchange with an infinite series or division by x is necessary. -/
noncomputable section
open scoped Topology
open Real Filter Set

namespace ST.Primitive
def F (x s : ℝ) := 2*x*arctan (s*x) - log (1+(s*x)^2)/s

theorem deriv (x : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (F x) (log (1+(s*x)^2)/s^2) s := by
  have h := (hasDerivAt_id' s).mul_const x
  have hq := ((h.pow 2).const_add 1).log (by dsimp; positivity)
  have hd := (h.arctan.const_mul (2*x)).sub (hq.div (hasDerivAt_id' s) hs.ne')
  convert hd using 1
  dsimp
  field_simp
  ring

theorem at_zero (x : ℝ) : Tendsto (F x) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun s : ℝ => log (1+(s*x)^2)/s) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun s : ℝ => s*x^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using h0.mul_const (x^2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    · filter_upwards [eventually_mem_nhdsWithin] with s hs
      exact div_nonneg (log_nonneg (by nlinarith)) (le_of_lt hs)
    · filter_upwards [eventually_mem_nhdsWithin] with s hs
      rw [div_le_iff₀ (show 0 < s from hs)]
      linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+(s*x)^2)]
  have ha := (continuous_arctan.tendsto _).comp (h0.mul_const x)
  simpa only [Function.comp_def,zero_mul,arctan_zero,mul_zero,sub_zero,F] using
    (ha.const_mul (2*x)).sub hl

theorem at_infty {x : ℝ} (hx : 0 ≤ x) : Tendsto (F x) atTop (𝓝 (π*x)) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [show F 0 = (fun _ => 0) by funext s; simp [F],mul_zero]
    exact tendsto_const_nhds
  have hl : Tendsto (fun s : ℝ => log (1+(s*x)^2)/s) atTop (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ => log s / s) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hb : Tendsto (fun s : ℝ => log (1+x^2)/s + 2*(log s / s)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := log (1+x^2))).div_atTop
        (show Tendsto (fun s : ℝ => s) atTop atTop from tendsto_id) |>.add (ht.const_mul 2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
      exact div_nonneg (log_nonneg (by nlinarith)) hs
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
      have hp : 0 < s := zero_lt_one.trans_le hs
      have he : 1+(s*x)^2 ≤ (1+x^2)*s^2 := by nlinarith
      have hh := log_le_log (by positivity) he
      rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at hh
      rw [← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right hh hp.le
  have ha := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
    (tendsto_id.atTop_mul_const h)
  have hd := (ha.const_mul (2*x)).sub hl
  rw [show 2*x*(π/2)-0 = π*x by ring] at hd
  exact hd

end ST.Primitive
end
