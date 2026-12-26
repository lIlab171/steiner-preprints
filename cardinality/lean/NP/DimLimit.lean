import NP.Savings

noncomputable section
open scoped Classical
open scoped Topology
open Filter Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

theorem dim_bounds (hn : 10240 ≤ n) :
    1 - 201 / cube n ≤ (minDim n:ℝ) / n ∧ (minDim n:ℝ) / n ≤ 1 := by
  have h₂ : 2 ≤ n := by omega
  have hk := (first_spec h₂).1
  have he : (minDim n:ℝ) = (firstSize n:ℝ) - 1 := by
    rw [minDim,Nat.cast_sub (by omega : 1 ≤ firstSize n),Nat.cast_one]
  have hle : (firstSize n:ℝ) ≤ n := by exact_mod_cast first_self h₂
  have hc := cube_eight (show 512 ≤ n by omega)
  have hp : 0 < (n:ℝ) := by positivity
  have hx := saved_upper hn
  rw [scale_eq_sq,saved_eq h₂] at hx
  have hh : 201 / cube n * n = 201 * cube n ^ 2 := by
    conv => lhs; rhs; rw [← cube_eq n]
    have hpos : 0 < cube n := by linarith
    field_simp
    ring
  rw [he,le_div_iff₀ hp,sub_mul,hh,div_le_iff₀ hp]
  constructor
  · nlinarith only [hx,hc]
  linarith

theorem cube_tendsto : Tendsto cube atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (b^3))] with m hm
  rcases le_total b 0 with h|h
  · exact h.trans (cube_nonneg _)
  exact cube_mono h hm

theorem dimension_limit : Tendsto (fun n => (minDim n:ℝ) / n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => 1 - 201 / cube n) atTop (𝓝 1) := by
    simp_rw [div_eq_mul_inv]
    simpa only [mul_zero,sub_zero,Function.comp_def] using
      (tendsto_const_nhds (x := (1:ℝ))).sub
        ((tendsto_const_nhds (x := (201:ℝ))).mul (tendsto_inv_atTop_zero.comp cube_tendsto))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 10240] with n hn using (dim_bounds hn).1
  filter_upwards [eventually_ge_atTop 10240] with n hn using (dim_bounds hn).2

theorem dimension_penalty {a : ℝ} (ha : a < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ a * n → rn n < rnd n d := by
  filter_upwards [eventually_ge_atTop 2,dimension_limit.eventually_const_lt ha] with n hn h
  intro d hp hd
  have hlt := hd.trans_lt ((lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp h)
  have hd' : d < minDim n := by exact_mod_cast hlt
  exact lt_of_le_of_ne (rn_le_rnd hn hp) (fun he => (not_le.mpr hd')
    ((threshold hn hp).mp he.symm))

#print axioms dimension_limit
#print axioms dimension_penalty
end NP
