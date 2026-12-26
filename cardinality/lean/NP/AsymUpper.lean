import NP.AsymLower

/-! Rounding to a multiple of a dyadic group size, with explicit errors. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST
namespace NP
variable {n k m : ℕ} {x : ℝ}

def cube (n : ℕ) : ℝ := (n:ℝ) ^ ((1:ℝ)/3)

theorem cube_nonneg (n : ℕ) : 0 ≤ cube n := by unfold cube; positivity

theorem cube_eq (n : ℕ) : cube n ^ 3 = (n:ℝ) := by
  rw [cube,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem cube_mono {x : ℝ} (hx : 0 ≤ x) (h : x^3 ≤ (n:ℝ)) : x ≤ cube n :=
  (pow_le_pow_iff_left₀ hx (cube_nonneg _) (by decide : 3 ≠ 0)).mp (h.trans_eq (cube_eq n).symm)

theorem group_scale (hx : 8 ≤ x) :
    ∃ m : ℕ, x^2 ≤ (2:ℝ)^(m+2) ∧ (2:ℝ)^(m+2) ≤ 2*x^2 := by
  let j := ⌊x^2⌋₊
  have hj : 2 ≤ j := Nat.le_floor (by norm_num; nlinarith)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.log_pos (by decide : 1 < 2) hj).ne'
  have hl := Nat.pow_log_le_self 2 (show j ≠ 0 by omega)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
  rw [hm] at hl hu
  refine ⟨m,((Nat.floor_lt (sq_nonneg x)).mp hu).le.trans_eq (by push_cast; rfl),?_⟩
  rw [show m+2 = (m+1)+1 by omega,pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left ((show (2:ℝ)^(m+1) ≤ j by exact_mod_cast hl).trans
    (Nat.floor_le (sq_nonneg x))) (by norm_num)

theorem charge_bound (hx : 8 ≤ x) (h : x^2 ≤ (2:ℝ)^(m+2)) : charge m * x ≤ 3 := by
  have hv := (Real.le_sqrt (by linarith) (by positivity)).mpr h
  have ha : 0 ≤ ρ / (1-ρ) := div_nonneg rho_pos.le (sub_nonneg.mpr rho_lt.le)
  have he : ρ / (1-ρ) ≤ 3 := (div_le_iff₀ (sub_pos.mpr rho_lt)).mpr
    (by linarith only [Split.rho_bounds.2])
  unfold charge
  apply (mul_le_mul_of_nonneg_left hv (div_nonneg ha (Real.sqrt_nonneg _))).trans
  rwa [div_mul_cancel₀ _ (by positivity : Real.sqrt ((2:ℝ)^(m+2)) ≠ 0)]

theorem rounded_upper (hx : 8 ≤ x) (hx' : x^3 = n) :
    excess n * x ≤ 12 := by
  obtain ⟨m,hl,hu⟩ := group_scale hx
  let H := 2^(m+2)
  let k := n - n % H
  have hh : (H:ℝ) ≤ 2*x^2 := by simpa [H] using hu
  have hkn : k ≤ n := Nat.sub_le _ _
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hg : (n:ℝ) - k ≤ 2*x^2 := by
    rw [show (k:ℝ) = (n:ℝ) - (n % H:ℕ) from Nat.cast_sub (Nat.mod_le _ _),sub_sub_cancel]
    exact le_trans (by exact_mod_cast (Nat.mod_lt n (show 0 < H by unfold H; positivity)).le) hh
  have h₀ : 0 ≤ x := by linarith
  have hx2 : 64 ≤ x^2 := by nlinarith
  have hx3 : 8*x^2 ≤ (n:ℝ) := by
    linarith only [hx',mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have hk : 2 ≤ k := by
    have h : (2:ℝ) ≤ k := by linarith only [hg,hx2,hx3]
    exact_mod_cast h
  have hk' : (n:ℝ) ≤ 2*((k:ℝ)-1) := by linarith only [hg,hx3,hx2]
  have hM : 0 < (k:ℝ)-1 := by linarith only [hk',hx3,hx2]
  have ha := (le_div_iff₀ hM).mp
    ((rn_anti hk hkn).trans (packed_bound hk (show 2^(m+2) ∣ k from Nat.dvd_sub_mod n)))
  have hb : ((n:ℝ)-k+1)*x ≤ 3*n := by
    linarith only [hx',mul_le_mul_of_nonneg_right (show (n:ℝ)-k+1 ≤ 3*x^2 by
      linarith only [hg,hx2]) h₀]
  have hC := mul_le_mul_of_nonneg_right C_bounds.2.le
    (mul_nonneg (show 0 ≤ (n:ℝ)-k+1 by linarith) h₀)
  apply le_of_mul_le_mul_right _ hM
  unfold excess
  linarith only [hk',hb,hC,mul_le_mul_of_nonneg_left ha (mul_nonneg (Nat.cast_nonneg n) h₀),
    mul_le_mul_of_nonneg_left (charge_bound hx hl) (Nat.cast_nonneg n)]

theorem asym_bound (hn : 512 ≤ n) : |excess n * cube n| ≤ 12 := by
  have hx := cube_mono (by norm_num : (0:ℝ) ≤ 8)
    (n := n) (by norm_num; exact_mod_cast hn)
  apply abs_le.mpr
  refine ⟨?_,rounded_upper hx (cube_eq n)⟩
  have hh : cube n ≤ Real.sqrt n := by
    apply (Real.le_sqrt (cube_nonneg _) (Nat.cast_nonneg _)).mpr
    rw [← cube_eq n]
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (cube n))]
  rcases le_total (excess n) 0 with h|h
  · linarith only [(excess_lower (by omega : 2 ≤ n)).2,mul_le_mul_of_nonpos_left hh h]
  linarith only [mul_nonneg h (cube_nonneg n)]

#print axioms asym_bound
end NP
end
