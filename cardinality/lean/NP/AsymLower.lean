import NP.Pack

/-! Uniform lower estimate for all cardinalities, using the preceding power of two. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST
namespace NP
variable {n m : ℕ}

def excess (n : ℕ) := (n:ℝ) * (rn n - C) - C

theorem above_chord (hm : 2 ≤ m) (he : Eligible m) (h : m ≤ n) (hn : n ≤ 2*m) :
    C + (C - deficit m) / ((n:ℝ)-1) ≤ rn n := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast h
  have hc : 0 ≤ C - deficit m := by linarith only [C_bounds.1,(deficit_bounds hm he).2]
  have hr : C + (C - deficit m) / ((m:ℝ)-1) = rate m := by
    apply mul_right_cancel₀ (show (m:ℝ)-1 ≠ 0 by linarith)
    rw [rate_mul hm,add_mul,div_mul_cancel₀ _ (by linarith : (m:ℝ)-1 ≠ 0),deficit]
    ring
  apply all_layers (by omega)
  intro k hk hl
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  by_cases hkm : k < m
  · have ht := div_le_div_of_nonneg_left hc (by linarith : 0 < (m:ℝ)-1)
      (show (m:ℝ)-1 ≤ (n:ℝ)-1 by linarith)
    have hv := add_le_add_left ht C
    rw [hr] at hv
    exact (mul_le_mul_of_nonneg_right hv (by linarith)).trans (record hm he k hk hkm).le
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast hl
  have hu := mul_le_mul_of_nonneg_left (show (k:ℝ)-1 ≤ (n:ℝ)-1 by linarith)
    (div_nonneg hc (show 0 ≤ (n:ℝ)-1 by linarith))
  rw [div_mul_cancel₀ _ (by linarith : (n:ℝ)-1 ≠ 0),deficit] at hu
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hkm)
  apply le_trans _ (chord hm he (show j ≤ m by omega))
  have hs := mul_le_mul_of_nonneg_left (slope_bounds hm he).1.le (Nat.cast_nonneg (α := ℝ) j)
  push_cast at hu ⊢
  unfold deficit
  linarith only [hu,hs]

theorem dyadic_deficit {j : ℕ} (hj : 1 ≤ j) (hm : m = 2^j) (hn : n ≤ 2*m) :
    deficit m * Real.sqrt n ≤ 1 := by
  subst m
  have hs : deficit (2^j) = saving (2^j) := by
    rw [deficit,(Built.dyadic j hj).value]
    push_cast
    ring
  rw [hs,saving,mul_assoc,← Real.sqrt_mul (by positivity)]
  have ht : 2 / ((↑(2^j : ℕ)):ℝ) * n ≤ 4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < (↑(2^j : ℕ):ℝ))]
    have h : (n:ℝ) ≤ 2 * (↑(2^j : ℕ):ℝ) := by exact_mod_cast hn
    linarith
  have hu := Real.sqrt_le_sqrt ht
  rw [show Real.sqrt 4 = 2 by apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp; rw [Real.sq_sqrt (by norm_num)]; norm_num] at hu
  exact (mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*C-1 by linarith only [C_bounds.1])).trans
    (by linarith only [Split.C_bound])

theorem excess_lower (hn : 2 ≤ n) :
    0.15 ≤ (n:ℝ) * (rn n - C) ∧ -1 ≤ excess n * Real.sqrt n := by
  let j := Nat.log 2 n
  let m := 2^j
  have hj : 1 ≤ j := Nat.log_pos (by decide) hn
  have hm : 2 ≤ m := (Built.dyadic j hj).design.card
  have he : Eligible m := Or.inl ⟨j,rfl⟩
  have hl : m ≤ n := Nat.pow_log_le_self _ (by omega)
  have hu : n ≤ 2*m := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ'] at h
    exact h.le
  have hs := above_chord hm he hl hu
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hv : C - deficit m ≤ (n:ℝ) * (rn n - C) := by
    have h := (div_le_iff₀ (show (0:ℝ) < n-1 by linarith)).mp
      (show (C - deficit m) / ((n:ℝ)-1) ≤ rn n - C by linarith only [hs])
    linarith only [h,C_le_rn hn]
  constructor
  · linarith only [hv,C_bounds.1,(deficit_bounds hm he).2]
  unfold excess
  linarith only [mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg n),dyadic_deficit hj rfl hu]

#print axioms above_chord
#print axioms excess_lower
end NP
end
