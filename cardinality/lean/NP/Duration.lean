import NP.AsymUpper

/-! Upper bounds for all constant intervals and existence of their last index. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST
namespace NP
variable {m n t : ℕ}

theorem cube_le (h : m ≤ n) : cube m ≤ cube n :=
  cube_mono (cube_nonneg _) ((cube_eq m).trans_le (by exact_mod_cast h))

theorem cube_eight (h : 512 ≤ n) : 8 ≤ cube n :=
  cube_mono (by norm_num) (by norm_num; exact_mod_cast h)

theorem same_size (hm : 2 ≤ m) (hn : 512 ≤ n) (he : rn m = rn n) : n ≤ 20*m := by
  have h : excess n ≤ 2 := by
    by_contra! hh
    have := mul_le_mul (cube_eight hn) hh.le (by norm_num) (cube_nonneg n)
    linarith only [this,(abs_le.mp (asym_bound hn)).2]
  unfold excess at h
  have hl := (excess_lower hm).1
  rw [he] at hl
  have h' : (n:ℝ) ≤ 20*m := by
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      mul_le_mul_of_nonneg_left (show (n:ℝ)*(rn n-C) ≤ 3 by linarith only [h,C_bounds.2])
        (Nat.cast_nonneg m)]
  exact_mod_cast h'

theorem same_upper (hm : 512 ≤ m) (hle : m ≤ n) (he : rn m = rn n) :
    (n:ℝ) - m ≤ 200 * cube m ^ 2 := by
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast hle
  have hx := cube_eight hm
  have hl := (abs_le.mp (asym_bound hm)).1
  have hu : excess n * cube m ≤ 12 := by
    rcases le_total (excess n) 0 with h|h
    · linarith only [mul_nonpos_of_nonpos_of_nonneg h (cube_nonneg m)]
    exact (mul_le_mul_of_nonneg_left (cube_le hle) h).trans
      (abs_le.mp (asym_bound (hm.trans hle))).2
  have ha : ((n:ℝ) - m) * (rn m - C) * cube m ≤ 24 := by
    unfold excess at hl hu
    rw [← he] at hu
    linarith only [hl,hu]
  have hb := mul_le_mul_of_nonneg_right (excess_lower (show 2 ≤ m by omega)).1
    (mul_nonneg (sub_nonneg.mpr hmn) (cube_nonneg m))
  have hc := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg m)
  apply le_of_mul_le_mul_right _ (by linarith : 0 < cube m)
  linarith only [hb,hc,cube_eq m,Nat.cast_nonneg (α := ℝ) m]

def duration (m : ℕ) :=
  Nat.findGreatest (fun t => rn (m+t) = rn m) (512+20*m)

theorem duration_spec (m : ℕ) : rn (m + duration m) = rn m :=
  Nat.findGreatest_spec (P := fun t => rn (m+t) = rn m) (Nat.zero_le (512+20*m)) (show rn (m+0) = rn m by rfl)

theorem le_duration (hm : 2 ≤ m) (he : rn (m+t) = rn m) : t ≤ duration m := by
  apply Nat.le_findGreatest _ he
  by_cases hn : 512 ≤ m+t
  · have := same_size hm hn he.symm
    omega
  omega

theorem duration_iff (hm : 2 ≤ m) : rn (m+t) = rn m ↔ t ≤ duration m := by
  refine ⟨le_duration hm,fun ht => le_antisymm (rn_anti hm (by omega)) ?_⟩
  exact (duration_spec m).symm.trans_le (rn_anti (by omega) (by omega))

theorem duration_upper (hm : 512 ≤ m) : (duration m:ℝ) ≤ 200 * cube m ^ 2 := by
  have h := same_upper hm (Nat.le_add_right m _) (duration_spec m).symm
  simpa only [Nat.cast_add,add_sub_cancel_left] using h

#print axioms same_upper
#print axioms duration_iff
#print axioms duration_upper
end NP
end
