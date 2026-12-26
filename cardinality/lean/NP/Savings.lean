import NP.Threshold
import NP.Asymptotics

noncomputable section
open scoped Classical
open Filter Asymptotics Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

def minDim (n : ℕ) := firstSize n - 1
def saved (n : ℕ) : ℝ := ↑(n - 1 - minDim n)
def fraction (n : ℕ) := saved n / scale n

theorem dimension_least (hn : 2 ≤ n) :
    IsLeast {d : ℕ | 0 < d ∧ rnd n d = rn n} (minDim n) := by
  have hk := (first_spec hn).1
  unfold minDim
  exact ⟨⟨by omega,sufficient_dim hn (by omega)⟩,
    fun _ h => (threshold hn h.1).mp h.2⟩

theorem saved_eq (hn : 2 ≤ n) : saved n = (n:ℝ) - firstSize n := by
  have hk := (first_spec hn).1
  have hu := first_self hn
  rw [saved,minDim,show n-1-(firstSize n-1) = n-firstSize n by omega,Nat.cast_sub hu]

theorem saved_upper (hn : 10240 ≤ n) : saved n ≤ 200 * scale n := by
  have h₂ : 2 ≤ n := by omega
  obtain ⟨hk,he⟩ := first_spec h₂
  have hi := same_size hk (show 512 ≤ n by omega) he
  have hu := first_self h₂
  rw [saved_eq h₂,scale_eq_sq]
  exact (same_upper (by omega) hu he).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cube_nonneg _) (cube_le hu) _) (by norm_num))

theorem saved_order : saved =O[atTop] scale := by
  apply IsBigO.of_bound 200
  filter_upwards [eventually_ge_atTop 10240] with n hn
  have h : 0 ≤ scale n := by rw [scale_eq_sq]; positivity
  have h' : 0 ≤ saved n := Nat.cast_nonneg _
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h,abs_of_nonneg h']
  exact saved_upper hn

theorem fraction_lower {m : ℕ} (hm : 8000 ≤ m) (he : Eligible m) :
    1/1800 ≤ fraction (m + width m) := by
  let k := m + width m
  have h₂ : 2 ≤ m := by omega
  have ht : 512 ≤ k := by unfold k; omega
  have hle : k ≤ 20*m := same_size h₂ ht (plateau h₂ he (width_window h₂)).symm
  have hk : (k:ℝ) ≤ 20*m := by exact_mod_cast hle
  have hm' : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have h₃ : cube k ≤ 3 * cube m := by
    apply (pow_le_pow_iff_left₀ (cube_nonneg _) (mul_nonneg (by norm_num)
      (cube_nonneg m)) (by decide : (3:ℕ) ≠ 0)).mp
    rw [cube_eq,mul_pow,cube_eq]
    linarith
  have h₄ := pow_le_pow_left₀ (cube_nonneg k) h₃ 2
  have hs : saved k = width m := by
    rw [saved_eq (by omega),show firstSize k = m from first_window h₂ he (width_window h₂)]
    simp [k]
  have hp : 0 < cube k := lt_of_lt_of_le (by norm_num) (cube_eight ht)
  change 1/1800 ≤ saved k / scale k
  rw [hs,scale_eq_sq,le_div_iff₀ (by positivity)]
  linarith only [h₄,width_lower hm]

theorem savings_limsup : 1/1800 ≤ limsup fraction atTop ∧ limsup fraction atTop ≤ 200 := by
  have hu : ∀ᶠ n : ℕ in atTop, fraction n ≤ 200 := by
    filter_upwards [eventually_ge_atTop 10240] with n hn
    have hp : 0 < scale n := by unfold scale; positivity
    exact (div_le_iff₀ hp).mpr (saved_upper hn)
  have hl : ∃ᶠ n : ℕ in atTop, 1/1800 ≤ fraction n := by
    rw [frequently_atTop]
    intro a
    let j := a + 8000
    have hj : j < 2^j := Nat.lt_two_pow_self
    refine ⟨2^j + width (2^j),by omega,fraction_lower (by omega) (Or.inl ⟨j,rfl⟩)⟩
  have hb : IsBoundedUnder (· ≥ ·) atTop fraction := by
    refine ⟨0, eventually_map.mpr (Eventually.of_forall ?_)⟩
    intro n
    change 0 ≤ fraction n
    unfold fraction saved scale
    positivity
  exact ⟨le_limsup_of_frequently_le hl (isBoundedUnder_of_eventually_le hu),
    limsup_le_of_le hb.isCoboundedUnder_le hu⟩

#print axioms dimension_least
#print axioms saved_order
#print axioms savings_limsup
end NP
