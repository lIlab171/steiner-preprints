import ST

/-! A strict variational bound for one enlarged pair. The perturbation
(1-t²)eᵢ - t eⱼ stays in the unit ball when 0 < t ≤ 1. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Tree CG.Pairing ST
namespace NP
variable {ι : Type} [Fintype ι] {i j k : ι} {t b : ℝ}

def axis (i : ι) := ρ • vec (atom i)

theorem row_axis (f : ι → ℝ) (i : ι) : ⟪vec f,axis i⟫ = ρ * f i := by
  rw [axis,real_inner_smul_right,euclidean_inner]
  simp only [vec_apply,sum_atom_right]

theorem axis_inner (i j : ι) : ⟪axis i,axis j⟫ = atom i j / 2 := by
  unfold axis at *
  rw [real_inner_smul_left,real_inner_smul_right,euclidean_inner]
  simp only [vec_apply,sum_atom_right]
  linear_combination atom i j * rho_sq

theorem axis_dist (h : i ≠ j) : dist (axis i) (axis j) = 1 := by
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [axis_inner,atom_of_ne h,atom_of_ne h.symm,atom_self]
  norm_num

def direction (i j : ι) (t : ℝ) := (1-t^2) • axis i - t • axis j

theorem direction_sq (h : i ≠ j) (ht : 0 < t) (ht' : t ≤ 1) :
    ⟪direction i j t,direction i j t⟫ ≤ 1/2 := by
  have hu : 0 ≤ t^2 * (1-t^2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  simp only [direction,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,axis_inner,atom_self,atom_of_ne h,atom_of_ne h.symm]
  linarith only [hu]

theorem direction_dist (h : i ≠ j) (hk : i ≠ k) (ht : 0 < t) (ht' : t ≤ 1) :
    dist (direction i j t) (axis k) ^ 2 ≤ 1 + t * atom j k := by
  have hz : ⟪direction i j t,axis k⟫ = - t * (atom j k / 2) := by
    rw [direction,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      axis_inner,axis_inner,atom_of_ne hk.symm]
    ring
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    inner_sub_right,real_inner_comm (direction i j t) (axis k),hz,axis_inner,atom_self]
  linarith only [direction_sq h ht ht']

def tilt (i j : ι) (t : ℝ) (k : ι) := if k = i then direction i j t else axis k

theorem tilt_short {X : Type} [MetricSpace X] (p : ι → X) (h : i ≠ j)
    (ht : 0 < t) (ht' : t ≤ 1) (hb : 1+t ≤ dist (p i) (p j) ^ 2)
    (hp : ∀ x y, x ≠ y → 1 ≤ dist (p x) (p y)) :
    ∀ x y, dist (tilt i j t x) (tilt i j t y) ≤ dist (p x) (p y) := by
  have hh (k : ι) (hk : k ≠ i) : dist (tilt i j t i) (tilt i j t k) ≤ dist (p i) (p k) := by
    rw [tilt,if_pos rfl,tilt,if_neg hk]
    apply le_of_sq_le_sq _ dist_nonneg
    apply (direction_dist h hk.symm ht ht').trans
    by_cases e : k = j
    · simpa [e] using hb
    rw [atom_of_ne e,mul_zero,add_zero]
    nlinarith only [hp i k hk.symm]
  intro x y
  by_cases e : x = y
  · simp [e]
  by_cases hx : x = i
  · subst x; exact hh y (Ne.symm e)
  by_cases hy : y = i
  · subst y; rw [dist_comm,dist_comm (p x)]; exact hh x hx
  rw [tilt,if_neg hx,tilt,if_neg hy,axis_dist e]
  exact hp x y e

theorem improve_tilt {B : ι → ι → ℝ} (hb : Lap B) (h : i ≠ j) (hl : 1 < b) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 1 + t ≤ b^2 ∧
      ρ * tr B < ∑ k, ⟪vec (B k),tilt i j t k⟫ := by
  have hd : 0 < |B i i|+1 := by positivity
  have hi := hb.neg i j h
  have hm : 0 < min 1 (min (b^2-1) (-B i j / (|B i i|+1))) :=
    lt_min one_pos (lt_min (by nlinarith) (div_pos (neg_pos.mpr hi) hd))
  obtain ⟨t,ht,hu⟩ := exists_between hm
  obtain ⟨ht',hu'⟩ := lt_min_iff.mp hu
  obtain ⟨htb,htd⟩ := lt_min_iff.mp hu'
  have hv : t * B i i < -B i j :=
    (mul_lt_mul_of_pos_left (show B i i < |B i i|+1 by linarith [le_abs_self (B i i)]) ht).trans
      ((lt_div_iff₀ hd).mp htd)
  refine ⟨t,ht,ht'.le,by linarith,?_⟩
  rw [tr,mul_sum]
  apply sum_lt_sum
  · intro k _
    by_cases e : k = i
    · subst k
      simp only [tilt,if_true,direction,inner_sub_right,real_inner_smul_right,row_axis]
      linarith only [mul_lt_mul_of_pos_left hv (mul_pos rho_pos ht)]
    rw [tilt,if_neg e,row_axis]
  · refine ⟨i,mem_univ _,?_⟩
    simp only [tilt,if_true,direction,inner_sub_right,real_inner_smul_right,row_axis]
    linarith only [mul_lt_mul_of_pos_left hv (mul_pos rho_pos ht)]

#print axioms improve_tilt
#print axioms tilt_short
end NP
end
