import NP.Threshold

noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

variable {V : Finset (Point d)} {m : Point d → ℝ}

def starCost (V : Finset (Point d)) (m : Point d → ℝ) (f : Point d → Point e)
    (u : Point e) := ∑ i ∈ V, m i * dist (f i) u ^ 2

def hub (V : Finset (Point d)) (m : Point d → ℝ) (f : Point d → Point e) :=
  (∑ i ∈ V, m i)⁻¹ • ∑ i ∈ V, m i • f i

theorem centered (hm : ∀ i ∈ V, 0 ≤ m i) (f : Point d → Point e) :
    ∑ i ∈ V, m i • (f i - hub V m f) = 0 := by
  rcases (sum_nonneg hm).eq_or_lt with h|h
  · apply sum_eq_zero
    intro i hi
    rw [(sum_eq_zero_iff_of_nonneg hm).mp h.symm i hi,zero_smul]
  simp only [smul_sub,sum_sub_distrib,← sum_smul]
  rw [hub,smul_smul,
    mul_inv_cancel₀ h.ne',one_smul,sub_self]

theorem center_shift (hm : ∀ i ∈ V, 0 ≤ m i) (f : Point d → Point e) (u : Point e) :
    starCost V m f u = starCost V m f (hub V m f) +
      (∑ i ∈ V, m i) * dist (hub V m f) u ^ 2 := by
  let z := hub V m f
  have hz : ∑ i ∈ V, m i * ⟪f i - z,u - z⟫ = 0 := by
    simp_rw [← real_inner_smul_left,← sum_inner,show ∑ i ∈ V, m i • (f i - z) = 0 from
      centered hm f,inner_zero_left]
  calc
    _ = ∑ i ∈ V, (m i * dist (f i) z ^ 2 + m i * dist z u ^ 2 -
        2 * (m i * ⟪f i - z,u - z⟫)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [dist_comm z u,dist_eq_norm,dist_eq_norm,dist_eq_norm,
        show f i - u = (f i - z) - (u - z) by abel,norm_sub_sq_real]
      ring
    _ = _ := by
      rw [sum_sub_distrib,sum_add_distrib,← mul_sum,hz,mul_zero,sub_zero,← sum_mul]
      rfl

def meshC (V : Finset (Point d)) (m : Point d → ℝ) (i j : Point d) :=
  m i * m j / (2 * ∑ k ∈ V, m k)

theorem star_mesh (hm : ∀ i ∈ V, 0 ≤ m i) (f : Point d → Point e) :
    (∑ i ∈ V, ∑ j ∈ V, meshC V m i j * dist (f i) (f j) ^ 2) =
      starCost V m f (hub V m f) := by
  let z := hub V m f
  let D := ∑ i ∈ V, m i
  have hsum : (∑ i ∈ V, ∑ j ∈ V, m i * m j * dist (f i) (f j) ^ 2) =
      2 * D * starCost V m f z := by
    have hn (i : Point d) : (∑ j ∈ V, m i * m j * dist (f i) (f j) ^ 2) =
        m i * (starCost V m f z + D * dist (f i) z ^ 2) := by
      rw [dist_comm (f i) z,← show starCost V m f (f i) =
        starCost V m f z + D * dist z (f i) ^ 2 from center_shift hm f (f i),starCost,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [dist_comm (f i),mul_assoc]
    simp_rw [hn,mul_add,sum_add_distrib,← sum_mul]
    have hv : (∑ i ∈ V, m i * (D * dist (f i) z ^ 2)) = D * starCost V m f z := by
      rw [starCost,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [hv]
    change D * _ + _ = _
    ring
  simp only [meshC,div_mul_eq_mul_div,← sum_div,hsum]
  change 2 * D * _ / (2 * D) = _
  rcases (sum_nonneg hm).eq_or_lt with h|h
  · have hD : D = 0 := h.symm
    rw [hD,mul_zero,zero_mul,zero_div]
    symm
    apply sum_eq_zero
    intro i hi
    rw [(sum_eq_zero_iff_of_nonneg hm).mp h.symm i hi,zero_mul]
  exact mul_div_cancel_left₀ _ (mul_pos (by norm_num) h).ne'

#print axioms center_shift
#print axioms star_mesh
end NP
