import CG.PairGeometry
import Mathlib.Analysis.Convex.Topology

/-! Variance and the finite Euclidean extension lemma.  The separating
weights are chosen by maximizing a concave quadratic on the simplex. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace CG.Ext

variable {ι H G : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

noncomputable def avg (p : ι → H) (w : ι → ℝ) := ∑ i, w i • p i

theorem avg_inner (p : ι → H) (w : ι → ℝ) (z : H) :
    ⟪avg p w, z⟫ = ∑ i, w i * ⟪p i,z⟫ := by
  simp only [avg,sum_inner,real_inner_smul_left]

theorem moment {w : ι → ℝ} (hw : w ∈ stdSimplex ℝ ι) (p : ι → H) (z : H) :
    ∑ i, w i * dist (p i) z ^ 2 =
      (∑ i, w i * ‖p i‖ ^ 2) - 2 * ⟪avg p w, z⟫ + ‖z‖ ^ 2 := by
  calc
    _ = ∑ i, (w i * ‖p i‖ ^ 2 - 2 * (w i * ⟪p i,z⟫) + w i * ‖z‖^2) := by
      apply sum_congr rfl
      intro i _
      rw [dist_eq_norm,norm_sub_sq_real]
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hw.2,one_mul,avg_inner]

theorem variance {w : ι → ℝ} (hw : w ∈ stdSimplex ℝ ι) (p : ι → H) :
    (∑ i, w i * (∑ j, w j * dist (p j) (p i) ^ 2)) =
      2 * ((∑ i, w i * ‖p i‖ ^ 2) - ‖avg p w‖ ^ 2) := by
  calc
    _ = ∑ i, (w i * (∑ j, w j * ‖p j‖ ^ 2) - 2 * (w i * ⟪p i,avg p w⟫)
                  + w i * ‖p i‖ ^ 2) := by
      apply sum_congr rfl
      intro i _
      rw [moment hw,real_inner_comm (p i)]
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hw.2,one_mul,← avg_inner,
        real_inner_self_eq_norm_sq]
      ring

def gain (q : ι → G) (r : ι → ℝ) (w : ι → ℝ) :=
  avg (fun i => ‖q i‖ ^ 2 - r i) w - ‖avg q w‖ ^ 2

theorem gain_nonpos {w : ι → ℝ} (hw : w ∈ stdSimplex ℝ ι)
    {p : ι → H} {q : ι → G} (hc : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) (x : H) :
    gain q (fun i => dist (p i) x ^ 2) w ≤ 0 := by
  have h : (∑ i, w i * ∑ j, w j * dist (q j) (q i) ^ 2) ≤
      ∑ i, w i * ∑ j, w j * dist (p j) (p i) ^ 2 :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (hc _ _) _) (hw.1 _)) (hw.1 _)
  rw [variance hw, variance hw] at h
  have hs : 0 ≤ ‖avg p w - x‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hs
  unfold gain
  simp only [avg,smul_eq_mul,mul_sub,sum_sub_distrib]
  rw [moment hw]
  unfold avg at *
  linarith

theorem avg_mix {H : Type*} [AddCommGroup H] [Module ℝ H]
    (v : ι → H) (w : ι → ℝ) (i : ι) (t : ℝ) :
    (∑ j, ((1-t) • w + t • (Pi.single i (1:ℝ) : ι → ℝ)) j • v j) =
      (1-t) • (∑ j, w j • v j) + t • v i := by
  simp only [Pi.add_apply,Pi.smul_apply,add_smul,smul_assoc,sum_add_distrib,← smul_sum]
  simp [Pi.single_apply,ite_smul]

theorem gain_mix (q : ι → G) (r w : ι → ℝ) (i : ι) (t : ℝ) :
    gain q r ((1-t) • w + t • (Pi.single i (1:ℝ) : ι → ℝ)) =
    (1-t)*gain q r w - t*r i + t*(1-t)*dist (avg q w) (q i)^2 := by
  have hb : avg q ((1-t) • w + t • (Pi.single i (1:ℝ) : ι → ℝ)) =
      Pairing.blend t (avg q w) (q i) := by
    unfold avg Pairing.blend
    rw [avg_mix]
    module
  have hv := Pairing.blend_dist_sq t (avg q w) (q i) 0
  simp only [dist_zero_right] at hv
  unfold gain
  rw [hb,hv]
  unfold avg
  rw [avg_mix,smul_eq_mul,smul_eq_mul]
  ring

theorem gain_continuous (q : ι → G) (r : ι → ℝ) : Continuous (gain q r) := by
  unfold gain avg
  fun_prop

end CG.Ext
