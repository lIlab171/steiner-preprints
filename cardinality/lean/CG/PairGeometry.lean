import CG.MST
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The centers of disjoint pairs in a regular simplex form another
regular simplex. The whole construction will use only affine combinations. -/
noncomputable section
open scoped Classical RealInnerProductSpace
namespace CG.Pairing

def ρ : ℝ := Real.sqrt 2 / 2
def b : ℝ := Real.sqrt 3 / 3

theorem rho_sq : ρ ^ 2 = 1 / 2 := by
  unfold ρ
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num
theorem b_sq : b ^ 2 = 1 / 3 := by
  unfold b
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num
theorem rho_pos : 0 < ρ := by unfold ρ; positivity
theorem b_pos : 0 < b := by unfold b; positivity
theorem rho_lt : ρ < 1 := by nlinarith [rho_sq]
theorem coeff : C * (2 - ρ) = 3 / 2 * b := by
  have h : 4 - Real.sqrt 2 ≠ 0 := by
    have h₁ := rho_lt
    unfold ρ at h₁
    linarith
  unfold C ρ b
  field_simp
  ring

theorem budget : (C-b)*ρ + (1-ρ)*(b*ρ) = 2*(C-b) := by
  linear_combination -coeff - b*rho_sq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def blend (r : ℝ) (x y : H) := x + r • (y - x)
def half (x y : H) := blend (1/2) x y

theorem blend_dist_sq (r : ℝ) (x y z : H) :
    dist (blend r x y) z ^ 2 = (1-r) * dist x z ^ 2 + r * dist y z ^ 2 -
      r * (1-r) * dist x y ^ 2 := by
  have h : blend r x y - z = (x - z) - r • (x - y) := by unfold blend; module
  rw [dist_eq_norm,h, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs,sq_abs]
  have h' : y - z = (x - z) - (x - y) := by abel
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,h',norm_sub_sq_real (x-z) (x-y)]
  ring

theorem blend_first (r : ℝ) (hr : 0 ≤ r) (x y : H) :
    dist x (blend r x y) = r * dist x y := by
  rw [dist_comm, dist_eq_norm,blend,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hr,← dist_eq_norm,dist_comm y]

theorem blend_last (r : ℝ) (hr : r ≤ 1) (x y : H) :
    dist y (blend r x y) = (1-r) * dist x y := by
  have h : blend r x y = blend (1-r) y x := by unfold blend; module
  rw [h,blend_first _ (sub_nonneg.mpr hr),dist_comm y]

theorem half_dist (x y z : H) :
    dist (half x y) z ^ 2 = (dist x z ^ 2 + dist y z ^ 2)/2 - dist x y ^ 2/4 := by
  rw [half,blend_dist_sq]
  ring

def Stable (L : H → Prop) : Prop :=
  ∀ x, L x → ∀ y, L y → ∀ r : ℝ, L (blend r x y)

theorem bisect_stable (x y : H) :
    Stable (fun z => dist z x ^ 2 = dist z y ^ 2) := by
  intro p hp q hq r
  rw [blend_dist_sq,blend_dist_sq,hp,hq]

variable {ι : Type} {p : ι × Bool → H} {s : ℝ}

def Regular {ι : Type} (p : ι → H) (s : ℝ) : Prop :=
  ∀ i j, i ≠ j → dist (p i) (p j) = s

def center (p : ι × Bool → H) (i : ι) := half (p (i,false)) (p (i,true))

theorem center_cross (hp : Regular p s) {i j : ι} (h : i ≠ j) (t : Bool) :
    dist (center p i) (p (j,t)) ^ 2 = 3 * s ^ 2 / 4 := by
  rw [center,half_dist,hp _ _ (by simp [h]),hp _ _ (by simp [h]),hp _ _ (by simp)]
  ring

theorem centers_regular (hp : Regular p s) (hs : 0 < s) :
    Regular (center p) (ρ*s) := by
  intro i j h
  have hh : dist (center p i) (center p j) ^ 2 = (ρ*s)^2 := by
    rw [dist_comm,center,half_dist,dist_comm (p (_,false)),dist_comm (p (_,true)),
      center_cross hp h,center_cross hp h,hp _ _ (by simp),mul_pow,rho_sq]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_pos rho_pos hs).le).mp hh

theorem centers_bisect (hp : Regular p s) (i j : ι) :
    dist (center p i) (p (j,false)) ^ 2 = dist (center p i) (p (j,true)) ^ 2 := by
  by_cases h : i = j
  · subst j
    rw [center,half_dist,half_dist,dist_self,dist_self,dist_comm (p (i,true))]
    ring
  rw [center_cross hp h,center_cross hp h]

theorem near_children (hp : Regular p s) (hs : 0 < s) {i : ι} {q : H}
    (hb : dist q (p (i,false)) ^ 2 = dist q (p (i,true)) ^ 2)
    (h : dist (center p i) q ≤ b * (ρ*s)) (t : Bool) :
    dist (p (i,t)) (blend ρ (center p i) q) ≤ b*s := by
  let v := blend ρ (center p i) q
  have hv : dist v (p (i,false)) ^ 2 = dist v (p (i,true)) ^ 2 :=
    bisect_stable _ _ _ (centers_bisect hp i i) _ hb _
  have hm : dist (center p i) v ≤ b*s/2 := by
    rw [show v = _ from rfl,blend_first _ rho_pos.le]
    apply (mul_le_mul_of_nonneg_left h rho_pos.le).trans_eq
    linear_combination b*s*rho_sq
  have hz : dist (center p i) v ^ 2 ≤ (b*s/2)^2 := by
    exact pow_le_pow_left₀ dist_nonneg hm 2
  have hx : dist (p (i,true)) v ^ 2 ≤ (b*s)^2 := by
    rw [center,half_dist,hp _ _ (by simp),dist_comm (p (i,false)),hv,dist_comm v] at hz
    linear_combination hz - (3/4)*s^2*b_sq
  apply (sq_le_sq₀ dist_nonneg (mul_pos b_pos hs).le).mp
  change dist (p (i,t)) v ^ 2 ≤ _
  cases t
  · rwa [dist_comm,hv,dist_comm]
  · exact hx

end CG.Pairing
