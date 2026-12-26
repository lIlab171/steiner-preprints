import ST.Recipe

/-! Geometry of the three- and four-terminal seeds and a split. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing
namespace ST.Recipe
variable {ι : Type} {d : ℕ} {s : ℝ}

theorem centroid_dist {p : Option Bool → Point d} (hp : Regular p s) (hs : 0 < s)
    (i : Option Bool) : dist (p i) (centroid p) = b*s := by
  apply (sq_eq_sq₀ dist_nonneg (mul_pos b_pos hs).le).mp
  rw [dist_comm,centroid,blend_dist_sq,half_dist,dist_comm (p none) (half _ _),
    half_dist,mul_pow,b_sq]
  rcases i with _ | (_ | _) <;>
    simp only [dist_self,hp none (some true) (by simp),hp none (some false) (by simp),
      hp (some false) (some true) (by simp),hp (some true) (some false) (by simp),
      hp (some true) none (by simp),hp (some false) none (by simp)] <;> ring

variable {p : ι × Bool → Point d} {q : ι → Point d}

theorem removed {i : ι} (h : dist (center p i) (q i) = b * (ρ*s)) :
    dist (center p i) (cut p q i) = b*s/2 := by
  rw [cut,blend_first _ rho_pos.le,h]
  linear_combination b*s*rho_sq

theorem children (hp : Regular p s) (hs : 0 < s) {i : ι}
    (hb : dist (q i) (p (i,false)) ^ 2 = dist (q i) (p (i,true)) ^ 2)
    (h : dist (center p i) (q i) = b * (ρ*s)) (t : Bool) :
    dist (p (i,t)) (cut p q i) = b*s := by
  have hv : dist (cut p q i) (p (i,false)) ^ 2 = dist (cut p q i) (p (i,true)) ^ 2 :=
    bisect_stable _ _ _ (centers_bisect hp i i) _ hb _
  have hz := congrArg (fun a : ℝ => a ^ 2) (removed h)
  dsimp only at hz
  have hx : dist (p (i,true)) (cut p q i) ^ 2 = (b*s)^2 := by
    rw [center,half_dist,hp _ _ (by simp),dist_comm (p (i,false)),hv,dist_comm (cut p q i)] at hz
    linear_combination hz - (3/4)*s^2*b_sq
  apply (sq_eq_sq₀ dist_nonneg (mul_pos b_pos hs).le).mp
  cases t
  · rwa [dist_comm,hv,dist_comm]
  · exact hx

variable {w : Bool × Bool → Point d}

theorem central_dist (hp : Regular w s) (hs : 0 < s) (i t : Bool) :
    dist (w (i,t)) (central w i) = b*s := by
  let q (j : Bool) := blend b (center w j) (center w (!j))
  apply children (q := q) hp hs _ _ t
  · exact bisect_stable _ _ _ (centers_bisect hp i i) _ (centers_bisect hp (!i) i) _
  · rw [show q i = _ from rfl,blend_first _ b_pos.le,
        centers_regular hp hs i (!i) (by cases i <;> decide)]

theorem central_eq (w : Bool × Bool → Point d) :
    central w false - central w true = (1 - 2*ρ*b) • (center w false - center w true) := by
  simp only [central,blend,Bool.not_false,Bool.not_true]
  module

theorem central_pos : 0 < 1 - 2*ρ*b := by
  have hsq : (2*ρ*b)^2 = 2/3 := by rw [mul_pow,mul_pow,rho_sq,b_sq]; norm_num
  nlinarith

theorem central_length (hp : Regular w s) (hs : 0 < s) :
    dist (central w false) (central w true) = (ρ-b)*s := by
  rw [dist_eq_norm,central_eq,norm_smul,Real.norm_eq_abs,abs_of_pos central_pos,← dist_eq_norm,
    centers_regular hp hs false true (by decide)]
  linear_combination -2*b*s*rho_sq

end ST.Recipe
end
