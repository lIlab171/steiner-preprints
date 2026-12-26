import ST.Fermat

/-! The four-terminal seed also has the direct description using
the centroid of all four terminals as a temporary neighbour. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing
namespace ST.Recipe
variable {d : ℕ} {s : ℝ} {p : Bool × Bool → Point d}

def middle (p : Bool × Bool → Point d) := half (center p false) (center p true)

theorem middle_eq (p : Bool × Bool → Point d) :
    middle p = (1/4:ℝ) • (p (false,false) + p (false,true) + p (true,false) + p (true,true)) := by
  unfold middle center half blend
  module

theorem middle_junction (p : Bool × Bool → Point d) :
    middle p = half (central p false) (central p true) := by
  simp only [middle,central,Bool.not_false,Bool.not_true,half,blend]
  module

theorem four_seed (hp : Regular p s) (hs : 0 < s) (i : Bool) :
    dist (center p i) (central p i) = b*s/2 ∧
    dist (middle p) (central p i) = (ρ-b)*s/2 ∧
    IsFermat (p (i,false)) (p (i,true)) (middle p) (central p i) := by
  have ha : 0 < ρ-b := by nlinarith only [rho_pos,rho_sq,b_sq]
  have e : dist (middle p) (central p i) = (ρ-b)*s/2 := by
    rw [middle_junction,half,dist_comm]
    cases i
    · rw [blend_first _ (by norm_num),central_length hp hs]; ring
    · rw [blend_last _ (by norm_num),central_length hp hs]; ring
  refine ⟨?_,e,?_⟩
  · rw [central,blend_first _ rho_pos.le,blend_first _ b_pos.le,
        centers_regular hp hs i (!i) (by cases i <;> decide)]
    linear_combination b*s*rho_sq
  apply on_line (t := center p i-center p (!i)) (m := -ρ*b) (n := 1/2-ρ*b)
    (mul_pos b_pos hs) (by positivity) (central_dist hp hs i _) (central_dist hp hs i _) e
  · change central p i - center p i = _
    unfold central blend
    module
  · cases i <;> simp only [middle,central,Bool.not_false,Bool.not_true,half,blend] <;> module
  · linear_combination -b*s*rho_sq

end ST.Recipe
end
