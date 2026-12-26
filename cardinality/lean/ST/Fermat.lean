import ST.Construction

/-! The junctions used by the explicit optimal recipes are actual Fermat
points. This checks the geometric step of the doubling construction,
including the central segment of the four-terminal seed. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Pairing
namespace ST.Recipe
variable {ι : Type} {d : ℕ} {s : ℝ}

def IsFermat (x y w z : Point d) : Prop :=
  ∀ u, dist z x + dist z y + dist z w ≤ dist u x + dist u y + dist u w

theorem support (x z u : Point d) :
    dist z x ^ 2 + ⟪z-x,u-z⟫ ≤ dist z x * dist u x := by
  have h := real_inner_le_norm (z-x) (u-x)
  rw [show u-x = u-z+(z-x) by abel,inner_add_right,real_inner_self_eq_norm_sq,
    show u-z+(z-x) = u-x by abel] at h
  rw [dist_eq_norm,dist_eq_norm,add_comm]
  exact h

theorem equilibrium {x y w z : Point d} {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hx : dist z x = r) (hy : dist z y = r) (hw : dist z w = a)
    (hb : a • ((z-x)+(z-y)) + r • (z-w) = 0) :
    IsFermat x y w z := by
  intro u
  have he := congrArg (fun v => ⟪v,u-z⟫) hb
  simp only [inner_add_left,real_inner_smul_left,inner_zero_left] at he
  have h₁ := support x z u
  have h₂ := support y z u
  have h₃ := support w z u
  rw [hx] at h₁
  rw [hy] at h₂
  rw [hw] at h₃
  rw [hx,hy,hw]
  apply le_of_mul_le_mul_left _ (mul_pos ha hr)
  linarith only [he,mul_le_mul_of_nonneg_left h₁ ha.le,
    mul_le_mul_of_nonneg_left h₂ ha.le,mul_le_mul_of_nonneg_left h₃ hr.le]

theorem on_line {x y w z t : Point d} {r a m n : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hx : dist x z = r) (hy : dist y z = r)
    (hw : dist w z = a) (hm : z-half x y = m • t) (hn : z-w = n • t)
    (he : a*2*m + r*n = 0) : IsFermat x y w z := by
  apply equilibrium hr ha ((dist_comm _ _).trans hx)
    ((dist_comm _ _).trans hy) ((dist_comm _ _).trans hw)
  have eq : z-x+(z-y) = (2:ℝ) • (z-half x y) := by unfold half blend; module
  rw [eq,hm,hn,smul_smul,smul_smul,smul_smul,← add_smul,he,zero_smul]

theorem triangle_fermat {p : Option Bool → Point d} (hp : Regular p s) (hs : 0 < s) :
    IsFermat (p (some false)) (p (some true)) (p none) (centroid p) := by
  have h (i : Option Bool) : dist (centroid p) (p i) = b*s :=
    (dist_comm _ _).trans (centroid_dist hp hs i)
  apply equilibrium (mul_pos b_pos hs) (mul_pos b_pos hs) (h _) (h _) (h _)
  unfold centroid half blend
  module

theorem central_fermat {p : Bool × Bool → Point d} (hp : Regular p s) (hs : 0 < s) (i : Bool) :
    IsFermat (p (i,false)) (p (i,true)) (central p (!i)) (central p i) := by
  have ha : 0 < ρ-b := by nlinarith only [rho_pos,rho_sq,b_sq]
  have e : dist (central p (!i)) (central p i) = (ρ-b)*s := by
    cases i
    · exact (dist_comm _ _).trans (central_length hp hs)
    · exact central_length hp hs
  apply on_line (t := center p i-center p (!i)) (m := -ρ*b) (n := 1-2*ρ*b)
    (mul_pos b_pos hs) (mul_pos ha hs) (central_dist hp hs i _) (central_dist hp hs i _) e
  · change central p i - center p i = _
    unfold central blend
    module
  · simp only [central,blend,Bool.not_not]; module
  · linear_combination -2*b*s*rho_sq

theorem split_fermat {p : ι × Bool → Point d} {q : ι → Point d} (hp : Regular p s)
    (hs : 0 < s) {i : ι}
    (hb : dist (q i) (p (i,false)) ^ 2 = dist (q i) (p (i,true)) ^ 2)
    (h : dist (center p i) (q i) = b * (ρ*s)) :
    IsFermat (p (i,false)) (p (i,true)) (q i) (cut p q i) := by
  have ha := mul_pos (sub_pos.mpr rho_lt) (mul_pos b_pos (mul_pos rho_pos hs))
  apply on_line (t := q i-center p i) (m := ρ) (n := ρ-1) (mul_pos b_pos hs) ha
    (children hp hs hb h _) (children hp hs hb h _)
  · rw [cut,blend_last _ rho_lt.le,h]
  · change cut p q i - center p i = _
    unfold cut blend; module
  · unfold cut blend; module
  · linear_combination 2*(1-ρ)*b*s*rho_sq

theorem doubling (r : Recipe) {p : r.Idx × Bool → Point d} (hp : Regular p s) (hs : 0 < s)
    (i : r.Idx) :
    let q := r.junction (center p)
    let z := cut p q i
    dist (center p i) z = b*s/2 ∧
    dist (p (i,false)) z = b*s ∧ dist (p (i,true)) z = b*s ∧
    IsFermat (p (i,false)) (p (i,true)) (q i) z := by
  let L := fun z => dist z (p (i,false)) ^ 2 = dist z (p (i,true)) ^ 2
  obtain ⟨hq,hd,_,_⟩ := r.core (mul_pos rho_pos hs) (centers_regular hp hs) L
    (bisect_stable _ _) (fun j => centers_bisect hp j i)
  exact ⟨removed (hd i),children hp hs (hq i) (hd i) _,children hp hs (hq i) (hd i) _,
    split_fermat hp hs (hq i) (hd i)⟩

end ST.Recipe
end
