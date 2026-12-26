import ST.Shapes
import ST.Network

/-!
# Doubling a test frame

The new coordinates come in orthogonal pairs. Their two directions are
the old coordinate and the difference of the new siblings.
-/
noncomputable section
open scoped Classical
open Finset CG CG.Tree CG.Pairing
namespace ST

def R : ℝ := 3 / 2 * b

theorem R_eq : R = Real.sqrt 3 / 2 := by unfold R b; ring
theorem R_sq : R ^ 2 = 3/4 := by unfold R; rw [mul_pow,b_sq]; norm_num
theorem R_pos : 0 < R := by rw [R_eq]; positivity
theorem balance : (2-ρ)*C = R := by rw [mul_comm,coeff]; rfl

variable {ι : Type} [Fintype ι] {u v : CG.Tree ι} {F : ι → ι → ℝ}

/-- Evaluate the old form when each test is supported at one leaf. -/
theorem scaled_form (u v : CG.Tree ι) (i j : ι) (a b : ℝ) :
    CG.Tree.Q u v (fun k => a * atom i k) (fun k => b * atom j k) =
      a*b * gram u v i j := by
  rw [Q_expand]
  simp [atom,mul_ite,ite_mul,mul_assoc]

theorem ortho (a b c d : ℝ) :
    ρ*(a+c)*(ρ*(b+d)) + ρ*(a-c)*(ρ*(b-d)) = a*b+c*d := by
  linear_combination 2*(a*b+c*d)*rho_sq

namespace Double

def s (z : Bool) : ℝ := if z then 1 else -1

def frame (F : ι → ι → ℝ) (x y : ι × Bool) : ℝ :=
  ρ * (F x.1 y.1 / 2 + (s x.2 * R * atom x.1 y.1) * s y.2)

omit [Fintype ι] in
theorem avg (i k : ι) (z : Bool) :
    (twoKids k).mean (atom (i,z)) = (1/2) * atom i k := by
  cases z <;> by_cases e : k = i <;> simp [twoKids,atom,e]

omit [Fintype ι] in
theorem diff (i k : ι) (z : Bool) :
    atom (i,z) (k,true) - atom (i,z) (k,false) = s z * atom i k := by
  cases z <;> by_cases e : k = i <;> simp [s,atom,e]

omit [Fintype ι] in
theorem local_dot (i j k : ι) (z w : Bool) :
    (frame F (i,z) (k,true) * frame F (j,w) (k,true) +
      frame F (i,z) (k,false) * frame F (j,w) (k,false)) =
    (1/2 * (1/2)) * (F i k * F j k) + (twoKids k).phi (atom (i,z)) (atom (j,w)) := by
  simp only [frame,s,if_true,Bool.false_eq_true,if_false,mul_one,mul_neg,← sub_eq_add_neg]
  rw [ortho]
  simp only [twoKids,phi,mean,diff]
  unfold s
  linear_combination ((if z then 1 else -1) * (if w then 1 else -1) * atom i k * atom j k) * R_sq

theorem square (hf : Full u v) (hs : Square (gram u v) F) :
    Square (gram (graft twoKids u) (graft twoKids v)) (frame F) := by
  rintro ⟨i,z⟩ ⟨j,w⟩
  rw [Fintype.sum_prod_type,gram,hf.form]
  simp only [Fintype.sum_bool,local_dot,avg]
  rw [sum_add_distrib,← mul_sum,hs,scaled_form]

theorem work (A t : ℝ) :
    ρ * (ρ * (A/2 + t)) = (ρ * (ρ*A) + t) / 2 := by
  linear_combination t * rho_sq

omit [Fintype ι] in
theorem diag {a : ℝ} (hd : ∀ i, ρ * F i i = a) (x : ι × Bool) :
    ρ * frame F x x = (ρ*a + R)/2 := by
  rcases x with ⟨i,z⟩
  cases z <;> simp [frame,s,work,hd]

omit [Fintype ι] in
theorem sibling {a : ℝ} (hd : ∀ i, ρ * F i i = a) (i : ι) :
    ρ * frame F (i,false) (i,true) = (ρ*a + R)/2 - R ∧
    ρ * frame F (i,true) (i,false) = (ρ*a + R)/2 - R := by
  simp [frame,s,work,hd]
  ring

end Double
end ST
end
