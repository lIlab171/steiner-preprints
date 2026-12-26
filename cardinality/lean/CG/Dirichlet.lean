import CG.Root

/-! The bilinear form of a Laplacian. Its positivity and its maximum
principle are obtained directly from the sign of the weights. -/
noncomputable section
open scoped Classical
open Finset
namespace CG
variable {ι : Type*} [Fintype ι]

noncomputable def act (B : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ := ∑ j, B i j * x j
noncomputable def form (B : ι → ι → ℝ) (x y : ι → ℝ) : ℝ := ∑ i, act B x i * y i
noncomputable def tr (B : ι → ι → ℝ) : ℝ := ∑ i, B i i

variable {B : ι → ι → ℝ}
@[simp] theorem act_add (B : ι → ι → ℝ) (x y : ι → ℝ) (i : ι) :
    act B (x + y) i = act B x i + act B y i := by
  simp only [act,Pi.add_apply,mul_add,sum_add_distrib]

@[simp] theorem act_sub (B : ι → ι → ℝ) (x y : ι → ℝ) (i : ι) :
    act B (x - y) i = act B x i - act B y i := by
  simp only [act,Pi.sub_apply,mul_sub,sum_sub_distrib]

@[simp] theorem act_smul (B : ι → ι → ℝ) (r : ℝ) (x : ι → ℝ) (i : ι) :
    act B (r • x) i = r * act B x i := by
  simp only [act,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

@[simp] theorem act_atom (B : ι → ι → ℝ) (x i : ι) :
    act B (atom x) i = B i x := sum_atom_right _ _

@[simp] theorem form_add_left (B : ι → ι → ℝ) (x y z : ι → ℝ) :
    form B (x + y) z = form B x z + form B y z := by
  simp only [form,act_add,add_mul,sum_add_distrib]

@[simp] theorem form_add_right (B : ι → ι → ℝ) (x y z : ι → ℝ) :
    form B x (y + z) = form B x y + form B x z := by
  simp only [form,Pi.add_apply,mul_add,sum_add_distrib]

@[simp] theorem form_sub_left (B : ι → ι → ℝ) (x y z : ι → ℝ) :
    form B (x - y) z = form B x z - form B y z := by
  simp only [form,act_sub,sub_mul,sum_sub_distrib]

@[simp] theorem form_sub_right (B : ι → ι → ℝ) (x y z : ι → ℝ) :
    form B x (y - z) = form B x y - form B x z := by
  simp only [form,Pi.sub_apply,mul_sub,sum_sub_distrib]

@[simp] theorem form_smul_left (B : ι → ι → ℝ) (r : ℝ) (x y : ι → ℝ) :
    form B (r • x) y = r * form B x y := by
  simp only [form,act_smul,mul_assoc,mul_sum]

@[simp] theorem form_smul_right (B : ι → ι → ℝ) (r : ℝ) (x y : ι → ℝ) :
    form B x (r • y) = r * form B x y := by
  simp only [form,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

@[simp] theorem form_atom (B : ι → ι → ℝ) (i j : ι) :
    form B (atom i) (atom j) = B j i := by
  rw [form,sum_atom_right,act_atom]

namespace Lap
theorem col (h : Lap B) (i : ι) : ∑ j, B j i = 0 := by
  simp only [h.sym _ i,h.zero]

theorem sum_act (h : Lap B) (x : ι → ℝ) : ∑ i, act B x i = 0 := by
  unfold act
  rw [sum_comm]
  simp only [← sum_mul,h.col,zero_mul,sum_const_zero]

theorem form_sym (h : Lap B) (x y : ι → ℝ) : form B x y = form B y x := by
  simp only [form,act,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h.sym j i]
  ring

theorem pos (h : Lap B) (x : ι → ℝ) : 0 ≤ form B x x := by
  have he : (∑ i, ∑ j, -B i j * (x i - x j)^2) = 2 * form B x x := by
    calc
      _ = ∑ i, ∑ j, (2 * (B i j * x j * x i) - B i j * x i^2 - B i j * x j^2) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
      _ = _ := by
        simp only [sum_sub_distrib,← sum_mul,← mul_sum,h.zero,zero_mul,sub_zero]
        have hz : (∑ i, ∑ j, B i j * x j^2) = 0 := by
          rw [sum_comm]
          simp only [← sum_mul,h.col,zero_mul,sum_const_zero]
        rw [hz,sub_zero]
        rfl
  have hn : 0 ≤ ∑ i, ∑ j, -B i j * (x i - x j)^2 := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    exact mul_nonneg (neg_nonneg.mpr (h.neg i j hij).le) (sq_nonneg _)
  rw [he] at hn
  linarith

theorem maximum (h : Lap B) (x : ι → ℝ) {i : ι} (hi : ∀ j, x j ≤ x i)
    (ha : act B x i ≤ 0) (j : ι) : x j = x i := by
  have hn (k : ι) (_ : k ∈ univ) : 0 ≤ B i k * (x k - x i) := by
    by_cases he : i = k
    · simp [he]
    exact mul_nonneg_of_nonpos_of_nonpos (h.neg _ _ he).le (sub_nonpos.mpr (hi k))
  have hs : ∑ k, B i k * (x k - x i) ≤ 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,h.zero,zero_mul,sub_zero]
    exact ha
  have hj := (sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm hs (sum_nonneg hn)) j (mem_univ j)
  by_cases he : i = j
  · rw [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left (h.neg _ _ he).ne)

end Lap
end CG
