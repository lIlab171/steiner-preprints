import CG.Energy
import CG.PairGeometry

/-! Test vectors on the tree with distinct leaves. The scalar q is the
mean of the on-support coordinates of the vector w. -/
noncomputable section
open scoped Classical
open Finset
namespace CG.Tree
open Pairing
variable {ι : Type*}

def w : Tree ι → ι → ℝ
  | leaf i => atom i
  | fork u v => ρ • (u.w + v.w)

def q : Tree ι → ℝ
  | leaf _ => 1
  | fork u v => ρ * (u.q + v.q) / 2

theorem q_le (t : Tree ι) : t.q ≤ 1 := by
  induction t with
  | leaf i => exact le_rfl
  | fork u v hu hv =>
    rw [q]
    linarith [mul_le_mul_of_nonneg_left (add_le_add hu hv) rho_pos.le,rho_lt]

/-- At least one branch is a fork for three or more distinct colors. -/
theorem q_fork (u v : Tree ι) : (fork u v).q ≤ ρ := by
  rw [q]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add u.q_le v.q_le) rho_pos.le]

theorem q_pair {u v : Tree ι} (h : 3 ≤ u.num + v.num) : u.q + v.q ≤ 1 + ρ := by
  cases u with
  | fork a b => linarith only [q_fork a b,v.q_le]
  | leaf i =>
    cases v with
    | fork a b => rw [q]; linarith only [q_fork a b]
    | leaf j => simp at h

def margin : ℝ := (C - 1/2)*(1-ρ)

theorem margin_pos : 0 < margin :=
  mul_pos (sub_pos.mpr C_bounds.1) (sub_pos.mpr rho_lt)

def surplus (k : ℕ) : ℝ := if 3 ≤ k then margin else 0

theorem surplus_le (u v : Tree ι) :
    2 * surplus (u.num + v.num) ≤ (2*C-1) * (2-u.q-v.q) := by
  have h : 0 ≤ 2*C-1 := by linarith [C_bounds.1]
  unfold surplus
  split
  · rename_i hn
    have ht : 1-ρ ≤ 2-u.q-v.q := by linarith only [q_pair hn]
    unfold margin
    linarith only [mul_le_mul_of_nonneg_left ht h]
  · rw [mul_zero]
    exact mul_nonneg h (by linarith only [u.q_le,v.q_le])

theorem w_support {i : ι} {t : Tree ι} (h : i ∉ t.tips) : t.w i = 0 := by
  induction t with
  | leaf x => exact atom_of_ne (fun he => h (mem_singleton.mpr he))
  | fork u v hu hv =>
    simp only [tips,mem_union,not_or] at h
    simp only [w,Pi.smul_apply,Pi.add_apply,hu h.1,hv h.2,add_zero,smul_zero]

theorem mean_w_disjoint {u v : Tree ι} (hd : Disjoint u.tips v.tips) :
    u.mean v.w = 0 := mean_const fun _ hi => w_support (split_disjoint hd hi)

theorem mean_add (t : Tree ι) (x y : ι → ℝ) :
    t.mean (x + y) = t.mean x + t.mean y := by
  induction t with
  | leaf i => rfl
  | fork u v hu hv => rw [mean,hu,hv,mean,mean]; ring

theorem mean_smul (t : Tree ι) (c : ℝ) (x : ι → ℝ) :
    t.mean (c • x) = c * t.mean x := by
  induction t with
  | leaf i => rfl
  | fork u v hu hv => rw [mean,hu,hv,mean]; ring

theorem mean_w {t : Tree ι} (h : t.Unique) : t.mean t.w = t.q := by
  induction t with
  | leaf i => rw [w,mean,atom_self,q]
  | fork u v hu hv =>
    rw [Unique] at h
    rw [w,mean,mean_smul,mean_smul,mean_add,mean_add,
      mean_w_disjoint h.2.2,mean_w_disjoint h.2.2.symm,hu h.1,hv h.2.1,q]
    ring

variable [Fintype ι] {B z : ι → ι → ℝ}

theorem form_mean (hz : Potential B z) (t : Tree ι) (x : ι → ℝ) :
    form B (avg z t) x = t.mean x - 1 / (Fintype.card ι : ℝ) * ∑ i, x i := by
  induction t with
  | leaf i => exact hz.form_apply i x
  | fork u v hu hv =>
    rw [avg,form_smul_left,form_add_left,hu,hv,mean]
    ring

theorem cross (hz : Potential B z) {u v : Tree ι} (h : (fork u v).Unique) :
    form B (avg z u - avg z v) (u.w - v.w) = u.q + v.q := by
  rw [Unique] at h
  rw [form_sub_right,form_sub_left,form_sub_left,form_mean hz,form_mean hz,
    form_mean hz,form_mean hz,mean_w_disjoint h.2.2,mean_w_disjoint h.2.2.symm,
    mean_w h.1,mean_w h.2.1]
  ring

theorem balance (B : ι → ι → ℝ) (u v : Tree ι) :
    form B (ρ • (u.w - v.w)) (ρ • (u.w - v.w)) +
      form B (fork u v).w (fork u v).w =
      form B u.w u.w + form B v.w v.w := by
  rw [w]
  simp only [form_smul_left,form_smul_right,form_sub_left,form_sub_right,
    form_add_left,form_add_right]
  linear_combination (2 * (form B u.w u.w + form B v.w v.w)) * rho_sq

end CG.Tree
