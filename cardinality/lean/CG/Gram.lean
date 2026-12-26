import CG.Form

/-! The Gram form on a surjective coloring is a complete weighted
Laplacian. Strict negativity across colors follows by a quantitative
induction on disjoint nonnegative test functions. -/
noncomputable section
open scoped Classical
open Finset
namespace CG
variable {ι α : Type*}

def atom (i : ι) : ι → ℝ := fun j => if j = i then 1 else 0
@[simp] theorem atom_self (i : ι) : atom i i = 1 := if_pos rfl
theorem atom_of_ne {i j : ι} (h : j ≠ i) : atom i j = 0 := if_neg h
theorem atom_sym (i j : ι) : atom i j = atom j i := by
  by_cases h : i = j
  · rw [h]
  rw [atom_of_ne h,atom_of_ne (Ne.symm h)]

theorem atom_nonneg (i j : ι) : 0 ≤ atom i j := by unfold atom; split <;> norm_num

theorem atom_sum (s : Finset ι) (a : ι → ℝ) {i : ι} (hi : i ∈ s) :
    ∑ j ∈ s, a j * atom j i = a i := by simp [atom,mul_ite,hi]

theorem sum_atom [Fintype ι] (a : ι → ℝ) (i : ι) :
    ∑ j, a j * atom j i = a i := atom_sum _ a (mem_univ i)

structure Lap [Fintype ι] (K : ι → ι → ℝ) : Prop where
  sym : ∀ i j, K i j = K j i
  zero : ∀ i, ∑ j, K i j = 0
  neg : ∀ i j, i ≠ j → K i j < 0

namespace Tree

theorem mean_nonneg (t : Tree α) {f : α → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ t.mean f := by
  induction t with
  | leaf x => exact hf x
  | fork u v hu hv => exact div_nonneg (add_nonneg hu hv) (by norm_num)

theorem mean_atom_pos {t : Tree α} {i : α} (hi : i ∈ t.tips) : 0 < t.mean (atom i) := by
  induction t with
  | leaf x => rw [mean,mem_singleton.mp hi,atom_self]; exact one_pos
  | fork u v hu hv =>
    rw [mean]
    apply half_pos
    rcases mem_union.mp hi with h | h
    · exact add_pos_of_pos_of_nonneg (hu h) (v.mean_nonneg (atom_nonneg i))
    · exact add_pos_of_nonneg_of_pos (u.mean_nonneg (atom_nonneg i)) (hv h)

theorem phi_bound (t : Tree α) {f g : α → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) (hd : ∀ i, f i * g i = 0) :
    t.phi f g + 2 * t.mean f * t.mean g ≤ 0 := by
  induction t with
  | leaf x =>
    rw [phi,mean,mean,mul_assoc,hd]
    norm_num
  | fork u v hu hv =>
    rw [phi,mean,mean]
    have h₁ := mul_nonneg (u.mean_nonneg hf) (u.mean_nonneg hg)
    have h₂ := mul_nonneg (v.mean_nonneg hf) (v.mean_nonneg hg)
    have h₃ := mul_nonneg (u.mean_nonneg hf) (v.mean_nonneg hg)
    have h₄ := mul_nonneg (v.mean_nonneg hf) (u.mean_nonneg hg)
    linarith

theorem Q_neg {u v : Tree α} {i j : α} (hi : i ∈ u.tips ∪ v.tips)
    (hj : j ∈ u.tips ∪ v.tips) (hne : i ≠ j) : Q u v (atom i) (atom j) < 0 := by
  have hd : ∀ x, atom i x * atom j x = 0 := by
    intro x
    by_cases h : x = i
    · rw [h,atom_of_ne hne,mul_zero]
    rw [atom_of_ne h,zero_mul]
  have hu := u.phi_bound (atom_nonneg i) (atom_nonneg j) hd
  have hv := v.phi_bound (atom_nonneg i) (atom_nonneg j) hd
  have h₁ := mean_atom_pos (t := fork u v) hi
  have h₂ := mean_atom_pos (t := fork u v) hj
  rw [mean] at h₁ h₂
  unfold Q
  linarith [mul_pos h₁ h₂]

def gram (u v : Tree α) (i j : α) : ℝ := Q u v (atom i) (atom j)

theorem gram_lap [Fintype α] {u v : Tree α} (h : u.tips ∪ v.tips = univ) :
    Lap (gram u v) := by
  refine ⟨fun i j => Q_sym _ _ _ _,?_,fun i j he => Q_neg
    (by rw [h]; exact mem_univ i) (by rw [h]; exact mem_univ j) he⟩
  intro i
  calc
    ∑ j, gram u v i j = ∑ j, (1:ℝ) * Q u v (atom j) (atom i) := by
      exact sum_congr rfl fun j _ => by rw [one_mul,gram,Q_sym]
    _ = Q u v (fun _ => 1) (atom i) :=
      (Q_sum _ _ _ (fun x _ => (sum_atom (fun _ => 1) x).symm) _).symm
    _ = _ := Q_const (c := 1) (fun _ _ => rfl) _

theorem Q_expand [Fintype α] (u v : Tree α) (f g : α → ℝ) :
    Q u v f g = ∑ i, f i * ∑ j, g j * gram u v i j := by
  rw [Q_sum univ f atom (fun x _ => (sum_atom f x).symm)]
  apply sum_congr rfl
  intro i _
  rw [Q_sym,Q_sum univ g atom (fun x _ => (sum_atom g x).symm)]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [gram,Q_sym]

end Tree
end CG
