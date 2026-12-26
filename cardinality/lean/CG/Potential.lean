import CG.Dirichlet
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Solve B zₓ = eₓ − 1/k by adding the matrix of ones. The choice of
gauge is immaterial. The maximum principle gives the required nonnegative
mixed differences, even though the Gram matrices before and after
deleting a leaf need not be ordered. -/
noncomputable section
open scoped Classical
open Finset
namespace CG
variable {ι : Type*} [Fintype ι] {B z : ι → ι → ℝ}

noncomputable def aug (B : ι → ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := act B x i + ∑ j, x j
  map_add' x y := by
    ext i
    simp only [Pi.add_apply,act_add,sum_add_distrib]
    ring
  map_smul' r x := by
    ext i
    simp only [Pi.smul_apply,act_smul,smul_eq_mul,← mul_sum,RingHom.id_apply,mul_add]

def Potential (B z : ι → ι → ℝ) : Prop :=
  ∀ i j, act B (z i) j = atom i j - 1 / (Fintype.card ι : ℝ)

namespace Lap
variable [Nonempty ι]

theorem aug_eq (h : Lap B) {x y : ι → ℝ} (he : aug B x = y)
    (hy : ∑ i, y i = 0) : ∑ i, x i = 0 ∧ act B x = y := by
  have ha (i : ι) : act B x i + ∑ j, x j = y i := congrFun he i
  have hs : ∑ i, (act B x i + ∑ j, x j) = 0 := (sum_congr rfl fun i _ => ha i).trans hy
  rw [sum_add_distrib,h.sum_act,zero_add,sum_const,card_univ,nsmul_eq_mul] at hs
  have hp : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hx := (mul_eq_zero.mp hs).resolve_left hp
  exact ⟨hx,funext fun i => by simpa only [hx,add_zero] using ha i⟩

theorem aug_injective (h : Lap B) : Function.Injective (aug B) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨hs,ha⟩ := h.aug_eq hx (by simp)
  obtain ⟨i,_,hi⟩ := exists_max_image univ x univ_nonempty
  have hc := h.maximum x (fun j => hi j (mem_univ j)) (le_of_eq (congrFun ha i))
  have he : (∑ _ : ι, x i) = 0 := (sum_congr rfl fun j _ => (hc j).symm).trans hs
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  have hp : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact funext fun j => (hc j).trans ((mul_eq_zero.mp he).resolve_left hp)

theorem potential (h : Lap B) : ∃ z, Potential B z := by
  have hf := LinearMap.injective_iff_surjective.mp h.aug_injective
  let y (i j : ι) := atom i j - 1 / (Fintype.card ι : ℝ)
  have hy (i : ι) : ∑ j, y i j = 0 := by
    have hp : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold y
    rw [sum_sub_distrib,sum_atom_one,sum_const,card_univ,nsmul_eq_mul,
      mul_one_div_cancel hp,sub_self]
  choose z hz using fun i => hf (y i)
  exact ⟨z,fun i j => congrFun (h.aug_eq (hz i) (hy i)).2 j⟩

end Lap
namespace Potential

theorem diff (h : Potential B z) (i j k : ι) :
    act B (z i - z j) k = atom i k - atom j k := by
  rw [act_sub,h _ _,h _ _,sub_sub_sub_cancel_right]

theorem eval (h : Potential B z) (i j : ι) (x : ι → ℝ) :
    form B (z i - z j) x = x i - x j := by
  unfold form
  simp only [h.diff,sub_mul,sum_sub_distrib,sum_atom_left]

theorem mixed (h : Potential B z) (hb : Lap B) (x y w : ι) :
    0 ≤ form B (z x - z y) (z x - z w) := by
  rw [h.eval]
  let v := z x - z w
  obtain ⟨i,_,hi⟩ := exists_max_image univ v ⟨x,mem_univ _⟩
  have hm (j : ι) := hi j (mem_univ j)
  change 0 ≤ v x - v y
  apply sub_nonneg.mpr
  by_cases hx : i = x
  · rw [← hx]; exact hm y
  have ha : act B v i ≤ 0 := by
    unfold v
    rw [h.diff,atom_of_ne hx]
    exact sub_le_self _ (atom_nonneg _ _)
  exact (hm y).trans (hb.maximum v hm ha x).symm.le

end Potential
end CG
