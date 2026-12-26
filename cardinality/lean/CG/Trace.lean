import CG.Potential

/-! Trace identity with a *fixed* potential field. In later reductions
only the scalar Gram matrix on the left changes. -/
noncomputable section
open scoped Classical
open Finset
namespace CG
variable {ι : Type*} [Fintype ι] {K B z : ι → ι → ℝ}

theorem Square.act_act (hs : Square K B) (hb : Lap B) (x : ι → ℝ) (i : ι) :
    act K x i = act B (act B x) i := by
  simp only [act,← hs _ _,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  rw [hb.sym j k,mul_assoc]

theorem Potential.form_apply (hz : Potential B z) (i : ι) (x : ι → ℝ) :
    form B (z i) x = x i - (1 / (Fintype.card ι : ℝ)) * ∑ j, x j := by
  simp only [form,hz _ _,sub_mul,sum_sub_distrib,sum_atom_left,← mul_sum]

theorem Potential.trace (hz : Potential B z) (hs : Square K B) (hk : Lap K)
    (hb : Lap B) : (∑ i, ∑ j, K i j * form B (z i) (z j)) = tr B := by
  unfold tr
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ j, K i j * (z i j - (1 / (Fintype.card ι : ℝ)) * ∑ k, z i k) :=
      sum_congr rfl fun j _ => by rw [hb.form_sym,hz.form_apply]
    _ = act K (z i) i := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hk.zero,zero_mul,sub_zero,act]
    _ = _ := by
      rw [hs.act_act hb]
      unfold act
      change (∑ j, B i j * act B (z i) j) = B i i
      simp only [hz _ _,mul_sub,sum_sub_distrib,← sum_mul,hb.zero,
        zero_mul,sub_zero,sum_atom_right]

end CG
