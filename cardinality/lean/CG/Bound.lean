import CG.Prune
import CG.Axes

/-! The branch estimate telescopes in the energy of the fixed
Laplacian. At the central edge the same test with coefficient one
suffices. No normalization by a possibly small q is required. -/
noncomputable section
open scoped Classical
open Finset
namespace CG.Tree
open Pairing
variable {ι : Type*} [Fintype ι] {B z : ι → ι → ℝ}

theorem twice_le (hb : Lap B) (x y : ι → ℝ) :
    2 * form B x y ≤ form B x x + form B y y := by
  have hp := hb.pos (x-y)
  rw [form_sub_left,form_sub_right,form_sub_right,hb.form_sym y x] at hp
  linarith

theorem test (hb : Lap B) (hz : Potential B z) {u v : Tree ι}
    (huv : (fork u v).Unique) (r : ℝ) :
    r * (u.q + v.q) ≤ ρ *
      (r^2 * form B (avg z u - avg z v) (avg z u - avg z v) +
        form B u.w u.w + form B v.w v.w - form B (fork u v).w (fork u v).w) := by
  have ht := twice_le hb (r • (avg z u - avg z v)) (ρ • (u.w - v.w))
  rw [form_smul_left,form_smul_right,cross hz huv,form_smul_left,form_smul_right,
    eq_sub_of_add_eq (balance B u v)] at ht
  have he : ρ * (2 * (r * (ρ * (u.q + v.q)))) = r * (u.q + v.q) := by
    linear_combination (2 * r * (u.q + v.q)) * rho_sq
  linarith only [he,mul_le_mul_of_nonneg_left ht rho_pos.le]

theorem fork_test (hb : Lap B) (hz : Potential B z) {u v : Tree ι}
    (huv : (fork u v).Unique) :
    2 * C * (u.q + v.q - (fork u v).q) ≤ ρ *
      (3/4 * form B (avg z u - avg z v) (avg z u - avg z v) +
        form B u.w u.w + form B v.w v.w - form B (fork u v).w (fork u v).w) := by
  have ht := test hb hz huv (3 / 2 * b)
  have he : (3 / 2 * b) ^ 2 = 3 / 4 := by rw [mul_pow,b_sq]; norm_num
  rw [he,← coeff] at ht
  rw [q]
  linarith only [ht]

theorem branch_bound (hb : Lap B) (hz : Potential B z)
    {t : Tree ι} (ht : t.Unique) :
    2 * C * ((t.num : ℝ) - t.q) ≤
    ρ * (part B z t + (∑ i ∈ t.tips, B i i) - form B t.w t.w) := by
  induction t with
  | leaf i => simp [q,w]
  | fork u v hu hv =>
    have hs := fork_test hb hz ht
    rw [Unique] at ht
    rw [num,Nat.cast_add,part_fork,tips,sum_union ht.2.2]
    linarith only [hs,hu ht.1,hv ht.2.1]

theorem distinct_bound (hb : Lap B) (hz : Potential B z)
    {u v : Tree ι} (h : u.tips ∪ v.tips = univ) (huv : (fork u v).Unique) :
    2 * (C * ((Fintype.card ι : ℝ) - 1) + 1 - C + surplus (Fintype.card ι)) ≤
      ρ * (energy B z u v + tr B) := by
  have hc : Fintype.card ι = u.num + v.num := by
    simpa only [tips,h,card_univ,num] using unique_iff.mp huv
  have he := test hb hz huv 1
  have hu := branch_bound hb hz (t := u) huv.1
  have hv := branch_bound hb hz (t := v) huv.2.1
  have hs : tr B = (∑ i ∈ u.tips, B i i) + ∑ i ∈ v.tips, B i i := by
    rw [← sum_union huv.2.2,h,tr]
  have hl := mul_nonneg rho_pos.le (hb.pos (fork u v).w)
  have hq := surplus_le u v
  rw [hc,Nat.cast_add,energy_edge,hs]
  linarith only [he,hu,hv,hl,hq]

theorem trace_bound {u v : Tree ι} (h : u.tips ∪ v.tips = univ)
    (hn : 2 ≤ Fintype.card ι) (hb : Lap B) (hs : Square (gram u v) B)
    (hz : Potential B z) :
    C * ((Fintype.card ι : ℝ) - 1) + (1-C) + surplus (Fintype.card ι) ≤ ρ * tr B := by
  obtain ⟨s,t,hst,hu,he⟩ := prune hb hz hn u v h
  rw [energy_trace h hb hs hz] at he
  have ht := distinct_bound hb hz hst hu
  linarith only [ht,mul_le_mul_of_nonneg_left he rho_pos.le]

end CG.Tree
