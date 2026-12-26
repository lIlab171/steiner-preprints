import CG.Bound

/-! The deletion comparison for the trace itself (S120, §3).
The proof of the lower bound uses the stronger convenience of keeping
the original test form throughout pruning. Here the comparison also
holds for a new root of the newly computed Gram matrix. -/
noncomputable section
open scoped Classical
open Finset
namespace CG
open Tree
variable {ι : Type*} [Fintype ι] {B D z : ι → ι → ℝ}

noncomputable def mix (z : ι → ι → ℝ) (x : ι → ℝ) : ι → ℝ := ∑ j, x j • z j

theorem mix_left (B z : ι → ι → ℝ) (x y : ι → ℝ) :
    form B (mix z x) y = ∑ j, x j * form B (z j) y := by
  have hs (s : Finset ι) : form B (∑ j ∈ s, x j • z j) y =
      ∑ j ∈ s, x j * form B (z j) y := by
    induction s using Finset.induction_on with
    | empty => simp [form,act]
    | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,form_add_left,ih,form_smul_left]
  exact hs univ

theorem mix_right (hb : Lap B) (z : ι → ι → ℝ) (x y : ι → ℝ) :
    form B y (mix z x) = ∑ j, x j * form B y (z j) := by
  rw [hb.form_sym,mix_left]
  exact sum_congr rfl fun j _ => by rw [hb.form_sym]

theorem Potential.mix_atom (hz : Potential B z) (hd : Lap D) (i : ι) :
    form B (mix z (D i)) (atom i) = D i i := by
  rw [mix_left]
  simp only [hz.form_apply,sum_atom_one,mul_one,mul_sub,sum_sub_distrib,← sum_mul,
    hd.zero,zero_mul,sub_zero,sum_atom_right]

theorem mix_square (hb : Lap B) (hd : Lap D) (z : ι → ι → ℝ)
    {u v : Tree ι} (hs : Square (gram u v) D) :
    (∑ i, form B (mix z (D i)) (mix z (D i))) = energy B z u v := by
  calc
    _ = ∑ i, ∑ j, ∑ k, D i j * (D i k * form B (z j) (z k)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [mix_left]
      exact sum_congr rfl fun j _ => by rw [mix_right hb,mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← hs j k,sum_mul]
      exact sum_congr rfl fun i _ => by rw [hd.sym i j,hd.sym i k,mul_assoc]

theorem trace_le_energy (hb : Lap B) (hz : Potential B z) (hd : Lap D)
    {u v : Tree ι} (hs : Square (gram u v) D) :
    2 * tr D ≤ energy B z u v + tr B := by
  rw [← mix_square hb hd z hs,tr,tr,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ht := twice_le hb (mix z (D i)) (atom i)
  rwa [hz.mix_atom hd,form_atom] at ht

theorem Tree.trace_delete (x : ι) (u v : Tree ι) (h : u.tips ∪ v.tips = univ)
    (hb : Lap B) (hs : Square (gram (leaf x) (fork u v)) B)
    (hd : Lap D) (ht : Square (gram u v) D) : tr D ≤ tr B := by
  letI : Nonempty ι := ⟨x⟩
  have hfull : (leaf x).tips ∪ (fork u v).tips = univ := by
    rw [tips,tips,h]
    ext i; simp
  obtain ⟨z,hz⟩ := hb.potential
  have he := energy_delete hb hz x u v
  rw [energy_trace hfull hb hs hz] at he
  linarith only [he,trace_le_energy hb hz hd ht]

theorem Tree.trace_independent (u v : Tree ι) (h : u.tips ∪ v.tips = univ)
    (hb : Lap B) (hs : Square (gram u v) B)
    (hd : Lap D) (ht : Square (gram u v) D) : tr D = tr B := by
  obtain ⟨i,_⟩ := u.tips_nonempty
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨a,ha⟩ := hb.potential
  obtain ⟨b,hb'⟩ := hd.potential
  have h₁ := trace_le_energy hb ha hd ht
  have h₂ := trace_le_energy hd hb' hb hs
  rw [energy_trace h hb hs ha] at h₁
  rw [energy_trace h hd ht hb'] at h₂
  linarith only [h₁,h₂]

end CG
