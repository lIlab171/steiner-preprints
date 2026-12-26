import CG.TraceComparison

/-! Strictness in S120 §3. A second maximum of the voltage would force
every voltage to be equal. Thus one nontrivial color in each branch
suffices for a strictly positive drop even after averaging. -/
noncomputable section
open scoped Classical
open Finset
namespace CG
variable {ι : Type*} [Fintype ι] {B D z : ι → ι → ℝ} {x y w : ι}

theorem Potential.mixed_pos (h : Potential B z) (hb : Lap B) (hy : y ≠ x) (hw : w ≠ x) :
    0 < form B (z x - z y) (z x - z w) := by
  rw [h.eval,sub_pos]
  let v := z x - z w
  change v y < v x
  by_contra! hxy
  have hm (i : ι) : v i ≤ v y := by
    have hi := h.mixed hb x i w
    rw [h.eval] at hi
    exact (sub_nonneg.mp hi).trans hxy
  have ha : act B v y ≤ 0 := by
    unfold v
    rw [h.diff,atom_of_ne hy]
    exact sub_le_self _ (atom_nonneg _ _)
  have hc := hb.maximum v hm ha
  have he : act B v x = 0 := by
    unfold act
    calc
      _ = ∑ j, B x j * v y := sum_congr rfl fun j _ => by rw [hc j]
      _ = _ := by rw [← sum_mul,hb.zero,zero_mul]
  unfold v at he
  rw [h.diff,atom_self,atom_of_ne hw.symm,sub_zero] at he
  exact one_ne_zero he

namespace Tree

theorem mixed_avg_pos (hb : Lap B) (hz : Potential B z) {u v : Tree ι}
    (hi : y ∈ u.tips) (hj : w ∈ v.tips) (hy : y ≠ x) (hw : w ≠ x) :
    0 < form B (z x - avg z u) (z x - avg z v) := by
  induction u with
  | leaf i =>
    rw [avg,← mem_singleton.mp hi]
    induction v with
    | leaf j =>
      rw [avg,← mem_singleton.mp hj]
      exact hz.mixed_pos hb hy hw
    | fork v t hv ht =>
      rw [avg,form_sub_right,form_smul_right,form_add_right]
      rcases mem_union.mp hj with hj | hj
      · have ha := hv hj
        have hn := mixed_avg hb hz x (leaf y) t
        rw [avg,form_sub_right] at hn
        rw [form_sub_right] at ha
        linarith
      · have ha := ht hj
        have hn := mixed_avg hb hz x (leaf y) v
        rw [avg,form_sub_right] at hn
        rw [form_sub_right] at ha
        linarith
  | fork s t hs ht =>
    rw [avg,form_sub_left,form_smul_left,form_add_left]
    rcases mem_union.mp hi with hi | hi
    · have ha := hs hi
      have hn := mixed_avg hb hz x t v
      rw [form_sub_left] at ha hn
      linarith
    · have ha := ht hi
      have hn := mixed_avg hb hz x s v
      rw [form_sub_left] at ha hn
      linarith

theorem trace_delete_lt (u v : Tree ι) (h : u.tips ∪ v.tips = univ)
    (hi : y ∈ u.tips) (hj : w ∈ v.tips) (hy : y ≠ x) (hw : w ≠ x)
    (hb : Lap B) (hs : Square (gram (leaf x) (fork u v)) B)
    (hd : Lap D) (ht : Square (gram u v) D) : tr D < tr B := by
  letI : Nonempty ι := ⟨x⟩
  have hfull : (leaf x).tips ∪ (fork u v).tips = univ := by
    rw [tips,tips,h]
    ext i; simp
  obtain ⟨z,hz⟩ := hb.potential
  have he := mixed_avg_pos hb hz hi hj hy hw
  rw [← energy_drop hb,energy_trace hfull hb hs hz] at he
  linarith only [he,trace_le_energy hb hz hd ht]

omit [Fintype ι] in
theorem gram_delete_same (x : ι) (u v : Tree ι)
    (h : (∀ i ∈ u.tips, i = x) ∨ (∀ j ∈ v.tips, j = x)) :
    gram (leaf x) (fork u v) = gram u v := by
  funext i j
  simp only [gram,Q,phi,mean]
  rcases h with hu | hv
  · have he (k : ι) : u.mean (atom k) = atom k x :=
      mean_const fun l hl => congrArg (atom k) (hu l hl)
    rw [he,he]
    ring
  · have he (k : ι) : v.mean (atom k) = atom k x :=
      mean_const fun l hl => congrArg (atom k) (hv l hl)
    rw [he,he]
    ring

/-- Deleting the leaf preserves the trace exactly when a whole neighboring
branch has its color. This includes a cherry with two equal labels. -/
theorem trace_delete_eq_iff (x : ι) (u v : Tree ι) (h : u.tips ∪ v.tips = univ)
    (hb : Lap B) (hs : Square (gram (leaf x) (fork u v)) B)
    (hd : Lap D) (ht : Square (gram u v) D) :
    tr D = tr B ↔ (∀ i ∈ u.tips, i = x) ∨ (∀ j ∈ v.tips, j = x) := by
  constructor
  · intro he
    by_contra! hn
    obtain ⟨⟨i,hi,hix⟩,⟨j,hj,hjx⟩⟩ := hn
    exact (trace_delete_lt u v h hi hj hix hjx hb hs hd ht).ne he
  · intro he
    rw [gram_delete_same x u v he] at hs
    exact trace_independent u v h hb hs hd ht

end Tree
end CG
