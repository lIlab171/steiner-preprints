import CG.Trace

/-! Energy of a colored tree using a fixed bilinear form and fixed
potentials. Expanding in the leaf basis gives both rotation invariance
and an exact local rule for pruning. -/
noncomputable section
open scoped Classical
open Finset
namespace CG.Tree
variable {ι : Type*} [Fintype ι] (B z : ι → ι → ℝ)

def avg (z : ι → ι → ℝ) : Tree ι → ι → ℝ
  | leaf i => z i
  | fork u v => (1/2 : ℝ) • (avg z u + avg z v)

def part (B z : ι → ι → ℝ) (t : Tree ι) : ℝ :=
  ∑ i, ∑ j, t.phi (atom i) (atom j) * form B (z i) (z j)

def energy (B z : ι → ι → ℝ) (u v : Tree ι) : ℝ :=
  ∑ i, ∑ j, gram u v i j * form B (z i) (z j)

theorem energy_swap (u v : Tree ι) :
    energy B z u v = energy B z v u := by
  unfold energy gram
  simp only [Q_swap u v]

theorem energy_turn (u v w : Tree ι) :
    energy B z (fork u v) w = energy B z u (fork v w) := by
  unfold energy gram
  simp only [Q_turn]

theorem energy_flip (u v w : Tree ι) :
    energy B z (fork u v) w = energy B z (fork v u) w := by
  unfold energy gram
  simp only [Q_flip u v w]

theorem form_avg_left (t : Tree ι) (x : ι → ℝ) :
    form B (avg z t) x = ∑ i, t.mean (atom i) * form B (z i) x := by
  induction t with
  | leaf j =>
    simp only [avg,mean,atom_sym _ j]
    exact (sum_atom_left j (fun i => form B (z i) x)).symm
  | fork u v hu hv =>
    rw [avg,form_smul_left,form_add_left,hu,hv,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mean]
    ring

theorem form_avg_right (t : Tree ι) (x : ι → ℝ) :
    form B x (avg z t) = ∑ i, t.mean (atom i) * form B x (z i) := by
  induction t with
  | leaf j =>
    simp only [avg,mean,atom_sym _ j]
    exact (sum_atom_left j (fun i => form B x (z i))).symm
  | fork u v hu hv =>
    rw [avg,form_smul_right,form_add_right,hu,hv,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mean]
    ring

theorem avg_square (u v : Tree ι) :
    form B (avg z u - avg z v) (avg z u - avg z v) =
    ∑ i, ∑ j, (u.mean (atom i) - v.mean (atom i)) *
      (u.mean (atom j) - v.mean (atom j)) * form B (z i) (z j) := by
  rw [form_sub_left,form_avg_left,form_avg_left,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sub_mul,form_sub_right,form_avg_right,form_avg_right,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

@[simp] theorem part_leaf (i : ι) : part B z (leaf i) = 0 := by simp [part]

theorem part_fork (u v : Tree ι) :
    part B z (fork u v) = part B z u + part B z v +
      3/4 * form B (avg z u - avg z v) (avg z u - avg z v) := by
  unfold part
  rw [avg_square]
  simp only [phi,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem energy_edge (u v : Tree ι) :
    energy B z u v = part B z u + part B z v +
      form B (avg z u - avg z v) (avg z u - avg z v) := by
  unfold energy gram Q part
  rw [avg_square]
  simp only [add_mul,sum_add_distrib]

variable {B z}

theorem energy_trace {u v : Tree ι} (h : u.tips ∪ v.tips = univ)
    (hb : Lap B) (hs : Square (gram u v) B) (hz : Potential B z) :
    energy B z u v = tr B :=
  hz.trace hs (gram_lap h) hb

theorem mixed_avg (hb : Lap B) (hz : Potential B z) (x : ι) (u v : Tree ι) :
    0 ≤ form B (z x - avg z u) (z x - avg z v) := by
  induction u with
  | leaf i =>
    rw [avg]
    induction v with
    | leaf j => exact hz.mixed hb _ _ _
    | fork v w hv hw =>
      rw [avg,form_sub_right,form_smul_right,form_add_right]
      rw [form_sub_right] at hv hw
      linarith
  | fork s t hs ht =>
    rw [avg,form_sub_left,form_smul_left,form_add_left]
    rw [form_sub_left] at hs ht
    linarith

theorem energy_drop (hb : Lap B) (z : ι → ι → ℝ) (x : ι) (u v : Tree ι) :
    energy B z (leaf x) (fork u v) - energy B z u v =
    form B (z x - avg z u) (z x - avg z v) := by
  rw [energy_edge,energy_edge,part_leaf,part_fork]
  simp only [avg,form_sub_left,form_sub_right,form_smul_left,form_smul_right,
    form_add_left,form_add_right,hb.form_sym (avg z u) (z x),
    hb.form_sym (avg z v) (z x),hb.form_sym (avg z v) (avg z u)]
  ring

theorem energy_delete (hb : Lap B) (hz : Potential B z) (x : ι) (u v : Tree ι) :
    energy B z u v ≤ energy B z (leaf x) (fork u v) := by
  rw [← sub_nonneg,energy_drop hb]
  exact mixed_avg hb hz x u v

end CG.Tree
