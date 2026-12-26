import NP.Positive

noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

variable {V : Finset (Point d)} {c : Weights d} {a b : Point d}

variable {T : Finset (Edge d)}

theorem S_pos_card (hn : 2 ≤ P.card) : 0 < S P :=
  (mul_pos C_pos (M_pos hn)).trans_le (CG.lower d P hn).2

theorem tight_circuit (hc : Connects P T) (ht : cost T = S P) (h : Circuit P T c) :
    cost T * pairCost P c id = S P ^ 2 := by
  have hu := h.lower (e := d) id
  rw [wire_energy,energy_id] at hu
  refine le_antisymm ((mul_le_mul_of_nonneg_left hu (cost_nonneg T)).trans_eq ?_) ?_
  · rw [ht,sq]
  simpa only [image_id] using (circuit_bound hc h (e := d) id)

def sqGap (P : Finset (Point d)) (i j : Point d) :=
  dist i j ^ 2 - beta P i j ^ 2

def weight (T : Finset (Edge d)) (c : Weights d) (i j : Point d) :=
  cost T * condW c i j

def loss (P : Finset (Point d)) (T : Finset (Edge d)) (c : Weights d) :=
  (∑ i ∈ P, ∑ j ∈ P, weight T c i j * sqGap P i j) / 2

theorem loss_eq (T : Finset (Edge d)) (P : Finset (Point d)) (c : Weights d) :
    loss P T c = cost T * pairCost P c id - cost T * pairCost P c (modelU P) := by
  let H (i j : Point d) := cost T * c i j * sqGap P i j
  have he : ∑ i ∈ P, ∑ j ∈ P, H i j =
      cost T * pairCost P c id - cost T * pairCost P c (modelU P) := by
    simp only [pairCost,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [model_realizes P i hi j hj]
    simp only [id,H,sqGap]
    ring
  rw [← he,loss,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  conv => rhs; rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [weight,condW,H,sqGap,dist_comm j i,beta_comm hj hi]
  ring

theorem loss_nonneg (h : Circuit P T c) : 0 ≤ loss P T c := by
  refine div_nonneg (sum_nonneg fun i hi => sum_nonneg fun j hj => ?_) (by norm_num)
  exact mul_nonneg (mul_nonneg (cost_nonneg T) (add_nonneg (h.valid _ hi _ hj)
    (h.valid _ hj _ hi))) (sub_nonneg.mpr (pow_le_pow_left₀ (beta_nonneg _ _ _)
      (beta_le hi hj) _))

theorem loss_bound (hn : 2 ≤ P.card) (hc : Connects P T) (ht : cost T = S P)
    (h : Circuit P T c) :
    S P ^ 2 - rn P.card ^ 2 * M P ^ 2 ≥ S P ^ 2 - S (P.image (modelU P)) ^ 2 ∧
    S P ^ 2 - S (P.image (modelU P)) ^ 2 ≥ loss P T c ∧ 0 ≤ loss P T c := by
  refine ⟨?_,?_,loss_nonneg h⟩
  · have hm := (model_realizes P).mst (many_nonempty hn)
    have hr := rn_le hn (card_image_of_injOn (model_realizes P).inj)
    rw [hm] at hr
    have hp := mul_nonneg (C_pos.le.trans (C_le_rn hn)) (M_pos hn).le
    rw [← mul_pow]
    exact sub_le_sub_left (pow_le_pow_left₀ hp ((le_div_iff₀ (M_pos hn)).mp hr) 2) _
  rw [loss_eq,tight_circuit hc ht h]
  exact sub_le_sub_left (circuit_bound hc h _) _

theorem weight_pos (hn : 2 ≤ P.card) (hc : Connects P T) (ht : cost T = S P)
    (h : Circuit P T c) (hl : LeavesOnly P T) (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) :
    0 < weight T c a b :=
  mul_pos (ht.symm ▸ S_pos_card hn) (circuit_positive hc hl h ha hb hne)

#print axioms tight_circuit
#print axioms loss_bound
#print axioms weight_pos
end NP
