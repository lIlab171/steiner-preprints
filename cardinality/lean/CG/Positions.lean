import CG.Forces
import CG.Bound

/-! A Euclidean realization of the simplexes of colors inside the
*original* force space. Only the Gram matrix of the grouped forces is
needed. The k positions may be chosen independently at each level. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace CG
open Pairing Tree
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K B z : ι → ι → ℝ} {G : ι → H}

noncomputable def lin (G : ι → H) (x : ι → ℝ) : H := ∑ i, x i • G i

theorem lin_sub (G : ι → H) (x y : ι → ℝ) : lin G (x-y) = lin G x - lin G y := by
  simp only [lin,Pi.sub_apply,sub_smul,sum_sub_distrib]

theorem factor_inner (hg : ∀ i j, ⟪G i,G j⟫ = K i j)
    (hs : Square K B) (hb : Lap B) (x y : ι → ℝ) :
    ⟪lin G x,lin G y⟫ = ∑ i, act B x i * act B y i := by
  rw [lin,lin,inner_weighted]
  change _ = form B x (act B y)
  rw [hb.form_sym]
  unfold form
  refine sum_congr rfl fun i _ => ?_
  rw [← hs.act_act hb,mul_comm (act K y i)]
  unfold act
  congr 1
  exact sum_congr rfl fun j _ => by rw [hg,mul_comm]

theorem pos_dist (hg : ∀ i j, ⟪G i,G j⟫ = K i j)
    (hs : Square K B) (hb : Lap B) (hz : Potential B z) {i j : ι} (hij : i ≠ j) :
    dist (ρ • lin G (z i)) (ρ • lin G (z j)) = 1 := by
  have hd : (∑ k, (atom i k - atom j k) * (atom i k - atom j k)) = 2 := by
    simp only [sub_mul,sum_sub_distrib,sum_atom_left,atom_self,
      atom_of_ne hij,atom_of_ne hij.symm]
    norm_num
  rw [dist_eq_norm,← smul_sub,← lin_sub]
  have he : ‖ρ • lin G (z i - z j)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,real_inner_smul_left,real_inner_smul_right,
      factor_inner hg hs hb,← mul_assoc,← sq,rho_sq]
    simp only [hz.diff,hd]
    norm_num
  nlinarith [norm_nonneg (ρ • lin G (z i - z j))]

theorem force_pos (hg : ∀ i j, ⟪G i,G j⟫ = K i j)
    (hs : Square K B) (hb : Lap B) (hz : Potential B z) (i j : ι) :
    ⟪G i,ρ • lin G (z j)⟫ = ρ * B i j := by
  rw [real_inner_smul_right]
  congr 1
  calc
    _ = act K (z j) i := by
      simp only [lin,inner_sum,real_inner_smul_right,hg,act]
      exact sum_congr rfl fun k _ => mul_comm _ _
    _ = _ := by
      rw [hs.act_act hb]
      change (∑ k, B i k * act B (z j) k) = B i j
      simp only [hz _ _,mul_sub,sum_sub_distrib,← sum_mul,hb.zero,
        zero_mul,sub_zero,sum_atom_right]

theorem pos_work (hg : ∀ i j, ⟪G i,G j⟫ = K i j)
    (hs : Square K B) (hb : Lap B) (hz : Potential B z) :
    ∑ i, ⟪G i,ρ • lin G (z i)⟫ = ρ * tr B := by
  rw [tr,mul_sum]
  exact sum_congr rfl fun i _ => force_pos hg hs hb hz i i

theorem positions {u v : Tree ι} (h : u.tips ∪ v.tips = univ)
    (hn : 2 ≤ Fintype.card ι) (hg : ∀ i j, ⟪G i,G j⟫ = gram u v i j) :
    ∃ Y : ι → H, (∀ i j, dist (Y i) (Y j) ≤ 1) ∧
      C * ((Fintype.card ι : ℝ)-1) + (1-C) + surplus (Fintype.card ι) ≤ ∑ i, ⟪G i,Y i⟫ := by
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨B,hb,hs⟩ := (gram_lap h).root
  obtain ⟨z,hz⟩ := hb.potential
  refine ⟨fun i => ρ • lin G (z i),?_,?_⟩
  · intro i j
    by_cases he : i = j
    · rw [he,dist_self]; exact zero_le_one
    exact (pos_dist hg hs hb hz he).le
  · rw [pos_work hg hs hb hz]
    exact trace_bound h hn hb hs hz

end CG
