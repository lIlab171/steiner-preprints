import ST.Double
import CG.PathGram

/-! The unit diagonal, the path formula from CG and the Laplacian
square root on the doubled tree. -/
noncomputable section
open scoped Classical
open Finset CG CG.Tree CG.Pairing
namespace ST
variable {ι : Type} {u v : CG.Tree ι} {i : ι}

theorem outside {t : CG.Tree ι} (hi : i ∉ t.tips) : ∀ j ∈ t.tips, atom i j = 0 :=
  fun _ hj => atom_of_ne (fun e => hi (e ▸ hj))

theorem local_diagonal {t : CG.Tree ι} (ht : t.Unique) (hi : i ∈ t.tips) :
    t.phi (atom i) (atom i) + t.mean (atom i)^2 = 1 := by
  induction t with
  | leaf j =>
    rw [mem_singleton.mp hi,phi,mean,atom_self]; norm_num
  | fork a b ha hb =>
    rw [CG.Tree.Unique] at ht
    rw [phi,mean]
    rcases mem_union.mp hi with h | h
    · have e := outside (split_disjoint ht.2.2 h)
      rw [phi_const e,mean_const e]
      linear_combination ha ht.1 h
    · have e := outside (split_disjoint ht.2.2.symm h)
      rw [phi_const e,mean_const e]
      linear_combination hb ht.2.1 h

variable [Fintype ι] {F : ι → ι → ℝ}

theorem Full.diagonal (hf : Full u v) (i : ι) : gram u v i i = 1 := by
  have ht := hf.once
  rw [CG.Tree.Unique] at ht
  rw [gram,CG.Tree.Q]
  rcases mem_union.mp (show i ∈ u.tips ∪ v.tips by rw [hf.all]; exact mem_univ _) with h | h
  · have e := outside (split_disjoint ht.2.2 h)
    rw [phi_const e,mean_const e]
    linear_combination local_diagonal ht.1 h
  · have e := outside (split_disjoint ht.2.2.symm h)
    rw [phi_const e,mean_const e]
    linear_combination local_diagonal ht.2.1 h

theorem Full.path (hf : Full u v) {i j : ι} (h : i ≠ j) :
    gram u v i j = -2 / (2:ℝ) ^ pathLength u v i j :=
  gram_path hf.once (hf.all.symm ▸ mem_univ _) (hf.all.symm ▸ mem_univ _) h

theorem Full.row (hf : Full u v) (hs : Square (gram u v) F) (i : ι) : F i i ^ 2 ≤ 1 := by
  rw [← hf.diagonal i,← hs i i,sq]
  exact single_le_sum (f := fun k => F i k * F i k)
    (fun k _ => mul_self_nonneg (F i k)) (mem_univ i)

namespace Double

theorem lap (hf : Full u v) (hs : Square (gram u v) F) (hb : Lap F) : Lap (frame F) := by
  have he : ∀ i j, frame F i j = frame F j i := by
    rintro ⟨i,z⟩ ⟨j,w⟩
    simp only [frame,hb.sym i j,atom_sym i j]
    ring
  refine ⟨he,(square hf hs).zero (gram_lap hf.double.all) he,?_⟩
  rintro ⟨i,z⟩ ⟨j,w⟩ h
  apply mul_neg_of_pos_of_neg rho_pos
  by_cases hij : i = j
  · subst j
    have hlt : F i i / 2 - R < 0 := by
      nlinarith only [hf.row hs i,R_sq,R_pos]
    cases z <;> cases w <;> simp [s] at h ⊢ <;> linarith
  · simp only [atom_of_ne (Ne.symm hij),mul_zero,zero_mul,add_zero]
    exact div_neg_of_neg_of_pos (hb.neg i j hij) (by norm_num)

end Double
end ST
end
