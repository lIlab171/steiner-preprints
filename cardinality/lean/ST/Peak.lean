import ST.RankTwo

/-! The inverse of I+tK in the rank-two formula. Solve against
the difference between a point mass and a branch distribution.
The potential has its maximum at the point mass, including the case
where that difference vanishes. -/
noncomputable section
open scoped Classical
open Matrix Finset CG CG.Tree
namespace ST.Deletion

variable {ι : Type}

def diff (x : ι) (u : CG.Tree ι) : ι → ℝ := fun i => atom i x - Det.prob u i
def rows (x : ι) (u v : CG.Tree ι) : Matrix (Fin 2) ι ℝ :=
  Matrix.of ![diff x u, diff x v]

theorem mean_le {z : ι → ℝ} {r : ℝ} (h : ∀ j, z j ≤ r) (u : CG.Tree ι) : u.mean z ≤ r := by
  induction u with
  | leaf j => exact h j
  | fork a b ha hb => rw [mean]; linarith

variable [Fintype ι] {t : ℝ} {K : ι → ι → ℝ}

theorem dot (x : ι) (u : CG.Tree ι) (z : ι → ℝ) :
    diff x u ⬝ᵥ z = z x - u.mean z := by
  rw [dotProduct_comm]
  simp only [diff,Det.prob,dotProduct,mul_sub,sum_sub_distrib,sum_atom]
  rw [mean_sum (t := u) univ z atom (fun i _ => (sum_atom z i).symm)]

theorem sum_zero (x : ι) (u : CG.Tree ι) : ∑ i, diff x u i = 0 := by
  have h := dot x u (fun _ => 1)
  rw [mean_const (c := 1) (fun _ _ => rfl),sub_self] at h
  simpa only [dotProduct,mul_one] using h

theorem pos_def (hk : Lap K) (ht : 0 < t) : (1 + t • Matrix.of K).PosDef := by
  have hid : (1 : Matrix ι ι ℝ).PosDef := by
    refine ⟨isHermitian_one,fun x hx => ?_⟩
    rw [one_mulVec,star_trivial]
    have hn : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg _
    exact hn.lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  apply hid.add_posSemidef
  have hh := Spectral.psd hk
  constructor
  · rw [Matrix.IsHermitian,conjTranspose_smul,star_trivial,hh.isHermitian.eq]
  · intro x
    rw [smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]
    exact mul_nonneg ht.le (hh.2 x)

theorem maximum (hk : Lap K) (ht : 0 < t) (x : ι) (v : CG.Tree ι) (z : ι → ℝ)
    (he : (1 + t • Matrix.of K) *ᵥ z = diff x v) : ∀ j, z j ≤ z x := by
  rw [add_mulVec,one_mulVec,smul_mulVec_assoc] at he
  have hz (i : ι) : z i + t * act K z i = diff x v i := congrFun he i
  have hs := congrArg (fun f : ι → ℝ => ∑ i, f i) he
  change (∑ i, (z i + t*act K z i)) = ∑ i, diff x v i at hs
  rw [sum_add_distrib,← mul_sum,hk.sum_act,mul_zero,add_zero,sum_zero] at hs
  have hne : (univ : Finset ι).Nonempty := ⟨x,mem_univ _⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ z hne
  have hm (j : ι) := hi j (mem_univ _)
  by_cases h : i = x
  · exact h ▸ hm
  have hp : 0 ≤ z i := by
    by_contra! hlt
    have hc : (∑ j, z j) < ∑ _j : ι, (0:ℝ) :=
      sum_lt_sum_of_nonempty hne fun j _ => (hm j).trans_lt hlt
    rw [hs,sum_const_zero] at hc
    exact (lt_irrefl _ hc).elim
  have hd : diff x v i ≤ 0 := by
    rw [diff,atom_of_ne (Ne.symm h)]
    exact sub_nonpos.mpr (v.mean_nonneg (atom_nonneg i))
  have ha : act K z i ≤ 0 := by
    apply le_of_not_gt
    intro hgt
    have e := mul_pos ht hgt
    linarith only [hz i,hp,hd,e]
  intro j
  exact (hm j).trans_eq (hk.maximum z hm ha x).symm

theorem mixed (hk : Lap K) (ht : 0 < t) (x : ι) (u v : CG.Tree ι) :
    0 ≤ (rows x u v * (1 + t • Matrix.of K)⁻¹ * (rows x u v)ᴴ) 0 1 := by
  let A : Matrix ι ι ℝ := 1 + t • Matrix.of K
  let z := A⁻¹ *ᵥ diff x v
  have he : A *ᵥ z = diff x v := by
    have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr (pos_def hk ht).det_pos.ne'
    unfold z
    rw [mulVec_mulVec,mul_nonsing_inv A hu,one_mulVec]
  have hh : (rows x u v)ᴴ = (rows x u v)ᵀ := by ext; simp
  rw [hh,Matrix.mul_assoc,Matrix.mul_apply]
  change 0 ≤ diff x u ⬝ᵥ z
  rw [dot]
  exact sub_nonneg.mpr (mean_le (maximum hk ht x v z he) u)

end ST.Deletion
end
