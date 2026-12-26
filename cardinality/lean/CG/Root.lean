import CG.Iteration

/-! The fixed point gives a symmetric Laplacian square root. Its row
sums follow from the squared norm of the sum of the columns. -/
noncomputable section
open scoped Classical
open Finset
namespace CG
variable {ι : Type*} [Fintype ι]

def Square (K B : ι → ι → ℝ) : Prop :=
  ∀ i j, ∑ k, B i k * B j k = K i j

theorem sum_atom_left (i : ι) (f : ι → ℝ) : ∑ j, atom i j * f j = f i := by
  simp [atom,ite_mul]

theorem sum_atom_right (i : ι) (f : ι → ℝ) : ∑ j, f j * atom i j = f i := by
  simp [atom,mul_ite]

@[simp] theorem sum_atom_one (i : ι) : ∑ j, atom i j = 1 := by
  simp [atom]

variable {K B : ι → ι → ℝ}

theorem Square.zero (hs : Square K B) (hk : Lap K)
    (hb : ∀ i j, B i j = B j i) (i : ι) : ∑ j, B i j = 0 := by
  let s := fun k => ∑ j, B j k
  have hv (j : ι) : ∑ k, B j k * s k = 0 := by
    simp only [s,mul_sum]
    rw [sum_comm]
    simp only [hs _ _,hk.zero]
  have he : ∑ k, s k * s k = 0 := by
    calc
      _ = ∑ k, ∑ j, B j k * s k := by
        exact sum_congr rfl fun k _ => sum_mul univ (fun j => B j k) (s k)
      _ = _ := by rw [sum_comm]; simp only [hv,sum_const_zero]
  have hi := (sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (s k))).mp he i (mem_univ i)
  calc
    _ = s i := sum_congr rfl fun j _ => hb _ _
    _ = 0 := by nlinarith

open Iteration

theorem Lap.walk (hk : Lap K) :
    ∃ c : ℝ, 0 < c ∧ Walk (fun i j => atom i j - K i j / c) := by
  let D := insert (0 : ℝ) (univ.image fun i => K i i)
  have hD : D.Nonempty := ⟨0,mem_insert_self ..⟩
  let c := D.max' hD + 1
  have hp : 0 < c := by
    have hd := le_max' D 0 (mem_insert_self ..)
    unfold c
    linarith
  refine ⟨c,hp,⟨?_,fun i j => by rw [atom_sym i j,hk.sym i j],?_⟩⟩
  · intro i j
    apply sub_nonneg.mpr
    by_cases hij : i = j
    · subst j
      rw [atom_self,div_le_iff₀ hp,one_mul]
      have hd := le_max' D (K i i) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
      unfold c
      linarith
    rw [atom_of_ne (Ne.symm hij)]
    exact div_nonpos_of_nonpos_of_nonneg (hk.neg i j hij).le hp.le
  · intro i
    rw [sum_sub_distrib,← sum_div,hk.zero,sum_atom_one]
    ring

theorem Lap.root (hk : Lap K) : ∃ B, Lap B ∧ Square K B := by
  obtain ⟨c,hc,hw⟩ := hk.walk
  let W := fun i j => atom i j - K i j / c
  let Y := limit W
  let B := fun i j => Real.sqrt c * (atom i j - Y i j)
  have hy (i j : ι) : Y i j = Y j i := sym_limit hw _ _
  have hsym (i j : ι) : B i j = B j i := by
    unfold B
    rw [atom_sym i j,hy i j]
  have hsq : Square K B := by
    intro i j
    have hf : ∑ k, Y i k * Y j k = 2 * Y i j - W i j := by
      have ht : Y i j = (W i j + ∑ k, Y i k * Y k j)/2 := fixed hw _ _
      rw [show (∑ k, Y i k * Y j k) = ∑ k, Y i k * Y k j from
        sum_congr rfl fun k _ => by rw [hy j k]]
      rw [eq_sub_iff_add_eq,add_comm,← (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mp ht,mul_comm]
    calc
      _ = ∑ k, c * (atom i k * atom j k - atom i k * Y j k -
            Y i k * atom j k + Y i k * Y j k) := by
          apply sum_congr rfl
          intro k _
          unfold B
          rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hc.le]
          ring
      _ = _ := by
          rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
            sum_atom_right,sum_atom_left,sum_atom_right,hf,hy j i]
          unfold W
          field_simp
          ring
  refine ⟨B,⟨hsym,hsq.zero hk hsym,?_⟩,hsq⟩
  intro i j hij
  have hp : 0 < W i j := by
    unfold W
    rw [atom_of_ne (Ne.symm hij)]
    exact sub_pos.mpr (div_neg_of_neg_of_pos (hk.neg _ _ hij) hc)
  have hv : 0 < Y i j := (half_pos hp).trans_le (Iteration.lower hw _ _)
  unfold B
  rw [atom_of_ne (Ne.symm hij)]
  exact mul_neg_of_pos_of_neg (Real.sqrt_pos.2 hc) (sub_neg.mpr hv)

end CG
