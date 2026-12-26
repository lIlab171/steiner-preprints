import ST.Spectrum

/-! A two-column determinant calculation for deleting a color occurrence.
The correction to 1 is -2r H₀₁ - r² det H. Here H is a positive
semidefinite Gram matrix for the inverse of the original matrix. -/
noncomputable section
open scoped Classical
open Matrix Finset
namespace ST.Deletion

def J (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, -r; -r, 0]

theorem det_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (h : A.PosSemidef) : 0 ≤ A.det := by
  rw [h.isHermitian.det_eq_prod_eigenvalues]
  exact prod_nonneg fun i _ => h.eigenvalues_nonneg i

theorem correction {r : ℝ} (hr : 0 ≤ r) {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hh : H.PosSemidef) (hp : 0 ≤ H 0 1) : (1 + J r * H).det ≤ 1 := by
  have hs : H 1 0 = H 0 1 := hh.isHermitian.apply 0 1
  have he : (1 + J r * H).det = 1 - 2*r*H 0 1 - r^2*H.det := by
    simp only [Matrix.det_fin_two,Matrix.add_apply,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two,hs]
    norm_num [J]
    ring
  rw [he]
  have hD : 0 ≤ H.det := det_nonneg hh
  exact le_trans (sub_le_self _ (mul_nonneg (sq_nonneg r) hD))
    (sub_le_self 1 (show 0 ≤ 2*r*H 0 1 by positivity))

variable {ι : Type} [Fintype ι]

theorem rank_two {A : Matrix ι ι ℝ} (hA : A.PosDef) (V : Matrix (Fin 2) ι ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ (V * A⁻¹ * Vᴴ) 0 1) :
    (A + Vᴴ * (J r * V)).det ≤ A.det := by
  have ht := hA.det_pos
  have h : A + Vᴴ * (J r * V) = A * (1 + (A⁻¹ * Vᴴ) * (J r * V)) := by
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc A,← Matrix.mul_assoc A,
      mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ht.ne'),Matrix.one_mul]
  rw [h,det_mul,det_one_add_mul_comm,Matrix.mul_assoc (J r),← Matrix.mul_assoc V]
  exact mul_le_of_le_one_right ht.le
    (correction hr (hA.inv.posSemidef.mul_mul_conjTranspose_same V) hp)

end ST.Deletion
end
