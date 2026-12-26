import ST.Determinant
import ST.Products
import CG.Dirichlet
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! Diagonalize the positive Laplacian square roots, never their
inverses. The product argument applies also to the constant mode. -/
noncomputable section
open scoped Classical
open Finset Matrix
namespace ST.Spectral
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {B K : ι → ι → ℝ} {D L : κ → κ → ℝ}

theorem psd (h : CG.Lap B) : (Matrix.of B).PosSemidef := by
  constructor
  · exact Matrix.ext fun i j => by
      rw [conjTranspose_apply,star_trivial,of_apply,of_apply,h.sym]
  · intro x
    rw [star_trivial,dotProduct_comm]
    exact h.pos x

theorem square (h : CG.Lap B) (hs : CG.Square K B) :
    Matrix.of K = Matrix.of B * Matrix.of B := by
  ext i j
  rw [of_apply,Matrix.mul_apply,← hs i j]
  exact sum_congr rfl fun k _ => by rw [of_apply,of_apply,h.sym j k]

theorem det_aux {x : ι → ℝ} {A U V : Matrix ι ι ℝ} (h : A = U * diagonal x * V)
    (hu : U*V = 1) (hv : V*U = 1) (t : ℝ) :
    (1 + t • (A*A)).det = ∏ i, (1+t*(x i)^2) := by
  have he : A*A = U * (diagonal x * diagonal x) * V := by
    rw [h,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U * diagonal x) V,
      hv,Matrix.mul_one,Matrix.mul_assoc U]
  have e : 1 + t • (A*A) = U * (1 + t • (diagonal x * diagonal x)) * V := by
    rw [he,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,
      Matrix.smul_mul,hu]
  have hd : V.det * U.det = 1 := by rw [← det_mul,hv,det_one]
  rw [e,det_mul,det_mul,mul_comm _ V.det,← mul_assoc,hd,one_mul,
    diagonal_mul_diagonal,← diagonal_smul,← diagonal_one,diagonal_add,det_diagonal]
  simp only [Pi.smul_apply,smul_eq_mul,pow_two]

theorem values (h : CG.Lap B) (hs : CG.Square K B) :
    ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ CG.tr B = ∑ i, x i ∧
      ∀ t : ℝ, (1 + t • Matrix.of K).det = ∏ i, (1+t*(x i)^2) := by
  have hp := psd h
  let x := hp.isHermitian.eigenvalues
  let U : Matrix ι ι ℝ := hp.isHermitian.eigenvectorUnitary
  have hv : star U * U = 1 := hp.isHermitian.eigenvectorUnitary.property.1
  have hu : U * star U = 1 := hp.isHermitian.eigenvectorUnitary.property.2
  have he : Matrix.of B = U * diagonal x * star U := by
    simpa only [RCLike.ofReal_real_eq_id,Function.id_comp] using hp.isHermitian.spectral_theorem
  refine ⟨x,hp.eigenvalues_nonneg,?_,fun t => ?_⟩
  · change (Matrix.of B).trace = _
    rw [he,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal]
  · rw [square h hs]
    exact det_aux he hu hv t

theorem trace_order (hb : CG.Lap B) (hs : CG.Square K B)
    (hd : CG.Lap D) (ht : CG.Square L D) (hn : Fintype.card ι = Fintype.card κ)
    (h : ∀ t : ℝ, 0 < t → (1 + t • Matrix.of K).det ≤ (1 + t • Matrix.of L).det) :
    CG.tr B ≤ CG.tr D := by
  obtain ⟨x,hx,ex,dx⟩ := values hb hs
  obtain ⟨y,hy,ey,dy⟩ := values hd ht
  rw [ex,ey]
  apply Products.sums hn _ hx hy
  intro t ht
  rw [← dx,← dy]
  exact h t ht

open CG.Tree

theorem minimum {u v : CG.Tree ι} {r s : CG.Tree κ}
    (hf : Full u v) (ho : Queue.Best u v) (hg : Full r s)
    (hn : Fintype.card κ = Fintype.card ι)
    (hb : CG.Lap B) (hs : CG.Square (gram u v) B)
    (hd : CG.Lap D) (ht : CG.Square (gram r s) D) :
    CG.tr B ≤ CG.tr D :=
  trace_order hb hs hd ht hn.symm fun _ h => Det.compare hf ho hg hn h

end ST.Spectral
end
