import ST.Graft
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination

/-!
A branch matrix is padded by the identity on all other indices.
Disjoint branches therefore multiply. We use a determinant-scaled
solution vector to avoid choices of inverses and division in the recursion.
-/
noncomputable section
open scoped Classical
open Finset Matrix CG.Tree
namespace ST.Det
variable {ι : Type*}

def bump (c : ℝ) (p : ι → ℝ) : Matrix ι ι ℝ := Matrix.of (fun i j => c*p i*p j)

def prob (u : CG.Tree ι) (i : ι) : ℝ := u.mean (CG.atom i)

def piece (t : ℝ) (u : CG.Tree ι) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => t * u.phi (CG.atom i) (CG.atom j))

def block (t : ℝ) (u : CG.Tree ι) : Matrix ι ι ℝ := 1 + piece t u

def whole (t : ℝ) (u v : CG.Tree ι) : Matrix ι ι ℝ := 1 + t • Matrix.of (gram u v)

def Local (u : CG.Tree ι) (p : ι → ℝ) : Prop := ∀ i, i ∉ u.tips → p i = 0

variable {u v : CG.Tree ι} {p q : ι → ℝ} {t : ℝ}

theorem prob_local (u : CG.Tree ι) : Local u (prob u) := by
  intro i hi
  apply mean_const
  exact fun j hj => CG.atom_of_ne (fun e => hi (e ▸ hj))

theorem piece_vanish (t : ℝ) {i j : ι} (h : i ∉ u.tips ∨ j ∉ u.tips) :
    piece t u i j = 0 := by
  simp only [piece,of_apply]
  rcases h with h | h
  · rw [phi_const (f := CG.atom i) (t := u) (c := 0)
      (fun k hk => CG.atom_of_ne (fun e => h (e ▸ hk))),mul_zero]
  · rw [phi_sym,phi_const (f := CG.atom j) (t := u) (c := 0)
      (fun k hk => CG.atom_of_ne (fun e => h (e ▸ hk))),mul_zero]

variable [Fintype ι]

theorem bump_apply (c : ℝ) (p q : ι → ℝ) :
    bump c p *ᵥ q = (c*(p ⬝ᵥ q)) • p := by
  funext i
  simp only [mulVec,dotProduct,bump,of_apply,Pi.smul_apply,smul_eq_mul,mul_sum,sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem bump_det {A : Matrix ι ι ℝ} {D : ℝ} (hd : A.det = D) (hp : D ≠ 0)
    (h : A *ᵥ q = D • p) (c : ℝ) :
    (A + bump c p).det = D + c * (p ⬝ᵥ q) := by
  have he :
      A + bump c p =
        A * (1 + replicateCol Unit ((c/D) • q) * replicateRow Unit p) := by
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc]
    congr 1
    have hx : A * replicateCol Unit ((c/D) • q) = replicateCol Unit (c • p) := by
      have eq : A *ᵥ ((c/D) • q) = c • p := by
        rw [mulVec_smul,h,smul_smul,div_mul_cancel₀ _ hp]
      exact Matrix.ext fun i _ => congrFun eq i
    rw [hx]
    ext i j
    simp [bump,Matrix.mul_apply]
  rw [he,det_mul,hd,det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,smul_eq_mul]
  field_simp

theorem Local.cross (hp : Local u p) (hq : Local v q) (hd : Disjoint u.tips v.tips) :
    p ⬝ᵥ q = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ u.tips
  · rw [hq i (disjoint_left.mp hd hi),mul_zero]
  · rw [hp i hi,zero_mul]

theorem Local.outside (hp : Local u p) (hd : Disjoint u.tips v.tips) (t : ℝ) :
    block t v *ᵥ p = p := by
  rw [block,add_mulVec,one_mulVec,add_eq_left]
  funext i
  change (∑ j, piece t v i j * p j) = 0
  apply sum_eq_zero
  intro j _
  by_cases hj : j ∈ u.tips
  · rw [piece_vanish t (Or.inr (disjoint_left.mp hd hj)),zero_mul]
  · rw [hp j hj,mul_zero]

theorem combine (t : ℝ) (hd : Disjoint u.tips v.tips) :
    block t u * block t v = 1 + piece t u + piece t v := by
  have hz : piece t u * piece t v = 0 := by
    ext i k
    rw [Matrix.mul_apply,zero_apply]
    apply sum_eq_zero
    intro j _
    by_cases hj : j ∈ u.tips
    · rw [piece_vanish t (Or.inl (disjoint_left.mp hd hj)),mul_zero]
    · rw [piece_vanish t (Or.inr hj),zero_mul]
  rw [block,block,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.one_mul,hz,add_zero]

theorem combine_comm (t : ℝ) (hd : Disjoint u.tips v.tips) :
    block t u * block t v = block t v * block t u := by
  rw [combine t hd,combine t hd.symm,add_right_comm]

theorem block_fork (t : ℝ) (hd : Disjoint u.tips v.tips) :
    block t (fork u v) = block t u * block t v + bump (3*t/4) (prob u - prob v) := by
  rw [combine t hd]
  ext i j
  simp only [block,piece,add_apply,bump,prob,of_apply,phi,Pi.sub_apply]
  ring

theorem whole_pair (t : ℝ) (hd : Disjoint u.tips v.tips) :
    whole t u v = block t u * block t v + bump t (prob u - prob v) := by
  rw [combine t hd]
  ext i j
  simp only [whole,piece,add_apply,smul_apply,smul_eq_mul,bump,prob,of_apply,
    gram,CG.Tree.Q,Pi.sub_apply]
  ring

end ST.Det
end
