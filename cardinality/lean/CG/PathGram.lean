import CG.Forces

/-! Identification of the scalar Gram form with formula (3) of S120.
Lengths count tree edges, including a central edge only for paths crossing
between the branches. All exponents are nonnegative. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace CG
namespace Tree
variable {α : Type*} {u v t : Tree α} {i j : α}

/-- Edge count from the root of a branch to a specified leaf. -/
def depth (i : α) : Tree α → ℕ
  | leaf _ => 0
  | fork u v => (if i ∈ u.tips then u.depth i else v.depth i) + 1

/-- Both leaves are in one branch. Count their paths to their first
common ancestor when they lie in different children. -/
def within (i j : α) : Tree α → ℕ
  | leaf _ => 0
  | fork u v =>
    if i ∈ u.tips then
      if j ∈ u.tips then u.within i j else u.depth i + v.depth j + 2
    else
      if j ∈ u.tips then v.depth i + u.depth j + 2 else v.within i j

/-- The two branch roots are joined by a single unrooted edge. -/
def pathLength (u v : Tree α) (i j : α) : ℕ :=
  if i ∈ u.tips then
    if j ∈ u.tips then u.within i j else u.depth i + v.depth j + 1
  else
    if j ∈ u.tips then v.depth i + u.depth j + 1 else v.within i j

private theorem absent (h : i ∉ t.tips) : ∀ k ∈ t.tips, atom i k = 0 := fun _ hk =>
  atom_of_ne (fun e => h (e ▸ hk))

theorem mean_depth (ht : t.Unique) (hi : i ∈ t.tips) :
    t.mean (atom i) = (1/2 : ℝ) ^ (t.depth i) := by
  induction t with
  | leaf k => rw [mean,mem_singleton.mp hi,atom_self,depth,pow_zero]
  | fork u v hu hv =>
    rw [Unique] at ht
    rw [mean,depth,pow_succ]
    rcases mem_union.mp hi with h | h
    · rw [if_pos h,hu ht.1 h,mean_const (absent (split_disjoint ht.2.2 h))]
      ring
    · have hi' := split_disjoint ht.2.2.symm h
      rw [if_neg hi',hv ht.2.1 h,mean_const (absent hi')]
      ring

private def branch (t : Tree α) (i j : α) :=
  t.phi (atom i) (atom j) + t.mean (atom i) * t.mean (atom j)

private theorem branch_eval (ht : t.Unique) (hi : i ∈ t.tips)
    (hj : j ∈ t.tips) (hne : i ≠ j) :
    branch t i j = -2 * (1/2 : ℝ) ^ (t.within i j) := by
  induction t with
  | leaf k =>
    exact (hne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim
  | fork u v hu hv =>
    rw [Unique] at ht
    have h₁ := ht.2.2
    rw [branch,phi,mean,mean,within]
    rcases mem_union.mp hi with a | a <;> rcases mem_union.mp hj with b | b
    · have ai := absent (split_disjoint h₁ a)
      have bj := absent (split_disjoint h₁ b)
      rw [if_pos a,if_pos b,phi_const ai,mean_const ai,mean_const bj,← hu ht.1 a b,branch]
      ring
    · have ai := absent (split_disjoint h₁ a)
      have bj := absent (split_disjoint h₁.symm b)
      rw [if_pos a,if_neg (split_disjoint h₁.symm b),phi_const ai,phi_sym u,phi_const bj,
        mean_const ai,mean_const bj,mean_depth ht.1 a,mean_depth ht.2.1 b,pow_add,pow_add]
      ring
    · have ai := absent (split_disjoint h₁.symm a)
      have bj := absent (split_disjoint h₁ b)
      rw [if_neg (split_disjoint h₁.symm a),if_pos b,phi_const ai,phi_sym v,phi_const bj,
        mean_const ai,mean_const bj,mean_depth ht.2.1 a,mean_depth ht.1 b,pow_add,pow_add]
      ring
    · have ai := absent (split_disjoint h₁.symm a)
      have bj := absent (split_disjoint h₁.symm b)
      rw [if_neg (split_disjoint h₁.symm a),if_neg (split_disjoint h₁.symm b),
        phi_const ai,mean_const ai,mean_const bj,← hv ht.2.1 a b,branch]
      ring

theorem gram_path (ht : (fork u v).Unique) (hi : i ∈ u.tips ∪ v.tips)
    (hj : j ∈ u.tips ∪ v.tips) (hne : i ≠ j) :
    gram u v i j = -2 / (2 : ℝ) ^ (pathLength u v i j) := by
  rw [Unique] at ht
  have hd := ht.2.2
  rw [div_eq_mul_one_div,← one_div_pow,gram,Q,pathLength]
  rcases mem_union.mp hi with a | a <;> rcases mem_union.mp hj with b | b
  · have ai := absent (split_disjoint hd a)
    have bj := absent (split_disjoint hd b)
    rw [if_pos a,if_pos b,phi_const ai,mean_const ai,mean_const bj,
      ← branch_eval ht.1 a b hne,branch]
    ring
  · have ai := absent (split_disjoint hd a)
    have bj := absent (split_disjoint hd.symm b)
    rw [if_pos a,if_neg (split_disjoint hd.symm b),phi_const ai,phi_sym u,phi_const bj,
      mean_const ai,mean_const bj,mean_depth ht.1 a,mean_depth ht.2.1 b,pow_succ,pow_add]
    ring
  · have ai := absent (split_disjoint hd.symm a)
    have bj := absent (split_disjoint hd b)
    rw [if_neg (split_disjoint hd.symm a),if_pos b,phi_const ai,phi_sym v,phi_const bj,
      mean_const ai,mean_const bj,mean_depth ht.2.1 a,mean_depth ht.1 b,pow_succ,pow_add]
    ring
  · have ai := absent (split_disjoint hd.symm a)
    have bj := absent (split_disjoint hd.symm b)
    rw [if_neg (split_disjoint hd.symm a),if_neg (split_disjoint hd.symm b),
      phi_const ai,mean_const ai,mean_const bj,← branch_eval ht.2.1 a b hne,branch]
    ring

end Tree
open Tree

theorem Fits.path_inner {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Finset α} {F : α → H} {u v : Tree α} {i j : α}
    (hf : Fits P u v F) (ht : (fork u v).Unique) (hi : i ∈ P) (hj : j ∈ P) (hne : i ≠ j) :
    ⟪F i,F j⟫ = -2 / (2 : ℝ) ^ (pathLength u v i j) := by
  rw [← gram_path ht (hf.full.symm ▸ hi) (hf.full.symm ▸ hj) hne,gram,← hf.eval]
  simp [atom,ite_smul,hi,hj]

end CG
