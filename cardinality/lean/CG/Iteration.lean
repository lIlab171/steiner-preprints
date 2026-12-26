import CG.Gram
import Mathlib.Topology.Order.MonotoneConvergence

/-! Construct the square root of a Laplacian by a monotone iteration.
All order comparisons here are entrywise. No spectral or operator order
is used. -/
noncomputable section
open scoped Classical Topology
open Filter Finset
namespace CG.Iteration
variable {ι : Type*} [Fintype ι] {W : ι → ι → ℝ}

structure Walk (W : ι → ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ W i j
  sym : ∀ i j, W i j = W j i
  rows : ∀ i, ∑ j, W i j = 1

def X (W : ι → ι → ℝ) : ℕ → ι → ι → ℝ
  | 0, _, _ => 0
  | n+1, i, j => (W i j + ∑ k, X W n i k * X W n k j)/2

theorem nonneg (h : Walk W) (n : ℕ) (i j : ι) : 0 ≤ X W n i j := by
  induction n generalizing i j with
  | zero => exact le_rfl
  | succ n ih =>
    rw [X]
    exact div_nonneg (add_nonneg (h.nonneg i j)
      (sum_nonneg fun k _ => mul_nonneg (ih i k) (ih k j))) (by norm_num)

theorem sym (h : Walk W) (n : ℕ) (i j : ι) : X W n i j = X W n j i := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [X,X,h.sym i j]
    congr 2
    apply sum_congr rfl
    intro k _
    rw [ih i k,ih k j,mul_comm]

theorem rows (h : Walk W) (n : ℕ) (i : ι) : ∑ j, X W n i j ≤ 1 := by
  induction n generalizing i with
  | zero => simp [X]
  | succ n ih =>
    simp only [X,← sum_div,sum_add_distrib,h.rows]
    rw [sum_comm]
    have hs : (∑ k, ∑ j, X W n i k * X W n k j) ≤ ∑ k, X W n i k := by
      apply sum_le_sum
      intro k _
      rw [← mul_sum]
      exact mul_le_of_le_one_right (nonneg h n i k) (ih k)
    linarith [ih i]

theorem mono (h : Walk W) (i j : ι) : Monotone (fun n => X W n i j) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing i j with
  | zero => exact nonneg h 1 i j
  | succ n ih =>
    rw [X, X]
    exact div_le_div_of_nonneg_right (add_le_add_left
      (sum_le_sum fun k _ => mul_le_mul (ih i k) (ih k j)
        (nonneg h _ _ _) (nonneg h _ _ _)) _) (by norm_num)

theorem bounded (h : Walk W) (i j : ι) :
    BddAbove (Set.range fun n => X W n i j) := by
  refine ⟨1,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (single_le_sum (f := X W n i) (fun k _ => nonneg h n i k) (mem_univ j)).trans (rows h n i)

def limit (W : ι → ι → ℝ) (i j : ι) := ⨆ n, X W n i j

theorem converges (h : Walk W) (i j : ι) :
    Tendsto (fun n => X W n i j) atTop (𝓝 (limit W i j)) :=
  tendsto_atTop_ciSup (mono h i j) (bounded h i j)

theorem fixed (h : Walk W) (i j : ι) :
    limit W i j = (W i j + ∑ k, limit W i k * limit W k j)/2 := by
  have h₁ : Tendsto (fun n => X W (n+1) i j) atTop (𝓝 (limit W i j)) :=
    (converges h i j).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique h₁
  simp only [X]
  exact Tendsto.div_const (tendsto_const_nhds.add <|
    tendsto_finset_sum _ fun k _ => (converges h i k).mul (converges h k j)) _

theorem lower (h : Walk W) (i j : ι) : W i j / 2 ≤ limit W i j := by
  have he : W i j / 2 = X W 1 i j := by simp [X]
  rw [he]
  exact le_ciSup (bounded h i j) 1

theorem sym_limit (h : Walk W) (i j : ι) : limit W i j = limit W j i := by
  unfold limit
  exact iSup_congr fun n => sym h n i j

end CG.Iteration
