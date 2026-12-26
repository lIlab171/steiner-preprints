import ST.Bijection
import ST.Network

/-! Invariance of the full Gram form, including repeated labels.
For any Laplacian root the maximum over all frames with the prescribed
Gram matrix, in standard simplex coordinates, equals the scaled trace. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Tree CG.Pairing
namespace ST
namespace Shape
variable {ι : Type} {a b c d : CG.Tree ι}

theorem R.values (h : R a b) (f g : ι → ℝ) :
    a.mean f = b.mean f ∧ a.mean g = b.mean g ∧ a.phi f g = b.phi f g := by
  induction h with
  | refl => exact ⟨rfl,rfl,rfl⟩
  | swap => simp only [mean,phi]; constructor <;> try constructor
            all_goals ring
  | pair _ _ i j =>
    simp only [mean,phi,i.1,i.2.1,i.2.2,j.1,j.2.1,j.2.2,and_self]
  | trans _ _ i j =>
    exact ⟨i.1.trans j.1,i.2.1.trans j.2.1,i.2.2.trans j.2.2⟩

theorem U.invariant (h : U a b c d) : gram a b = gram c d := by
  induction h with
  | branches i j =>
    funext x y
    obtain ⟨ha,hb,hc⟩ := i.values (atom x) (atom y)
    obtain ⟨hd,he,hf⟩ := j.values (atom x) (atom y)
    simp only [gram,CG.Tree.Q,ha,hb,hc,hd,he,hf]
  | flip => funext x y; exact Q_swap ..
  | slide => funext x y; exact Q_turn ..
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

theorem U.entries {κ : Type} {p q : CG.Tree κ} (f : ι ≃ κ)
    (h : U (a.map f) (b.map f) p q) (i j : ι) : gram p q (f i) (f j) = gram a b i j := by
  rw [← h.invariant,gram,gram,Q_map]
  simp only [atom,f.injective.eq_iff]
  rfl

end Shape

variable {ι : Type} [Fintype ι] {K B : ι → ι → ℝ}

theorem polar (hb : Lap B) (hs : Square K B) :
    IsGreatest {r : ℝ | ∃ F : ι → ι → ℝ, Square K F ∧ ρ * tr F = r} (ρ * tr B) := by
  refine ⟨⟨B,hs,rfl⟩,?_⟩
  rintro r ⟨F,hf,rfl⟩
  have hg (i j : ι) : ⟪vec (F i),vec (F j)⟫ = K i j := by
    rw [euclidean_inner]
    exact hf i j
  apply (maximum_work hg hs hb).2
  refine ⟨fun i => EuclideanSpace.single i ρ,?_,?_⟩
  · intro i j
    by_cases hij : i = j
    · simp [hij]
    apply le_of_eq
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    dsimp only
    rw [dist_eq_norm,norm_sub_sq_real,EuclideanSpace.norm_single,EuclideanSpace.norm_single,
      EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,if_neg hij,
      Real.norm_eq_abs,sq_abs,rho_sq]
    ring
  · simp only [tr,mul_sum,EuclideanSpace.inner_single_right,vec_apply]
    exact sum_congr rfl fun i _ => by simp [mul_comm]

end ST
end
