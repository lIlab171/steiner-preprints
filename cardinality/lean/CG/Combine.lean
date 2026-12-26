import CG.Forces
import CG.Layers

/-! Apply the finite positive functional coordinatewise. Dualizing
against the resulting difference proves the distance estimate without
any integrability assumptions on the choice of positions. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace CG
open Net.K
variable {α ι : Type*} [Fintype ι]

theorem L_sum (L : Functional) (s : Finset α) (f : α → ℝ → ℝ) :
    L (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, L (f i) := by
  rw [← map_sum]
  congr 1
  ext t
  rw [sum_apply]

theorem L_mul (L : Functional) (r : ℝ) (f : ℝ → ℝ) :
    L (fun t => r * f t) = r * L f := L.map_smul r f

theorem L_add (L : Functional) (f g : ℝ → ℝ) :
    L (fun t => f t + g t) = L f + L g := L.map_add f g

theorem L_sub (L : Functional) (f g : ℝ → ℝ) :
    L (fun t => f t - g t) = L f - L g := L.map_sub f g

noncomputable def combine (L : Functional) (X : ℝ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  vec (fun i => L (fun t => X t i))

theorem inner_combine (L : Functional) (v : EuclideanSpace ℝ ι)
    (X : ℝ → EuclideanSpace ℝ ι) :
    ⟪v,combine L X⟫ = L (fun t => ⟪v,X t⟫) := by
  simp only [euclidean_inner,combine,vec_apply]
  rw [L_sum L univ (fun i t => v i * X t i)]
  exact sum_congr rfl fun i _ => (L_mul L (v i) (fun t => X t i)).symm

theorem combine_dist {S : Finset ℝ} {L : Functional} (hL : ExactOn S L)
    {a : ℝ} (ha : a ∈ S) (hn : 0 ≤ a) (X Y : ℝ → EuclideanSpace ℝ ι)
    (hd : ∀ t : ℝ, 0 ≤ t → dist (X t) (Y t) ≤ pulse a t) :
    dist (combine L X) (combine L Y) ≤ a := by
  let v := combine L X - combine L Y
  have h : ‖v‖^2 ≤ ‖v‖ * a := by
    calc
      _ = ⟪v,combine L X - combine L Y⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = L (fun t => ⟪v,X t - Y t⟫) := by
        simp only [inner_sub_right,inner_combine]
        exact (L_sub L (fun t => ⟪v,X t⟫) (fun t => ⟪v,Y t⟫)).symm
      _ ≤ L (fun t => ‖v‖ * pulse a t) := by
        refine hL.mono fun t ht _ => (real_inner_le_norm v (X t - Y t)).trans ?_
        rw [← dist_eq_norm (X t) (Y t)]
        exact mul_le_mul_of_nonneg_left (hd t ht) (norm_nonneg _)
      _ = _ := by rw [L_mul,hL.pulse_eq _ ha]
  rw [dist_eq_norm]
  change ‖v‖ ≤ a
  nlinarith

theorem combine_work (L : Functional) (P : Finset α) (F : α → EuclideanSpace ℝ ι)
    (g : ℝ → α → EuclideanSpace ℝ ι) :
    ∑ x ∈ P, ⟪F x,combine L (fun t => g t x)⟫ =
      L (fun t => ∑ x ∈ P, ⟪F x,g t x⟫) := by
  simp only [inner_combine]
  exact (L_sum L P (fun x t => ⟪F x,g t x⟫)).symm

end CG
