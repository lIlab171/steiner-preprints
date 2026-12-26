import NP.Realization
import NP.WindowDimension

noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

theorem dist_form {ι : Type} [Fintype ι] (p : ι → Point d) {w : ι → ℝ}
    (hw : ∑ i, w i = 0) :
    (∑ i, w i * ∑ j, w j * dist (p i) (p j) ^ 2) = -2 * ‖∑ i, w i • p i‖ ^ 2 := by
  have ht (i : ι) : (∑ j, w j * dist (p i) (p j) ^ 2) =
      (∑ j, w j * ‖p j‖ ^ 2) - 2 * ∑ j, w j * ⟪p i,p j⟫ := by
    calc
      _ = ∑ j, (w j * ‖p i‖ ^ 2 + w j * ‖p j‖ ^ 2 - 2 * (w j * ⟪p i,p j⟫)) := by
        apply sum_congr rfl
        intro j _
        rw [dist_eq_norm,norm_sub_sq_real]
        ring
      _ = _ := by
        rw [sum_sub_distrib,sum_add_distrib,← sum_mul,hw,zero_mul,zero_add,mul_sum]
  rw [← real_inner_self_eq_norm_sq,inner_weighted]
  simp only [ht,mul_sub,sum_sub_distrib,← sum_mul,hw,zero_mul,zero_sub,neg_mul]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)

def Ultra (P : Finset (Point d)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, dist x z ≤ max (dist x y) (dist y z)

theorem minimal_geometry (hp : MinimalAt P n) :
    Ultra P ∧ AffineIndependent ℝ (fun x : ↥P => (x : Point d)) := by
  have he {x y : Point d} (hx : x ∈ P) (hy : y ∈ P) : beta P x y = dist x y :=
    beta_rigid hp (model_realizes P) hx hy
  constructor
  · intro x hx y hy z hz
    rw [← he hx hz,← he hx hy,← he hy hz]
    exact beta_tri hx hy hz
  rw [affineIndependent_iff_of_fintype]
  intro w hw he'
  rw [weightedVSub_eq_linear_combination _ hw] at he'
  apply (Fintype.linearIndependent_iff.mp (stack_independent hp.1)) w
  have hd (i j : ↥P) : dist (stack i) (stack j) = dist (i : Point d) (j : Point d) :=
    (stack_dist i j).trans (he i.2 j.2)
  have hz := dist_form (stack (P := P)) hw
  simp only [hd] at hz
  have h₀ := dist_form (fun i : ↥P => (i : Point d)) hw
  rw [he',norm_zero] at h₀
  rw [h₀] at hz
  exact norm_eq_zero.mp (by nlinarith only [hz])

theorem threshold (hn : 2 ≤ n) (hd : 0 < d) :
    rnd n d = rn n ↔ firstSize n - 1 ≤ d := by
  constructor
  · intro he
    obtain ⟨P,hp⟩ := exists_minimal hn hd he
    have h₁ := lower_card hp.1 hp.2.1 hp.2.2.1
    have h₂ := affine_card hp.1 (minimal_geometry hp).2
    omega
  exact fun h => sufficient_dim hn (by omega)

theorem first_geometry (hn : 2 ≤ n) (hc : P.card = firstSize n)
    (hr : S P / M P = rn (firstSize n)) :
    Ultra P ∧ AffineIndependent ℝ (fun x : ↥P => (x : Point d)) :=
  minimal_geometry (is_minimal hn hc (hr.trans (first_spec hn).2))

#print axioms minimal_geometry
#print axioms threshold
#print axioms first_geometry
end NP
