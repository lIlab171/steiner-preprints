import NP.Classes
import NP.BetaM

noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

abbrev Slots (P : Finset (Point d)) := ↥(radii P) × ↥P
abbrev dimU (P : Finset (Point d)) := Fintype.card (Slots P)

def stack (i : ↥P) : Point (dimU P) :=
  vec (fun k => let c := (Fintype.equivFin (Slots P)).symm k
                component c.1 i c.2)

theorem slot (i : ↥P) (c : Slots P) :
    stack i (Fintype.equivFin (Slots P) c) = component c.1 i c.2 := by
  exact congrArg (fun a : Slots P => component a.1 i a.2)
    ((Fintype.equivFin (Slots P)).symm_apply_apply c)

theorem stack_dist (i j : ↥P) : dist (stack i) (stack j) = beta P i j := by
  apply (sq_eq_sq₀ dist_nonneg (beta_nonneg _ _ _)).mp
  rw [dist_eq_norm,PiLp.norm_sq_eq_of_L2,← (Fintype.equivFin (Slots P)).sum_comp,
    Fintype.sum_prod_type]
  have h := step_sum (zero_radius (P := P) ⟨i,i.2⟩)
    (fun _ hr => radii_nonneg hr) (beta_spec i.2 j.2).1
  rw [sum_filter,← sum_coe_sort] at h
  apply Eq.trans _ h
  refine sum_congr rfl fun r _ => ?_
  rw [← component_sq r.2 i j,dist_eq_norm,PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply,slot]

def modelU (P : Finset (Point d)) (x : Point d) : Point (dimU P) :=
  if h : x ∈ P then stack (P := P) ⟨x,h⟩ else 0

theorem model_realizes (P : Finset (Point d)) : Realizes P (modelU P) := by
  intro x hx y hy
  rw [modelU,dif_pos hx,modelU,dif_pos hy]
  exact stack_dist _ _

theorem stack_independent (hp : 2 ≤ P.card) : LinearIndependent ℝ (stack (P := P)) := by
  obtain ⟨r,hr,hpos,hl⟩ := isolated_level hp
  rw [Fintype.linearIndependent_iff]
  intro w he i
  let k := Fintype.equivFin (Slots P) (⟨r,hr⟩,i)
  have hh := congrArg (fun z : Point (dimU P) => ⟪z,vec (atom k)⟫) he
  simp only [sum_inner,real_inner_smul_left,inner_zero_left,euclidean_inner,vec_apply,
    sum_atom_right] at hh
  have hc (j : ↥P) : stack j k = Real.sqrt (stepSq (radii P) r) * (Pairing.ρ * atom j i) := by
    unfold k
    rw [slot]
    change component r j i = _
    rw [component,hl j]
    rfl
  rw [sum_eq_single i] at hh
  · rw [hc,atom_self,mul_one] at hh
    exact (mul_eq_zero.mp hh).resolve_right
      (mul_pos (Real.sqrt_pos.mpr (step_pos _ hpos)) Pairing.rho_pos).ne'
  · intro j _ hj
    rw [hc,atom_of_ne hj.symm]
    ring
  · exact fun h => False.elim (h (mem_univ _))

#print axioms model_realizes
#print axioms stack_independent
end NP
