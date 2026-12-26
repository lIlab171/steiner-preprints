import CG.Lower
import CG.Sharp
import CG.TraceComparison

/-! Edge cases of the estimates. These are statements about arbitrary
terminals and colors, not numerical tests at selected coordinates. -/
noncomputable section
open scoped Classical
open Finset
namespace CG
variable {d : ℕ}

/-- On two distinct terminals both infima are the distance. -/
theorem two_points {x y : Point d} (hxy : x ≠ y) :
    M {x,y} = dist x y ∧ S {x,y} = dist x y := by
  let P : Finset (Point d) := {x,y}
  have hn : P.card = 2 := card_pair hxy
  have hpair : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → dist u v = dist x y := by
    intro u hu v hv hne
    simp only [P,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (hne rfl).elim
    · rfl
    · exact dist_comm _ _
    · exact (hne rfl).elim
  have hm : M P = dist x y := by
    rw [equilateral_M (many_nonempty hn.ge) hpair,hn]
    norm_num
  obtain ⟨A,ha⟩ := exists_mst P
  obtain ⟨e,he⟩ := ha.ne hn.ge
  have ho := ha.opt (many_nonempty hn.ge)
  have hw := (strong d P hn.ge).2 A ho e he
  rw [hm,hpair _ (ho.1 e he).1 _ (ho.1 e he).2 (ha.no_loop he)] at hw
  exact ⟨hm,le_antisymm ((S_le_M P).trans_eq hm) (by change dist x y ≤ S P; linarith)⟩

namespace Tree
variable {ι : Type*}

theorem three_leaves (x y : ι) :
    gram (leaf x) (fork (leaf x) (leaf y)) = gram (leaf x) (leaf y) := by
  funext i j
  simp only [gram,Q,mean,phi]
  ring

open Pairing

noncomputable def pair_root (i j : Bool) : ℝ := if i = j then ρ else -ρ

theorem pair_lap : Lap pair_root := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    simp only [pair_root,eq_comm (a := i) (b := j)]
  · intro i
    cases i <;> simp [pair_root]
  · intro i j h
    rw [pair_root,if_neg h]
    exact neg_neg_of_pos rho_pos

theorem pair_square :
    Square (gram (leaf true) (leaf false)) pair_root := by
  intro i j
  cases i <;> cases j <;>
    simp [gram,Q,atom,pair_root,← sq,rho_sq] <;> nlinarith [rho_sq]

/-- On three leaves labeled by two colors, including a repeated color
on the leaf to be removed, the work ρ tr B is exactly one. -/
theorem three_two {B : Bool → Bool → ℝ} (hb : Lap B)
    (hs : Square (gram (leaf true) (fork (leaf true) (leaf false))) B) :
    ρ * tr B = 1 := by
  rw [three_leaves] at hs
  have h : (fork (leaf true) (leaf false)).tips = univ := by
    ext i; cases i <;> simp
  rw [trace_independent (leaf true) (leaf false) h pair_lap pair_square hb hs]
  simp only [tr,Fintype.sum_bool,pair_root,if_true]
  nlinarith [rho_sq]

end Tree
end CG
