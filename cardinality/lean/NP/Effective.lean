import NP.Links

noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

variable {V : Finset (Point d)} {c : Weights d} {a b : Point d}

structure Effective (P V : Finset (Point d)) (c w : Weights d) : Prop where
  valid : Valid P w
  pos : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Link P V c i j → 0 < condW w i j
  lower : ∀ {e} (f : Point d → Point e), pairCost P w f ≤ pairCost V c f
  lift : ∀ {e} (f : Point d → Point e), ∃ g : Point d → Point e,
    (∀ i ∈ P, g i = f i) ∧ pairCost V c g = pairCost P w f

theorem effective_exists (hp : P ⊆ V) (h : Valid V c) : ∃ w, Effective P V c w := by
  induction V using Finset.strongInductionOn generalizing c with
  | _ V ih =>
    by_cases he : V ⊆ P
    · obtain rfl := Subset.antisymm hp he
      exact ⟨c,h,fun _ _ _ _ hn hl => hl.final hn,fun _ => le_rfl,
        fun f => ⟨f,fun _ _ => rfl,rfl⟩⟩
    obtain ⟨x,hx,hx'⟩ := not_subset.mp he
    let W := V.erase x
    have he : V = insert x W := (insert_erase hx).symm
    have hp' : P ⊆ W :=
      fun i hi => mem_erase.mpr ⟨fun hh => hx' (hh ▸ hi),hp hi⟩
    have hW : x ∉ W := by simp [W]
    have hc : Valid (insert x W) c := he ▸ h
    obtain ⟨w,hw⟩ := ih W (erase_ssubset hx) hp' hc.drop
    rw [he]
    refine ⟨w,hw.valid,?_,?_,?_⟩
    · intro i hi j hj hn hl
      exact hw.pos i hi j hj hn (hl.drop hc hW (hp' hi) (hp' hj))
    · intro e f
      rw [pair_step hW hc]
      exact (hw.lower f).trans (le_add_of_nonneg_right
        (mul_nonneg (sum_nonneg hc.arm) (sq_nonneg _)))
    intro e f
    obtain ⟨g,hg,hg'⟩ := hw.lift f
    obtain ⟨u,hu,hu'⟩ := pair_lift hW hc g
    exact ⟨u,fun i hi => (hu i (hp' hi)).trans (hg i hi),hu'.trans hg'⟩

#print axioms effective_exists
end NP
