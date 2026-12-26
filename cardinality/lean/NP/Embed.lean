import NP.Limits

/-! Moving a labelled configuration to a common dimension. -/
noncomputable section
open scoped Classical Topology
open Finset CG CG.Pairing ST Filter
namespace NP
variable {d e n t : ℕ} {ι : Type} [Fintype ι] {a : ℝ}

def pad (h : d ≤ e) (x : Point d) : Point e :=
  vec (Function.extend (Fin.castLEEmb h) x 0)

theorem pad_dist (h : d ≤ e) (x y : Point d) : dist (pad h x) (pad h y) = dist x y := by
  let f := Fin.castLEEmb h
  rw [dist_eq_norm,dist_eq_norm,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  rw [← sum_subset (subset_univ (univ.image f)),sum_image f.injective.injOn]
  · apply sum_congr rfl
    intro i _
    change ‖Function.extend f x 0 (f i) - Function.extend f y 0 (f i)‖^2 = _
    rw [f.injective.extend_apply,f.injective.extend_apply]
    rfl
  intro j _ hj
  have ht : ¬ ∃ i, f i = j := by simpa using hj
  change ‖Function.extend f x 0 j - Function.extend f y 0 j‖^2 = _
  rw [Function.extend_apply' x _ j ht,Function.extend_apply' y _ j ht]
  simp

theorem compress (p : ι → Point d) (i : ι) (he : Fintype.card ι ≤ e+1) :
    ∃ q : ι → Point e, q i = 0 ∧ ∀ j k, dist (q j) (q k) = dist (p j) (p k) := by
  let v := fun j => p j - p i
  let s := (univ.erase i).image v
  let V := Submodule.span ℝ (↑s : Set (Point d))
  have hr : Module.finrank ℝ V ≤ e := by
    apply (finrank_span_finset_le_card (R := ℝ) s).trans
    apply card_image_le.trans
    rw [card_erase_of_mem (mem_univ i),card_univ]
    omega
  have hv (j : ι) : v j ∈ V := by
    by_cases hj : j = i
    · simp [v,hj]
    exact Submodule.subset_span (show v j ∈ s from
      mem_image_of_mem _ (mem_erase.mpr ⟨hj,mem_univ _⟩))
  let w (j : ι) : V := ⟨v j,hv j⟩
  let b := (stdOrthonormalBasis ℝ V).repr
  let u (j : ι) := pad hr (b (w j))
  refine ⟨fun j => u j - u i, sub_self _,?_⟩
  intro j k
  simp only [dist_sub_right,u,pad_dist,b.isometry.dist_eq]
  change dist (p j - p i) (p k - p i) = dist (p j) (p k)
  exact dist_sub_right _ _ _

theorem enumerate {P : Finset (Point d)} (hc : P.card = n) :
    ∃ p : Fin n → Point d, Function.Injective p ∧ pts p = P := by
  let g := (Fintype.equivFinOfCardEq (show Fintype.card ↥P = n by simpa)).symm
  refine ⟨fun i => (g i).val, Subtype.val_injective.comp g.injective,?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (g i).property
  intro h
  exact mem_image.mpr ⟨g.symm ⟨x,h⟩,mem_univ _,by simp⟩

#print axioms compress
#print axioms enumerate
end NP
end
