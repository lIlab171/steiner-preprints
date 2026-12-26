import ST.Bijection
import ST.Uniform

/-! Automorphisms carrying any designated leaf to any other.
The construction commutes with doubling and survives relabelling. -/
noncomputable section
open scoped Classical
open CG.Tree Finset
namespace ST.Shape
variable {ι κ : Type} {a b : CG.Tree ι} {p q : CG.Tree κ}

def Transitive (a b : CG.Tree ι) :=
  ∀ i j, ∃ f : ι ≃ ι, f i = j ∧ U (a.map f) (b.map f) a b

theorem Transitive.transfer (ht : Transitive a b) (f : ι ≃ κ) (h : U (a.map f) (b.map f) p q) :
    Transitive p q := by
  intro i j
  obtain ⟨g,he,hg⟩ := ht (f.symm i) (f.symm j)
  let k := f.symm.trans (g.trans f)
  refine ⟨k,by simp [k,he],?_⟩
  have m := (h.map k).symm
  have z := hg.map f
  rw [comp,comp] at m z
  have e : ⇑k ∘ ⇑f = ⇑f ∘ ⇑g := by ext x; simp [k]
  rw [e] at m
  exact m.trans (z.trans h)

theorem transitive_two : Transitive (leaf false) (leaf true) := by
  intro i j
  refine ⟨Equiv.swap i j,Equiv.swap_apply_left _ _,?_⟩
  cases i <;> cases j <;> simp only [CG.Tree.map,Equiv.swap_apply_def] <;>
    first | exact .flip .. | exact .branches (.refl _) (.refl _)

theorem first_swap (x y z : CG.Tree ι) : U x (fork y z) y (fork x z) :=
  (U.flip ..).trans ((U.slide ..).trans (.branches (.refl _) (.swap ..)))

theorem last_swap (x y z : CG.Tree ι) : U x (fork y z) z (fork y x) :=
  (U.branches (.refl _) (.swap ..)).trans
    ((first_swap x z y).trans (.branches (.refl _) (.swap ..)))

theorem transitive_three : Transitive (leaf none) tri := by
  intro i j
  refine ⟨Equiv.swap i j,Equiv.swap_apply_left _ _,?_⟩
  rcases i with _ | (_ | _) <;> rcases j with _ | (_ | _) <;>
    simp only [tri,CG.Tree.map,Equiv.swap_apply_def] <;>
    first | exact .branches (.refl _) (.refl _) | exact .branches (.refl _) (.swap ..)
          | exact first_swap .. | exact last_swap ..

theorem pair_move (f : ι ≃ ι) (j k : Bool) (a : CG.Tree ι) :
    R ((graft twoKids a).map (f.prodCongr (Equiv.swap j k)))
      (graft twoKids (a.map f)) := by
  induction a with
  | leaf i =>
    cases j <;> cases k <;>
      first | exact .refl _ | exact .swap .. 
  | fork _ _ i j => exact .pair i j

theorem Transitive.double (h : Transitive a b) :
    Transitive (graft twoKids a) (graft twoKids b) := by
  rintro ⟨i,s⟩ ⟨j,t⟩
  obtain ⟨f,e,hf⟩ := h i j
  refine ⟨f.prodCongr (Equiv.swap s t),by simp [e],?_⟩
  exact (U.branches (pair_move f s t a) (pair_move f s t b)).trans (hf.subst twoKids)

end ST.Shape
end
