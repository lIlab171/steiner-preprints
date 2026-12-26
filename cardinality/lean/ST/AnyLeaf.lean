import ST.Transitive

/-! Every leaf of the actual queue tree works, without fixing either
the order of the terminal labels or the side of the last cut. -/
noncomputable section
open scoped Classical
open CG.Tree Finset
namespace ST
namespace Queue
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {a b : CG.Tree ι} {p q : CG.Tree κ} {i : ι}

theorem Marked.transfer (h : Marked a b i) (f : ι ≃ κ)
    (hu : Shape.U (a.map f) (b.map f) p q) : Marked p q (f i) := by
  intro x y hx hl hr
  have e : mark (f i) x y ∘ f = mark i x y := by
    ext j
    simp only [Function.comp_apply,mark,f.injective.eq_iff]
  have he := hu.score (mark (f i) x y)
  unfold value at he
  rw [Shape.comp,Shape.comp,e] at he
  rw [← Fintype.card_congr f,value,← he]
  exact h _ _ hx hl hr

end Queue

namespace Shape
variable {n : ℕ} {L : ℝ}

def Model (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a b : CG.Tree ι) (i : ι),
    Fintype.card ι = n ∧ Full a b ∧ Queue.Marked a b i ∧ Transitive a b

theorem model_two : Model 2 :=
  ⟨Bool,inferInstance,_,_,_,Fintype.card_bool,full_two,Queue.marked_two,transitive_two⟩

theorem model_three : Model 3 :=
  ⟨Option Bool,inferInstance,_,_,_,by simp,full_three,Queue.marked_three,transitive_three⟩

theorem Model.double (h : Model n) : Model (n*2) := by
  obtain ⟨ι,_,a,b,i,hn,hf,hm,ht⟩ := h
  exact ⟨ι × Bool,inferInstance,_,_,_,by simp [hn],hf.double,hm.double hf,ht.double⟩

theorem model_recipe (r : Recipe) : Model r.n := by
  induction r with
  | three => rw [Recipe.n_three]; exact model_three
  | four => rw [Recipe.n_four]; exact model_two.double
  | twice _ h => rw [Recipe.n_twice]; exact h.double

theorem model (h : Built n L) : Model n := by
  cases h with
  | two => exact model_two
  | recipe r => exact model_recipe r

end Shape

namespace Queue
variable {n : ℕ} {a b : CG.Tree (Fin n)} {c d : CG.Tree (Fin (n+1))}

theorem Run.symmetry (h : Run (seeds n) a b) (he : Eligible n) :
    Shape.Transitive a b ∧ ∀ i, Marked a b i := by
  obtain ⟨_,hb⟩ := Built.eligible (by simpa using h.full.card) he
  obtain ⟨ι,_,p,q,i,hn,hf,hm,ht⟩ := Shape.model hb
  obtain ⟨f,hf'⟩ := (hm.best.same hf hn h).relabel hf h.full
  have hu := ht.transfer f hf'
  refine ⟨hu,fun j => ?_⟩
  obtain ⟨g,hg,hg'⟩ := hu (f i) j
  exact hg ▸ (hm.transfer f hf').transfer g hg'

theorem Run.any_leaf (h : Run (seeds n) a b) (he : Eligible n)
    (h' : Run (seeds (n+1)) c d) (i : Fin n) :
    Shape.Same (graft (oneSplit i) a) (graft (oneSplit i) b) c d :=
  ((h.symmetry he).2 i).split_shape h.full (by simp) h'

end Queue
end ST
end
