import ST.Isom

/-! Changing a cut always lifts through the erasure of labels. For
full trees the erased-shape relation thus gives an actual bijection
of the leaf sets, respecting each of the local tree moves. -/
noncomputable section
open scoped Classical
open CG.Tree Finset
namespace ST.Shape
variable {ι κ α : Type} {a b c d : CG.Tree ι} {p q r s : CG.Tree Unit}

theorem comp (t : CG.Tree ι) (f : ι → κ) (g : κ → α) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t with
  | leaf => rfl
  | fork _ _ h k => exact congrArg₂ fork h k

theorem graft_map (t : CG.Tree ι) (f : ι → κ) :
    graft (fun i => leaf (f i)) t = t.map f := by
  induction t with
  | leaf => rfl
  | fork _ _ h k => exact congrArg₂ fork h k

theorem U.map (h : U a b c d) (f : ι → κ) :
    U (a.map f) (b.map f) (c.map f) (d.map f) := by
  simpa only [graft_map] using h.subst (fun i => leaf (f i))

theorem U.tips (h : U a b c d) : a.tips ∪ b.tips = c.tips ∪ d.tips := by
  have e {j k : CG.Tree ι} (g : R j k) : j.tips = k.tips := by
    induction g with
    | refl => rfl
    | swap => exact union_comm _ _
    | pair _ _ i j => rw [CG.Tree.tips,CG.Tree.tips,i,j]
    | trans _ _ i j => exact i.trans j
  induction h with
  | branches i j => rw [e i,e j]
  | flip => exact union_comm _ _
  | slide => exact union_assoc _ _ _
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

theorem R.reverse (h : R a b) : R b a := by
  induction h with
  | refl => exact .refl _
  | swap => exact .swap _ _
  | pair _ _ i j => exact .pair i j
  | trans _ _ i j => exact .trans j i

theorem unpair (h : bare a = fork p q) :
    ∃ x y, a = fork x y ∧ bare x = p ∧ bare y = q := by
  cases a with
  | leaf => simp [bare] at h
  | fork x y => exact ⟨x,y,rfl,(fork.inj h).1,(fork.inj h).2⟩

theorem R.lift (h : R p q) (hp : bare a = p) : ∃ b, R a b ∧ bare b = q := by
  induction h generalizing a with
  | refl => exact ⟨a,.refl _,hp⟩
  | swap =>
    obtain ⟨x,y,rfl,rfl,rfl⟩ := unpair hp
    exact ⟨_,.swap x y,rfl⟩
  | pair _ _ i j =>
    obtain ⟨x,y,rfl,hx,hy⟩ := unpair hp
    obtain ⟨z,hz,ez⟩ := i hx
    obtain ⟨w,hw,ew⟩ := j hy
    exact ⟨_,.pair hz hw,congrArg₂ fork ez ew⟩
  | trans _ _ i j =>
    obtain ⟨x,hx,ex⟩ := i hp
    obtain ⟨y,hy,ey⟩ := j ex
    exact ⟨_,.trans hx hy,ey⟩

def Lifts (ι : Type) (p q r s : CG.Tree Unit) :=
  ∀ a b : CG.Tree ι, bare a = p → bare b = q → ∃ c d, U a b c d ∧ bare c = r ∧ bare d = s

theorem Lifts.trans {t v : CG.Tree Unit} (h : Lifts ι p q r s) (k : Lifts ι r s t v) :
    Lifts ι p q t v := by
  intro a b ha hb
  obtain ⟨x,y,g,hx,hy⟩ := h a b ha hb
  obtain ⟨z,w,j,hz,hw⟩ := k x y hx hy
  exact ⟨z,w,g.trans j,hz,hw⟩

theorem U.lifts (h : U p q r s) : Lifts ι p q r s ∧ Lifts ι r s p q := by
  induction h with
  | branches h k =>
    have e {x y z w : CG.Tree Unit} (i : R x z) (j : R y w) : Lifts ι x y z w := by
      intro a b ha hb
      obtain ⟨u,hu,eu⟩ := i.lift ha
      obtain ⟨v,hv,ev⟩ := j.lift hb
      exact ⟨_,_,.branches hu hv,eu,ev⟩
    exact ⟨e h k,e h.reverse k.reverse⟩
  | flip => constructor <;> exact fun _ _ ha hb => ⟨_,_,.flip ..,hb,ha⟩
  | slide =>
    constructor
    · intro a b ha hb
      obtain ⟨x,y,rfl,ex,ey⟩ := unpair ha
      exact ⟨_,_,.slide ..,ex,congrArg₂ fork ey hb⟩
    · intro a b ha hb
      obtain ⟨x,y,rfl,ex,ey⟩ := unpair hb
      exact ⟨_,_,(U.slide a x y).symm,congrArg₂ fork ha ex,ey⟩
  | symm _ i => exact i.symm
  | trans _ _ i j => exact ⟨i.1.trans j.1,j.2.trans i.2⟩

end ST.Shape
end
