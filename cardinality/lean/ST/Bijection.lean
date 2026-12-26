import ST.Relabel

/-! Equivalence of erased shape and equality after a permutation
of the labels and the permitted changes of root and order. -/
noncomputable section
open scoped Classical
open CG.Tree Finset
namespace ST.Shape
variable {ι κ : Type} {a b c d : CG.Tree ι} {p q : CG.Tree κ}

theorem map_congr {f g : ι → κ} (t : CG.Tree ι) (h : ∀ i ∈ t.tips, f i = g i) :
    t.map f = t.map g := by
  induction t with
  | leaf i => exact congrArg leaf (h i (mem_singleton_self _))
  | fork x y i j =>
    exact congrArg₂ fork (i fun z hz => h z (mem_union_left _ hz))
      (j fun z hz => h z (mem_union_right _ hz))

theorem align (h : bare a = bare p) (hu : a.Unique) : ∃ f : ι → κ, a.map f = p := by
  induction a generalizing p with
  | leaf i =>
    cases p with
    | leaf j => exact ⟨fun _ => j,rfl⟩
    | fork => simp [bare] at h
  | fork x y i j =>
    obtain ⟨z,w,rfl,ex,ey⟩ := unpair (p := bare x) (q := bare y) h.symm
    rw [CG.Tree.Unique] at hu
    obtain ⟨f,hf⟩ := i ex.symm hu.1
    obtain ⟨g,hg⟩ := j ey.symm hu.2.1
    refine ⟨fun k => if k ∈ x.tips then f k else g k,congrArg₂ fork ?_ ?_⟩
    · exact (map_congr _ fun _ hk => if_pos hk).trans hf
    · exact (map_congr _ fun _ hk => if_neg (split_disjoint hu.2.2.symm hk)).trans hg

theorem U.num (h : U a b c d) : a.num + b.num = c.num + d.num := by
  have e {j k : CG.Tree ι} (g : R j k) : j.num = k.num := by
    induction g with
    | refl => rfl
    | swap => exact add_comm _ _
    | pair _ _ i j => rw [CG.Tree.num,CG.Tree.num,i,j]
    | trans _ _ i j => exact i.trans j
  induction h with
  | branches i j => rw [e i,e j]
  | flip => exact add_comm _ _
  | slide => exact add_assoc _ _ _
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

theorem bare_num (t : CG.Tree ι) : (bare t).num = t.num := by
  induction t with
  | leaf => rfl
  | fork _ _ h k => exact congrArg₂ Nat.add h k

variable [Fintype ι] [Fintype κ]

theorem Same.relabel (h : Same a b p q) (hf : Full a b) (hg : Full p q) :
    ∃ f : ι ≃ κ, U (a.map f) (b.map f) p q := by
  obtain ⟨x,y,hm,hx,hy⟩ := (U.lifts h).1 a b rfl rfl
  have ht := hm.tips.symm.trans hf.all
  have hn := hm.num.symm.trans hf.size
  have he : Fintype.card ι = Fintype.card κ := by
    have hs := U.num h
    simpa only [bare_num,hf.size,hg.size] using hs
  have hu : (fork x y).Unique := by
    rw [unique_iff,tips,ht,card_univ,num,hn]
  obtain ⟨f,hf'⟩ := align (a := fork x y) (p := fork p q) (congrArg₂ fork hx hy) hu
  have sur : Function.Surjective f := by
    intro j
    have hj : j ∈ (fork p q).tips := by rw [tips,hg.all]; exact mem_univ _
    rw [← hf',tips_map] at hj
    obtain ⟨i,_,hi⟩ := mem_image.mp hj
    exact ⟨i,hi⟩
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,he⟩),?_⟩
  rw [CG.Tree.map] at hf'
  rw [← (fork.inj hf').1,← (fork.inj hf').2]
  exact hm.map f

omit [Fintype ι] [Fintype κ] in
theorem of_relabel (f : ι → κ) (h : U (a.map f) (b.map f) p q) : Same a b p q := by
  have g := h.map (fun _ => ())
  rw [comp,comp] at g
  exact g

theorem same_iff (hf : Full a b) (hg : Full p q) :
    Same a b p q ↔ ∃ f : ι ≃ κ, U (a.map f) (b.map f) p q :=
  ⟨fun h => h.relabel hf hg,fun ⟨f,h⟩ => of_relabel f h⟩

end ST.Shape
end
