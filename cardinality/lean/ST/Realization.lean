import ST.Network
import CG.PairNet

/-! Realizations of full abstract trees. The two routes start at a
common point on the cut edge. Paths are allowed to have intermediate
vertices and zero length. The comparison in both directions uses cost
with multiplicity in a realization and the actual finite set for CG.S. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Tree
namespace ST
variable {d : ℕ} {P V : Finset (Point d)} {u v : CG.Tree (Point d)}
  {x : Point d} {c : ℝ}

structure Realized (P : Finset (Point d)) (u v : CG.Tree (Point d)) (c : ℝ) : Prop where
  all : (fork u v).tips = P
  sep : Disjoint u.tips v.tips
  routes : ∃ V x a b, Route V x u a ∧ Route V x v b ∧ c = a + b

theorem Realized.unique (h : Realized P u v c) : (fork u v).Unique := by
  obtain ⟨_,_,_,_,hu,hv,_⟩ := h.routes
  exact ⟨hu.unique,hv.unique,h.sep⟩

theorem reduce {A : Finset (Edge d)} (ha : Connects P A) (hn : 2 ≤ P.card) :
    ∃ u v c, Realized P u v c ∧ c ≤ cost A := by
  obtain ⟨x,u,c,hx,hr,he,hc⟩ := realize ha hn
  refine ⟨u,leaf x,c,⟨?_,?_,_,x,c,0,hr,.here _,(add_zero _).symm⟩,hc⟩
  · ext i
    by_cases e : i = x
    · subst i; simp [hx]
    simp [he,e]
  · simp [he]

theorem route_edges (h : Route V x u c) :
    ∃ A : Finset (Edge d), cost A ≤ c ∧ ∀ i ∈ u.tips, (graph A).Reachable x i := by
  induction h with
  | here x =>
    refine ⟨∅,by simp [cost],fun i hi => ?_⟩
    rw [mem_singleton.mp hi]
  | @move x y t a _ _ _ ih =>
    obtain ⟨A,ha,he⟩ := ih
    refine ⟨A ∪ {(x,y)},(cost_union _ _).trans (add_le_add ha (by simp [cost])),?_⟩
    intro i hi
    have hv : (graph (A ∪ {(x,y)})).Reachable x y :=
      Net.reach_edge (.inl (mem_union_right _ (mem_singleton_self _)))
    exact hv.trans ((he i hi).mono (Net.graph_mono subset_union_left))
  | @join _ s t _ _ _ _ _ ih jh =>
    obtain ⟨A,ha,he⟩ := ih
    obtain ⟨B,hb,hf⟩ := jh
    refine ⟨A ∪ B,(cost_union A B).trans (add_le_add ha hb),?_⟩
    intro i hi
    have hh : i ∈ s.tips ∨ i ∈ t.tips := by
      letI : DecidableEq (Point d) := fun _ _ => Classical.propDecidable _
      exact mem_union.mp hi
    rcases hh with h|h
    · exact (he _ h).mono (Net.graph_mono subset_union_left)
    · exact (hf _ h).mono (Net.graph_mono subset_union_right)

theorem Realized.network (h : Realized P u v c) :
    ∃ A, Connects P A ∧ cost A ≤ c := by
  obtain ⟨V,x,a,b,hu,hv,rfl⟩ := h.routes
  obtain ⟨A,hc,he⟩ := route_edges (hu.join hv h.sep)
  rw [h.all] at he
  exact ⟨A,Net.connects_of_root he,hc⟩

theorem lower_iff (hn : 2 ≤ P.card) :
    c ≤ S P ↔ ∀ u v l, Realized P u v l → c ≤ l := by
  constructor
  · intro h u v l hl
    obtain ⟨_,he,hc⟩ := hl.network
    exact h.trans ((S_le he).trans hc)
  · intro h
    apply le_S
    intro A ha
    obtain ⟨u,v,l,hf,hc⟩ := reduce ha hn
    exact (h u v l hf).trans hc

theorem Realized.work {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F g : Point d → H} (h : Realized P u v c) (hf : Fits P u v F) (hg : CG.Ext.Short P g) :
    ∑ i ∈ P, ⟪F i, g i⟫ ≤ c := by
  obtain ⟨V,x,a,b,hu,hv,rfl⟩ := h.routes
  letI : DecidableEq (Point d) := fun _ _ => Classical.propDecidable _
  obtain ⟨f,he,hs⟩ := CG.Ext.extend hg V
  have hl : CG.Ext.Short V f := fun _ hi _ hj =>
    hs _ (mem_union_left _ hi) _ (mem_union_left _ hj)
  have hi : Fits P v u F := by
    refine ⟨(union_comm ..).trans h.all,fun i j => ?_⟩
    exact (hf.eval i j).trans (Q_swap ..)
  have ha := hu.work hl hf h.sep
  have hb := hv.work hl hi h.sep.symm
  have hz := hf.zero
  rw [← h.all,tips,sum_union h.sep] at hz
  calc
    _ = ∑ i ∈ P, ⟪F i,f i⟫ := sum_congr rfl fun i hi => by rw [he i hi]
    _ ≤ _ := by
      rw [← h.all,tips,sum_union h.sep]
      refine (add_le_add ha hb).trans_eq ?_
      rw [add_add_add_comm,← inner_add_left,hz,inner_zero_left,add_zero]

end ST
end
