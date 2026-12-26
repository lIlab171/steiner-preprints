import NP.First

/-! Existence of an optimal finite network, without an a priori bound
on Steiner coordinates. A branch value has an extra stem of variable length. -/
noncomputable section
open scoped Classical
open Finset CG CG.Tree ST
namespace NP
variable {d : ℕ} {x y : Point d} {P V : Finset (Point d)}
  {t u v : CG.Tree (Point d)} {a : ℝ}

theorem stem_min {f : Point d → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (x : Point d) : ∃ y, ∀ z, f y + dist x y ≤ f z + dist x z := by
  have hc : Continuous (fun z => f z + dist x z) :=
    hf.add (continuous_const.dist continuous_id)
  have h : x ∈ Metric.closedBall x (f x) := Metric.mem_closedBall_self (hn _)
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall x (f x)).exists_isMinOn ⟨x,h⟩ hc.continuousOn
  refine ⟨y,fun z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall x (f x)
  · exact hy hz
  rw [Metric.mem_closedBall,dist_comm,not_le] at hz
  apply (hy h).trans
  simp only [dist_self,add_zero]
  linarith only [hz,hn z]

structure Branch (t : CG.Tree (Point d)) (f : Point d → ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  step : ∀ x y, f x ≤ f y + dist x y
  low : ∀ {V x a}, Route V x t a → f x ≤ a
  high : ∀ x, ∃ A : Finset (Edge d), cost A ≤ f x ∧ ∀ i ∈ t.tips, (graph A).Reachable x i

theorem Branch.continuous {f : Point d → ℝ} (h : Branch t f) : Continuous f := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  constructor <;> linarith only [h.step x y,h.step y x,dist_comm x y]

theorem branch_leaf (x : Point d) : Branch (leaf x) (fun z => dist z x) := by
  refine ⟨fun _ => dist_nonneg,fun z y => ?_,?_,?_⟩
  · linarith only [dist_triangle z y x]
  · intro V z a h
    generalize hh : leaf x = t at h
    induction h with
    | here y => cases hh; exact (dist_self _).le
    | @move z y _ _ _ _ _ ih => linarith only [ih hh,dist_triangle z y x]
    | join => contradiction
  intro z
  refine ⟨{(z,x)},by simp [cost],?_⟩
  intro i hi
  rw [mem_singleton.mp hi]
  exact Net.reach_edge (Or.inl (mem_singleton_self _))

theorem branch_fork {f g : Point d → ℝ} (hf : Branch u f) (hg : Branch v g) :
    ∃ r, Branch (fork u v) r := by
  choose p hp using stem_min (hf.continuous.add hg.continuous) (fun x => add_nonneg (hf.nn x) (hg.nn x))
  let r x := f (p x) + g (p x) + dist x (p x)
  have hr (x y : Point d) : r x ≤ f y + g y + dist x y := hp x y
  have hs (x y : Point d) : r x ≤ r y + dist x y := by
    apply (hr x (p y)).trans
    unfold r
    linarith only [dist_triangle x y (p y)]
  refine ⟨r,fun x => add_nonneg (add_nonneg (hf.nn _) (hg.nn _)) dist_nonneg,hs,?_,?_⟩
  · intro V x a h
    generalize hh : fork u v = t at h
    induction h with
    | here => contradiction
    | @move z y _ _ _ _ _ ih => exact (hs z y).trans (add_le_add_right (ih hh) _)
    | @join z _ _ _ _ ha hb _ _ _ =>
      cases hh
      exact (hr z z).trans (by rw [dist_self,add_zero]; exact add_le_add (hf.low ha) (hg.low hb))
  intro x
  obtain ⟨A,ha,hA⟩ := hf.high (p x)
  obtain ⟨B,hb,hB⟩ := hg.high (p x)
  let F : Finset (Edge d) := {(x,p x)}
  refine ⟨(A ∪ B) ∪ F,(cost_union _ _).trans ?_,?_⟩
  · exact add_le_add ((cost_union _ _).trans (add_le_add ha hb)) (by simp [cost,F])
  intro i hi
  have hl : (graph ((A ∪ B) ∪ F)).Reachable x (p x) :=
    Net.reach_edge (Or.inl (mem_union_right _ (mem_singleton_self _)))
  apply hl.trans
  apply SimpleGraph.Reachable.mono (Net.graph_mono subset_union_left)
  have hi' : i ∈ u.tips ∨ i ∈ v.tips := by
    letI : DecidableEq (Point d) := fun _ _ => Classical.propDecidable _
    exact mem_union.mp hi
  rcases hi' with hi|hi
  · exact (hA i hi).mono (Net.graph_mono subset_union_left)
  exact (hB i hi).mono (Net.graph_mono subset_union_right)

theorem branch_exists (t : CG.Tree (Point d)) : ∃ f, Branch t f := by
  induction t with
  | leaf x => exact ⟨_,branch_leaf x⟩
  | fork u v ih jh => exact branch_fork ih.choose_spec jh.choose_spec

theorem optimal_network (hn : 2 ≤ P.card) :
    ∃ A, Connects P A ∧ cost A = S P := by
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := finite_gap (a := S P) (P ×ˢ pool P P.card)
    (fun p c => p.2.tips = P.erase p.1 ∧ ∃ V, Route V p.1 p.2 c) (by
      intro p hp
      have hx := (mem_product.mp hp).1
      by_cases he : p.2.tips = P.erase p.1
      · obtain ⟨f,hf⟩ := branch_exists p.2
        obtain ⟨A,ha,hA⟩ := hf.high p.1
        have hc : Connects P A := by
          apply Net.connects_of_root (r := p.1)
          intro i hi
          by_cases hh : i = p.1
          · rw [hh]
          exact hA i (he.symm ▸ mem_erase.mpr ⟨hh,hi⟩)
        refine ⟨f p.1,lt_of_lt_of_le (lt_of_le_of_ne (S_le hc) (h A hc).symm) ha,?_⟩
        rintro _ ⟨_,V,hr⟩
        exact hf.low hr
      exact ⟨S P+1,by linarith,fun _ hr => (he hr.1).elim⟩)
  apply (not_le.mpr hb)
  apply le_S
  intro E hc
  obtain ⟨x,t,c,hx,hr,he,hl⟩ := realize hc hn
  have ht := unique_iff.mp hr.unique
  have hs : t.tips ⊆ P := he.trans_subset (erase_subset _ _)
  have he' : t.num ≤ P.card := ht.symm.trans_le (card_le_card hs)
  exact (hb' (x,t) (mem_product.mpr ⟨hx,contains P hs he'⟩) c ⟨he,_,hr⟩).trans hl

#print axioms optimal_network
end NP
end
