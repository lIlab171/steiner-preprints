import CG.Trim
import CG.Work
import CG.Level
import CG.Combine

/-! Combine the level maps against the fixed forces and compare their
work with the original, arbitrary connecting network. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace CG
open Net.K Tree
variable {d : ℕ} {P : Finset (Point d)} {A T E : Finset (Edge d)} {e : Edge d} {r : ℝ}

theorem MST.contraction {ι : Type*} [Fintype ι] {F : Point d → EuclideanSpace ℝ ι}
    {u v : Tree (Point d)} (ha : MST P A) (hn : P.Nonempty)
    (ho : Optimal P T) (he : e ∈ T) (hf : Fits P u v F) (hr : Third P r) :
    ∃ y : Point d → EuclideanSpace ℝ ι, Ext.Short P y ∧
      C * M P + (1-C) * len e + margin * r ≤ ∑ x ∈ P, ⟪F x,y x⟫ := by
  let D := (P ×ˢ P).image len
  have hnD : ∀ a ∈ D, 0 ≤ a := by
    intro a h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact dist_nonneg
  obtain ⟨L,hL⟩ := exact_exists D hnD
  choose! g hg hw using ha.single_level hn ho he hf hr
  refine ⟨fun x => combine L (fun t => g t x),?_,?_⟩
  · intro x hx y hy
    have hxy : dist x y ∈ D := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
    exact combine_dist hL hxy dist_nonneg (fun t => g t x) (fun t => g t y) (fun t ht => hg t ht x hx y hy)
  · have heD : len e ∈ D := mem_image_of_mem _ (int_sub ho.1 he)
    rw [combine_work L P F g,ha.layer hn hL]
    calc
      _ = L (fun t => C * ((groups P t).card - (1:ℝ)) + (1-C) * pulse (len e) t +
          margin * pulse r t) := by
        rw [L_add L (fun t => C * ((groups P t).card - (1:ℝ)) + (1-C) * pulse (len e) t)
          (fun t => margin * pulse r t), L_mul L margin (pulse r),hL.pulse_eq r hr.mem,
          L_add L (fun t => C * ((groups P t).card - (1:ℝ)))
          (fun t => (1-C) * pulse (len e) t),
          L_mul L C (fun t => (groups P t).card - (1:ℝ)),
          L_mul L (1-C) (pulse (len e)),hL.pulse_eq _ heD]
      _ ≤ _ := hL.mono fun t ht _ => hw t ht

theorem network_bound_extra (hn : 2 ≤ P.card) (ho : Optimal P T) (he : e ∈ T)
    (hc : Connects P E) (h₃ : Third P r) :
    C * M P + (1-C) * len e + margin * r ≤ cost E := by
  obtain ⟨x,t,c,hr,hroute,ht,hcost⟩ := realize hc hn
  have hp : (fork t (leaf x)).tips = P := by
    ext i
    by_cases hi : i = x
    · subst i; simp [hr]
    simp [ht,hi]
  have hd : Disjoint t.tips (leaf x).tips := by simp [ht]
  have hne := many_nonempty hn
  obtain ⟨F,hf⟩ := forces (u := t) (v := leaf x) hp hne
  obtain ⟨A,ha⟩ := exists_mst P
  obtain ⟨y,hy,hw⟩ := ha.contraction hne ho he hf h₃
  exact hw.trans ((work_bound hroute hy hf hd).trans hcost)

theorem network_bound (hn : 2 ≤ P.card) (ho : Optimal P T) (he : e ∈ T)
    (hc : Connects P E) : C * M P + (1-C) * len e ≤ cost E := by
  simpa only [mul_zero,add_zero] using
    network_bound_extra hn ho he hc (third_zero (many_nonempty hn))

/-- The strengthened estimate for every edge of every optimum. -/
theorem strong : Strong := by
  intro k Q hn
  exact ⟨optimal_exists hn,fun _ ho _ he =>
    le_S (fun _ hc => network_bound hn ho he hc)⟩

/-- Universal lower bound, including positivity of the denominator. -/
theorem lower : Lower := strong_to_lower strong

end CG
