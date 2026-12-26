import ST.Minimum
import CG.Lower

/-! The queue trace bound at every threshold of a finite point set.
The routing and averaging arguments follow CG.Level and CG.Lower. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Net.K CG.Tree CG.Pairing

namespace ST
variable {d : ℕ} {P : Finset (Point d)} {L : Functional}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : Point d → H} {u v : CG.Tree (Point d)}

theorem level_bound (hn : P.Nonempty) (hf : Fits P u v F) (t : ℝ) :
    ∃ g : Point d → H, (∀ x ∈ P, ∀ y ∈ P, dist (g x) (g y) ≤ pulse (dist x y) t) ∧
      E (groups P t).card ≤ ∑ x ∈ P, ⟪F x,g x⟫ := by
  by_cases hk : 2 ≤ (groups P t).card
  · obtain ⟨a,haP⟩ := hn
    let l (x : Point d) : ↥(groups P t) :=
      if hx : x ∈ P then ⟨clusters P t x,mem_image_of_mem _ hx⟩
      else ⟨clusters P t a,mem_image_of_mem _ haP⟩
    have hl (x : Point d) (hx : x ∈ P) : (l x).val = clusters P t x := by
      simp only [l,dif_pos hx]
    have hsur : ∀ i, ∃ x ∈ P, l x = i := by
      intro i
      obtain ⟨x,hx,hi⟩ := mem_image.mp i.property
      exact ⟨x,hx,Subtype.ext ((hl x hx).trans hi)⟩
    have hall := full_map hf.full hsur
    obtain ⟨D,hD,hs⟩ := (gram_lap hall).root
    obtain ⟨Y,hy,hw⟩ := (maximum_work (hf.gather_gram l) hs hD).1
    refine ⟨fun x => Y (l x),?_,?_⟩
    · intro x hx y hy'
      unfold pulse
      split
      · exact hy _ _
      · rename_i hd
        have heq : l x = l y := Subtype.ext (by
          rw [hl x hx,hl y hy',cluster_eq hx hy' (le_of_not_gt hd)])
        change dist (Y (l x)) (Y (l y)) ≤ 0
        rw [heq,dist_self]
    · rw [gather_work] at hw
      exact (E_floor hk _ _ _ _ (Fintype.card_coe _) hall hD hs).trans_eq hw.symm
  · refine ⟨fun _ => 0,?_,?_⟩
    · intro x _ y _
      rw [dist_self]
      unfold pulse
      split <;> norm_num
    · simp [E_small (lt_of_not_ge hk)]

theorem layers (hn : 2 ≤ P.card) (hL : ExactOn ((P ×ˢ P).image len) L) :
    L (fun t => E (groups P t).card) ≤ S P := by
  apply le_S
  intro A hc
  obtain ⟨x,t,c,hr,hroute,ht,hcost⟩ := realize hc hn
  have hp : (fork t (leaf x)).tips = P := by
    ext i
    by_cases hi : i = x
    · subst i; simp [hr]
    simp [ht,hi]
  have hd : Disjoint t.tips (leaf x).tips := by simp [ht]
  have hne := many_nonempty hn
  obtain ⟨F,hf⟩ := forces (u := t) (v := leaf x) hp hne
  choose g hg hw using level_bound hne hf
  have hy : Ext.Short P (fun x => combine L (fun t => g t x)) := by
    intro x hx y hy
    have hxy : dist x y ∈ (P ×ˢ P).image len :=
      mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
    exact combine_dist hL hxy dist_nonneg (fun t => g t x) (fun t => g t y)
      (fun t _ => hg t x hx y hy)
  have hm : L (fun t => E (groups P t).card) ≤ L (fun t => ∑ x ∈ P, ⟪F x,g t x⟫) :=
    hL.mono fun t _ _ => hw t
  rw [← combine_work] at hm
  exact hm.trans ((work_bound hroute hy hf hd).trans hcost)

end ST
end
