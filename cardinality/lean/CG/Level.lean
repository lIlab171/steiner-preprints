import CG.Positions

/-! At threshold t, group the forces by the components of all terminal
edges of length ≤ t. The same construction applies to any optimal edge
e. If there is just one component, the zero map suffices. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace CG
open Net.K Tree
variable {α ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def gather (P : Finset α) (F : α → H) (l : α → ι) (i : ι) : H :=
  ∑ x ∈ P, atom i (l x) • F x

theorem gather_work [Fintype ι] (P : Finset α) (F : α → H) (l : α → ι) (Y : ι → H) :
    ∑ i, ⟪gather P F l i,Y i⟫ = ∑ x ∈ P, ⟪F x,Y (l x)⟫ := by
  simp only [gather,sum_inner,real_inner_smul_left]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp [atom,ite_mul]

theorem Fits.gather_gram {P : Finset α} {F : α → H} {u v : Tree α}
    (hf : Fits P u v F) (l : α → ι) (i j : ι) :
    ⟪gather P F l i,gather P F l j⟫ = gram (u.map l) (v.map l) i j := by
  unfold gram gather
  rw [Q_map]
  exact hf.eval (fun x => atom i (l x)) (fun x => atom j (l x))

variable {d : ℕ} {P : Finset (Point d)} {A T : Finset (Edge d)} {e : Edge d}
  {F : Point d → H} {u v : Tree (Point d)}

/-- A breakpoint below which at least three components survive.
Zero is always available on a nonempty set. -/
structure Third (P : Finset (Point d)) (r : ℝ) : Prop where
  mem : r ∈ (P ×ˢ P).image len
  many : ∀ t : ℝ, 0 ≤ t → t < r → 3 ≤ (groups P t).card

theorem third_zero (hn : P.Nonempty) : Third P 0 := by
  obtain ⟨x,hx⟩ := hn
  exact ⟨mem_image.mpr ⟨(x,x),mem_product.mpr ⟨hx,hx⟩,dist_self x⟩,
    fun _ h h' => (not_lt.mpr h h').elim⟩

theorem Third.step {r : ℝ} (hr : Third P r) (t : ℝ) (ht : 0 ≤ t) :
    margin * pulse r t ≤ surplus (groups P t).card := by
  by_cases he : t < r
  · simp only [pulse,if_pos he,mul_one,surplus,if_pos (hr.many t ht he),le_refl]
  simp only [pulse,if_neg he,mul_zero,surplus]
  split
  · exact margin_pos.le
  · exact le_rfl

theorem MST.single_level (ha : MST P A) (hn : P.Nonempty) (ho : Optimal P T) (he : e ∈ T)
    (hf : Fits P u v F) {r : ℝ} (hr : Third P r) (t : ℝ) (ht : 0 ≤ t) :
    ∃ g : Point d → H, (∀ x ∈ P, ∀ y ∈ P, dist (g x) (g y) ≤ pulse (dist x y) t) ∧
      C * ((groups P t).card - (1:ℝ)) + (1-C) * pulse (len e) t + margin * pulse r t ≤
        ∑ x ∈ P, ⟪F x,g x⟫ := by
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
    have hc : 2 ≤ Fintype.card ↥(groups P t) := by rwa [Fintype.card_coe]
    obtain ⟨Y,hy,hw⟩ := positions (full_map hf.full hsur) hc (hf.gather_gram l)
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
    · rw [gather_work,Fintype.card_coe] at hw
      apply le_trans _ hw
      have hp : pulse (len e) t ≤ 1 := by unfold pulse; split <;> norm_num
      exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_right (sub_nonneg.mpr C_bounds.2.le) hp))
        (hr.step t ht)
  · have hle : ¬ t < len e := fun h => hk (ha.threshold hn ho he ht h)
    have hlt : ¬ t < r := fun h => hk (le_trans (by decide) (hr.many t ht h))
    refine ⟨fun _ => 0,?_,?_⟩
    · intro x _ y _
      rw [dist_self]
      unfold pulse
      split <;> norm_num
    · have hc : ((groups P t).card : ℝ) ≤ 1 := by exact_mod_cast (show (groups P t).card ≤ 1 by omega)
      simp only [pulse,if_neg hle,if_neg hlt,mul_zero,add_zero,inner_zero_right,sum_const_zero]
      exact mul_nonpos_of_nonneg_of_nonpos C_pos.le (sub_nonpos.mpr hc)

end CG
