import NP.Tilt
import NP.Pool
import NP.Layers

/-! Strictness of the simplex trace bound for any separated set with
at least one longer distance. No attainment assumption on the network. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Tree CG.Pairing ST
namespace NP
variable {d n : ℕ} {P : Finset (Point d)} {a : ℝ}

theorem scale_dist {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ha : 0 ≤ a) (x y : H) : dist (a • x) (a • y) = a * dist x y := by
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,dist_eq_norm]

theorem strict_separated (hn : 2 ≤ P.card) (ha : 0 < a)
    (hd : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → a ≤ dist x y)
    {x y : Point d} (hx : x ∈ P) (hy : y ∈ P) (hm : a < dist x y) :
    a * E P.card < S P := by
  let i : ↥P := ⟨x,hx⟩
  let j : ↥P := ⟨y,hy⟩
  have hne : i ≠ j := fun he => (dist_pos.mp (ha.trans hm)) (congrArg Subtype.val he)
  let p (k : ↥P) := a⁻¹ • (k : Point d)
  have hp (u v : ↥P) (hu : u ≠ v) : 1 ≤ dist (p u) (p v) := by
    rw [show dist (p u) (p v) = a⁻¹ * dist u.val v.val from
      scale_dist (inv_nonneg.mpr ha.le) _ _,← div_eq_inv_mul,le_div_iff₀ ha,one_mul]
    exact hd _ u.property _ v.property (fun h => hu (Subtype.ext h))
  have hij : 1 < dist (p i) (p j) := by
    change 1 < dist (a⁻¹ • x) (a⁻¹ • y)
    rw [scale_dist (inv_nonneg.mpr ha.le),← div_eq_inv_mul,lt_div_iff₀ ha,one_mul]
    exact hm
  let l (z : Point d) : ↥P := if h : z ∈ P then ⟨z,h⟩ else i
  have hl (z : Point d) (hz : z ∈ P) : l z = ⟨z,hz⟩ := dif_pos hz
  apply strict_inf hn
  intro u v hall
  letI : DecidableEq (Point d) := fun _ _ => Classical.propDecidable _
  have hall' : u.tips ∪ v.tips = P := hall
  have hf := full_map hall' (l := l) (fun k => ⟨k.val,k.property,hl _ k.property⟩)
  obtain ⟨B,hB,hs⟩ := (gram_lap hf).root
  have hE := E_floor hn _ _ _ B (Fintype.card_coe P) hf hB hs
  obtain ⟨t,ht,ht',hb,hw⟩ := improve_tilt hB hne hij
  let Y := tilt i j t
  have hY := tilt_short p hne ht ht' hb hp
  let g (z : Point d) := a • Y (l z)
  have hg : CG.Ext.Short P g := by
    intro z hz w hw'
    rw [show g z = a • Y ⟨z,hz⟩ by simp [g,hl z hz],
      show g w = a • Y ⟨w,hw'⟩ by simp [g,hl w hw'],scale_dist ha.le]
    apply (mul_le_mul_of_nonneg_left (hY ⟨z,hz⟩ ⟨w,hw'⟩) ha.le).trans
    change a * dist (a⁻¹ • z) (a⁻¹ • w) ≤ dist z w
    rw [scale_dist (inv_nonneg.mpr ha.le),← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  let F (z : Point d) := vec (B (l z))
  have he (k : ↥P) : F k.val = vec (B k) := by unfold F; rw [hl _ k.property]
  have hfit : Fits P u v F := by
    refine ⟨hall',fun f q => ?_⟩
    have hint (k m : ↥P) : ⟪F k.val,F m.val⟫ = gram (u.map l) (v.map l) k m := by
      rw [he,he,euclidean_inner]
      exact hs k m
    calc
      _ = CG.Tree.Q (u.map l) (v.map l) (fun k => f k.val) (fun k => q k.val) := by
        rw [← sum_coe_sort P (fun z => f z • F z),← sum_coe_sort P (fun z => q z • F z),
          inner_weighted univ (fun k : ↥P => F k.val) (fun k => f k.val) (fun k => q k.val),
          Q_expand]
        simp only [hint]
      _ = _ := by
        rw [Q_map]
        apply Q_congr
        · intro k hk; rw [hl _ (hall' ▸ hk)]
        · intro k hk; rw [hl _ (hall' ▸ hk)]
  refine ⟨_,mul_lt_mul_of_pos_left (hE.trans_lt hw) ha,?_⟩
  intro c hr
  apply le_trans _ (hr.work hfit hg)
  rw [← sum_coe_sort P (fun z => ⟪F z,g z⟫),mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro k _
  simp only [he,g,hl _ k.property,real_inner_smul_right,Y]

def Equidistant (P : Finset (Point d)) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → dist x y = a

theorem unique_min (hn : 2 ≤ n) (he : Eligible n) (hc : P.card = n)
    (h : S P / M P = rn n) : Equidistant P := by
  have hn' : 2 ≤ P.card := by omega
  rw [exact_eligible hn he,div_eq_iff (M_pos hn').ne'] at h
  obtain ⟨a,ha,hm,hM⟩ := (at_record hn he hc).2 h.le
  rw [hM,← mul_assoc,rate_mul hn,mul_comm] at h
  refine ⟨a,ha,?_⟩
  intro x hx y hy hxy
  apply le_antisymm _ (hm.2 _ hx _ hy hxy)
  by_contra! hh
  have hs := strict_separated hn' ha hm.2 hx hy hh
  rw [hc,h] at hs
  exact (lt_irrefl _ hs)

#print axioms strict_separated
#print axioms unique_min
end NP
end
