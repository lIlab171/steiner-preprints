import CG.Forces
import CG.Route
import CG.Extension

/-! The vector sum along each tree edge has norm one. The work of the
terminal forces against any contraction is bounded by the realized
length, using the finite extension theorem at the auxiliary vertices. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace CG
open Tree
variable {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {P V : Finset α} {F : α → H} {u v t : Tree α}

namespace Fits

theorem turn (h : Fits P (fork u v) t F) : Fits P u (fork v t) F := by
  refine ⟨?_,fun f g => (h.eval f g).trans (Q_turn ..)⟩
  rw [tips,← union_assoc,← tips,h.full]

theorem flip (h : Fits P (fork u v) t F) : Fits P (fork v u) t F := by
  refine ⟨?_,fun f g => (h.eval f g).trans (Q_flip ..)⟩
  rw [tips,union_comm v.tips,← tips,h.full]

theorem zero (h : Fits P u v F) : ∑ i ∈ P, F i = 0 := by
  have hc := h.eval (fun _ => 1) (fun _ => 1)
  simp only [one_smul,real_inner_self_eq_norm_sq,
    Q_const (c := 1) (fun _ _ => rfl)] at hc
  exact norm_eq_zero.mp (by nlinarith)

theorem cut (h : Fits P u v F) (hd : Disjoint u.tips v.tips) :
    ‖∑ i ∈ u.tips, F i‖ = 1 := by
  let f := fun i => if i ∈ u.tips then (1 : ℝ) else 0
  have h₁ : ∀ i ∈ u.tips, f i = 1 := fun _ hi => if_pos hi
  have h₂ : ∀ i ∈ v.tips, f i = 0 := fun _ hi => if_neg (split_disjoint hd.symm hi)
  have hu : u.tips ⊆ P := h.full ▸ subset_union_left
  have hsum : (∑ i ∈ P, f i • F i) = ∑ i ∈ u.tips, F i := by
    rw [← sum_subset hu (f := fun i => f i • F i) (fun i _ hi => by
      simp only [f,if_neg hi,zero_smul])]
    exact sum_congr rfl fun i hi => by rw [h₁ i hi,one_smul]
  have hc := h.eval f f
  rw [hsum,real_inner_self_eq_norm_sq,Q,phi_const h₁,phi_const h₂,
    mean_const h₁,mean_const h₂] at hc
  nlinarith [norm_nonneg (∑ i ∈ u.tips, F i)]

end Fits

variable [NormedAddCommGroup α] {x : α} {c : ℝ} {g : α → H}

theorem Route.work (hr : Route V x t c) (hg : Ext.Short V g)
    (hf : Fits P t u F) (hd : Disjoint t.tips u.tips) :
    ∑ i ∈ t.tips, ⟪F i,g i⟫ ≤ c + ⟪∑ i ∈ t.tips, F i,g x⟫ := by
  induction hr generalizing u with
  | here => simp
  | @move x y t a hx hy _ ih =>
    have hc := real_inner_le_norm (∑ i ∈ t.tips, F i) (g y - g x)
    rw [hf.cut hd,one_mul,← dist_eq_norm,inner_sub_right] at hc
    have he := (hc.trans (hg y hy x hx)).trans_eq (dist_comm y x)
    linarith only [ih hf hd,he]
  | @join x s t a b _ _ hst ih jh =>
    rw [tips,disjoint_union_left] at hd
    have hs := ih hf.turn (disjoint_union_right.mpr ⟨hst,hd.1⟩)
    have ht := jh hf.flip.turn (disjoint_union_right.mpr ⟨hst.symm,hd.2⟩)
    rw [tips,sum_union hst,sum_union hst,inner_add_left]
    linarith only [hs,ht]

theorem work_bound [InnerProductSpace ℝ α] (hr : Route V x t c) (hg : Ext.Short P g)
    (hf : Fits P t (leaf x) F) (hd : Disjoint t.tips (leaf x).tips) :
    ∑ i ∈ P, ⟪F i,g i⟫ ≤ c := by
  obtain ⟨f,he,hs⟩ := Ext.extend hg V
  have ht : Ext.Short V f := fun _ hi _ hj =>
    hs _ (mem_union_left _ hi) _ (mem_union_left _ hj)
  have h := hr.work ht hf hd
  have hz := hf.zero
  rw [← hf.full,sum_union hd,tips,sum_singleton] at hz
  have hw : ⟪∑ i ∈ t.tips, F i,f x⟫ + ⟪F x,f x⟫ = 0 := by
    rw [← inner_add_left,hz,inner_zero_left]
  calc
    _ = ∑ i ∈ P, ⟪F i,f i⟫ := sum_congr rfl fun i hi => by rw [he i hi]
    _ ≤ _ := by
      rw [← hf.full,sum_union hd,tips,sum_singleton]
      linarith only [h,hw]

end CG
