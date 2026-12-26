import NP.Beta

noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

theorem beta_bound (hp : P.Nonempty) {T : Finset (Edge d)}
    (hi : Internal P T) (hc : Connects P T) :
    M P ≤ ∑ i ∈ T, bw P i := by
  obtain ⟨A,hA⟩ := exists_mst P
  obtain ⟨B,_,_,h⟩ := greedy (bw P) (full_inside P)
  have hB := h (bw P) (fun _ _ _ _ he => he)
  obtain ⟨L,hL⟩ := exact_exists (radii P) (fun _ hr => radii_nonneg hr)
  have h₁ : ∀ i ∈ P ×ˢ P, len i ∈ radii P := fun _ hi => mem_image_of_mem len hi
  have h₂ : ∀ i ∈ P ×ˢ P, bw P i ∈ radii P := fun _ hi =>
    (beta_spec (mem_product.mp hi).1 (mem_product.mp hi).2).1
  refine le_trans ?_ (hB.minimal (full_inside P) (fun _ _ => beta_nonneg _ _ _)
    (int_sub hi) (spans_iff_conn.mpr hc) hp)
  rw [← (hA.opt hp).2.2]
  change (∑ i ∈ A, len i) ≤ _
  rw [hA.1.integral hL h₁ (full_spans _) hp,hB.integral hL h₂ (full_spans _) hp]
  apply le_of_eq
  congr 1
  funext t
  rw [(beta_same P t).count_eq P]

def Realizes (P : Finset (Point d)) (f : Point d → Point e) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, dist (f x) (f y) = beta P x y

variable {f : Point d → Point e}

theorem Realizes.short (hf : Realizes P f) : Ext.Short P f :=
  fun _ hx _ hy => (hf _ hx _ hy).trans_le (beta_le hx hy)

theorem Realizes.inj (hf : Realizes P f) : Set.InjOn f ↑P := by
  intro x hx y hy he
  by_contra h
  have h' := hf x hx y hy
  rw [he,dist_self] at h'
  exact (beta_pos hx hy h).ne h'

theorem Realizes.mst (hf : Realizes P f) (hp : P.Nonempty) : M (P.image f) = M P := by
  refine le_antisymm (Transport.short rfl hf.short).2 (le_M ?_)
  intro T hi hc
  let g (u : Point e) := if h : ∃ a ∈ P, f a = u then h.choose else 0
  have hg (a : Point d) (ha : a ∈ P) : g (f a) = a := by
    have h : ∃ b ∈ P, f b = f a := ⟨a,ha,rfl⟩
    rw [show g (f a) = _ from dif_pos h]
    exact hf.inj h.choose_spec.1 ha h.choose_spec.2
  have hu (u : Point e) (hu : u ∈ P.image f) : g u ∈ P ∧ f (g u) = u := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    rw [hg a ha]
    exact ⟨ha,rfl⟩
  have hm : (P.image f).image g = P := by
    rw [image_image]
    exact (image_congr (g := id) hg).trans image_id
  have hc' := map_network g hc
  rw [hm] at hc'
  have hi' : Internal P (T.image (Prod.map g g)) := by
    intro i h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨(hu _ (hi a ha).1).1,(hu _ (hi a ha).2).1⟩
  apply (beta_bound hp hi' hc').trans
  apply (sum_image_le_of_nonneg (fun _ _ => beta_nonneg _ _ _)).trans
  apply le_of_eq
  apply sum_congr rfl
  intro i h
  obtain ⟨ha,ha'⟩ := hu _ (hi i h).1
  obtain ⟨hb,hb'⟩ := hu _ (hi i h).2
  change beta P (g i.1) (g i.2) = dist i.1 i.2
  rw [← hf _ ha _ hb,ha',hb']

theorem beta_rigid (hp : MinimalAt P n) (hf : Realizes P f) (hx : x ∈ P) (hy : y ∈ P) :
    beta P x y = dist x y := by
  rw [← hf x hx y hy]
  apply rigid_contraction hp hf.short _ hx hy
  have he := hf.mst (many_nonempty hp.1)
  have hb := (rn_anti hp.1 hp.2.1).trans (rn_le hp.1 (card_image_of_injOn hf.inj))
  rw [he,← hp.2.2.1] at hb
  exact le_antisymm (Transport.short rfl hf.short).1 ((div_le_div_iff_of_pos_right
    (M_pos hp.1)).mp hb)

#print axioms Realizes.mst
#print axioms beta_rigid
end NP
