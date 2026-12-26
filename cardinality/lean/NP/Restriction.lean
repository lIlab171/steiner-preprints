import NP.Threshold

noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

theorem ultra_image (P : Finset (Point d)) : Ultra (P.image (modelU P)) := by
  intro a ha b hb c hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  rw [model_realizes P _ hi _ hk,model_realizes P _ hi _ hj,model_realizes P _ hj _ hk]
  exact beta_tri hi hj hk

def ultraRatios (n : ℕ) : Set ℝ :=
  {r | ∃ d : ℕ, 0 < d ∧ ∃ P : Finset (Point d), P.card = n ∧ Ultra P ∧ S P / M P = r}

theorem ultra_glb (hn : 2 ≤ n) : IsGLB (ultraRatios n) (rn n) := by
  constructor
  · rintro r ⟨_,_,_,hc,_,rfl⟩
    exact rn_le hn hc
  intro r hr
  apply (rn_glb hn).2
  rintro s ⟨d,_,P,hc,rfl⟩
  have h₂ := hn.trans_eq hc.symm
  have hf := model_realizes P
  have hu := card_image_of_injOn hf.inj
  have hd := ambient_pos (h₂.trans_eq hu.symm)
  have h : S (P.image (modelU P)) / M (P.image (modelU P)) ∈ ultraRatios n :=
    ⟨_,hd,_,hu.trans hc,ultra_image P,rfl⟩
  apply (hr h).trans
  rw [hf.mst (many_nonempty h₂)]
  exact div_le_div_of_nonneg_right (Transport.short rfl hf.short).1 (M_pos h₂).le

#print axioms ultra_glb
end NP
