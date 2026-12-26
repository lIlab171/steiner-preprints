import NP.Group

/-! Split a multiple of 2^(m+2) into groups, one per occupied binary digit. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST
namespace NP
variable {d n k m : ℕ}

def charge (m : ℕ) := ρ / (1-ρ) / Real.sqrt ((2:ℝ)^(m+2))

theorem charge_step (m : ℕ) :
    ρ / Real.sqrt ((2:ℝ)^(m+2)) + charge (m+1) = charge m := by
  have hu := reciprocal (m+2)
  have hv := reciprocal (m+1+2)
  unfold charge
  rw [← mul_one_div ρ (Real.sqrt _), ← mul_one_div (ρ / (1-ρ)) (Real.sqrt _),
    ← mul_one_div (ρ / (1-ρ)) (Real.sqrt _),← hu,← hv]
  rw [show m+1+2 = m+2+1 by omega,pow_succ]
  have hh := sub_pos.mpr rho_lt
  field_simp
  ring

theorem pack (l : ℕ) : ∀ m (U : Finset (Fin d)), U.card = l * 2^(m+2) → Hub U (charge m) := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro m U hc
    by_cases hl : l = 0
    · have he : U = ∅ := card_eq_zero.mp (by rw [hc,hl,zero_mul])
      subst U
      refine ⟨∅,by simp,?_⟩
      simp only [cost,sum_empty,card_empty,Nat.cast_zero,mul_zero,zero_add,charge]
      exact div_nonneg (div_nonneg rho_pos.le (sub_nonneg.mpr rho_lt.le)) (Real.sqrt_nonneg _)
    rcases Nat.even_or_odd l with h|h
    · obtain ⟨j,rfl⟩ := h
      have he : U.card = j * 2^(m+1+2) := by
        rw [hc,show m+1+2 = m+2+1 by omega,pow_succ]
        ring
      apply (ih j (by omega) (m+1) U he).mono
      rw [← charge_step m]
      exact le_add_of_nonneg_left (div_nonneg rho_pos.le (Real.sqrt_nonneg _))
    obtain ⟨j,rfl⟩ := h
    obtain ⟨V,hv,he⟩ := exists_subset_card_eq
      (show 2^(m+2) ≤ U.card by rw [hc,add_mul,one_mul]; omega)
    have hw : (U \ V).card = j * 2^(m+1+2) := by
      rw [card_sdiff hv,he,hc,add_mul,one_mul,Nat.add_sub_cancel,
        show m+1+2 = m+2+1 by omega,pow_succ]
      ring
    have hh := hub_union (dyadic_hub V he) (ih j (by omega) (m+1) _ hw) disjoint_sdiff_self_right
    rw [union_sdiff_of_subset hv,he,Nat.cast_pow,Nat.cast_ofNat,charge_step] at hh
    exact hh

theorem packed_bound (hk : 2 ≤ k) (hm : 2^(m+2) ∣ k) :
    rn k ≤ (C*k + charge m) / ((k:ℝ)-1) := by
  obtain ⟨l,hl⟩ := hm
  let A := pts (axis (ι := Fin k))
  have ha : UnitSimplex k A := by
    constructor
    · have hi : Function.Injective (axis (ι := Fin k)) := by
        intro i j h
        by_contra hij
        have := axis_dist hij
        rw [h,dist_self] at this
        norm_num at this
      rw [show A = _ from rfl,pts_exact hi,Fintype.card_fin]
    intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact axis_dist (by rintro rfl; contradiction)
  obtain ⟨F,hf,hc⟩ := pack l m (univ : Finset (Fin k)) (by rw [card_univ,Fintype.card_fin]; exact hl.trans (Nat.mul_comm _ _))
  have hf' : Connects A F := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact (hf i hi).symm.trans (hf j hj)
  apply (rn_le hk ha.1).trans
  rw [ha.mst (by omega),ha.1]
  rw [card_univ,Fintype.card_fin] at hc
  apply div_le_div_of_nonneg_right ((S_le hf').trans hc)
  have : (2:ℝ) ≤ k := by exact_mod_cast hk
  linarith

#print axioms packed_bound
end NP
end
