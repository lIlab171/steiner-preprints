import ST.Affine
import ST.Spanning
import ST.Gain

/-! The endpoint arithmetic and the equal-cardinality comparison.
All decimals in this file denote exact rationals. -/
noncomputable section
open scoped Classical
open Finset CG
namespace ST

theorem endpoint : (0.0014 - 2*ε - 8/100000)*511 - 0.67 = (1749:ℝ)/500000 := by
  norm_num [ε]

theorem strict_gap {x L p q : ℝ} (hx : 512 ≤ x) (h₀ : 0 ≤ L) (hl : L < x*C)
    (hp : L+C+0.0014 < p) (hq : q ≤ L+ε) :
    p / x - q / (x-1+ε) > 8 / (100000*x) := by
  have hx' : 0 < x := by linarith
  have hden : 0 < x-1 := by linarith
  have hden' : 0 < x-1+ε := by linarith only [hden,eps_pos]
  have e : (8:ℝ)/(100000*x) = (8/100000)/x := by rw [div_div]
  have h₁ : q / (x-1+ε) ≤ (L+ε)/(x-1) :=
    (div_le_div_of_nonneg_right hq hden'.le).trans
    (div_le_div_of_nonneg_left (add_nonneg h₀ eps_pos.le) hden (le_add_of_nonneg_right eps_pos.le))
  have h₂ : (L+ε)/(x-1) < (p-8/100000)/x := by
    rw [div_lt_iff₀ hden,div_mul_eq_mul_div,lt_div_iff₀ hx']
    have he : 0.67 < (0.0014 - 2*ε - 8/100000)*(x-1) := by
      have ht := mul_le_mul_of_nonneg_left (show (511:ℝ) ≤ x-1 by linarith)
        (show 0 ≤ 0.0014 - 2*ε - 8/100000 by norm_num [ε])
      linarith only [ht,endpoint]
    have hh := mul_lt_mul_of_pos_right hp hden
    have hc := mul_nonneg (show 0 ≤ x-2 by linarith) eps_pos.le
    linarith only [he,hl,hh,Split.C_bound,hc]
  rw [gt_iff_lt,e,lt_sub_iff_add_lt,add_comm,← lt_sub_iff_add_lt,← sub_div]
  exact h₁.trans_lt h₂

theorem counterexamples : Counterexamples := by
  intro n hn h
  have hpos : 0 < n := by omega
  obtain ⟨L,hl⟩ := Built.eligible (by omega) h
  refine ⟨realize_simplex hpos,q_card hpos,q_affine hpos,q_mst hpos,?_⟩
  intro d P hp
  have hm : M P = (n:ℝ) := by
    rw [hp.mst (by omega),hp.1,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  obtain ⟨E,_,he⟩ := hl.witness (face_simplex n)
  refine ⟨hm,?_⟩
  rw [hm,q_mst]
  exact strict_gap (by exact_mod_cast hn) (he ▸ cost_nonneg E) hl.design.lt_bound
    (hl.design.next (by omega) hp) (q_upper hpos hl)

theorem example513 : Example513 := by
  obtain ⟨⟨P,hp⟩,hc,hi,hm,h⟩ := counterexamples 512 (by decide) (Or.inl ⟨9,by decide⟩)
  obtain ⟨he,hg⟩ := h 512 P hp
  refine ⟨P,Q 512 (by decide),hp,rfl,hc,hi,?_,?_,?_⟩
  · norm_num at he
    exact he
  · norm_num [ε] at hm ⊢
    exact hm
  · norm_num at hg ⊢
    exact hg

end ST
end
