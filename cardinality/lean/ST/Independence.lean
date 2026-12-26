import ST.Separation

/-! Affine independence of either set, without any assumption on the
dimension of the space containing the prescribed simplex. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG
namespace ST

theorem UnitSimplex.affine {n d : ℕ} {P : Finset (Point d)} (h : UnitSimplex n P) :
    AffineIndependent ℝ (fun x : ↥P => (x : Point d)) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw he
  rw [weightedVSub_eq_linear_combination _ hw] at he
  let c := ∑ x, w x * ‖(x : Point d)‖ ^ 2
  have hconst (y : ↥P) : w y = -c := by
    have hz := congrArg (fun z => ⟪z,(y : Point d)⟫) he
    simp only [sum_inner,real_inner_smul_left,inner_zero_left] at hz
    have eq : -w y = c := by
      calc
        _ = ∑ x, (w x - if x = y then w x else 0) := by
          rw [sum_sub_distrib,hw,Fintype.sum_ite_eq',zero_sub]
        _ = ∑ x, (w x * ‖(x : Point d)‖ ^ 2 -
            2 * (w x * ⟪(x : Point d),(y : Point d)⟫) + w x * ‖(y : Point d)‖ ^ 2) := by
          refine sum_congr rfl fun x _ => ?_
          by_cases hxy : x = y
          · rw [hxy,if_pos rfl,real_inner_self_eq_norm_sq]
            ring
          have hd := h.2 x x.2 y y.2 (fun h => hxy (Subtype.ext h))
          have hs : dist (x : Point d) (y : Point d) ^ 2 = 1 ^ 2 := congrArg (fun t : ℝ => t^2) hd
          rw [dist_eq_norm,norm_sub_sq_real] at hs
          rw [if_neg hxy]
          linear_combination -w x * hs
        _ = c := by
          rw [sum_add_distrib,sum_sub_distrib,← sum_mul,hw,← mul_sum,hz]
          simp [c]
    linarith only [eq]
  intro y
  have hpos := Fintype.card_pos_iff.mpr (show Nonempty ↥P from ⟨y⟩)
  simp only [hconst,sum_const,card_univ,nsmul_eq_mul] at hw
  exact (hconst y).trans ((mul_eq_zero.mp hw).resolve_left (by positivity))

theorem example513_strong :
    ∃ P Q' : Finset (Point 512),
      UnitSimplex 513 P ∧ Q' = Q 512 (by decide) ∧ P.card = 513 ∧ Q'.card = 513 ∧
      AffineIndependent ℝ (fun x : ↥P => (x : Point 512)) ∧
      AffineIndependent ℝ (fun x : ↥Q' => (x : Point 512)) ∧
      M P = 512 ∧ M Q' = 511 + 1 / 1000000 ∧
      S P / M P - S Q' / M Q' > 1 / 6400000 := by
  obtain ⟨P,Q',hp,hq,hc,hi,hm,hm',hg⟩ := example513
  refine ⟨P,Q',hp,hq,hp.1,hc,hp.affine,hi,hm,hm',?_⟩
  norm_num at hg ⊢
  exact hg

end ST
end
