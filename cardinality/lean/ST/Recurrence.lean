import ST.Diagonal
import ST.Uniform

/-! Orthonormal coordinates for the doubled form and the recurrence
of the queue energy for every number of leaves. -/
noncomputable section
open scoped Classical
open Finset CG CG.Tree CG.Pairing
namespace ST
namespace Double
variable {ι : Type}

def mix (x y : ι → ℝ) (j : ι × Bool) := ρ * (x j.1 + s j.2 * y j.1)

theorem onto (z : ι × Bool → ℝ) : ∃ x y, mix x y = z := by
  refine ⟨fun i => ρ * (z (i,true) + z (i,false)),
    fun i => ρ * (z (i,true) - z (i,false)),?_⟩
  funext ⟨i,t⟩
  cases t <;> simp only [mix,s,if_true,Bool.false_eq_true,if_false]
  · linear_combination 2*z (i,false)*rho_sq
  · linear_combination 2*z (i,true)*rho_sq

variable [Fintype ι] {u v : CG.Tree ι}

theorem orthogonal (x y w z : ι → ℝ) :
    ∑ j, mix x y j * mix w z j = ∑ i, x i * w i + ∑ i, y i * z i := by
  rw [Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,mix,s,if_true,Bool.false_eq_true,if_false,one_mul,neg_mul,
    ← sub_eq_add_neg]
  exact ortho _ _ _ _

theorem blocks (hf : Full u v) (x y w z : ι → ℝ) :
    CG.Tree.Q (graft twoKids u) (graft twoKids v) (mix x y) (mix w z) =
      1/2 * CG.Tree.Q u v x w + 3/2 * ∑ i, y i * z i := by
  have e (p q : ι → ℝ) : (fun i => (twoKids i).mean (mix p q)) = fun i => ρ * p i := by
    funext i
    simp only [twoKids,mean,mix,s,if_true,Bool.false_eq_true,if_false]
    ring
  rw [hf.form,e,e,Q_expand,Q_expand,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by
      linear_combination x i * w j * gram u v i j * rho_sq
  · refine sum_congr rfl fun i _ => ?_
    simp only [twoKids,phi,mean,mix,s,if_true,Bool.false_eq_true,if_false]
    linear_combination 3*y i * z i * rho_sq

theorem trace (F : ι → ι → ℝ) :
    ρ * tr (frame F) = ρ * (ρ * tr F) + Fintype.card ι * R := by
  have e (i : ι) :
      ρ * (frame F (i,true) (i,true) + frame F (i,false) (i,false)) =
        ρ * (ρ * F i i) + R := by
    simp only [frame,s,if_true,Bool.false_eq_true,if_false,atom_self]
    linear_combination 2 * R * rho_sq
  rw [tr,Fintype.sum_prod_type,mul_sum]
  simp only [Fintype.sum_bool,e,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,tr]

end Double

theorem E_double {n : ℕ} (hn : 2 ≤ n) : E (2*n) = ρ * E n + n * R := by
  obtain ⟨u,v,hr⟩ := Queue.output hn
  obtain ⟨F,hb,hs⟩ := (gram_lap hr.full.all).root
  have hc : Fintype.card (Fin n × Bool) = 2*n := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]
  rw [← (hr.best.double hr.full).energy hr.full.double hc (Double.lap hr.full hs hb)
    (Double.square hr.full hs), Double.trace,Fintype.card_fin,
    hr.best.energy hr.full (Fintype.card_fin n) hb hs]

end ST
end
