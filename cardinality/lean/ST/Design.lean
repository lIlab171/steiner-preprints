import ST.Double

/-! Equal diagonals and a designated pair with the two off-diagonal
entries needed for a rotation. No hypotheses on a competitor. -/
noncomputable section
open scoped Classical
open Finset CG CG.Tree CG.Pairing
namespace ST

inductive Design (n : ℕ) (L : ℝ) : Prop where
  | mk {ι : Type} [Fintype ι] {u v : CG.Tree ι} (i : ι) (a : ℝ) (F : ι → ι → ℝ)
      (card : Fintype.card ι = n) (hf : Full u v) (hm : Queue.Marked u v i)
      (hs : Square (gram u v) F) (hd : ∀ k, ρ * F k k = a)
      (len : L = n * a) (lt : a < C)
      (pair : 4 ≤ n → ∃ j, j ≠ i ∧ ρ * F i j = a-R ∧ ρ * F j i = a-R)

namespace Design
variable {n : ℕ} {L : ℝ}

theorem two : Design 2 1 := by
  let F (i j : Bool) := if i = j then ρ else -ρ
  refine mk false (1/2) F (by simp) full_two Queue.marked_two ?_ ?_ (by norm_num)
    C_bounds.1 (by intro h; omega)
  · intro i j
    cases i <;> cases j <;> simp [F,Fintype.sum_bool,gram,CG.Tree.Q,atom] <;>
      nlinarith only [rho_sq]
  · intro k; simp [F,← sq,rho_sq]

theorem b_lt : b < C := by
  have hρ : 1/2 < ρ := by nlinarith [rho_pos,rho_sq]
  have h : 0 < 2-ρ := by linarith [rho_lt]
  apply lt_of_mul_lt_mul_left _ h.le
  rw [balance,R]
  nlinarith only [mul_pos (sub_pos.mpr hρ) b_pos]

theorem three : Design 3 (Real.sqrt 3) := by
  let F (i j : Option Bool) := if i = j then 2*ρ*b else -ρ*b
  have e : ρ^2*b^2 = 1/6 := by rw [rho_sq,b_sq]; norm_num
  refine mk none b F (by simp) full_three Queue.marked_three ?_ ?_
    (by unfold b; push_cast; ring) b_lt (by intro h; omega)
  · rintro (_ | (_ | _)) (_ | (_ | _)) <;>
      simp [F,Fintype.sum_option,Fintype.sum_bool,tri,gram,CG.Tree.Q,atom] <;>
      ring_nf <;> rw [e] <;> norm_num
  · intro k
    simp only [F,if_true]
    linear_combination (2*b)*rho_sq

theorem double (h : Design n L) : Design (n*2) (ρ*L + n*R) := by
  obtain ⟨i,a,F,hc,hf,hm,hs,hd,hl,lt,_⟩ := h
  refine mk (i,false) ((ρ*a+R)/2) (Double.frame F) (by simp [hc])
    hf.double (hm.double hf) (Double.square hf hs) (Double.diag hd) ?_ ?_ ?_
  · rw [hl]; push_cast; ring
  · linarith only [balance,mul_lt_mul_of_pos_left lt rho_pos]
  · exact fun _ => ⟨(i,true),by simp,Double.sibling hd i⟩

theorem floor (h : Design n L) : TraceFloor n L := by
  obtain ⟨i,a,F,hc,hf,hm,hs,hd,hl,_,_⟩ := h
  have hv := hf.frame hm.best hs
  simpa only [tr,mul_sum,hd,sum_const,card_univ,hc,nsmul_eq_mul,← hl] using hv

theorem lt_bound (h : Design n L) : L < n*C := by
  obtain ⟨i,a,F,hc,hf,_,_,_,hl,lt,_⟩ := h
  rw [hl]
  exact mul_lt_mul_of_pos_left lt (by have ht := hf.card; exact_mod_cast (show 0 < n by omega))

theorem card (h : Design n L) : 2 ≤ n := by
  obtain ⟨_,_,_,hc,hf,_⟩ := h
  exact hc ▸ hf.card

end Design
end ST
end
