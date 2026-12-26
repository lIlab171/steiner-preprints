import ST.Rotate

/-! Work at the split and strict rational bounds for its increase. -/
noncomputable section
open scoped Classical
open Finset CG CG.Tree CG.Pairing
namespace ST
namespace Split

variable {ι : Type} [Fintype ι] {i j : ι} {F : ι → ι → ℝ} {a : ℝ}

def gain (a : ℝ) : ℝ := (80*(1-ρ)*(R-a) - 2*(1+ρ)*a) / 1601

theorem work (hij : j ≠ i) (hd : ∀ k, ρ*F k k = a)
    (hij' : ρ*F i j = a-R) (hji : ρ*F j i = a-R) :
    ρ * tr (lifted i (rotate i j F)) =
      Fintype.card ι * a + R - (1-ρ)*a + gain a := by
  let G := rotate i j F
  let f (x : Option ι) := ρ * lifted i G x x
  have he (k : ι) (hi : k ≠ i) : f (some k) = ρ * G k k := by
    simp [f,lifted,extend,weight,parent,hi]
  have hi : f none + f (some i) = ρ*(ρ*G i i) + R := by
    simp only [f,lifted,extend,weight,parent,Option.getD_some,Option.getD_none,if_true,
      sign,atom_self]
    linear_combination (2*R)*rho_sq
  have hg : ρ * G i i = c*a + s*(a-R) := by
    simp only [G,rotate,if_true]
    linear_combination c * hd i + s * hij'
  have hj : f (some j) = c*a - s*(a-R) := by
    rw [he j hij]
    simp only [G,rotate,if_neg hij,if_true]
    linear_combination c * hd j - s * hji
  have hh (k : ι) (hi : k ≠ i) (hj : k ≠ j) : f (some k) = a := by
    rw [he k hi]
    simp only [G,rotate,if_neg hi,if_neg hj,hd]
  rw [tr,mul_sum]
  change ∑ k, f k = _
  rw [Fintype.sum_option,replace₂ hij _ (fun _ => a) hh,sum_const,card_univ,nsmul_eq_mul]
  rw [hg] at hi
  unfold c s at hi hj
  unfold gain
  linear_combination hi + hj

theorem rho_bounds : 0.707 < ρ ∧ ρ < 0.7072 := by
  constructor <;> nlinarith only [rho_sq,rho_pos]

theorem R_bounds : 0.866 < R ∧ R < 0.8661 := by
  constructor <;> nlinarith only [R_sq,R_pos]

theorem C_bound : C < 0.67 := by
  have hn := rho_bounds.2
  have hm : 0 < 2-ρ := by linarith
  apply lt_of_mul_lt_mul_left _ hm.le
  rw [balance]
  linarith only [hn,R_bounds.2]

theorem improved (ha : a < C) : C + 0.0014 < R - (1-ρ)*a + gain a := by
  have hu := ha.trans C_bound
  have hr : ρ < 0.708 := by linarith only [rho_bounds.2]
  have h₁ : 0.292 * 0.196 < (1-ρ)*(R-a) := by
    apply mul_lt_mul_of_pos_of_nonneg' <;> linarith [R_bounds.1]
  have h₂ : (1+ρ)*a < 1.708 * 0.67 := by
    calc
      _ < (1+ρ)*0.67 := mul_lt_mul_of_pos_left hu (by linarith only [rho_pos])
      _ < _ := by linarith
  have h₃ : C < R - (1-ρ)*a := by
    linarith only [balance,mul_lt_mul_of_pos_left ha (sub_pos.mpr rho_lt)]
  unfold gain
  linarith only [h₁,h₂,h₃]

end Split

theorem Design.split {n : ℕ} {L : ℝ} (h : Design n L) (hn : 4 ≤ n) :
    ∃ l, TraceFloor (n+1) l ∧ L + C + 0.0014 < l := by
  obtain ⟨i,a,F,hc,hf,hm,hs,hd,hl,lt,hj⟩ := h
  obtain ⟨j,hji,hi,hj'⟩ := hj hn
  have hb := (hf.split i).frame (hm.split hf)
    (Split.square i hf (Split.rotate_square hji hs))
  rw [Fintype.card_option,hc,Split.work hji hd hi hj',hc,← hl] at hb
  exact ⟨_,hb,by linarith only [Split.improved lt]⟩

theorem Design.next {n d : ℕ} {L : ℝ} {P : Finset (Point d)}
    (h : Design n L) (hn : 4 ≤ n) (hp : UnitSimplex (n+1) P) :
    L + C + 0.0014 < S P := by
  obtain ⟨l,hl,he⟩ := h.split hn
  exact he.trans_le (hl.lower (by omega) hp)

end ST
end
