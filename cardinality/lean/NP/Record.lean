import NP.Chord
import NP.Reduction

/-! Strict records of the normalized queue energy on both doubling families. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST
namespace NP
variable {n j k : ℕ}

theorem double_eligible (he : Eligible n) : Eligible (2*n) := by
  rcases he with ⟨l,rfl⟩|⟨l,rfl⟩
  · exact Or.inl ⟨l+1,by rw [pow_succ']⟩
  · exact Or.inr ⟨l+1,by rw [pow_succ]; ring⟩

theorem grow {P : ℕ → Prop} (h₂ : P 2) (h₃ : P 3)
    (hd : ∀ n, 2 ≤ n → Eligible n → P n → P (2*n))
    (hn : 2 ≤ n) (he : Eligible n) : P n := by
  have h (a : ℕ) (ha : 2 ≤ a) (he' : Eligible a) (hp : P a) (l : ℕ) :
      2 ≤ a*2^l ∧ Eligible (a*2^l) ∧ P (a*2^l) := by
    induction l with
    | zero => simpa using And.intro ha (And.intro he' hp)
    | succ l ih =>
      rw [show a*2^(l+1) = 2*(a*2^l) by rw [pow_succ]; ring]
      exact ⟨by omega,double_eligible ih.2.1,hd _ ih.1 ih.2.1 ih.2.2⟩
  rcases he with ⟨l,rfl⟩|⟨l,rfl⟩
  · cases l with
    | zero => simp at hn
    | succ l =>
      rw [pow_succ']
      exact (h 2 le_rfl (Or.inl ⟨1,rfl⟩) h₂ l).2.2
  · exact (h 3 (by decide) (Or.inr ⟨0,rfl⟩) h₃ l).2.2

def deficit (n : ℕ) := (n:ℝ)*C - E n
def rate (n : ℕ) := E n / ((n:ℝ)-1)

theorem rate_mul (hn : 2 ≤ n) : rate n * ((n:ℝ)-1) = E n := by
  exact div_mul_cancel₀ _ (by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                              linarith)

theorem deficit_double (hn : 2 ≤ n) : deficit (2*n) = ρ * deficit n := by
  rw [deficit,deficit,E_double hn]
  push_cast
  linear_combination (n:ℝ) * ST.balance

theorem val_three : E 3 = Real.sqrt 3 := (Built.recipe .three).value

theorem deficit_bounds (hn : 2 ≤ n) (he : Eligible n) :
    0 < deficit n ∧ deficit n < 0.34 := by
  constructor
  · obtain ⟨_,hb⟩ := Built.eligible hn he
    rw [deficit,hb.value]
    exact sub_pos.mpr hb.design.lt_bound
  · refine grow (P := fun k => deficit k < 0.34) ?_ ?_ ?_ hn he
    · change deficit 2 < 0.34
      rw [deficit,Built.two.value]
      norm_num
      linarith only [Split.C_bound]
    · change deficit 3 < 0.34
      rw [deficit,val_three]
      have hr := Split.R_bounds.1
      rw [R_eq] at hr
      norm_num
      linarith only [hr,Split.C_bound]
    intro m hm _ ih
    rw [deficit_double hm]
    exact (mul_lt_mul_of_pos_left ih rho_pos).trans (by linarith only [rho_lt])

theorem slope_eq (hn : 2 ≤ n) :
    (n:ℝ) * (slope n - C) = (1-ρ) * deficit n := by
  rw [slope,deficit]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [← ST.balance]
  field_simp
  ring

theorem slope_bounds (hn : 2 ≤ n) (he : Eligible n) : C < slope n ∧ slope n < rate n := by
  obtain ⟨hd,hu⟩ := deficit_bounds hn he
  have hs := slope_eq hn
  have hl : C < slope n := by
    have hz := mul_pos (sub_pos.mpr rho_lt) hd
    rw [← hs] at hz
    exact sub_pos.mp (pos_of_mul_pos_right hz (by positivity))
  refine ⟨hl,?_⟩
  have hρ : 0 < 2 - ρ := by linarith only [rho_lt]
  have hw : (2-ρ) * deficit n < C :=
    (mul_lt_mul_of_pos_left hu hρ).trans (by linarith only [Split.rho_bounds.1,C_bounds.1])
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (n:ℝ)-1 by linarith)
  rw [rate_mul hn]
  unfold deficit at hw hs
  linarith only [hw,hs,hl]

theorem rate_double (hn : 2 ≤ n) (he : Eligible n) :
    slope n < rate (2*n) ∧ rate (2*n) < rate n := by
  have h := (slope_bounds hn he).2
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht := rate_mul (n := 2*n) (by omega)
  rw [endpoint hn] at ht
  push_cast at ht
  constructor
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*(n:ℝ)-1 by linarith)
    linarith only [ht,rate_mul hn,mul_lt_mul_of_pos_right h (show 0 < (n:ℝ)-1 by linarith)]
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*(n:ℝ)-1 by linarith)
    linarith only [ht,rate_mul hn,mul_lt_mul_of_pos_right h (show 0 < (n:ℝ) by linarith)]

theorem record (hn : 2 ≤ n) (he : Eligible n) :
    ∀ k : ℕ, 2 ≤ k → k < n → rate n * ((k:ℝ)-1) < E k := by
  refine grow (P := fun m => ∀ k : ℕ, 2 ≤ k → k < m → rate m * ((k:ℝ)-1) < E k)
    (by omega) ?_ ?_ hn he
  · intro k hk h
    have h' : k = 2 := by omega
    rw [h',rate,val_three,Built.two.value]
    have hr := Split.R_bounds.2
    rw [R_eq] at hr
    norm_num
    linarith only [hr]
  intro m hm hel ih k hk hl
  obtain ⟨hs,hr⟩ := rate_double hm hel
  by_cases h : k < m
  · have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    exact (mul_lt_mul_of_pos_right hr (show 0 < (k:ℝ)-1 by linarith)).trans (ih k hk h)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  have hl' : (l:ℝ) < m := by exact_mod_cast (show l < m by omega)
  have ht := rate_mul (n := 2*m) (by omega)
  rw [endpoint hm] at ht
  apply lt_of_lt_of_le _ (chord hm hel (show l ≤ m by omega))
  push_cast at ht ⊢
  linarith only [ht,mul_lt_mul_of_pos_right hs (sub_pos.mpr hl')]

theorem eligible512 : Eligible 512 := Or.inl ⟨9,by decide⟩

theorem earlier512 : Review.Earlier := by
  intro k hk h
  have he := (record (by decide) eligible512 k hk h).le
  norm_num [rate] at he
  exact he

theorem bounds512_513 {d : ℕ} (P : Finset (Point d)) (hn : P.card = 512 ∨ P.card = 513) :
    E 512 / 511 * M P ≤ S P ∧ (P.card = 513 → E 512 / 511 * M P < S P) :=
  Review.lower P earlier512 hn

#print axioms record
#print axioms bounds512_513
end NP
end
