import NP.Gain
import NP.Simplex

/-! Constant intervals, nonattainment, and the first cardinality
where a given value is possible. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST
namespace NP
variable {d n t k : ℕ} {P : Finset (Point d)} {c : ℝ}

theorem from_layers (hn : 2 ≤ n) (hf : Floors n c)
    (hl : c * ((n:ℝ)-1) ≤ E n) (hc : P.card = n) :
    c * M P ≤ S P ∧ (c * ((n:ℝ)-1) < E n → c * M P < S P) := by
  obtain ⟨a,ha,_,hs,_⟩ := first_layer hn hc hf
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl) ha.le)).trans hs,
    fun h => (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr h) ha)).trans_le hs⟩

theorem all_layers (hn : 2 ≤ n) (h : ∀ k : ℕ, 2 ≤ k → k ≤ n → c * ((k:ℝ)-1) ≤ E k) :
    c ≤ rn n :=
  le_rn hn fun _ _ hc =>
    (from_layers hn (fun k hk hl => h k hk hl.le) (h _ hn le_rfl) hc).1

theorem strict_before (hn : 2 ≤ n) (he : Eligible n) (hk : 2 ≤ k) (hl : k < n) :
    rn n < rn k := by
  rw [exact_eligible hn he]
  obtain ⟨b,hb,h⟩ := finite_gap (a := rate n) (Finset.Icc 2 k)
    (fun i x => x = rate i) (by
      intro i hi
      obtain ⟨h₂,hk'⟩ := mem_Icc.mp hi
      have hi' : (2:ℝ) ≤ i := by exact_mod_cast h₂
      exact ⟨rate i,(lt_div_iff₀ (by linarith : (0:ℝ) < i-1)).mpr
        (record hn he _ h₂ (hk'.trans_lt hl)),fun _ e => e.ge⟩)
  apply hb.trans_le
  apply all_layers hk
  intro i hi hle
  have hi' : (2:ℝ) ≤ i := by exact_mod_cast hi
  exact (le_div_iff₀ (by linarith : (0:ℝ) < i-1)).mp
    (h i (mem_Icc.mpr ⟨hi,hle⟩) (rate i) rfl)

theorem in_window (hn : 2 ≤ n) (he : Eligible n) (hw : Window n t) :
    ∀ i : ℕ, 2 ≤ i → i ≤ n+t → rate n * ((i:ℝ)-1) ≤ E i := by
  intro i hi hl
  rcases lt_trichotomy i n with h|rfl|h
  · exact (record hn he i hi h).le
  · exact (rate_mul hn).le
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h.le
    exact (window_bump hn he (by omega) (hw.mono (by omega))).le

theorem plateau (hn : 2 ≤ n) (he : Eligible n) (hw : Window n t) :
    rn (n+t) = rn n := by
  apply le_antisymm (rn_anti hn (by omega))
  rw [exact_eligible hn he]
  exact all_layers (by omega) (in_window hn he hw)

theorem not_attained (hn : 2 ≤ n) (he : Eligible n) (ht : 0 < t) (hw : Window n t)
    (hc : P.card = n+t) : rn (n+t) < S P / M P := by
  have hf := in_window hn he hw
  rw [plateau hn he hw,exact_eligible hn he,lt_div_iff₀ (M_pos (by omega))]
  exact (from_layers (by omega) (fun i hi hl => hf i hi hl.le)
    (hf _ (by omega) le_rfl) hc).2 (window_bump hn he ht hw)

theorem limit_support (hn : 2 ≤ n) (he : Eligible n) (hw : Window n t)
    (h₂ : 2 ≤ P.card) (hc : P.card ≤ n+t) (hr : S P / M P = rn (n+t)) :
    P.card = n ∧ Equidistant P := by
  rw [plateau hn he hw] at hr
  have hcard : P.card = n := by
    rcases lt_trichotomy P.card n with h|h|h
    · exact (not_le.mpr (strict_before hn he h₂ h) ((rn_le h₂ rfl).trans_eq hr)).elim
    · exact h
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h.le
      have hw' := hw.mono (show j ≤ t by omega)
      have he' := not_attained hn he (by omega) hw' hj
      rw [plateau hn he hw',hr] at he'
      exact (lt_irrefl _ he').elim
  exact ⟨hcard,unique_min hn he hcard hr⟩

theorem window_one (hn : 481 ≤ n) : Window n 1 := by
  rw [window_sq (by omega)]
  have h := Nat.pow_le_pow_left (show 480 ≤ n-1 by omega) 2
  simpa using h

#print axioms plateau
#print axioms not_attained
#print axioms limit_support
end NP
end
