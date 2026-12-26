import CG.Network

/-! Both sets of lengths are inhabited and bounded below, even for the
empty terminal set.  No attainment assumption enters the use of sInf. -/
noncomputable section
open scoped Classical
open Finset
namespace CG

variable {d : ℕ} {P : Finset (Point d)} {E : Finset (Edge d)} {c : ℝ}

def insideLengths (P : Finset (Point d)) : Set ℝ :=
  {r | ∃ E : Finset (Edge d), Internal P E ∧ Connects P E ∧ cost E = r}
def lengths (P : Finset (Point d)) : Set ℝ :=
  {r | ∃ E : Finset (Edge d), Connects P E ∧ cost E = r}

theorem cost_nonneg (E : Finset (Edge d)) : 0 ≤ cost E :=
  sum_nonneg fun _ _ => dist_nonneg

theorem insideLengths_nonempty (P : Finset (Point d)) : (insideLengths P).Nonempty :=
  ⟨_, P ×ˢ P, fun _ he => mem_product.mp he, Net.complete_connects P, rfl⟩

theorem lengths_nonempty (P : Finset (Point d)) : (lengths P).Nonempty :=
  ⟨_, P ×ˢ P, Net.complete_connects P, rfl⟩

theorem insideLengths_bdd (P : Finset (Point d)) : BddBelow (insideLengths P) :=
  ⟨0, by rintro _ ⟨F, _, _, rfl⟩; exact cost_nonneg F⟩

theorem lengths_bdd (P : Finset (Point d)) : BddBelow (lengths P) :=
  ⟨0, by rintro _ ⟨F, _, rfl⟩; exact cost_nonneg F⟩

theorem M_le (hi : Internal P E) (hc : Connects P E) : M P ≤ cost E :=
  csInf_le (insideLengths_bdd P) ⟨E,hi,hc,rfl⟩

theorem S_le (hc : Connects P E) : S P ≤ cost E :=
  csInf_le (lengths_bdd P) ⟨E,hc,rfl⟩

theorem le_M (h : ∀ F, Internal P F → Connects P F → c ≤ cost F) : c ≤ M P := by
  apply le_csInf (insideLengths_nonempty P)
  rintro _ ⟨F, hi, hc, rfl⟩
  exact h F hi hc

theorem le_S (h : ∀ F, Connects P F → c ≤ cost F) : c ≤ S P := by
  apply le_csInf (lengths_nonempty P)
  rintro _ ⟨F, hc, rfl⟩
  exact h F hc

theorem S_le_M (P : Finset (Point d)) : S P ≤ M P :=
  le_M fun _ _ hc => S_le hc

theorem C_bounds : 1 / 2 < C ∧ C < 1 := by
  have a : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have b : 1 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have e : 3 / 2 < Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have f : Real.sqrt 3 < 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have h : 0 < 4 - Real.sqrt 2 := by linarith
  rw [C, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith

theorem C_pos : 0 < C := lt_trans (by norm_num) C_bounds.1

theorem exact_of_bounds (lo : Lower) (up : Sharp) : Exact := by
  constructor
  · rintro _ ⟨k, Q, hn, rfl⟩
    exact (le_div_iff₀ (lo k Q hn).1).mpr (lo k Q hn).2
  · intro r hr
    by_contra! h
    obtain ⟨k, Q, hn, hq⟩ := up (r - C) (sub_pos.mpr h)
    have := hr (show S Q / M Q ∈ ratios from ⟨k,Q,hn,rfl⟩)
    linarith
end CG
