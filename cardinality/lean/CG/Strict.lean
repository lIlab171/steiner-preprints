import CG.Lower
import CG.Sharp

/-! The strict sign of (1) when there are at least three terminals.
It is essential that the improvement is independent of the competing
network. The last result records that the universal infimum is not attained. -/
noncomputable section
open scoped Classical
open Finset
namespace CG
open Net.K Tree
variable {d : ℕ} {P : Finset (Point d)} {T A : Finset (Edge d)} {e f : Edge d}

/-- The shorter of any two distinct Kruskal edges bounds the interval
on which there are at least three components. Ties are allowed. -/
theorem MST.third (ha : MST P A) (hn : P.Nonempty)
    (he : e ∈ A) (hf : f ∈ A) (hne : e ≠ f) :
    Third P (min (len e) (len f)) := by
  constructor
  · rcases min_choice (len e) (len f) with h | h
    · rw [h]
      exact mem_image_of_mem _ (ha.1.1 he)
    · rw [h]
      exact mem_image_of_mem _ (ha.1.1 hf)
  intro t _ ht
  have hmem {a : Edge d} (hm : a ∈ A) (hl : t < len a) : a ∈ heavy A len t :=
    mem_sdiff.mpr ⟨hm,fun h => (not_le.mpr hl) (level_mem.mp h).2⟩
  have hcard : 1 < (heavy A len t).card := one_lt_card.mpr
    ⟨e,hmem he (lt_min_iff.mp ht).1,f,hmem hf (lt_min_iff.mp ht).2,hne⟩
  have h := ha.1.tail t
  rw [(full_spans P).count_one hn] at h
  change 3 ≤ count id P (level (P ×ˢ P) len t)
  rw [← h]
  omega

theorem positive_third (hn : 3 ≤ P.card) : ∃ r, 0 < r ∧ Third P r := by
  obtain ⟨A,ha⟩ := exists_mst P
  have hp := many_nonempty (P := P) (by omega)
  have hc := ha.1.card (full_spans P) hp
  obtain ⟨a,ha',b,hb,hab⟩ := one_lt_card.mp (show 1 < A.card by omega)
  exact ⟨_,lt_min (dist_pos.mpr (ha.no_loop ha')) (dist_pos.mpr (ha.no_loop hb)),
    ha.third hp ha' hb hab⟩

theorem strict_strong (hn : 3 ≤ P.card) (ho : Optimal P T) (he : e ∈ T) :
    C * M P + (1-C) * dist e.1 e.2 < S P := by
  obtain ⟨r,hp,hr⟩ := positive_third hn
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos margin_pos hp))
    (le_S fun _ hc => network_bound_extra (by omega) ho he hc hr)

/-- A finite-cardinality gap above C, sharp for two terminals. -/
theorem ratio_gap (hn : 2 ≤ P.card) :
    C + (1-C)/((P.card : ℝ)-1) ≤ S P / M P := by
  obtain ⟨A,ha⟩ := exists_mst P
  obtain ⟨a,he,hm⟩ := exists_max_image A len (ha.ne hn)
  have ho := ha.opt (many_nonempty hn)
  have hc : (A.card : ℝ) + 1 = P.card := by
    exact_mod_cast ha.1.card (full_spans P) (many_nonempty hn)
  have hp : 0 < (P.card : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hM : M P ≤ ((P.card : ℝ)-1)*len a := by
    rw [← ho.2.2,← hc,add_sub_cancel_right,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum hm
  rw [le_div_iff₀ (M_pos hn),add_mul,div_mul_eq_mul_div]
  refine le_trans (add_le_add le_rfl ?_) ((strong _ P hn).2 A ho a he)
  rw [div_le_iff₀ hp]
  change (1-C)*M P ≤ (1-C) * len a * _
  linarith only [mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr C_bounds.2.le)]

theorem ratio_strict (hn : 2 ≤ P.card) : C < S P / M P :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (div_pos (sub_pos.mpr C_bounds.2)
    (sub_pos.mpr (Nat.one_lt_cast.mpr hn)))) (ratio_gap hn)

theorem not_attained : C ∉ ratios := by
  rintro ⟨k,Q,hn,h⟩
  exact (ratio_strict hn).ne h.symm

end CG
