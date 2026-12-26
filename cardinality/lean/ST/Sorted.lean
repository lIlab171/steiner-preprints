import ST.Layers
import ST.Threshold
import CG.Sharp

/-! The sorted edge bound. Every entry counts with multiplicity.
The coefficient for a head y followed by l is E (l.length + 2),
namely E (N + 1 - j) at the j-th edge of a tree on N points. -/
noncomputable section
open scoped Classical
open Finset CG CG.Net.K
namespace ST

def amounts (r : ℝ) : List ℝ → ℝ
  | [] => 0
  | y :: l => (y-r)*E (l.length+2) + amounts y l

namespace Sorted
def tail (l : List ℝ) (t : ℝ) := (l.filter (fun x => decide (t < x))).length
def stepAt (r : ℝ) (l : List ℝ) (t : ℝ) := if t < r then 0 else E (tail l t+1)

theorem difference {l : List ℝ} {r y : ℝ} (h : r ≤ y) (hy : ∀ x ∈ l, y ≤ x) :
    stepAt r (y::l) =
      fun t => E (l.length+2) * (pulse y t - pulse r t) + stepAt y l t := by
  funext t
  by_cases ht : t < r
  · simp [stepAt,pulse,ht,ht.trans_le h]
  by_cases hty : t < y
  · have hf : (l.filter (fun x => decide (t < x))) = l :=
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (hty.trans_le (hy x hx)))
    simp [stepAt,pulse,ht,hty,tail,hf]
  simp [stepAt,pulse,ht,hty,tail]

variable {D : Finset ℝ} {L : Functional}

theorem sum_layers (hL : ExactOn D L) (l : List ℝ) (hs : l.Pairwise (· ≤ ·))
    (hm : ∀ y ∈ l, y ∈ D) (r : ℝ) (hr : r ∈ D) (hle : ∀ y ∈ l, r ≤ y) :
    L (stepAt r l) = amounts r l := by
  induction l generalizing r with
  | nil =>
    have he : stepAt r [] = 0 := by
      funext t
      simp [stepAt,tail,E_small (by decide : 1 < 2)]
    rw [he,map_zero,amounts]
  | cons y l ih =>
    obtain ⟨hy,hs'⟩ := List.pairwise_cons.mp hs
    have hym := hm y (by simp)
    rw [difference (hle y (by simp)) hy,
      L_add L (fun t => E (l.length+2) * (pulse y t - pulse r t)) (stepAt y l),
      L_mul L _ (fun t => pulse y t - pulse r t),L_sub L (pulse y) (pulse r),
      hL.pulse_eq _ hym,hL.pulse_eq _ hr,
      ih hs' (fun z hz => hm z (List.mem_cons_of_mem _ hz)) y hym hy,amounts,mul_comm]

variable {d : ℕ} {P : Finset (Point d)} {T : Finset (Edge d)} {l : List ℝ}

theorem tail_eq (he : (l : Multiset ℝ) = T.val.map len) (t : ℝ) :
    tail l t = (heavy T len t).card := by
  unfold tail
  rw [← Multiset.coe_card, ← Multiset.filter_coe (fun x => t < x),he,Multiset.filter_map,
    Multiset.card_map]
  simp only [heavy,level,← filter_not,not_le,card,filter_val,Function.comp_def]

theorem lower (hn : 2 ≤ P.card) (ho : Optimal P T)
    (hs : l.Pairwise (· ≤ ·)) (he : (l : Multiset ℝ) = T.val.map len) :
    amounts 0 l ≤ S P := by
  let D := (P ×ˢ P).image len
  have hnn : ∀ a ∈ D, 0 ≤ a := by
    intro a h
    obtain ⟨e,_,rfl⟩ := mem_image.mp h
    exact dist_nonneg
  have hm (y : ℝ) (hy : y ∈ l) : y ∈ D := by
    have hy' : y ∈ (l : Multiset ℝ) := hy
    rw [he] at hy'
    obtain ⟨e,heT,rfl⟩ := Multiset.mem_map.mp hy'
    exact mem_image_of_mem _ (int_sub ho.1 heT)
  have hp := many_nonempty hn
  obtain ⟨L,hL⟩ := exact_exists D hnn
  rw [← sum_layers hL l hs hm 0 (third_zero hp).mem (fun y hy => hnn y (hm y hy))]
  refine le_trans (le_of_eq (hL.congr ?_)) (layers hn hL)
  intro t ht _
  rw [stepAt, if_neg (not_lt.mpr ht),tail_eq he,thresholdCount hp ho ht]

theorem as_sum (l : List ℝ) (r : ℝ) :
    amounts r l = ∑ i ∈ range l.length,
      (l.getD i 0 - (r::l).getD i 0) * E (l.length+1-i) := by
  induction l generalizing r with
  | nil => simp [amounts]
  | cons y l ih =>
    rw [amounts,ih,List.length_cons,sum_range_succ',add_comm]
    simp only [Nat.add_sub_add_right,List.getD_cons_zero,List.getD_cons_succ,Nat.sub_zero]

def lengths (T : Finset (Edge d)) := Multiset.sort (· ≤ ·) (T.val.map len)

theorem entries (T : Finset (Edge d)) :
    (lengths T).Pairwise (· ≤ ·) ∧ ((lengths T : List ℝ) : Multiset ℝ) = T.val.map len :=
  ⟨Multiset.sort_sorted _ _,Multiset.sort_eq _ _⟩

theorem length_eq (he : (l : Multiset ℝ) = T.val.map len) : l.length = T.card := by
  rw [← Multiset.coe_card,he,Multiset.card_map]
  rfl

end Sorted

variable {d : ℕ} {P : Finset (Point d)} {T : Finset (Edge d)} {l : List ℝ}

/-- The sorted edge inequality in one-based indexing with a zero
prepended. The fallback of getD is never needed on this interval. -/
theorem sorted_bound (hn : 2 ≤ P.card) (ho : Optimal P T) (hc : T.card+1 = P.card)
    (hs : l.Pairwise (· ≤ ·)) (he : (l : Multiset ℝ) = T.val.map len) :
    let a (j : ℕ) := (0::l).getD j 0
    ∑ j ∈ Ico 1 P.card, (a j - a (j-1)) * E (P.card+1-j) ≤ S P := by
  have hl := Sorted.length_eq he
  dsimp only
  refine le_trans (le_of_eq ?_) (Sorted.lower hn ho hs he)
  rw [Sorted.as_sum, sum_Ico_eq_sum_range, ← hc, ← hl, Nat.add_sub_cancel]
  apply sum_congr rfl
  intro j _
  rw [Nat.add_comm 1 j,List.getD_cons_succ,Nat.add_sub_cancel,Nat.add_sub_add_right]

theorem sorted_mst (hn : 2 ≤ P.card) (ha : MST P T) :
    (Sorted.lengths T).length + 1 = P.card ∧
      let a (j : ℕ) := (0::Sorted.lengths T).getD j 0
      ∑ j ∈ Ico 1 P.card, (a j - a (j-1)) * E (P.card+1-j) ≤ S P := by
  obtain ⟨hs,he⟩ := Sorted.entries T
  have hp := many_nonempty hn
  have hc := ha.1.card (full_spans _) hp
  exact ⟨by rw [Sorted.length_eq he,hc],sorted_bound hn (ha.opt hp) hc hs he⟩

end ST
end
