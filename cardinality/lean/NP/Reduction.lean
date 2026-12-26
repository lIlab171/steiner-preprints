import ST

/- Reduction to bounds on the queue energies. Record proves Earlier. -/
open scoped Classical
open Finset CG CG.Net.K ST
noncomputable section
namespace Review
theorem gap513 : E 512 / 511 * 512 + 1 / 12000 < E 513 := by
  have hel : Eligible 512 := Or.inl ⟨9, by decide⟩
  have hg : E 512 + C + 0.0014 < E 513 := ST.e_gain (by decide : 4 ≤ 512) hel
  obtain ⟨L,hL⟩ := Built.eligible (by decide : 2 ≤ 512) hel
  have hu := hL.design.lt_bound
  rw [← hL.value] at hu
  norm_num at hu
  linarith only [hg, hu, ST.Split.C_bound]

def c : ℝ := E 512 / 511
def Earlier : Prop := ∀ k : ℕ, 2 ≤ k → k < 512 → c * ((k : ℝ) - 1) ≤ E k

theorem floorList (earlier : Earlier) (l : List ℝ) (r : ℝ)
    (hl : l.length + 1 ≤ 512) (hs : l.Pairwise (· ≤ ·)) (hr : ∀ x ∈ l, r ≤ x) :
    c * (l.sum - (l.length : ℝ)*r) ≤ amounts r l := by
  induction l generalizing r with
  | nil => simp [amounts]
  | cons y l ih =>
    obtain ⟨hy, ht⟩ := List.pairwise_cons.mp hs
    rw [List.length_cons] at hl
    have h : c * (((l.length+2 : ℕ) : ℝ) - 1) ≤ E (l.length+2) := by
      by_cases he : l.length+2 = 512
      · rw [he]; unfold c; norm_num
      · exact earlier _ (by omega) (by omega)
    have hh := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hr y (by simp)))
    have hi := ih y (by omega) ht hy
    rw [amounts, List.sum_cons, List.length_cons]
    push_cast at hh ⊢
    linarith only [hh, hi]

theorem lower {d : ℕ} (P : Finset (Point d)) (earlier : Earlier)
    (hn : P.card = 512 ∨ P.card = 513) :
    c * M P ≤ S P ∧ (P.card = 513 → c * M P < S P) := by
  obtain ⟨T, hT⟩ := exists_mst P
  have h2 : 2 ≤ P.card := by omega
  have hp := many_nonempty h2
  have ho := hT.opt hp
  have hc := hT.1.card (full_spans _) hp
  let l := ST.Sorted.lengths T
  obtain ⟨hs,he⟩ := ST.Sorted.entries T
  change l.Pairwise (· ≤ ·) at hs
  change (l : Multiset ℝ) = T.val.map len at he
  have hl := ST.Sorted.length_eq he
  have hS := ST.Sorted.lower h2 ho hs he
  have hM : l.sum = M P := by
    rw [← ho.2.2, ← Multiset.sum_coe, he]
    rfl
  have hpos (x : ℝ) (hx : x ∈ l) : 0 < x := by
    have hx' : x ∈ (l : Multiset ℝ) := hx
    rw [he] at hx'
    obtain ⟨e, h, rfl⟩ := Multiset.mem_map.mp hx'
    exact dist_pos.mpr (hT.no_loop h)
  rw [← hM]
  rcases hn with h|h
  · have hf := floorList earlier l 0 (by omega) hs (fun x hx => (hpos x hx).le)
    simp only [mul_zero, sub_zero] at hf
    exact ⟨hf.trans hS, fun _ => by omega⟩
  · suffices ht : c * l.sum < S P from ⟨ht.le, fun _ => ht⟩
    apply lt_of_lt_of_le _ hS
    have size : l.length = 512 := by omega
    clear hM hS he hl
    generalize l = xs at hs hpos size ⊢
    cases xs with
    | nil => simp at size
    | cons y ys =>
      rw [List.length_cons] at size
      have hlen : ys.length = 511 := by omega
      have hy := hpos y (by simp)
      obtain ⟨hb,ht⟩ := List.pairwise_cons.mp hs
      have tail := floorList earlier ys y (by omega) ht hb
      have strict : c * 512 < E 513 := by unfold c; linarith only [gap513]
      have head := mul_lt_mul_of_pos_left strict hy
      rw [List.sum_cons, amounts, hlen, sub_zero]
      rw [hlen] at tail
      norm_num at tail ⊢
      linarith only [head,tail]

#print axioms gap513
#print axioms floorList
#print axioms lower
end Review
