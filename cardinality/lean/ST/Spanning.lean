import ST.Points
import ST.Threshold

/-! The shortest edge of Q is unique as an unoriented edge. An
optimal internal network cannot contain both orientations of a
positive edge, and a Kruskal tree has exactly n nonloops. -/
noncomputable section
open scoped Classical
open Finset CG CG.Net.K
namespace ST
variable {d n : ℕ} {P : Finset (Point d)} {T : Finset (Edge d)} {x y : Point d}

theorem no_reverse (ho : Optimal P T) (he : (x,y) ∈ T) (hne : x ≠ y) : (y,x) ∉ T := by
  intro hr
  let U := T.erase (x,y)
  have hr' : (y,x) ∈ U := mem_erase.mpr ⟨by simp [hne],hr⟩
  exact essential ho he (dist_pos.mpr hne) (erase_subset _ _) (by simp [U])
    (direct (f := id) hr').symm

theorem attach (hc : Connects P T) (hy : y ∈ P) (x : Point d) :
    Connects (insert x P) (T ∪ {(x,y)}) ∧ cost (T ∪ {(x,y)}) ≤ cost T + dist x y := by
  have all (z : Point d) (hz : z ∈ insert x P) : (graph (T ∪ {(x,y)})).Reachable z y := by
    rcases mem_insert.mp hz with rfl|h
    · exact Net.reach_edge (Or.inl (mem_union_right _ (mem_singleton_self _)))
    · exact (hc _ h _ hy).mono (Net.graph_mono subset_union_left)
  exact ⟨fun a ha b hb => (all a ha).trans (all b hb).symm,
    (cost_union T {(x,y)}).trans_eq (by simp only [cost,sum_singleton])⟩

theorem face_mem (i : Fin n) : v i ∈ face n := mem_image_of_mem _ (mem_univ _)

theorem q_upper (hn : 0 < n) {L : ℝ} (h : Built n L) : S (Q n hn) ≤ L+ε := by
  obtain ⟨E,hc,he⟩ := h.witness (face_simplex n)
  obtain ⟨h₁,h₂⟩ := attach hc (face_mem (first hn)) (extra n hn)
  rw [he,short] at h₂
  exact (S_le h₁).trans h₂

theorem q_mst_upper (hn : 0 < n) : M (Q n hn) ≤ (n:ℝ) - 1 + ε := by
  obtain ⟨A,ha⟩ := exists_mst (face n)
  obtain ⟨hi,hc,hm⟩ := ha.opt ⟨_,face_mem (first hn)⟩
  rw [(face_simplex n).mst hn,(face_simplex n).1] at hm
  obtain ⟨hc',hb⟩ := attach hc (face_mem (first hn)) (extra n hn)
  rw [hm,short] at hb
  refine (M_le ?_ hc').trans hb
  intro e he
  rcases mem_union.mp he with h|h
  · exact ⟨mem_insert_of_mem (hi e h).1,mem_insert_of_mem (hi e h).2⟩
  rw [mem_singleton.mp h]
  exact ⟨mem_insert_self _ _,mem_insert_of_mem (face_mem _)⟩

def closePair (hn : 0 < n) (e : Edge n) : Prop :=
  e = (extra n hn,v (first hn)) ∨ e = (v (first hn),extra n hn)

theorem near_pair (hn : 0 < n) {e : Edge n}
    (hi : e.1 ∈ Q n hn ∧ e.2 ∈ Q n hn) (hne : e.1 ≠ e.2) (h : len e < 1) :
    closePair hn e := by
  rcases e with ⟨x,y⟩
  change x ∈ insert (extra n hn) (face n) ∧ y ∈ insert (extra n hn) (face n) at hi
  change dist x y < 1 at h
  rcases mem_insert.mp hi.1 with rfl|hx <;> rcases mem_insert.mp hi.2 with rfl|hy
  · exact (hne rfl).elim
  · by_cases e : y = v (first hn)
    · exact Or.inl (by rw [e])
    exact (not_le.mpr h (other hn hy e)).elim
  · by_cases e : x = v (first hn)
    · exact Or.inr (by rw [e])
    rw [dist_comm] at h
    exact (not_le.mpr h (other hn hx e)).elim
  · exact (ne_of_lt h ((face_simplex n).2 x hx y hy hne)).elim

theorem q_mst_lower (hn : 0 < n) : (n:ℝ) - 1 + ε ≤ M (Q n hn) := by
  obtain ⟨T,hT⟩ := exists_mst (Q n hn)
  have hpos := card_pos.mp (show 0 < (Q n hn).card by rw [q_card]; omega)
  have ho := hT.opt hpos
  have hcard := hT.1.card (full_spans _) hpos
  rw [q_card] at hcard
  have ht : T.card = n := by omega
  rw [← ho.2.2]
  by_cases h : ∀ e ∈ T, 1 ≤ len e
  · calc
      _ ≤ ∑ _e ∈ T, (1:ℝ) := by rw [sum_const,nsmul_eq_mul,ht]; norm_num [ε]; linarith
      _ ≤ _ := sum_le_sum h
  push_neg at h
  obtain ⟨e,he,hlt⟩ := h
  have hp := near_pair hn (ho.1 e he) (hT.no_loop he) hlt
  have hh : len e = ε := by
    rcases hp with rfl|rfl
    · exact short hn
    · exact (dist_comm _ _).trans (short hn)
  have hg (f : Edge n) (hf : f ∈ T.erase e) : 1 ≤ len f := by
    by_contra! hlt'
    obtain ⟨hne,hfT⟩ := mem_erase.mp hf
    have hp' := near_pair hn (ho.1 f hfT) (hT.no_loop hfT) hlt'
    rcases hp with rfl|rfl <;> rcases hp' with rfl|rfl
    · exact hne rfl
    · exact no_reverse ho he (hT.no_loop he) hfT
    · exact no_reverse ho he (hT.no_loop he) hfT
    · exact hne rfl
  change _ ≤ ∑ e ∈ T, len e
  rw [← sum_erase_add _ _ he,hh]
  exact add_le_add_right ((le_of_eq (by
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem he,ht,Nat.cast_sub hn]; simp :
      (n:ℝ)-1 = ∑ _e ∈ T.erase e, (1:ℝ))).trans (sum_le_sum hg)) _

theorem q_mst (hn : 0 < n) : M (Q n hn) = (n:ℝ)-1 + ε :=
  (q_mst_upper hn).antisymm (q_mst_lower hn)

end ST
end
