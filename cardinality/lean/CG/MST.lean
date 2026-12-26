import CG.Basic
import CG.Layers

/-! Kruskal on the finite complete graph. Capping the weight at any
threshold also handles tied edges and arbitrary minimizing networks. -/
noncomputable section
open scoped Classical
open Finset
namespace CG
open Net.K

variable {d : ℕ} {P : Finset (Point d)} {T A : Finset (Edge d)}
def len (e : Edge d) : ℝ := dist e.1 e.2

theorem spans_iff_conn : Spans id P T ↔ Connects P T := pair_spans

theorem full_inside (P : Finset (Point d)) : Inside id P (P ×ˢ P) :=
  fun _ he => mem_product.mp he

theorem full_spans (P : Finset (Point d)) : Spans id P (P ×ˢ P) :=
  spans_iff_conn.mpr (Net.complete_connects P)

theorem int_sub (hi : Internal P T) : T ⊆ P ×ˢ P :=
  fun e he => mem_product.mpr (hi e he)

theorem many_nonempty (hn : 2 ≤ P.card) : P.Nonempty :=
  card_pos.mp (by omega)

def MST (P : Finset (Point d)) (A : Finset (Edge d)) : Prop :=
  Greedy id P (P ×ˢ P) A len ∧
  ∀ t : ℝ, Greedy id P (P ×ˢ P) A (fun e => min (len e) t)

theorem exists_mst (P : Finset (Point d)) : ∃ A, MST P A := by
  obtain ⟨A,_,_,h⟩ := greedy len (full_inside P)
  exact ⟨A,h len (fun _ _ _ _ he => he),fun t => h _ fun _ _ _ _ he => min_le_min_right t he⟩

theorem MST.opt (ha : MST P A) (hn : P.Nonempty) : Optimal P A := by
  have hi : Internal P A := (full_inside P).mono ha.1.1
  have hc := spans_iff_conn.mp (ha.1.spans (full_spans P))
  refine ⟨hi, hc, le_antisymm (le_M ?_) (M_le hi hc)⟩
  intro F hF h
  exact ha.1.minimal (full_inside P) (fun _ _ => dist_nonneg) (int_sub hF)
    (spans_iff_conn.mpr h) hn

theorem MST.ne (ha : MST P A) (hn : 2 ≤ P.card) : A.Nonempty := by
  have h := ha.1.card (full_spans P) (many_nonempty hn)
  exact card_pos.mp (by omega)

theorem optimal_exists (hn : 2 ≤ P.card) : ∃ T, Optimal P T ∧ T.Nonempty := by
  obtain ⟨A,h⟩ := exists_mst P
  exact ⟨A,h.opt (many_nonempty hn),h.ne hn⟩

/-- If all the Kruskal edges have length ≤ t, so do all the edges of
every optimum.  This conclusion remains valid in the presence of loops. -/
theorem MST.cap (ha : MST P A) (hn : P.Nonempty)
    (ho : Optimal P T) {t : ℝ} (ht : 0 ≤ t) (hall : ∀ e ∈ A, len e ≤ t) :
    ∀ e ∈ T, len e ≤ t := by
  intro e he
  by_contra! h
  have hlt : (∑ f ∈ T, min (len f) t) < cost T :=
    sum_lt_sum (fun _ _ => min_le_left _ _) ⟨e,he,min_lt_of_right_lt h⟩
  have hc := (ha.2 t).minimal (full_inside P) (fun _ _ => le_min dist_nonneg ht)
    (int_sub ho.1) (spans_iff_conn.mpr ho.2.1) hn
  have eq : (∑ f ∈ A, min (len f) t) = cost A :=
    sum_congr rfl fun f hf => min_eq_left (hall f hf)
  rw [eq, (ha.opt hn).2.2] at hc
  rw [ho.2.2] at hlt
  exact (not_lt.mpr hc) hlt

theorem M_pos (hn : 2 ≤ P.card) : 0 < M P := by
  obtain ⟨A,ho,_⟩ := optimal_exists hn
  have h : 1 < P.card := hn
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp h
  obtain ⟨a,ha,b,hb,he⟩ := Net.cut_edge (ho.2.1 x hx y hy)
    (mem_singleton_self x) (show y ∉ ({x} : Finset (Point d)) by simp [hne.symm])
  have hab : a ≠ b := fun heq => hb (heq ▸ ha)
  rw [← ho.2.2]
  apply sum_pos' (fun _ _ => dist_nonneg)
  rcases he with he | he
  · exact ⟨(a,b),he,dist_pos.mpr hab⟩
  · exact ⟨(b,a),he,dist_pos.mpr hab.symm⟩

def clusters (P : Finset (Point d)) (t : ℝ) : Point d → Point d → Prop :=
  J id (level (P ×ˢ P) len t)

def groups (P : Finset (Point d)) (t : ℝ) :=
  P.image (clusters P t)

theorem cluster_eq {x y : Point d} (hx : x ∈ P) (hy : y ∈ P) {t : ℝ}
    (hd : dist x y ≤ t) : clusters P t x = clusters P t y :=
  class_eq.mpr (direct (i := (x,y)) (level_mem.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hd⟩))

theorem MST.threshold (ha : MST P A) (hn : P.Nonempty)
    (ho : Optimal P T) {e : Edge d} (he : e ∈ T) {t : ℝ}
    (ht : 0 ≤ t) (hle : t < len e) : 2 ≤ (groups P t).card := by
  have hh : ¬ (∀ f ∈ A, len f ≤ t) := fun h => (not_le.mpr hle) (ha.cap hn ho ht h _ he)
  push_neg at hh
  obtain ⟨f,hf,hft⟩ := hh
  have hfn : f ∈ heavy A len t :=
    mem_sdiff.mpr ⟨hf,fun h => (not_le.mpr hft) (level_mem.mp h).2⟩
  have h := ha.1.tail t
  rw [(full_spans P).count_one hn] at h
  change 2 ≤ count id P (level (P ×ˢ P) len t)
  rw [← h]
  have : 0 < (heavy A len t).card := card_pos.mpr ⟨_,hfn⟩
  omega

theorem MST.layer (ha : MST P A) (hn : P.Nonempty)
    {L : Functional} (hL : ExactOn ((P ×ˢ P).image len) L) :
    M P = L (fun t => ((groups P t).card : ℝ) - 1) := by
  rw [← (ha.opt hn).2.2]
  exact ha.1.integral hL (fun _ hi => mem_image_of_mem _ hi) (full_spans P) hn

theorem strong_to_lower (hs : Strong) : Lower := by
  intro k Q hn
  obtain ⟨⟨F,ho,e,he⟩,h⟩ := hs k Q hn
  exact ⟨M_pos hn,(le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr C_bounds.2.le) dist_nonneg)).trans (h F ho e he)⟩

end CG
