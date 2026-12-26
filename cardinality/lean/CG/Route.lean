import CG.Tree

/-! A realization of a branch from a specified base point. Moving the
base permits a path of original segments in place of a single edge.
Joining at the same point models high degrees and internal terminals. -/
noncomputable section
open scoped Classical
open Finset
namespace CG
open Tree
variable {H : Type*} [MetricSpace H]

inductive Route (V : Finset H) : H → Tree H → ℝ → Prop
  | here (x : H) : Route V x (.leaf x) 0
  | move {x y : H} {t : Tree H} {a : ℝ} (hx : x ∈ V) (hy : y ∈ V)
      (h : Route V y t a) : Route V x t (a + dist x y)
  | join {x : H} {s t : Tree H} {a b : ℝ} (hs : Route V x s a) (ht : Route V x t b)
      (hd : Disjoint s.tips t.tips) : Route V x (.fork s t) (a+b)

namespace Route
variable {x p : H} {V : Finset H} {s t u : Tree H} {a b c : ℝ}

theorem unique (h : Route V x t a) : t.Unique := by
  induction h with
  | here => trivial
  | move _ _ _ ih => exact ih
  | join _ _ hd ih jh => exact ⟨ih,jh,hd⟩

private theorem graft_join
    (ht : Route V x t b) (hd : Disjoint s.tips t.tips) (hp : p ∈ s.tips)
    (hu : Disjoint u.tips ((s.tips ∪ t.tips).erase p))
    (ih : Disjoint u.tips (s.tips.erase p) →
      ∃ z, Route V x z (a+c) ∧ z.tips = s.tips.erase p ∪ u.tips) :
    ∃ z, Route V x z (a+b+c) ∧ z.tips = (s.tips ∪ t.tips).erase p ∪ u.tips := by
  have hpt : p ∉ t.tips := split_disjoint hd hp
  obtain ⟨z,hz,ez⟩ := ih (hu.mono_right (erase_subset_erase _ subset_union_left))
  have hd' : Disjoint z.tips t.tips := by
    rw [ez,disjoint_union_left]
    exact ⟨hd.mono_left (erase_subset _ _),hu.mono_right (fun y hy =>
      mem_erase.mpr ⟨fun (e : y = p) => hpt (e ▸ hy),mem_union_right _ hy⟩)⟩
  refine ⟨fork z t,by rw [add_right_comm]; exact join hz ht hd',?_⟩
  ext y
  by_cases hyp : y = p
  · subst y; simp [ez,hpt]
  simp [ez,hyp,or_assoc,or_left_comm,or_comm]

/-- Replace a single terminal by a new branch rooted there. -/
theorem graft (h : Route V x t a) (hp : p ∈ t.tips) (hnew : Route V p u c)
    (hd : Disjoint u.tips (t.tips.erase p)) :
    ∃ z, Route V x z (a+c) ∧ z.tips = t.tips.erase p ∪ u.tips := by
  induction h with
  | here y =>
    have e := mem_singleton.mp hp
    subst y
    exact ⟨u,by rwa [zero_add],by simp⟩
  | @move x y t b hx hy _ ih =>
    obtain ⟨z,hz,ez⟩ := ih hp hd
    exact ⟨z,by rw [add_right_comm]; exact move hx hy hz,ez⟩
  | @join x s t a b _ ht hst ih jh =>
    rcases mem_union.mp hp with h | h
    · exact graft_join ht hst h hd (ih h)
    · rename_i hs
      rw [tips,union_comm] at hd
      rw [tips,union_comm s.tips t.tips,add_comm a]
      exact graft_join hs hst.symm h hd (jh h)

/-- A new terminal is fed by a single edge, retaining its parent as a
terminal exactly when needed. -/
theorem attach {x y : H} (hx : x ∈ V) (hy : y ∈ V) (hne : y ≠ x)
    (D : Finset H) : ∃ u, Route V x u (dist x y) ∧
      u.tips = insert y (if x ∈ D then {x} else ∅) := by
  have hh : Route V x (leaf y) (dist x y) := by
    simpa only [zero_add] using move hx hy (here y)
  by_cases h : x ∈ D
  · have hd : Disjoint (leaf y).tips (leaf x).tips := by simp [hne.symm]
    exact ⟨fork (leaf y) (leaf x), by simpa using join hh (here x) hd,by ext z; simp [h]⟩
  exact ⟨_,hh,by simp [h]⟩
end Route
end CG
