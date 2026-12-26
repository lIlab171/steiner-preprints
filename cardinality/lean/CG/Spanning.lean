/- Adapted from local/gilbert-pollak/verification-20261212/lean/GP/Spanning.lean. -/
import CG.Network

/-! Growth of a short-edge spanning tree. -/

noncomputable section
open scoped Classical
open Finset
namespace CG.Net
universe u
variable {α : Type u}

theorem graph_mono {E F : Finset (α × α)} (h : E ⊆ F) : graph E ≤ graph F := by
  intro x y he
  rw [adj_iff] at he ⊢
  exact ⟨he.1.imp (fun hxy => h hxy) (fun hyx => h hyx),he.2⟩

theorem connects_mono {E F : Finset (α × α)} {P : Finset α}
    (h : E ⊆ F) (hc : Connects E P) : Connects F P :=
  fun x hx y hy => (hc x hx y hy).mono (graph_mono h)

theorem connects_of_root {E : Finset (α × α)} {P : Finset α} {r : α}
    (h : ∀ x ∈ P, (graph E).Reachable r x) : Connects E P :=
  fun x hx y hy => (h x hx).symm.trans (h y hy)

theorem connects_extend {E : Finset (α × α)} {P : Finset α}
    (h : Connects E P) {a : α} (ha : a ∈ P) (b : α) :
    Connects (insert (a,b) E) (insert b P) := by
  apply connects_of_root (r := a)
  intro x hx
  rcases mem_insert.mp hx with rfl | h'
  · exact reach_edge (Or.inl (mem_insert_self _ _))
  exact connects_mono (subset_insert _ _) h _ ha _ h'

theorem internal_extend {E : Finset (α × α)} {P : Finset α}
    (h : Internal P E) {a : α} (ha : a ∈ P) (b : α) :
    Internal (insert b P) (insert (a,b) E) := by
  intro e he
  rcases mem_insert.mp he with rfl | h'
  · exact ⟨mem_insert_of_mem ha, mem_insert_self _ _⟩
  exact ⟨mem_insert_of_mem (h e h').1,mem_insert_of_mem (h e h').2⟩

/-- Only a cut condition is needed. The selected edges have no repetitions,
    and the resulting set has exactly n−1 members. -/
theorem span_of_cuts {P : Finset α} (hp : P.Nonempty)
    (ok : α → α → Prop)
    (hcut : ∀ R : Finset α, R.Nonempty → R ⊂ P →
      ∃ a ∈ R, ∃ b ∈ P, b ∉ R ∧ ok a b) :
    ∃ F : Finset (α × α), Internal P F ∧ Connects F P ∧ F.card + 1 = P.card ∧
      ∀ e ∈ F, ok e.1 e.2 := by
  obtain ⟨r,hr⟩ := hp
  suffices aux : ∀ n : ℕ, ∀ R : Finset α, R.Nonempty → R ⊆ P → P.card ≤ R.card + n →
      ∀ E, Internal R E → Connects E R → E.card + 1 = R.card → (∀ e ∈ E, ok e.1 e.2) →
      ∃ F : Finset (α × α), Internal P F ∧ Connects F P ∧ F.card + 1 = P.card ∧
        ∀ e ∈ F, ok e.1 e.2 by
    refine aux P.card {r} (singleton_nonempty _) (singleton_subset_iff.mpr hr)
      (Nat.le_add_left _ _) ∅ (by simp [Internal]) ?_ (by simp) (by simp)
    intro x hx y hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
  intro n
  induction n with
  | zero =>
    intro R _ hR hn E hI hc hcard hOk
    have eq := eq_of_subset_of_card_le hR (by simpa using hn)
    subst R
    exact ⟨E,hI,hc,hcard,hOk⟩
  | succ n ih =>
    intro R hne hR hn E hI hc hcard hOk
    by_cases h : P ⊆ R
    · have eq := Subset.antisymm hR h
      subst R
      exact ⟨E,hI,hc,hcard,hOk⟩
    obtain ⟨a,ha,b,hb,hbr,ho⟩ := hcut R hne ⟨hR,h⟩
    have hnE : (a,b) ∉ E := fun he => hbr (hI _ he).2
    refine ih (insert b R) (insert_nonempty _ _) (insert_subset hb hR)
      (by rw [card_insert_of_not_mem hbr]; omega)
      (insert (a,b) E) (internal_extend hI ha _) (connects_extend hc ha _)
      (by rw [card_insert_of_not_mem hnE,card_insert_of_not_mem hbr,hcard]) ?_
    intro e he
    rcases mem_insert.mp he with rfl | he'
    · exact ho
    exact hOk e he'

end CG.Net
