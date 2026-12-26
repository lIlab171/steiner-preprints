/- Adapted from local/gilbert-pollak/verification-20261212/lean/GP/Network.lean. -/
import CG.Spec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A finite set of (possibly oriented) segments represents an undirected network.
All segments in the set are charged, including redundant copies in opposite
directions. No restriction to a preselected Steiner topology is imposed.
-/

noncomputable section
open scoped Classical
open Finset

namespace CG.Net
universe u
variable {α : Type u}

def graph (E : Finset (α × α)) : SimpleGraph α :=
  SimpleGraph.fromEdgeSet ((fun e : α × α => s(e.1, e.2)) '' (E : Set (α × α)))

def Connects (E : Finset (α × α)) (P : Finset α) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, (graph E).Reachable a b

def Internal (P : Finset α) (E : Finset (α × α)) : Prop :=
  ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P

noncomputable def weight (w : α → α → ℝ) (E : Finset (α × α)) : ℝ :=
  ∑ e ∈ E, w e.1 e.2

theorem adj_iff {E : Finset (α × α)} {x y : α} :
    (graph E).Adj x y ↔ ((x,y) ∈ E ∨ (y,x) ∈ E) ∧ x ≠ y := by
  rw [graph, SimpleGraph.fromEdgeSet_adj]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨⟨a,b⟩, hab, h⟩
    change s(a,b) = s(x,y) at h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hab
    · exact Or.inr hab
  · rintro (h | h)
    · exact ⟨(x,y), h, rfl⟩
    · exact ⟨(y,x), h, Sym2.eq_swap⟩

theorem reach_edge {E : Finset (α × α)} {x y : α}
    (he : (x,y) ∈ E ∨ (y,x) ∈ E) : (graph E).Reachable x y := by
  by_cases h : x = y
  · subst y; exact .rfl
  exact (adj_iff.mpr ⟨he,h⟩).reachable

theorem complete_connects (P : Finset α) : Connects (P ×ˢ P) P := by
  intro x hx y hy
  exact reach_edge (Or.inl (mem_product.mpr ⟨hx,hy⟩))

theorem cut_edge {E : Finset (α × α)} {x y : α} {R : Finset α}
    (hxy : (graph E).Reachable x y) (hx : x ∈ R) (hy : y ∉ R) :
    ∃ a ∈ R, ∃ b ∉ R, (a,b) ∈ E ∨ (b,a) ∈ E := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c h _ ih =>
    by_cases hb : b ∈ R
    · exact ih hb hy
    exact ⟨a, hx, b, hb, (adj_iff.mp h).1⟩

/-- Grow a connected part of a network, paying for each used edge once.
The result does not require a simple input tree or a chosen edge orientation. -/
theorem grow [DecidableEq α] {E : Finset (α × α)} {P : Finset α}
    (hconn : Connects E P) {r : α} (hr : r ∈ P)
    (w : α → α → ℝ) (w0 : ∀ a b, 0 ≤ w a b) (ws : ∀ a b, w a b = w b a)
    (V : Finset α → ℝ)
    (step : ∀ R : Finset α, r ∈ R → ∀ a ∈ R, ∀ b ∉ R,
      V (insert b R) ≤ V R + w a b) :
    ∃ R : Finset α, P ⊆ R ∧ V R ≤ V {r} + weight w E := by
  suffices aux : ∀ F : Finset (α × α), ∀ S : Finset α, r ∈ S →
      (∀ e ∈ E, e ∉ F → e.1 ∈ S ∧ e.2 ∈ S) →
      ∃ R : Finset α, P ⊆ R ∧ V R ≤ V S + weight w F by
    exact aux E {r} (mem_singleton_self r) (by intro _ h hn; exact (hn h).elim)
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro S hrs paid
    by_cases done : P ⊆ S
    · exact ⟨S, done, le_add_of_nonneg_right
        (sum_nonneg fun e _ => w0 e.1 e.2)⟩
    obtain ⟨y,hy,hys⟩ := Finset.not_subset.mp done
    obtain ⟨a, ha, b, hb, h⟩ := cut_edge (hconn r hr y hy) hrs hys
    have one : ∃ e ∈ F, e.1 ∈ insert b S ∧ e.2 ∈ insert b S ∧ w e.1 e.2 = w a b := by
      rcases h with h | h
      · have he : (a,b) ∈ F := by
          by_contra hn
          exact hb (paid _ h hn).2
        exact ⟨_, he, mem_insert_of_mem ha, mem_insert_self _ _, rfl⟩
      · have he : (b,a) ∈ F := by
          by_contra hn
          exact hb (paid _ h hn).1
        exact ⟨_, he, mem_insert_self _ _, mem_insert_of_mem ha, ws _ _⟩
    obtain ⟨e, he, h₁, h₂, hw⟩ := one
    have next : ∀ d ∈ E, d ∉ F.erase e → d.1 ∈ insert b S ∧ d.2 ∈ insert b S := by
      intro d hd hn
      by_cases de : d = e
      · subst d; exact ⟨h₁,h₂⟩
      obtain ⟨h₃,h₄⟩ := paid d hd (fun hf => hn (mem_erase.mpr ⟨de,hf⟩))
      exact ⟨mem_insert_of_mem h₃, mem_insert_of_mem h₄⟩
    obtain ⟨R, hR, hcost⟩ := ih _ (erase_ssubset he) _ (mem_insert_of_mem hrs) next
    refine ⟨R,hR,?_⟩
    have ew : weight w (F.erase e) + w e.1 e.2 = weight w F :=
      sum_erase_add F (fun d : α × α => w d.1 d.2) he
    linarith only [step S hrs a ha b hb, hcost, ew, hw]

end CG.Net
