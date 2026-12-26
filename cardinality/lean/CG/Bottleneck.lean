import CG.MST
import Mathlib.Tactic.Tauto

/-! Path form of the bottleneck lemma, directly for every optimizer.
An exchange can be performed even if an arbitrary set of ordered pairs
was used to represent the network. -/
noncomputable section
open scoped Classical
open Finset
namespace CG
open Net.K

private theorem flips {a b c d : Prop} (hp : ¬ (a ↔ b)) (hq : ¬ (c ↔ d)) :
    (a ↔ c) ↔ (b ↔ d) := by tauto

private theorem exchange {α : Type*} [DecidableEq α] {S L : Finset (α × α)}
    {x y : α} (h : J id S x y) (hl : ¬ J id L x y) :
    ∃ e ∈ S, e ∉ L ∧ J id (insert (x,y) (S.erase e)) e.1 e.2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : ∃ a ∈ S, J id (S.erase a) x y
    · obtain ⟨a,ha,hh⟩ := he
      obtain ⟨e,hem,hen,hj⟩ := ih _ (erase_ssubset ha) hh
      exact ⟨e,mem_of_mem_erase hem,hen,
        hj.mono (insert_subset_insert _ (erase_subset_erase _ (erase_subset _ _)))⟩
    obtain ⟨e,hem,hen⟩ := not_subset.mp (show ¬ S ⊆ L from fun hs => hl (h.mono hs))
    refine ⟨e,hem,hen,?_⟩
    have hn : ¬ J id (S.erase e) x y := fun hj => he ⟨e,hem,hj⟩
    obtain ⟨p,hp⟩ := not_forall.mp hn
    obtain ⟨hp,hs⟩ := Classical.not_imp.mp hp
    have hp' : ¬ (p e.1 ↔ p e.2) := by
      intro hpe
      apply hs
      apply h p
      intro i hi
      by_cases hie : i = e
      · subst i; exact hpe
      exact hp i (mem_erase.mpr ⟨hie,hi⟩)
    intro q hq
    have heq : q x ↔ q y := hq _ (mem_insert_self ..)
    apply Classical.byContradiction
    intro hne
    have hw : (p x ↔ q x) ↔ (p y ↔ q y) := by
      apply h (fun a => p a ↔ q a)
      intro i hi
      by_cases hie : i = e
      · subst i; exact flips hp' hne
      have hi' := mem_erase.mpr ⟨hie,hi⟩
      rw [hp i hi',hq i (mem_insert_of_mem hi')]
    apply hs
    rw [heq] at hw
    clear * - hw
    tauto

/-- The optimum contains a path of maximum edge length at most dist x y.
Equivalently x and y are connected already in this threshold subgraph. -/
theorem Optimal.bottleneck {d : ℕ} {P : Finset (Point d)} {T : Finset (Edge d)}
    (ho : Optimal P T) {x y : Point d} (hx : x ∈ P) (hy : y ∈ P) :
    (graph (level T len (dist x y))).Reachable x y := by
  suffices hj : J id (level T len (dist x y)) x y by
    simpa only [image_id] using join_iff.mp hj
  by_contra hl
  have hs := spans_iff_conn.mpr ho.2.1
  obtain ⟨e,he,hen,hj⟩ := exchange (hs x hx y hy) hl
  have hlt : dist x y < len e := lt_of_not_ge (fun h => hen (level_mem.mpr ⟨he,h⟩))
  let R := insert (x,y) (T.erase e)
  have hi : Internal P R := by
    intro f hf
    rcases mem_insert.mp hf with rfl | h
    · exact ⟨hx,hy⟩
    exact ho.1 f (mem_of_mem_erase h)
  have hc : Connects P R := by
    apply spans_iff_conn.mp
    intro a ha b hb
    apply (hs a ha b hb).replace
    intro f hf
    by_cases h : f = e
    · subst f; exact hj
    exact direct (mem_insert_of_mem (mem_erase.mpr ⟨h,hf⟩))
  have hne : (x,y) ∉ T.erase e := fun hm =>
    hl (direct (i := (x,y)) (level_mem.mpr ⟨mem_of_mem_erase hm,le_rfl⟩))
  have hcost : cost R = dist x y + cost (T.erase e) := sum_insert hne
  have heq : cost (T.erase e) + len e = cost T := sum_erase_add T len he
  linarith only [M_le hi hc,ho.2.2,hcost,heq,hlt]

end CG
