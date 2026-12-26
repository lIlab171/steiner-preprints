import CG.Bottleneck

/-! The threshold count, including ties and zero-cost loops.
This argument is also used in the companion paper's supplementary check. -/
noncomputable section
open scoped Classical
open Finset CG CG.Net.K

namespace ST
variable {d : ℕ} {P : Finset (Point d)} {T U : Finset (Edge d)} {e : Edge d}

/-- No positive-cost edge of an optimal internal network is redundant. -/
theorem essential (ho : Optimal P T) (he : e ∈ T) (hp : 0 < len e)
    (hs : U ⊆ T) (hne : e ∉ U) : ¬ J id U e.1 e.2 := by
  intro hj
  have hi : Internal P (T.erase e) :=
    fun f hf => ho.1 f (mem_of_mem_erase hf)
  have hc : Connects P (T.erase e) := by
    apply spans_iff_conn.mp
    intro x hx y hy
    apply (spans_iff_conn.mpr ho.2.1 x hx y hy).replace
    intro f hf
    by_cases h : f = e
    · subst f
      exact hj.mono (fun i hu => mem_erase.mpr ⟨fun eq => hne (eq ▸ hu),hs hu⟩)
    exact direct (mem_erase.mpr ⟨h,hf⟩)
  have eq : cost (T.erase e) + len e = cost T := sum_erase_add T len he
  linarith only [M_le hi hc, ho.2.2, eq, hp]

/-- The threshold count for every optimum, even with loops or ties. -/
theorem thresholdCount (hn : P.Nonempty) (ho : Optimal P T)
    {t : ℝ} (ht : 0 ≤ t) :
    (groups P t).card = (heavy T len t).card + 1 := by
  let S := level T len t
  have same : Same id S (level (P ×ˢ P) len t) := by
    apply same_of_replace (level_mono (int_sub ho.1) len t)
    intro e he
    obtain ⟨hm,hl⟩ := level_mem.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    have hj : J id (level T len (len e)) e.1 e.2 := by
      apply join_iff.mpr
      rw [image_id]
      exact ho.bottleneck hx hy
    exact hj.mono fun f hf => level_mem.mpr
      ⟨(level_mem.mp hf).1, (level_mem.mp hf).2.trans hl⟩
  have aux : ∀ F : Finset (Edge d), F ⊆ heavy T len t →
      count id P (S ∪ F) + F.card = count id P S := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert e F hnF ih =>
      intro h
      have hs : F ⊆ heavy T len t := (subset_insert _ _).trans h
      obtain ⟨he,heS⟩ := mem_sdiff.mp (h (mem_insert_self _ _))
      have hp : 0 < len e :=
        ht.trans_lt (lt_of_not_ge fun hle => heS (level_mem.mpr ⟨he,hle⟩))
      have sub : S ∪ F ⊆ T := union_subset (level_subset T len t) (hs.trans sdiff_subset)
      have ne : e ∉ S ∪ F := fun hu => (mem_union.mp hu).elim heS hnF
      have hj := essential ho he hp sub ne
      have hd := count_insert_drop (f := id) (i := e) (ho.1 e he).1 (ho.1 e he).2 hj
      rw [union_insert, card_insert_of_not_mem hnF]
      have h₁ := ih hs
      omega
  have h := aux (heavy T len t) Subset.rfl
  have eq : S ∪ heavy T len t = T := union_sdiff_of_subset (level_subset T len t)
  rw [eq, (spans_iff_conn.mpr ho.2.1).count_one hn, same.count_eq P] at h
  exact h.symm.trans (Nat.add_comm _ _)

end ST
end
