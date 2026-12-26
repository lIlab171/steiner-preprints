import NP.Cut

/-! Cutting an incident edge forces a terminal of a minimal support to be a leaf. -/
noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d n : ℕ} {P : Finset (Point d)} {x y z : Point d} {T : Finset (Edge d)}

theorem erase_disconnect (hc : Connects P T) (ht : cost T = S P)
    {e : Edge d} (he : e ∈ T) (hd : e.1 ≠ e.2) :
    ¬ J id (T.erase e) e.1 e.2 := by
  intro h
  have ha : Connects P (T.erase e) := by
    apply spans_iff_conn.mp
    intro a ha b hb
    apply (spans_iff_conn.mpr hc a ha b hb).replace
    intro g hg
    by_cases hh : g = e
    · subst g; exact h
    exact direct (f := id) (mem_erase.mpr ⟨hh,hg⟩)
  have heq := add_sum_erase T (fun b : Edge d => dist b.1 b.2) he
  change dist e.1 e.2 + cost (T.erase e) = cost T at heq
  linarith only [heq,S_le ha,ht,dist_pos.mpr hd]

theorem choose_edge (h : (graph T).Adj x y) : ∃ e ∈ T, e = (x,y) ∨ e = (y,x) := by
  rcases (Net.adj_iff.mp h).1 with h|h
  · exact ⟨_,h,Or.inl rfl⟩
  exact ⟨_,h,Or.inr rfl⟩

theorem edge_pos {e : Edge d} (h : e ∈ T) (hne : e.1 ≠ e.2) : 0 < cost T :=
  sum_pos' (fun _ _ => dist_nonneg) ⟨e,h,dist_pos.mpr hne⟩

theorem terminal_leaf (hp : MinimalAt P n) (hx : x ∈ P) (hc : Connects P T)
    (ht : cost T = S P) (hy : (graph T).Adj x y) (hz : (graph T).Adj x z) : y = z := by
  by_contra hne
  obtain ⟨e,he,he'⟩ := choose_edge hy
  obtain ⟨f,hf,hf'⟩ := choose_edge hz
  have hxy := (Net.adj_iff.mp hy).2
  have hxz := (Net.adj_iff.mp hz).2
  have h₁ : e.1 ≠ e.2 := by rcases he' with rfl|rfl <;> simp [hxy,hxy.symm]
  have h₂ : f.1 ≠ f.2 := by rcases hf' with rfl|rfl <;> simp [hxz,hxz.symm]
  have hfe : f ≠ e := by
    rcases he' with rfl|rfl <;> rcases hf' with rfl|rfl <;> simp [hxz,hxy,Ne.symm hne,hxz.symm]
  let R := J (id : Edge d → Edge d) (T.erase e) y
  have hR : R y := J.refl _ _ _
  have hN : ¬ R x := by
    intro h
    apply erase_disconnect hc ht he h₁
    rcases he' with he'|he'
    · rw [show e.1 = x by rw [he'],show e.2 = y by rw [he']]
      exact J.symm h
    rw [show e.1 = y by rw [he'],show e.2 = x by rw [he']]
    exact h
  have hr (g : Edge d) (hg : g ∈ T) (hge : g ≠ e) : R g.1 ↔ R g.2 := by
    have hg' : J id (T.erase e) g.1 g.2 := direct (f := id) (mem_erase.mpr ⟨hge,hg⟩)
    exact ⟨fun h => J.trans h hg',fun h => J.trans h hg'.symm⟩
  apply cut_terminal hp hx hc ht R hN
  · intro g hg hn
    have heq : g = e := Classical.byContradiction fun h => hn (hr _ hg h)
    rw [heq]
    rcases he' with rfl|rfl <;> simp
  · apply edge_pos _ h₁
    refine mem_filter.mpr ⟨he,?_⟩
    rcases he' with rfl|rfl <;> simp only [hR,or_true,true_or]
  apply edge_pos _ h₂
  refine mem_filter.mpr ⟨hf,?_⟩
  have hh := hr _ hf hfe
  rcases hf' with rfl|rfl
  · exact not_or.mpr ⟨hN,fun h => hN (hh.mpr h)⟩
  exact not_or.mpr ⟨fun h => hN (hh.mp h),hN⟩

#print axioms terminal_leaf
end NP
end
