import CG.Route
import CG.MST

/-! From arbitrary finite networks to full binary branches. Each growth
step pays for one actual remaining edge. The invariant serves every
nonempty subset of the reached points, so unwanted leaves disappear. -/
noncomputable section
open scoped Classical
open Finset
namespace CG

variable {H : Type*} [MetricSpace H] {V D R : Finset H} {r x y : H} {a : ℝ}

def Serves (V : Finset H) (r : H) (R : Finset H) (a : ℝ) : Prop :=
  ∀ D : Finset H, D ⊆ R → D.Nonempty →
    ∃ t c, Route V r t c ∧ t.tips = D ∧ c ≤ a

theorem serves_root (V : Finset H) (r : H) : Serves V r {r} 0 := by
  intro D hd hn
  obtain ⟨d,he⟩ := hn
  have er : d = r := mem_singleton.mp (hd he)
  subst d
  exact ⟨.leaf r,0,.here _,(Subset.antisymm hd (singleton_subset_iff.mpr he)).symm,le_rfl⟩

theorem Serves.step (h : Serves V r R a) (hx : x ∈ R) (hy : y ∉ R)
    (hxV : x ∈ V) (hyV : y ∈ V) : Serves V r (insert y R) (a + dist x y) := by
  intro D hd hn
  have hD : D.erase y ⊆ R := by
    intro z hz
    obtain ⟨hz',hz⟩ := mem_erase.mp hz
    exact (mem_insert.mp (hd hz)).resolve_left hz'
  by_cases hyD : y ∈ D
  · obtain ⟨t,c,hc,ht,hle⟩ := h (insert x (D.erase y)) (insert_subset hx hD)
      (insert_nonempty _ _)
    have hne : y ≠ x := by rintro rfl; exact hy hx
    obtain ⟨u,hu,hu'⟩ := Route.attach hxV hyV hne D
    have hxt : x ∈ t.tips := ht.symm ▸ mem_insert_self _ _
    have dis : Disjoint u.tips (t.tips.erase x) := by
      rw [hu',ht,disjoint_left]
      intro z hz hz'
      obtain ⟨hnx,hxy⟩ := mem_erase.mp hz'
      have hny := (mem_erase.mp ((mem_insert.mp hxy).resolve_left hnx)).1
      have h' := (mem_insert.mp hz).resolve_left hny
      split at h'
      · exact hnx (mem_singleton.mp h')
      · simp at h'
    obtain ⟨z,hz,ez⟩ := hc.graft hxt hu dis
    refine ⟨z,_,hz,?_,add_le_add_right hle _⟩
    rw [ez,ht,hu']
    ext p
    by_cases hpx : p = x
    · subst p; by_cases he : x ∈ D <;> simp [he,hne.symm]
    by_cases hpy : p = y
    · subst p; simp [hyD]
    by_cases he : x ∈ D <;> simp [hpx,hpy,he]
  · rw [erase_eq_of_not_mem hyD] at hD
    obtain ⟨t,c,hc,ht,hle⟩ := h D hD hn
    exact ⟨t,c,hc,ht,hle.trans (le_add_of_nonneg_right dist_nonneg)⟩

variable {d : ℕ} {P : Finset (Point d)} {E : Finset (Edge d)}

def vertices (E : Finset (Edge d)) : Finset (Point d) := E.image Prod.fst ∪ E.image Prod.snd

theorem endpoints (e : Edge d) (he : e ∈ E) :
    e.1 ∈ vertices E ∧ e.2 ∈ vertices E :=
  ⟨mem_union_left _ (mem_image_of_mem _ he), mem_union_right _ (mem_image_of_mem _ he)⟩

/-- Cut exploration, adapted from the growth argument in Network. -/
theorem serves_network (hc : Connects P E) {r : Point d} (hr : r ∈ P) :
    Serves (vertices E) r P (cost E) := by
  letI : DecidableEq (Point d) := fun _ _ => Classical.propDecidable _
  suffices aux : ∀ (F : Finset (Edge d)) (R : Finset (Point d)) (c : ℝ), r ∈ R →
      Serves (vertices E) r R c →
      (∀ e ∈ E, e ∉ F → e.1 ∈ R ∧ e.2 ∈ R) →
      Serves (vertices E) r P (c + cost F) by
    simpa only [zero_add] using aux E {r} 0 (mem_singleton_self _) (serves_root _ _)
      (fun _ h hn => (hn h).elim)
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro R c hrs hs paid
    by_cases h : P ⊆ R
    · intro D hd hn
      obtain ⟨t,b,hb,ht,hle⟩ := hs D (hd.trans h) hn
      exact ⟨_,_,hb,ht,hle.trans (le_add_of_nonneg_right (cost_nonneg F))⟩
    obtain ⟨z,hz,hzr⟩ := not_subset.mp h
    obtain ⟨a,ha,b,hb,h⟩ := Net.cut_edge (hc r hr z hz) hrs hzr
    have one : ∃ e ∈ F, a ∈ vertices E ∧ b ∈ vertices E ∧
        e.1 ∈ insert b R ∧ e.2 ∈ insert b R ∧ len e = dist a b := by
      rcases h with he | he
      · have hf : (a,b) ∈ F := by
          by_contra hn
          exact hb (paid _ he hn).2
        exact ⟨_,hf,(endpoints _ he).1,(endpoints _ he).2,
          mem_insert_of_mem ha,mem_insert_self _ _,rfl⟩
      · have hf : (b,a) ∈ F := by
          by_contra hn
          exact hb (paid _ he hn).1
        exact ⟨_,hf,(endpoints _ he).2,(endpoints _ he).1,
          mem_insert_self _ _,mem_insert_of_mem ha,dist_comm _ _⟩
    obtain ⟨e,he,hav,hbv,h₁,h₂,hw⟩ := one
    have next : ∀ f ∈ E, f ∉ F.erase e → f.1 ∈ insert b R ∧ f.2 ∈ insert b R := by
      intro f hf hn
      by_cases fe : f = e
      · subst f; exact ⟨h₁,h₂⟩
      obtain ⟨h₃,h₄⟩ := paid f hf (fun hh => hn (mem_erase.mpr ⟨fe,hh⟩))
      exact ⟨mem_insert_of_mem h₃,mem_insert_of_mem h₄⟩
    have eq : cost (F.erase e) + len e = cost F := sum_erase_add F len he
    rw [← eq,hw,add_comm (cost _),← add_assoc]
    exact ih _ (erase_ssubset he) _ _ (mem_insert_of_mem hrs) (hs.step ha hb hav hbv) next

theorem realize (hc : Connects P E) (hn : 2 ≤ P.card) :
    ∃ (r : Point d) (t : Tree (Point d)) (c : ℝ), r ∈ P ∧
      Route (vertices E) r t c ∧ t.tips = P.erase r ∧ c ≤ cost E := by
  obtain ⟨r,hr⟩ := many_nonempty hn
  have hD : (P.erase r).Nonempty := card_pos.mp (by rw [card_erase_of_mem hr]; omega)
  obtain ⟨t,c,ht,he,hle⟩ := serves_network hc hr _ (erase_subset _ _) hD
  exact ⟨r,t,c,hr,ht,he,hle⟩
end CG
