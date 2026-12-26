import NP.Variation

/-! Equality propagates from edges through every free vertex.
At terminals the leaf condition supplies the same propagation. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {T : Finset (Edge d)}
  {x y z i : Point d} {f : Point d → Point e}

structure MatchNet (P : Finset (Point d)) (T : Finset (Edge d)) (f : Point d → Point e) : Prop where
  conn : Connects P T
  opt : cost T = S P
  opt' : cost T = S (P.image f)
  short : Ext.Short (vertices T ∪ P) f

theorem MatchNet.edge (h : MatchNet P T f) (ha : (graph T).Adj x y) :
    dist (f x) (f y) = dist x y := by
  have he := tight_edges h.conn h.opt' h.short
  rcases (Net.adj_iff.mp ha).1 with ha|ha
  · exact he (x,y) ha
  rw [dist_comm,dist_comm x y]
  exact he (y,x) ha

theorem MatchNet.free (h : MatchNet P T f) (hi : i ∈ P) (hx : x ∉ P)
    (ht : dist (f i) (f x) = dist i x) (ha : (graph T).Adj x y) :
    dist (f i) (f y) = dist i y := by
  have he := tight_edges h.conn h.opt' h.short
  have hu := stationary h.conn h.opt' he hx i
  have hv := stationary (f := id) h.conn (by simpa using h.opt) (fun _ _ => rfl) hx i
  have hh : dist (f x) (f i) = dist x i := by rw [dist_comm,ht,dist_comm]
  have hs (z : Point d) (hz : z ∈ vertices T) (heq : dist (f x) (f z) = dist x z) :
      slopeAt f x i z ≤ slopeAt id x i z := by
    have hs := h.short i (mem_union_right _ hi) z (mem_union_left _ hz)
    simp only [slopeAt,id,heq,hh]
    linarith only [pow_le_pow_left₀ dist_nonneg hs 2]
  have hl (a : Edge d) (hA : a ∈ T) : linearPart f x i a ≤ linearPart id x i a := by
    unfold linearPart
    apply div_le_div_of_nonneg_right _ dist_nonneg
    apply add_le_add
    · split_ifs with h₁
      · exact hs _ (endpoints _ hA).2 (by rw [← h₁]; exact he _ hA)
      exact le_rfl
    split_ifs with h₂
    · exact hs _ (endpoints _ hA).1 (by rw [← h₂,dist_comm,dist_comm _ a.1]; exact he _ hA)
    exact le_rfl
  have hterm := (sum_eq_sum_iff_of_le hl).mp (hu.trans hv.symm)
  have hne := (Net.adj_iff.mp ha).2
  have h₀ : slopeAt f x i y = slopeAt id x i y := by
    rcases (Net.adj_iff.mp ha).1 with ha|ha
    · have hh' := hterm _ ha
      simp only [linearPart,hne.symm,ite_false,ite_true,add_zero] at hh'
      exact (div_left_inj' (dist_pos.mpr hne).ne').mp hh'
    have hh' := hterm _ ha
    simp only [linearPart,hne.symm,ite_false,ite_true,zero_add] at hh'
    exact (div_left_inj' (dist_pos.mpr hne.symm).ne').mp hh'
  simp only [slopeAt,id,h.edge ha,hh] at h₀
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [h₀])

theorem reach_step {G : Point d → Prop} (hs : ∀ a b, (graph T).Adj a b → G a → G b)
    (hr : (graph T).Reachable x y) : G x → G y := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact id
  | cons ha _ ih => exact fun h => ih (hs _ _ ha h)

theorem MatchNet.rigid (h : MatchNet P T f) (hp : MinimalAt P n) (hi : i ∈ P) (hy : y ∈ P) :
    dist (f i) (f y) = dist i y := by
  let F (z : Point d) := dist (f i) (f z) = dist i z
  let G (z : Point d) := F z ∧ ∀ u, (graph T).Adj z u → F u
  have h₀ : G i := ⟨by simp [F],fun _ hu => h.edge hu⟩
  have step {a b : Point d} (hab : (graph T).Adj a b) (hg : G a) : G b := by
    have hb := hg.2 b hab
    refine ⟨hb,fun c hc => ?_⟩
    by_cases ht : b ∈ P
    · rw [terminal_leaf hp ht h.conn h.opt hc hab.symm]; exact hg.1
    exact h.free hi ht hb hc
  exact (reach_step (G := G) (fun _ _ => step) (h.conn i hi y hy) h₀).1

theorem rigid_contraction (hp : MinimalAt P n) (hs : Ext.Short P f)
    (he : S (P.image f) = S P) (hi : i ∈ P) (hy : y ∈ P) :
    dist (f i) (f y) = dist i y := by
  obtain ⟨T,hc,ht⟩ := optimal_network hp.1
  obtain ⟨g,hg,hg'⟩ := Ext.extend hs (vertices T)
  have hd : (fun a b : Point d => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq (Point d)) := Subsingleton.elim _ _
  rw [hd] at hg'
  have h : MatchNet P T g := ⟨hc,ht,by rw [image_congr hg,he,ht],hg'⟩
  rw [← hg _ hi,← hg _ hy]
  exact h.rigid hp hi hy

#print axioms rigid_contraction
end NP
end
