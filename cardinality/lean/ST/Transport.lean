import ST.Network

/-! Terminal distances determine both infima. We prove the stronger
one-sided statement for a short map, which need not be injective and
may change the ambient dimension. The extension is needed only at
finitely many auxiliary points of the current network. -/
noncomputable section
open scoped Classical
open Finset CG
namespace ST.Transport
variable {d e : ℕ} {P : Finset (Point d)} {A : Finset (Edge d)}
  {T : Finset (Point e)} {f : Point d → Point e}

theorem map_path {x y : Point d} (f : Point d → Point e) (h : (graph A).Reachable x y) :
    (graph (A.image (Prod.map f f))).Reachable (f x) (f y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | @cons a b _ h _ ih =>
    have k : (graph (A.image (Prod.map f f))).Reachable (f a) (f b) := by
      apply Net.reach_edge
      rcases (Net.adj_iff.mp h).1 with hx|hx
      · exact .inl (mem_image_of_mem (Prod.map f f) hx)
      · exact .inr (mem_image_of_mem (Prod.map f f) hx)
    exact k.trans ih

theorem map_connects (h : Connects P A) (he : P.image f = T) :
    Connects T (A.image (Prod.map f f)) := by
  subst T
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact map_path f (h i hi j hj)

theorem map_cost (h : ∀ a ∈ A, dist (f a.1) (f a.2) ≤ dist a.1 a.2) :
    cost (A.image (Prod.map f f)) ≤ cost A := by
  refine le_trans (sum_image_le_of_nonneg
    (f := fun a : Edge e => dist a.1 a.2) (fun _ _ => dist_nonneg)) ?_
  exact sum_le_sum h

theorem short (he : P.image f = T) (h : CG.Ext.Short P f) :
    S T ≤ S P ∧ M T ≤ M P := by
  constructor
  · apply le_S
    intro A ha
    obtain ⟨g,hg,hs⟩ := CG.Ext.extend h (vertices A)
    have eq : P.image g = T := (image_congr hg).trans he
    refine (S_le (map_connects ha eq)).trans (map_cost ?_)
    intro a ha
    have hx : a.1 ∈ vertices A := mem_union_left _ (mem_image_of_mem Prod.fst ha)
    have hy : a.2 ∈ vertices A := mem_union_right _ (mem_image_of_mem Prod.snd ha)
    letI : DecidableEq (Point d) := fun _ _ => Classical.propDecidable _
    exact hs _ (mem_union_left _ hx) _ (mem_union_left _ hy)
  · apply le_M
    intro A hi ha
    refine (M_le ?_ (map_connects ha he)).trans (map_cost ?_)
    · intro a hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      rw [← he]
      exact ⟨mem_image_of_mem f (hi _ hb).1,mem_image_of_mem f (hi _ hb).2⟩
    · exact fun a h' => h _ (hi a h').1 _ (hi a h').2

variable {ι : Type} [Fintype ι] {p : ι → Point d} {q : ι → Point e}

theorem contract (h : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) :
    S (univ.image q) ≤ S (univ.image p) ∧ M (univ.image q) ≤ M (univ.image p) := by
  let f (x : Point d) := if hx : ∃ i, p i = x then q hx.choose else 0
  have hf (i : ι) : f (p i) = q i := by
    have hx : ∃ j, p j = p i := ⟨i,rfl⟩
    rw [show f (p i) = _ from dif_pos hx]
    apply dist_le_zero.mp
    simpa only [hx.choose_spec,dist_self] using h hx.choose i
  refine short (f := f) ?_ ?_
  · rw [image_image]
    exact image_congr fun i _ => hf i
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  rw [hf,hf]
  exact h i j

theorem congruent (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    S (univ.image p) = S (univ.image q) ∧ M (univ.image p) = M (univ.image q) := by
  have hl := contract fun i j => (h i j).le
  have hr := contract fun i j => (h i j).ge
  exact ⟨hl.1.antisymm hr.1,hl.2.antisymm hr.2⟩

end ST.Transport
end
