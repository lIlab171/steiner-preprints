import ST.Fermat

/-! Images of the actual junctions and edges under a linear map.
The argument applies both to the split and to a change of scale. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing
namespace ST.Recipe

variable {d d' : ℕ} {ι : Type} (f : Point d →ₗ[ℝ] Point d')

theorem map_center (p : ι × Bool → Point d) :
    center (f ∘ p) = f ∘ center p := by
  funext i
  simp only [Function.comp_apply,center,half,blend,map_add,map_smul,map_sub]

theorem map_central (p : Bool × Bool → Point d) (i : Bool) :
    central (f ∘ p) i = f (central p i) := by
  simp only [central,map_center,Function.comp_apply,blend,map_add,map_smul,map_sub]

theorem map_cut (p : ι × Bool → Point d) (q : ι → Point d) :
    cut (f ∘ p) (f ∘ q) = f ∘ cut p q := by
  funext i
  simp only [cut,map_center,Function.comp_apply,blend,map_add,map_smul,map_sub]

theorem map_junction (r : Recipe) (p : r.Idx → Point d) :
    r.junction (f ∘ p) = f ∘ r.junction p := by
  induction r with
  | three =>
    funext i
    simp only [Function.comp_apply,junction,centroid,half,blend,map_add,map_smul,map_sub]
  | four => exact funext fun i => map_central f p i.1
  | twice r ih =>
    funext i
    rw [Function.comp_apply,junction,junction,map_center,ih,map_cut]; rfl

theorem map_append [Fintype ι] (e : Finset (Edge d)) (p q : ι → Point d) :
    appendEdges (e.image (Prod.map f f)) (f ∘ p) (f ∘ q) =
      (appendEdges e p q).image (Prod.map f f) := by
  rw [appendEdges,appendEdges,image_union,image_image]
  rfl

theorem map_inner (r : Recipe) (p : r.Idx → Point d) :
    r.innerEdges (f ∘ p) = (r.innerEdges p).image (Prod.map f f) := by
  induction r with
  | three => exact (image_empty _).symm
  | four => rw [innerEdges,innerEdges,image_singleton,map_central,map_central]; rfl
  | twice r ih =>
    rw [innerEdges,innerEdges,map_center,ih,map_junction,map_cut,map_append]

theorem map_network (r : Recipe) (p : r.Idx → Point d) :
    r.network (f ∘ p) = (r.network p).image (Prod.map f f) := by
  rw [network,network,map_inner,map_junction,map_append]

end ST.Recipe
end
