import NP.Effective

noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

variable {V : Finset (Point d)} {c : Weights d} {a b : Point d}

variable {T : Finset (Edge d)}

def wire (T : Finset (Edge d)) (i j : Point d) :=
  if (i,j) ∈ T then (dist i j)⁻¹ else 0

theorem wire_valid (T : Finset (Edge d)) (V : Finset (Point d)) : Valid V (wire T) := by
  intro i _ j _
  unfold wire
  split
  · exact inv_nonneg.mpr dist_nonneg
  exact le_rfl

theorem wire_adj (h : (graph T).Adj a b) :
    a ∈ vertices T ∧ b ∈ vertices T ∧ 0 < condW (wire T) a b := by
  obtain ⟨he,hn⟩ := Net.adj_iff.mp h
  rcases he with he|he
  · obtain ⟨ha,hb⟩ := endpoints _ he
    refine ⟨ha,hb,add_pos_of_pos_of_nonneg ?_ (wire_valid T _ b hb a ha)⟩
    rw [wire,if_pos he]
    exact inv_pos.mpr (dist_pos.mpr hn)
  obtain ⟨hb,ha⟩ := endpoints _ he
  refine ⟨ha,hb,add_pos_of_nonneg_of_pos (wire_valid T _ a ha b hb) ?_⟩
  rw [wire,if_pos he]
  exact inv_pos.mpr (dist_pos.mpr hn.symm)

theorem wire_energy (P : Finset (Point d)) (T : Finset (Edge d)) (f : Point d → Point e) :
    pairCost (vertices T ∪ P) (wire T) f = energy T f := by
  let V := vertices T ∪ P
  let g (a : Edge d) := dist (f a.1) (f a.2)^2 / dist a.1 a.2
  have ht : T ⊆ V ×ˢ V := fun a ha => mem_product.mpr
    ⟨mem_union_left _ (endpoints a ha).1,mem_union_left _ (endpoints a ha).2⟩
  have he : (V ×ˢ V).filter (· ∈ T) = T := by
    ext a
    exact mem_filter.trans ⟨And.right,fun h => ⟨ht h,h⟩⟩
  change _ = ∑ a ∈ T, g a
  conv => rhs; rw [← he,sum_filter,sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [wire,g,ite_mul,zero_mul,div_eq_inv_mul]

theorem energy_id (T : Finset (Edge d)) : energy T id = cost T := by
  refine sum_congr rfl fun i _ => ?_
  change dist i.1 i.2 ^ 2 / dist i.1 i.2 = dist i.1 i.2
  by_cases h : i.1 = i.2
  · simp [h]
  rw [sq,mul_div_cancel_right₀ _ (dist_pos.mpr h).ne']

theorem energy_lower (hc : Connects P T) (f : Point d → Point e) :
    S (P.image f)^2 ≤ cost T * energy T f := by
  have hh : S (P.image f) ≤ ∑ a ∈ T, dist (f a.1) (f a.2) :=
    (S_le (map_network f hc)).trans
      (sum_image_le_of_nonneg (f := fun i : Edge e => dist i.1 i.2) fun _ _ => dist_nonneg)
  have hz : 0 ≤ S (P.image f) := le_S fun _ _ => cost_nonneg _
  apply (pow_le_pow_left₀ hz hh 2).trans
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul T (fun _ _ => dist_nonneg)
    (fun _ _ => div_nonneg (sq_nonneg _) dist_nonneg)
  intro i _
  by_cases h : i.1 = i.2
  · simp [h]
  rw [mul_div_cancel₀ _ (dist_pos.mpr h).ne']

abbrev Circuit (P : Finset (Point d)) (T : Finset (Edge d)) (w : Weights d) :=
  Effective P (vertices T ∪ P) (wire T) w

theorem circuit_exists (P : Finset (Point d)) (T : Finset (Edge d)) : ∃ w, Circuit P T w :=
  effective_exists subset_union_right (wire_valid _ _)

theorem circuit_bound (hc : Connects P T) (h : Circuit P T c) (f : Point d → Point e) :
    S (P.image f)^2 ≤ cost T * pairCost P c f := by
  obtain ⟨g,hg,he⟩ := h.lift f
  rw [wire_energy] at he
  rw [← he,← image_congr hg]
  exact energy_lower hc g

#print axioms wire_energy
#print axioms circuit_bound
end NP
