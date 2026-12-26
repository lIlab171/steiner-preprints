import NP.Leaves

/-! A short map preserving optimal length satisfies the same stationarity
equations at each free vertex. Resistances equal the original lengths. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST
namespace NP
variable {d e : ℕ} {P : Finset (Point d)} {T : Finset (Edge d)}
  {x i : Point d} {f : Point d → Point e}

def energy (T : Finset (Edge d)) (f : Point d → Point e) :=
  ∑ a ∈ T, dist (f a.1) (f a.2)^2 / dist a.1 a.2

theorem length_bound (hc : Connects P T) (f : Point d → Point e) :
    2 * S (P.image f) ≤ energy T f + cost T := by
  have hh : S (P.image f) ≤ ∑ a ∈ T, dist (f a.1) (f a.2) :=
    (S_le (map_network f hc)).trans
      (sum_image_le_of_nonneg (f := fun e : Edge e => dist e.1 e.2) fun _ _ => dist_nonneg)
  apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [energy,cost,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro a _
  by_cases h : a.1 = a.2
  · simp [h]
  rw [← sub_le_iff_le_add,le_div_iff₀ (dist_pos.mpr h)]
  nlinarith only [sq_nonneg (dist (f a.1) (f a.2) - dist a.1 a.2)]

theorem tight_edges (hc : Connects P T) (hs : cost T = S (P.image f))
    (hh : Ext.Short (vertices T ∪ P) f) :
    ∀ a ∈ T, dist (f a.1) (f a.2) = dist a.1 a.2 := by
  have h (a : Edge d) (ha : a ∈ T) : dist (f a.1) (f a.2) ≤ dist a.1 a.2 :=
    hh _ (mem_union_left _ (endpoints a ha).1) _ (mem_union_left _ (endpoints a ha).2)
  have he : ∑ a ∈ T, dist (f a.1) (f a.2) = ∑ a ∈ T, dist a.1 a.2 := by
    refine (sum_le_sum h).antisymm ?_
    change cost T ≤ _
    rw [hs]
    exact (S_le (map_network f hc)).trans
      (sum_image_le_of_nonneg (f := fun a : Edge e => dist a.1 a.2) fun _ _ => dist_nonneg)
  exact (sum_eq_sum_iff_of_le h).mp he

theorem quad_min {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ t*a + t^2*b) : a = 0 := by
  let u := 2*(|b|+1)
  have hu : 0 < u := by unfold u; positivity
  have hv : b < u := by unfold u; linarith [le_abs_self b,abs_nonneg b]
  have h' := h (-a/u)
  field_simp at h'
  by_contra hh
  rw [le_div_iff₀ (by positivity : 0 < u*u^2),zero_mul] at h'
  linarith only [h',mul_lt_mul_of_pos_left hv (mul_pos (sq_pos_of_ne_zero hh) hu)]

def perturb (f : Point d → Point e) (x i : Point d) (t : ℝ) (z : Point d) :=
  if z = x then blend t (f x) (f i) else f z

def slopeAt (f : Point d → Point e) (x i y : Point d) :=
  dist (f i) (f y)^2 - dist (f x) (f y)^2 - dist (f x) (f i)^2

def linearPart (f : Point d → Point e) (x i : Point d) (a : Edge d) :=
  ((if a.1 = x then slopeAt f x i a.2 else 0) +
   (if a.2 = x then slopeAt f x i a.1 else 0)) / dist a.1 a.2

def squarePart (f : Point d → Point e) (x i : Point d) (a : Edge d) :=
  (if a.1 = x ∨ a.2 = x then dist (f x) (f i)^2 else 0) / dist a.1 a.2

theorem expand_edge (f : Point d → Point e) (x i : Point d) (t : ℝ) (a : Edge d) :
    dist (perturb f x i t a.1) (perturb f x i t a.2)^2 / dist a.1 a.2 =
      dist (f a.1) (f a.2)^2 / dist a.1 a.2 + t * linearPart f x i a + t^2 * squarePart f x i a := by
  by_cases hx : a.1 = x <;> by_cases hy : a.2 = x
  · simp [hx,hy,linearPart,squarePart]
  · simp only [linearPart,squarePart,slopeAt,perturb,hx,hy,if_true,if_false,true_or,
      blend_dist_sq]
    ring
  · simp only [linearPart,squarePart,slopeAt,perturb,hx,hy,if_true,if_false,or_true]
    rw [dist_comm _ (blend _ _ _),dist_comm (f a.1) (f x),blend_dist_sq]
    ring
  simp [linearPart,squarePart,perturb,hx,hy]

theorem stationary (hc : Connects P T) (hs : cost T = S (P.image f))
    (he : ∀ a ∈ T, dist (f a.1) (f a.2) = dist a.1 a.2) (hx : x ∉ P) (i : Point d) :
    ∑ a ∈ T, linearPart f x i a = 0 := by
  have hf : energy T f = cost T := by
    apply sum_congr rfl
    intro a ha
    rw [he _ ha]
    by_cases h : a.1 = a.2
    · simp [h]
    rw [sq,mul_div_cancel_right₀ _ (dist_pos.mpr h).ne']
  apply quad_min (b := ∑ a ∈ T, squarePart f x i a)
  intro t
  have h := length_bound hc (perturb f x i t)
  have hi : P.image (perturb f x i t) = P.image f := by
    apply image_congr
    intro z hz
    exact if_neg (by rintro rfl; contradiction)
  rw [hi,← hs,energy] at h
  simp_rw [expand_edge] at h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at h
  unfold energy at hf
  linarith only [h,hf]

#print axioms stationary
end NP
end
