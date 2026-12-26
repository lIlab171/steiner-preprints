import NP.Star

noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

abbrev Weights (d : ℕ) := Point d → Point d → ℝ
variable {V : Finset (Point d)} {c : Weights d} {a b : Point d}

def Valid (V : Finset (Point d)) (c : Weights d) : Prop :=
  ∀ i ∈ V, ∀ j ∈ V, 0 ≤ c i j

def pairCost (V : Finset (Point d)) (c : Weights d) (f : Point d → Point e) :=
  ∑ i ∈ V, ∑ j ∈ V, c i j * dist (f i) (f j) ^ 2

def condW (c : Weights d) (x i : Point d) := c x i + c i x

def dropW (V : Finset (Point d)) (c : Weights d) (x : Point d) : Weights d :=
  fun i j => c i j + meshC V (condW c x) i j

theorem cond_comm (c : Weights d) (x i : Point d) : condW c x i = condW c i x :=
  add_comm _ _

theorem Valid.rest (h : Valid (insert x V) c) : Valid V c :=
  fun _ hi _ hj => h _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj)

theorem Valid.arm (h : Valid (insert x V) c) : ∀ i ∈ V, 0 ≤ condW c x i :=
  fun _ hi => add_nonneg (h _ (mem_insert_self _ _) _ (mem_insert_of_mem hi))
    (h _ (mem_insert_of_mem hi) _ (mem_insert_self _ _))

theorem Valid.drop (h : Valid (insert x V) c) : Valid V (dropW V c x) :=
  fun _ hi _ hj => add_nonneg (h.rest _ hi _ hj)
    (div_nonneg (mul_nonneg (h.arm _ hi) (h.arm _ hj))
      (mul_nonneg (by norm_num) (sum_nonneg h.arm)))

theorem pair_congr (c : Weights d) {f g : Point d → Point e}
    (h : ∀ i ∈ V, f i = g i) : pairCost V c f = pairCost V c g := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [h i hi,h j hj]

theorem pair_split (hx : x ∉ V) (c : Weights d) (f : Point d → Point e) :
    pairCost (insert x V) c f = pairCost V c f + starCost V (condW c x) f (f x) := by
  rw [pairCost,sum_insert hx]
  simp_rw [sum_insert hx,sum_add_distrib]
  have hr : starCost V (condW c x) f (f x) =
      (∑ j ∈ V, c x j * dist (f x) (f j) ^ 2) +
      (∑ j ∈ V, c j x * dist (f j) (f x) ^ 2) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [dist_comm (f x),condW,add_mul]
  rw [hr,pairCost,dist_self]
  ring

theorem pair_step (hx : x ∉ V) (h : Valid (insert x V) c) (f : Point d → Point e) :
    pairCost (insert x V) c f = pairCost V (dropW V c x) f +
      (∑ i ∈ V, condW c x i) * dist (hub V (condW c x) f) (f x) ^ 2 := by
  rw [pair_split hx,center_shift h.arm,← star_mesh h.arm]
  simp only [pairCost,dropW,add_mul,sum_add_distrib,add_assoc]

theorem pair_lift (hx : x ∉ V) (h : Valid (insert x V) c) (f : Point d → Point e) :
    ∃ g : Point d → Point e, (∀ i ∈ V, g i = f i) ∧
      pairCost (insert x V) c g = pairCost V (dropW V c x) f := by
  let g (i : Point d) := if i = x then hub V (condW c x) f else f i
  have hg (i : Point d) (hi : i ∈ V) : g i = f i :=
    if_neg (show i ≠ x by rintro rfl; contradiction)
  have hz : hub V (condW c x) g = g x := by
    have hu : g x = hub V (condW c x) f := if_pos rfl
    rw [hu,hub,hub]
    congr 1
    exact sum_congr rfl fun i hi => by rw [hg _ hi]
  refine ⟨g,hg,?_⟩
  rw [pair_step hx h,pair_congr _ hg,hz,dist_self]
  ring

#print axioms pair_step
#print axioms pair_lift
end NP
