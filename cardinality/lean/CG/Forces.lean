import CG.Root

/-! Represent the full Gram form by forces in a single Euclidean space
indexed by the original terminals. All subsequent partitions will
combine these same vectors. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace CG
open Tree
variable {α ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def vec [Fintype ι] (x : ι → ℝ) : EuclideanSpace ℝ ι := (WithLp.equiv 2 _).symm x

@[simp] theorem vec_apply [Fintype ι] (x : ι → ℝ) (i : ι) : vec x i = x i := rfl

theorem euclidean_inner [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x,y⟫ = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by rw [RCLike.inner_apply]; simp [mul_comm]

theorem inner_weighted (s : Finset ι) (F : ι → H) (f g : ι → ℝ) :
    ⟪∑ i ∈ s, f i • F i, ∑ j ∈ s, g j • F j⟫ =
      ∑ i ∈ s, f i * ∑ j ∈ s, g j * ⟪F i,F j⟫ := by
  rw [sum_inner]
  simp only [real_inner_smul_left]
  simp only [inner_sum,real_inner_smul_right]

theorem Tree.Q_congr_left {u v : Tree α} {f f' : α → ℝ}
    (hf : ∀ i ∈ u.tips ∪ v.tips, f i = f' i) (g : α → ℝ) :
    Q u v f g = Q u v f' g := by
  rw [Q_sum (univ : Finset Unit) (fun _ => 1) (fun _ => f')
    (fun x hx => by simp [hf x hx])]
  simp

theorem Tree.Q_congr {u v : Tree α} {f g f' g' : α → ℝ}
    (hf : ∀ i ∈ u.tips ∪ v.tips, f i = f' i)
    (hg : ∀ i ∈ u.tips ∪ v.tips, g i = g' i) :
    Q u v f g = Q u v f' g' := by
  rw [Q_congr_left hf,Q_sym,Q_congr_left hg,Q_sym]

structure Fits (P : Finset α) (u v : Tree α) (F : α → H) : Prop where
  full : u.tips ∪ v.tips = P
  eval : ∀ f g : α → ℝ,
    ⟪∑ i ∈ P, f i • F i, ∑ j ∈ P, g j • F j⟫ = Q u v f g

theorem full_map {P : Finset α} {u v : Tree α} (h : u.tips ∪ v.tips = P)
    [Fintype ι] {l : α → ι} (hl : ∀ i, ∃ x ∈ P, l x = i) :
    (u.map l).tips ∪ (v.map l).tips = univ := by
  rw [tips_map,tips_map,← image_union,h]
  ext i
  exact iff_of_true (mem_image.mpr (hl i)) (mem_univ _)

theorem forces {P : Finset α} {u v : Tree α} (h : u.tips ∪ v.tips = P)
    (hp : P.Nonempty) : ∃ F : α → EuclideanSpace ℝ ↥P, Fits P u v F := by
  obtain ⟨r,hr⟩ := hp
  let l (x : α) : ↥P := if hx : x ∈ P then ⟨x,hx⟩ else ⟨r,hr⟩
  have hl (x : α) (hx : x ∈ P) : l x = ⟨x,hx⟩ := dif_pos hx
  have hall := full_map h (l := l) (fun i => ⟨i.val,i.property,hl i.val i.property⟩)
  obtain ⟨B,_,hs⟩ := (gram_lap hall).root
  let F := fun x : α => vec (B (l x))
  have he (i : ↥P) : F i.val = vec (B i) := by unfold F; rw [hl _ i.property]
  refine ⟨F,h,fun f g => ?_⟩
  have hint (i j : ↥P) : ⟪F i.val,F j.val⟫ = gram (u.map l) (v.map l) i j := by
    rw [he,he,euclidean_inner]
    exact hs i j
  calc
    _ = Q (u.map l) (v.map l) (fun i => f i.val) (fun i => g i.val) := by
      rw [← sum_coe_sort P (fun x => f x • F x),← sum_coe_sort P (fun x => g x • F x),
        inner_weighted univ (fun i : ↥P => F i.val) (fun i => f i.val) (fun i => g i.val),
        Q_expand]
      simp only [hint]
    _ = _ := by
      rw [Q_map]
      apply Q_congr
      · intro i hi; rw [hl _ (h ▸ hi)]
      · intro i hi; rw [hl _ (h ▸ hi)]

end CG
