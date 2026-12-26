import NP.Transport

/-! Lipschitz estimates on labelled configurations. Repeated labels cost zero. -/
noncomputable section
open scoped Classical NNReal
open Finset CG CG.Net.K ST
namespace NP
variable {d : ℕ} {P Q : Finset (Point d)} {x y : Point d}
  {ι : Type} [Fintype ι] {r : ℝ}

theorem add_M (hx : x ∈ P) (y : Point d) : M (insert y P) ≤ M P + dist x y := by
  obtain ⟨A,hA⟩ := exists_mst P
  obtain ⟨hi,hc,he⟩ := hA.opt ⟨x,hx⟩
  obtain ⟨hc',hh⟩ := ST.attach hc hx y
  have ha : Internal (insert y P) (A ∪ {(y,x)}) := by
    intro e h
    rcases mem_union.mp h with h|h
    · exact ⟨mem_insert_of_mem (hi e h).1,mem_insert_of_mem (hi e h).2⟩
    rw [mem_singleton.mp h]
    exact ⟨mem_insert_self _ _,mem_insert_of_mem hx⟩
  rw [he,dist_comm y x] at hh
  exact (M_le ha hc').trans hh

theorem extend_M (hp : P ⊆ Q) (h : ∀ x ∈ Q, ∃ y ∈ P, dist y x ≤ r) :
    M Q ≤ M P + (Q.card:ℝ)*r := by
  suffices ht : M (Q ∪ P) ≤ M P + (Q.card:ℝ)*r by
    rwa [union_eq_left.mpr hp] at ht
  clear hp
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    obtain ⟨y,hy,he⟩ := h x (mem_insert_self _ _)
    have hs := ih fun i hi => h i (mem_insert_of_mem hi)
    have hm := add_M (mem_union_right s hy) x
    rw [insert_union,card_insert_of_not_mem hx]
    push_cast
    linarith only [hm,he,hs]

def pts (p : ι → Point d) := univ.image p

theorem mem_pts (p : ι → Point d) (i : ι) : p i ∈ pts p :=
  mem_image_of_mem p (mem_univ _)

theorem pts_card (p : ι → Point d) : (pts p).card ≤ Fintype.card ι :=
  card_image_le.trans_eq card_univ

theorem pts_exact {p : ι → Point d} (hi : Function.Injective p) :
    (pts p).card = Fintype.card ι := by rw [pts,card_image_of_injective _ hi,card_univ]

theorem move_M [Nonempty ι] (p q : ι → Point d) :
    M (pts p) ≤ M (pts q) + (4*(Fintype.card ι:ℝ)) * dist p q := by
  let f (x : Point d) := if h : ∃ i, q i = x then p h.choose else 0
  have ha (x : Point d) (hx : x ∈ pts q) : f x ∈ pts p ∧ dist (f x) x ≤ dist p q := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have h : ∃ j, q j = q i := ⟨i,rfl⟩
    rw [show f (q i) = _ from dif_pos h]
    exact ⟨mem_pts p _,by simpa only [h.choose_spec] using dist_le_pi_dist p q h.choose⟩
  have hp : (pts q).Nonempty := ⟨_,mem_pts q (Classical.arbitrary ι)⟩
  have he := close_mst f hp (fun _ h => (ha _ h).2)
  have hs : (pts q).image f ⊆ pts p := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (ha y hy).1
  have h : ∀ x ∈ pts p, ∃ y ∈ (pts q).image f, dist y x ≤ 2*dist p q := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine ⟨_,mem_image_of_mem f (mem_pts q i),?_⟩
    linarith only [dist_triangle (f (q i)) (q i) (p i),dist_comm (q i) (p i),
      (ha _ (mem_pts q i)).2,dist_le_pi_dist p q i]
  have hm (u : ι → Point d) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pts_card u)) (dist_nonneg (x := p) (y := q))
  linarith only [extend_M hs h,he,hm p,hm q,dist_nonneg (x := p) (y := q)]

theorem move_S (p q : ι → Point d) :
    S (pts p) ≤ S (pts q) + (Fintype.card ι:ℝ) * dist p q := by
  apply sub_le_iff_le_add.mp
  apply le_S
  intro A hA
  have h : Linked A q := fun i j => hA _ (mem_pts q i) _ (mem_pts q j)
  obtain ⟨B,hB,he⟩ := attach_links h p (r := dist p q)
    fun i => by rw [dist_comm]; exact dist_le_pi_dist p q i
  have hc : Connects (pts p) B := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hB i j
  exact sub_le_iff_le_add.mpr ((S_le hc).trans he)

theorem continuous_M [Nonempty ι] : Continuous (fun p : ι → Point d => M (pts p)) := by
  apply LipschitzWith.continuous (K := (4:ℝ≥0)*Fintype.card ι)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq,abs_le]
  push_cast
  constructor <;> linarith only [move_M p q,move_M q p,
    congrArg (fun r : ℝ => 4*(Fintype.card ι:ℝ)*r) (dist_comm p q)]

theorem continuous_S : Continuous (fun p : ι → Point d => S (pts p)) := by
  apply LipschitzWith.continuous (K := (Fintype.card ι:ℝ≥0))
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq,abs_le]
  push_cast
  constructor <;> linarith only [move_S p q,move_S q p,
    congrArg (fun r : ℝ => (Fintype.card ι:ℝ)*r) (dist_comm p q)]

#print axioms continuous_M
#print axioms continuous_S
end NP
end
