import ST

/-! Elementary metric estimates for finite networks, including collisions. -/
noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d e : ℕ} {P Q : Finset (Point d)} {Y : Finset (Point e)}
  {r : ℝ} {x y : Point d}

theorem map_network (f : Point d → Point e) {T : Finset (Edge d)}
    (hc : Connects P T) :
    Connects (P.image f) (T.image (Prod.map f f)) := by
  apply spans_iff_conn.mp
  intro a ha b hb
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  apply (spans_iff_conn.mpr hc p hp q hq).lift f
  intro i hi
  exact direct (f := id) (mem_image_of_mem (Prod.map f f) hi)

theorem map_mst (f : Point d → Point e) (hp : P.Nonempty)
    (hd : ∀ x ∈ P, ∀ y ∈ P, dist (f x) (f y) ≤ dist x y + r) :
    M (P.image f) ≤ M P + ((P.card:ℝ) - 1)*r := by
  obtain ⟨T,hT⟩ := exists_mst P
  obtain ⟨hi,hc,he⟩ := hT.opt hp
  have ht := hT.1.card (full_spans _) hp
  have hn : (T.card:ℝ) + 1 = P.card := by exact_mod_cast ht
  have ha : Internal (P.image f) (T.image (Prod.map f f)) := by
    intro a h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact ⟨mem_image_of_mem _ (hi b hb).1,mem_image_of_mem _ (hi b hb).2⟩
  apply (M_le ha (map_network f hc)).trans
  unfold cost
  apply (sum_image_le_of_nonneg (fun _ _ => dist_nonneg)).trans
  calc
    _ ≤ ∑ a ∈ T, (dist a.1 a.2 + r) :=
      sum_le_sum fun a h => hd _ (hi a h).1 _ (hi a h).2
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← he,← hn,add_sub_cancel_right]
      rfl

theorem close_mst (f : Point d → Point d) (hp : P.Nonempty)
    (hf : ∀ x ∈ P, dist (f x) x ≤ r) :
    M (P.image f) ≤ M P + ((P.card:ℝ)-1)*(2*r) := by
  apply map_mst _ hp
  intro a ha b hb
  linarith only [dist_triangle (f a) a (f b),dist_triangle a b (f b),
    hf a ha,hf b hb,dist_comm (f b) b]

theorem append_S (hx : x ∈ P) (y : Point d) : S (insert y P) ≤ S P + dist y x := by
  apply sub_le_iff_le_add.mp
  apply le_S
  intro T hT
  obtain ⟨hc,he⟩ := ST.attach hT hx y
  exact sub_le_iff_le_add.mpr ((S_le hc).trans he)

theorem append_M (hx : x ∈ P) (hy : y ∉ P) :
    M P ≤ M (insert y P) + (P.card:ℝ)*(2*dist y x) := by
  let f (z : Point d) := if z = y then x else z
  have h : (insert y P).image f = P := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      rcases mem_insert.mp ha with rfl|ht
      · simpa [f] using hx
      · have hn : a ≠ y := by rintro rfl; contradiction
        simpa [f,hn] using ht
    intro hz
    have hn : z ≠ y := by rintro rfl; contradiction
    exact mem_image.mpr ⟨z,mem_insert_of_mem hz,by simp [f,hn]⟩
  have hc : ∀ z ∈ insert y P, dist (f z) z ≤ dist y x := by
    intro z _
    by_cases he : z = y
    · simp [f,he,dist_comm]
    simp [f,he,dist_nonneg]
  simpa only [h,card_insert_of_not_mem hy,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    using close_mst f (insert_nonempty _ _) hc

theorem fresh (P : Finset (Point d)) (h : x ≠ y) (hr : 0 < r) :
    ∃ z ∉ P, dist z x < r := by
  have hd := dist_pos.mpr h
  let L := univ.image (fun i : ↥P => dist (i : Point d) x)
  have hi := Set.Ioo_infinite (show (0:ℝ) < min r (dist x y) from lt_min hr hd)
  have hn : ¬ Set.Ioo 0 (min r (dist x y)) ⊆ (↑L : Set ℝ) :=
    fun hs => hi (L.finite_toSet.subset hs)
  obtain ⟨a,ha,hl⟩ := Set.not_subset.mp hn
  obtain ⟨ha₀,ha'⟩ := ha
  obtain ⟨har,hax⟩ := lt_min_iff.mp ha'
  have hu : a / dist x y < 1 := (div_lt_one hd).mpr hax
  obtain ⟨z,hz,_⟩ := exists_dist_eq x y (sub_nonneg.mpr hu.le)
    (show 0 ≤ a / dist x y by positivity) (by ring)
  rw [div_mul_cancel₀ _ hd.ne',dist_comm] at hz
  refine ⟨z,?_,hz.trans_lt har⟩
  intro hm
  exact hl (mem_image.mpr ⟨⟨z,hm⟩,mem_univ _,hz⟩)

#print axioms append_M
#print axioms fresh
end NP
end
