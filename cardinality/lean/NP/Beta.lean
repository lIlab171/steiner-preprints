import NP.Rigid

noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

def radii (P : Finset (Point d)) := (P ×ˢ P).image len

theorem radii_nonneg {r : ℝ} (hr : r ∈ radii P) : 0 ≤ r := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  exact dist_nonneg

theorem zero_radius (hp : P.Nonempty) : 0 ∈ radii P := by
  obtain ⟨i,hi⟩ := hp
  exact mem_image.mpr ⟨(i,i),mem_product.mpr ⟨hi,hi⟩,dist_self i⟩

def joined (P : Finset (Point d)) (x y : Point d) :=
  (radii P).filter (fun t => clusters P t x y)

def beta (P : Finset (Point d)) (x y : Point d) :=
  if h : (joined P x y).Nonempty then (joined P x y).min' h else 0

theorem direct_join (hx : x ∈ P) (hy : y ∈ P) : dist x y ∈ joined P x y := by
  have hm : (x,y) ∈ P ×ˢ P := mem_product.mpr ⟨hx,hy⟩
  have hl : dist x y ∈ radii P := mem_image.mpr ⟨(x,y),hm,rfl⟩
  have hj : clusters P (dist x y) x y :=
    direct (f := id) (i := (x,y)) (level_mem.mpr ⟨hm,le_rfl⟩)
  exact mem_filter.mpr ⟨hl,hj⟩

theorem beta_spec (hx : x ∈ P) (hy : y ∈ P) :
    beta P x y ∈ radii P ∧ clusters P (beta P x y) x y := by
  suffices h : beta P x y ∈ joined P x y from mem_filter.mp h
  change beta P x y ∈ joined P x y
  rw [beta,dif_pos (show (joined P x y).Nonempty from ⟨_,direct_join hx hy⟩)]
  exact min'_mem _ _

theorem beta_nonneg (P : Finset (Point d)) (x y : Point d) : 0 ≤ beta P x y := by
  unfold beta
  split
  · exact radii_nonneg (mem_filter.mp (min'_mem _ _)).1
  exact le_rfl

theorem beta_min {t : ℝ} (ht : t ∈ joined P x y) : beta P x y ≤ t := by
  rw [beta,dif_pos (show (joined P x y).Nonempty from ⟨_,ht⟩)]
  exact min'_le _ _ ht

theorem beta_le (hx : x ∈ P) (hy : y ∈ P) : beta P x y ≤ dist x y :=
  beta_min (direct_join hx hy)

theorem beta_self (hx : x ∈ P) : beta P x x = 0 :=
  le_antisymm ((beta_le hx hx).trans_eq (dist_self _)) (beta_nonneg _ _ _)

theorem beta_conn (hx : x ∈ P) (hy : y ∈ P) {t : ℝ} (ht : beta P x y ≤ t) :
    clusters P t x y :=
  J.mono (beta_spec hx hy).2 (fun _ ha => level_mem.mpr
    ⟨(level_mem.mp ha).1,(level_mem.mp ha).2.trans ht⟩)

theorem beta_comm (hx : x ∈ P) (hy : y ∈ P) : beta P x y = beta P y x := by
  apply le_antisymm
  · exact beta_min (mem_filter.mpr ⟨(beta_spec hy hx).1,J.symm (beta_spec hy hx).2⟩)
  exact beta_min (mem_filter.mpr ⟨(beta_spec hx hy).1,J.symm (beta_spec hx hy).2⟩)

theorem beta_tri (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) :
    beta P x z ≤ max (beta P x y) (beta P y z) := by
  apply beta_min
  apply mem_filter.mpr
  refine ⟨?_,J.trans (beta_conn hx hy (le_max_left _ _)) (beta_conn hy hz (le_max_right _ _))⟩
  rcases max_choice (beta P x y) (beta P y z) with h|h <;> rw [h]
  · exact (beta_spec hx hy).1
  exact (beta_spec hy hz).1

theorem beta_pos (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) : 0 < beta P x y := by
  by_contra! h
  have hJ : J id (level (P ×ˢ P) len 0) x y := beta_conn hx hy h
  apply hne
  refine (hJ (fun a => x = a) ?_).mp rfl
  intro i hi
  have he : i.1 = i.2 := dist_le_zero.mp (level_mem.mp hi).2
  simp only [id, he]

def bw (P : Finset (Point d)) (i : Edge d) := beta P i.1 i.2

theorem beta_same (P : Finset (Point d)) (t : ℝ) :
    Same id (level (P ×ˢ P) len t) (level (P ×ˢ P) (bw P) t) := by
  apply same_of_replace
  · intro i hi
    obtain ⟨he,hl⟩ := level_mem.mp hi
    obtain ⟨ha,hb⟩ := mem_product.mp he
    exact level_mem.mpr ⟨he,(beta_le ha hb).trans hl⟩
  intro i hi
  obtain ⟨he,hl⟩ := level_mem.mp hi
  obtain ⟨ha,hb⟩ := mem_product.mp he
  exact beta_conn ha hb hl

#print axioms beta_tri
#print axioms beta_same
end NP
