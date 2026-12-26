import NP.Steps

noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

variable {r : ℝ} {i j : ↥P}

def ballC (r : ℝ) (i : ↥P) : {s : Set ↥P // s.Nonempty} :=
  ⟨{j | j = i ∨ beta P i j < r},i,Or.inl rfl⟩

def lab (r : ℝ) (i : ↥P) : ↥P := (ballC r i).2.some

theorem ball_mem (hr : 0 < r) (i j : ↥P) :
    j ∈ (ballC r i).1 ↔ beta P i j < r := by
  refine ⟨?_,Or.inr⟩
  rintro (rfl|h)
  · rwa [beta_self j.2]
  exact h

theorem lab_close (hr : 0 < r) (i : ↥P) : beta P i (lab r i) < r :=
  (ball_mem hr _ _).mp (ballC r i).2.some_mem

theorem lab_eq (hr : 0 < r) : lab r i = lab r j ↔ beta P i j < r := by
  constructor
  · intro he
    have h := lab_close hr i
    rw [he] at h
    refine (beta_tri i.2 (lab r j).2 j.2).trans_lt (max_lt h ?_)
    rw [beta_comm (lab r j).2 j.2]
    exact lab_close hr j
  intro hl
  have he : ballC r i = ballC r j := by
    apply Subtype.ext
    ext u
    rw [ball_mem hr,ball_mem hr]
    have hl' : beta P j i < r := (beta_comm j.2 i.2).trans_lt hl
    exact ⟨fun h => (beta_tri j.2 i.2 u.2).trans_lt (max_lt hl' h),
      fun h => (beta_tri i.2 j.2 u.2).trans_lt (max_lt hl h)⟩
  exact congrArg (fun s : {s : Set ↥P // s.Nonempty} => s.2.some) he

def component (r : ℝ) (i : ↥P) : EuclideanSpace ℝ ↥P :=
  Real.sqrt (stepSq (radii P) r) • axis (lab r i)

theorem component_sq (hr : r ∈ radii P) (i j : ↥P) :
    dist (component r i) (component r j) ^ 2 =
      if r ≤ beta P i j then stepSq (radii P) r else 0 := by
  rcases (radii_nonneg hr).eq_or_lt with he|h
  · subst r
    simp [component,step_zero]
  by_cases hl : r ≤ beta P i j
  · have hn := mt (lab_eq (i := i) (j := j) h).mp (not_lt.mpr hl)
    rw [if_pos hl,component,component,scale_dist (Real.sqrt_nonneg _),axis_dist hn,
      mul_one,Real.sq_sqrt (step_pos _ h).le]
  rw [if_neg hl,component,component,(lab_eq (i := i) (j := j) h).mpr (not_le.mp hl),
    dist_self,zero_pow (by decide : (2:ℕ) ≠ 0)]

theorem isolated_level (hp : 2 ≤ P.card) :
    ∃ r ∈ radii P, 0 < r ∧ ∀ i : ↥P, lab r i = i := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hp
  let A := (radii P).filter (0 < ·)
  have ha : A.Nonempty := ⟨_,mem_filter.mpr ⟨(beta_spec hx hy).1,beta_pos hx hy hne⟩⟩
  let r := A.min' ha
  obtain ⟨hm,hr⟩ := mem_filter.mp (show r ∈ A from min'_mem _ ha)
  refine ⟨r,hm,hr,?_⟩
  intro i
  by_contra hne'
  have hn : (i : Point d) ≠ (lab r i : Point d) := fun he => hne' (Subtype.ext he.symm)
  have hu : beta P i (lab r i) ∈ A :=
    mem_filter.mpr ⟨(beta_spec i.2 (lab r i).2).1,beta_pos i.2 (lab r i).2 hn⟩
  exact (not_lt.mpr (min'_le A _ hu)) (lab_close hr i)

#print axioms component_sq
#print axioms isolated_level
end NP
