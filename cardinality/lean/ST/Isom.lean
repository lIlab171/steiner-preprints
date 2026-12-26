import ST.Greedy
import ST.Graft

/-! Shape equivalence via explicit local moves. R permits exactly
interchanges of children. U additionally permits changing the cut edge
and reversing its orientation. The moves do not change any leaf label. -/
noncomputable section
open scoped Classical
open CG.Tree

namespace ST.Shape
variable {ι κ : Type} {a b c d e f : CG.Tree ι}

inductive R : CG.Tree ι → CG.Tree ι → Prop
  | refl (a) : R a a
  | swap (a b) : R (fork a b) (fork b a)
  | pair {a b c d} (h : R a c) (g : R b d) : R (fork a b) (fork c d)
  | trans {a b c} (h : R a b) (g : R b c) : R a c

inductive U : CG.Tree ι → CG.Tree ι → CG.Tree ι → CG.Tree ι → Prop
  | branches {a b c d} (h : R a c) (g : R b d) : U a b c d
  | flip (a b) : U a b b a
  | slide (a b c) : U (fork a b) c a (fork b c)
  | symm {a b c d} (h : U a b c d) : U c d a b
  | trans {a b c d e f} (h : U a b c d) (g : U c d e f) : U a b e f

theorem R.subst (h : R a b) (k : ι → CG.Tree κ) : R (graft k a) (graft k b) := by
  induction h with
  | refl => exact .refl _
  | swap => exact .swap _ _
  | pair _ _ ih jh => exact .pair ih jh
  | trans _ _ ih jh => exact .trans ih jh

theorem U.subst (h : U a b c d) (k : ι → CG.Tree κ) :
    U (graft k a) (graft k b) (graft k c) (graft k d) := by
  induction h with
  | branches h g => exact .branches (h.subst k) (g.subst k)
  | flip => exact .flip _ _
  | slide => exact .slide _ _ _
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

open Queue

theorem R.message (h : R a b) (k : ι → ℝ) : ev (a.map k) = ev (b.map k) := by
  induction h with
  | refl => rfl
  | swap => exact pair_comm _ _
  | pair _ _ ih jh => exact congrArg₂ Queue.pair ih jh
  | trans _ _ ih jh => exact ih.trans jh

theorem U.score (h : U a b c d) (k : ι → ℝ) : value a b k = value c d k := by
  induction h with
  | branches h g => exact congrArg₂ edge (h.message k) (g.message k)
  | flip => exact edge_comm _ _
  | slide => exact turn _ _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

/-- Forget labels, but retain each internal vertex and its two children. -/
def bare (a : CG.Tree ι) : CG.Tree Unit := a.map fun _ => ()

def Same {α β : Type} (a b : CG.Tree α) (c d : CG.Tree β) :=
  U (bare a) (bare b) (bare c) (bare d)

theorem bare_score (a b : CG.Tree ι) (x : ℝ) :
    value (bare a) (bare b) (fun _ => x) = value a b (fun _ => x) := by
  have e (t : CG.Tree ι) : (bare t).map (fun _ => x) = t.map (fun _ => x) := by
    induction t with
    | leaf => rfl
    | fork _ _ ih jh => exact congrArg₂ fork ih jh
  rw [value,e,e]
  rfl

theorem Same.score {c d : CG.Tree κ} (h : Same a b c d) (x : ℝ) :
    value a b (fun _ => x) = value c d (fun _ => x) := by
  rw [← bare_score,← bare_score c d]
  exact U.score h _

variable {p q r s : CG.Tree ℝ} {x z : ℝ}

theorem expose (q : CG.Tree ℝ) (h : x ∈ bag p) :
    ∃ t, bag p + bag q = x ::ₘ bag t ∧ U p q (leaf x) t := by
  induction p generalizing q with
  | leaf y =>
    have e : x = y := by simpa using h
    subst y
    exact ⟨q,by simp,.branches (.refl _) (.refl _)⟩
  | fork a b ha hb =>
    rcases Multiset.mem_add.mp h with hx | hx
    · obtain ⟨t,ht,he⟩ := ha (fork b q) hx
      exact ⟨t,by rw [bag,add_assoc,← ht,bag],(U.slide ..).trans he⟩
    · obtain ⟨t,ht,he⟩ := hb (fork a q) hx
      exact ⟨t,by rw [bag,add_comm (bag a),add_assoc,← ht,bag],
        (U.branches (.swap ..) (.refl _)).trans ((U.slide ..).trans he)⟩

theorem expose_top {S : Multiset ℝ} (h : bag p + bag q = x ::ₘ S) :
    ∃ t, bag t = S ∧ U p q (leaf x) t := by
  have hm : x ∈ bag p + bag q := by rw [h]; simp
  rcases Multiset.mem_add.mp hm with hx | hx
  · obtain ⟨t,ht,he⟩ := expose q hx
    exact ⟨t,(Multiset.cons_inj_right x).mp (ht.symm.trans h),he⟩
  · obtain ⟨t,ht,he⟩ := expose p hx
    rw [add_comm] at ht
    exact ⟨t,(Multiset.cons_inj_right x).mp (ht.symm.trans h),(U.flip ..).trans he⟩

theorem follow (h : z ∈ bag p) :
    ∃ L : Spine, bag p = z ::ₘ side L ∧ R p (chain L (leaf z)) := by
  induction p with
  | leaf y =>
    have e : z = y := by simpa using h
    subst y
    exact ⟨[],rfl,.refl _⟩
  | fork a b ha hb =>
    rcases Multiset.mem_add.mp h with hz | hz
    · obtain ⟨L,hl,he⟩ := ha hz
      refine ⟨b::L,?_,(R.swap ..).trans (.pair (.refl _) he)⟩
      rw [bag,add_comm,hl,Multiset.add_cons,side_cons]
    · obtain ⟨L,hl,he⟩ := hb hz
      refine ⟨a::L,?_,.pair (.refl _) he⟩
      rw [bag,hl,Multiset.add_cons,side_cons]

theorem across (L : Spine) (p q : CG.Tree ℝ) : U p (chain L q) q (chain L.reverse p) := by
  induction L generalizing p with
  | nil => exact .flip _ _
  | cons r L ih =>
    rw [List.reverse_cons,chain_append,chain_cons]
    exact (U.slide ..).symm.trans ((U.branches (.swap ..) (.refl _)).trans (ih (fork r p)))

theorem U.top (h : U p q r s) : Queue.top p q = Queue.top r s := by
  have e (t : CG.Tree ℝ) : t.map id = t := by
    induction t with
    | leaf => rfl
    | fork _ _ ih jh => exact congrArg₂ fork ih jh
  simpa only [value,e] using h.score id

end ST.Shape
end
