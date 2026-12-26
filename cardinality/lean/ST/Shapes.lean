import ST.Graft

/-! Two-terminal and three-terminal seeds, simultaneous doubling, and
the optimal tree on one more leaf. The distinguished leaf is explicit. -/
noncomputable section
open scoped Classical
open Finset CG.Tree
namespace ST
variable {ι : Type*}

def twoKids (i : ι) : CG.Tree (ι × Bool) := fork (leaf (i,true)) (leaf (i,false))
def oneSplit (i j : ι) : CG.Tree (Option ι) :=
  if j = i then fork (leaf (some j)) (leaf none) else leaf (some j)

def tri : CG.Tree (Option Bool) := fork (leaf (some true)) (leaf (some false))

theorem full_two : Full (leaf false) (leaf true) := by
  constructor
  · ext i; cases i <;> simp
  · simp

theorem full_three : Full (leaf none) tri := by
  constructor
  · ext i; cases i with
    | none => simp
    | some j => cases j <;> simp [tri]
  · simp [tri]

variable [Fintype ι] {u v : CG.Tree ι}

theorem Full.double (h : Full u v) : Full (graft twoKids u) (graft twoKids v) := by
  apply h.extend
  · rintro ⟨i,b⟩
    exact ⟨i,by cases b <;> simp [twoKids]⟩
  · simp [twoKids,Fintype.card_prod]

theorem Full.split (h : Full u v) (i : ι) : Full (graft (oneSplit i) u) (graft (oneSplit i) v) := by
  apply h.extend
  · intro j
    cases j with
    | none => exact ⟨i,by simp [oneSplit]⟩
    | some j => exact ⟨j,by by_cases h : j = i <;> simp [oneSplit,h]⟩
  · have e (j : ι) : (oneSplit i j).num = 1 + if j = i then 1 else 0 := by
      by_cases he : j = i <;> simp [oneSplit,he]
    simp [e,sum_add_distrib]

namespace Queue
open Multiset (replicate)

def mark {α : Type*} (i : α) (x y : ℝ) (j : α) := if j = i then y else x

def Marked (u v : CG.Tree ι) (i : ι) : Prop :=
  ∀ x y : ℝ, 0 < x → x/2 ≤ y → y ≤ x →
    Lower (y ::ₘ replicate (Fintype.card ι - 1) x) (value u v (mark i x y))

theorem marked_two : Marked (leaf false) (leaf true) false := by
  intro x y _ _ _
  simpa [value,top,mark,Fintype.card_bool] using two y x

theorem marked_three : Marked (leaf none) tri none := by
  intro x y hx hl hu
  have hy : 0 < y := by linarith
  have h := merge (S := y ::ₘ 0) hx hx Multiset.cons_ne_zero
    (by intro w hw; have : w = y := by simpa using hw
        subst w
        exact ⟨hy,hu,hu⟩) (two (step x x) y)
  rw [Multiset.cons_swap x y,Multiset.cons_swap x y,
    ← edge_scale,← pair_point hx hx,edge_comm] at h
  simpa [value,top,tri,mark,Fintype.card_option,Fintype.card_bool] using h

variable {i : ι}

theorem Marked.best (h : Marked u v i) : Best u v := by
  intro x hx
  have hi := h x x hx (by linarith) le_rfl
  have e : mark i x x = fun _ => x := by funext j; simp [mark]
  rw [e,← Multiset.replicate_succ,Nat.sub_add_cancel
    (Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩))] at hi
  exact hi

theorem Marked.double (h : Marked u v i) (hf : Full u v) :
    Marked (graft twoKids u) (graft twoKids v) (i,false) := by
  intro x y hx hl hu
  obtain ⟨hp,h₁,h₂⟩ := next_weight hx hl hu
  have hy := hp.trans_le hl
  have he (j : ι) :
      ev ((twoKids j).map (mark (i,false) x y)) =
        scale (if j = i then factor x y else factor x x)
          (point (mark i (x/2) (step x y) j)) := by
    by_cases he : j = i
    · subst j
      simpa [twoKids,mark] using pair_point hx hy
    · simpa [twoKids,mark,he,step_same hx] using pair_point hx hx
  have prod :
      (∏ j, if j = i then factor x y else factor x x) =
        factor x x ^ (Fintype.card ι - 1) * factor x y := by
    rw [← prod_erase_mul _ _ (mem_univ i),if_pos rfl]
    congr 1
    calc
      _ = ∏ _j ∈ univ.erase i, factor x x := prod_congr rfl fun j hj =>
        if_neg (mem_erase.mp hj).1
      _ = _ := by rw [prod_const,card_erase_of_mem (mem_univ _),card_univ]
  have hn := hf.card
  rw [substitute hf twoKids _ _ _ he,prod,Fintype.card_prod,Fintype.card_bool,
    show Fintype.card ι * 2 - 1 = 2*(Fintype.card ι-1)+1 by omega]
  exact round (by omega) hx hl hu (h _ _ hp h₁ h₂)

theorem Marked.split (h : Marked u v i) (hf : Full u v) :
    Best (graft (oneSplit i) u) (graft (oneSplit i) v) := by
  intro x hx
  have he (j : ι) :
      ev ((oneSplit i j).map (fun _ => x)) =
        scale (if j = i then factor x x else 1) (point (mark i x (x/2) j)) := by
    by_cases hj : j = i
    · subst j
      simpa [oneSplit,mark,step_same hx] using pair_point hx hx
    · simp [oneSplit,mark,hj]
  have hn := hf.card
  rw [substitute hf _ _ _ _ he,Fintype.card_option,
    show Fintype.card ι + 1 = (Fintype.card ι-1)+2 by omega]
  have prod : (∏ j : ι, if j = i then factor x x else 1) = factor x x := by simp
  rw [prod]
  exact split_one (by omega) hx (h _ _ hx le_rfl (by linarith))

end Queue
end ST
end
