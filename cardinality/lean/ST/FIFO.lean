import ST.Graft

/-!
The actual first-in first-out rule for **all** cardinalities. At every
stage the queue is decreasing in response and contained in [m/2,m].
After removing the front two entries x ≥ y, take the next m to be y.
This proves the ordering independently of any tie-breaking convention.
-/
noncomputable section
open scoped Classical
open CG.Tree
namespace ST.Queue

def Ordered (l : List ℝ) : Prop :=
  l.Pairwise (· ≥ ·) ∧ ∃ m : ℝ, 0 < m ∧ ∀ a ∈ l, m/2 ≤ a ∧ a ≤ m

theorem start (n : ℕ) {x : ℝ} (hx : 0 < x) : Ordered (List.replicate n x) := by
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),x,hx,?_⟩
  intro a ha
  rw [(List.mem_replicate.mp ha).2]
  exact ⟨by linarith,le_rfl⟩

theorem advance {x y : ℝ} {l : List ℝ} (ho : Ordered (x :: y :: l)) :
    0 < x ∧ 0 < y ∧ (∀ a ∈ l, 0 < a ∧ a ≤ x ∧ a ≤ y) ∧ Ordered (l ++ [step x y]) := by
  obtain ⟨h,m,hm,hb⟩ := ho
  obtain ⟨hx,h'⟩ := List.pairwise_cons.mp h
  obtain ⟨hy,hl⟩ := List.pairwise_cons.mp h'
  have hyx : y ≤ x := hx _ (List.mem_cons_self)
  have hxm := hb x (by simp)
  have hym := hb y (by simp)
  have hw (a : ℝ) (ha : a ∈ l) : m/2 ≤ a ∧ a ≤ y :=
    ⟨(hb a (by simp [ha])).1,hy a ha⟩
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  have hu := step_mono px py hxm.2 hym.2
  have hd := step_mono py py hyx (le_refl y)
  rw [step_same hm] at hu
  rw [step_same py] at hd
  refine ⟨px,py,fun a ha => ⟨by linarith [(hw a ha).1],(hy a ha).trans hyx,hy a ha⟩,
    List.pairwise_append.mpr ⟨hl,by simp,?_⟩,y,py,?_⟩
  · intro a ha b h
    rw [List.mem_singleton.mp h]
    exact hu.trans (hw a ha).1
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact ⟨by linarith [(hw a h).1],hy a h⟩
    rw [List.mem_singleton.mp h]
    exact ⟨hd,by linarith⟩

variable {ι : Type} {x : ℝ}
@[simp] def response (x : ℝ) : CG.Tree ι → ℝ
  | leaf _ => x
  | fork u v => step (response x u) (response x v)

@[simp] def weight (x : ℝ) : CG.Tree ι → ℝ
  | leaf _ => 1
  | fork u v => weight x u * weight x v * factor (response x u) (response x v)

theorem response_pos (hx : 0 < x) (u : CG.Tree ι) : 0 < response x u := by
  induction u with
  | leaf _ => exact hx
  | fork _ _ h g => exact step_pos h g

theorem readout (hx : 0 < x) (u : CG.Tree ι) :
    ev (u.map (fun _ => x)) = scale (weight x u) (point (response x u)) := by
  induction u with
  | leaf i => simp
  | fork u v hu hv =>
    rw [CG.Tree.map,ev,hu,hv,pair_scale,pair_point (response_pos hx _) (response_pos hx _),
      scale_scale,weight,response]

inductive Run : List (CG.Tree ι) → CG.Tree ι → CG.Tree ι → Prop
  | finish (a b) : Run [a,b] a b
  | pop {u v a b l} (hne : l ≠ []) (h : Run (l ++ [fork a b]) u v) : Run (a :: b :: l) u v

theorem run_exists (l : List (CG.Tree ι)) (hn : 2 ≤ l.length) : ∃ u v, Run l u v := by
  match l with
  | [] => simp at hn
  | [_] => simp at hn
  | [a,b] => exact ⟨_,_,.finish a b⟩
  | a :: b :: c :: l =>
    obtain ⟨u,v,h⟩ := run_exists ((c :: l) ++ [fork a b]) (by simp)
    exact ⟨u,v,.pop (by simp) h⟩
termination_by l.length
decreasing_by simp

variable {l : List (CG.Tree ι)} {u v : CG.Tree ι}

theorem Run.bound (hr : Run l u v) (hx : 0 < x) (ho : Ordered (l.map (response x))) :
    ∃ r : ℝ, Lower (l.map (response x)) r ∧
      value u v (fun _ => x) = (l.map (weight x)).prod * r := by
  induction hr with
  | finish a b =>
    refine ⟨_,two (response x a) (response x b),?_⟩
    rw [value,top,readout hx,readout hx,edge_scale,edge_comm,edge_scale,edge_comm]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  | @pop u v a b l hn hr ih =>
    obtain ⟨ha,hb,hg,hnxt⟩ := advance (x := response x a) (y := response x b)
      (l := l.map (response x)) ho
    obtain ⟨r,hl,he⟩ := ih (by simpa only [List.map_append,List.map_cons,List.map_nil,response])
    rw [List.map_append,← Multiset.coe_add,add_comm] at hl
    have hs : (↑(l.map (response x)) : Multiset ℝ) ≠ 0 := by simpa using hn
    refine ⟨_,merge ha hb hs hg hl,?_⟩
    rw [he,List.map_append,List.prod_append]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,weight]
    ring

end ST.Queue
end
