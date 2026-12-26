import ST.Round
import CG.Gram

/-! Substituting a tree at each leaf. The scalar tree calculation and
the Gram form obey the very same substitution. -/
noncomputable section
open scoped Classical
open Finset CG.Tree
namespace ST
variable {ι κ : Type*}

structure Full [Fintype ι] (u v : CG.Tree ι) : Prop where
  all : u.tips ∪ v.tips = univ
  once : (fork u v).Unique

def graft (f : ι → CG.Tree κ) : CG.Tree ι → CG.Tree κ
  | leaf i => f i
  | fork u v => fork (graft f u) (graft f v)

namespace Graft

theorem mem (f : ι → CG.Tree κ) (u : CG.Tree ι) (j : κ) :
    j ∈ (graft f u).tips ↔ ∃ i ∈ u.tips, j ∈ (f i).tips := by
  induction u with
  | leaf i => simp [graft]
  | fork u v hu hv =>
    simp only [graft,tips,mem_union,hu,hv,or_and_right,exists_or]

theorem count (f : ι → CG.Tree κ) {t : CG.Tree ι} (ht : t.Unique) :
    (graft f t).num = ∑ i ∈ t.tips, (f i).num := by
  induction t with
  | leaf i => simp [graft]
  | fork u v hu hv =>
    rw [graft,num,hu ht.1,hv ht.2.1,tips,sum_union ht.2.2]

theorem avg (f : ι → CG.Tree κ) (t : CG.Tree ι) (a : κ → ℝ) :
    (graft f t).mean a = t.mean (fun i => (f i).mean a) := by
  induction t <;> simp_all only [graft,mean]

theorem internal (f : ι → CG.Tree κ) {t : CG.Tree ι} (ht : t.Unique) (a b : κ → ℝ) :
    (graft f t).phi a b =
      t.phi (fun i => (f i).mean a) (fun i => (f i).mean b) +
      ∑ i ∈ t.tips, (f i).phi a b := by
  induction t with
  | leaf i => simp [graft]
  | fork u v hu hv =>
    rw [graft,phi,hu ht.1,hv ht.2.1,phi,tips,sum_union ht.2.2]
    simp only [avg]
    ring

open Queue

theorem message (f : ι → CG.Tree κ) (a : κ → ℝ) (s b : ι → ℝ)
    (h : ∀ i, ev ((f i).map a) = scale (s i) (point (b i)))
    {t : CG.Tree ι} (ht : t.Unique) :
    ev ((graft f t).map a) = scale (∏ i ∈ t.tips, s i) (ev (t.map b)) := by
  induction t with
  | leaf i => simp [graft,h]
  | fork u v hu hv =>
    rw [graft,CG.Tree.map,ev,hu ht.1,hv ht.2.1,pair_scale,tips,prod_union ht.2.2,CG.Tree.map,ev]

end Graft

variable [Fintype ι] {u v : CG.Tree ι}

theorem Full.size (h : Full u v) : u.num + v.num = Fintype.card ι := by
  have he := unique_iff.mp h.once
  rw [tips,h.all,card_univ,num] at he
  exact he.symm

theorem Full.card (h : Full u v) : 2 ≤ Fintype.card ι := by
  have hp := u.num_pos
  have hq := v.num_pos
  rw [← h.size]
  omega

theorem Full.extend [Fintype κ] (h : Full u v) (f : ι → CG.Tree κ)
    (hc : ∀ j, ∃ i, j ∈ (f i).tips) (hn : ∑ i, (f i).num = Fintype.card κ) :
    Full (graft f u) (graft f v) := by
  have hall : (graft f (fork u v)).tips = univ := by
    ext j
    rw [Graft.mem,tips,h.all]
    simp only [mem_univ,true_and,iff_true]
    exact hc j
  refine ⟨hall,unique_iff.mpr ?_⟩
  change (graft f (fork u v)).tips.card = (graft f (fork u v)).num
  rw [hall,card_univ,Graft.count f h.once,tips,h.all,hn]

theorem Full.form (h : Full u v) (f : ι → CG.Tree κ) (a b : κ → ℝ) :
    CG.Tree.Q (graft f u) (graft f v) a b =
      CG.Tree.Q u v (fun i => (f i).mean a) (fun i => (f i).mean b) +
        ∑ i, (f i).phi a b := by
  unfold CG.Tree.Q
  rw [Graft.internal f h.once.1,Graft.internal f h.once.2.1,
    ← h.all,sum_union h.once.2.2]
  simp only [Graft.avg]
  ring

namespace Queue

def value {ι : Type*} (a b : CG.Tree ι) (x : ι → ℝ) := top (a.map x) (b.map x)

theorem substitute (h : Full u v) (f : ι → CG.Tree κ) (a : κ → ℝ) (s b : ι → ℝ)
    (he : ∀ i, ev ((f i).map a) = scale (s i) (point (b i))) :
    value (graft f u) (graft f v) a = (∏ i, s i) * value u v b := by
  unfold value top
  rw [Graft.message f a s b he h.once.1,Graft.message f a s b he h.once.2.1,
    ← h.all,prod_union h.once.2.2,edge_scale,edge_comm,edge_scale,edge_comm,mul_assoc]

omit [Fintype ι] in
theorem same_bag (t : CG.Tree ι) (x : ℝ) :
    bag (t.map (fun _ => x)) = Multiset.replicate t.num x := by
  induction t with
  | leaf i => rfl
  | fork u v hu hv => rw [CG.Tree.map,bag,hu,hv,num,Multiset.replicate_add]

/-- An optimal shape against all trees at every constant positive weight. -/
def Best (a b : CG.Tree ι) : Prop :=
  ∀ x : ℝ, 0 < x → Lower (Multiset.replicate (Fintype.card ι) x)
    (value a b (fun _ => x))

theorem Best.compare {α : Type*} [Fintype α] {a b : CG.Tree α} (h : Best u v)
    (ha : Full a b) (hc : Fintype.card α = Fintype.card ι) {x : ℝ} (hx : 0 < x) :
    value u v (fun _ => x) ≤ value a b (fun _ => x) := by
  apply h x hx
  rw [same_bag,same_bag,← Multiset.replicate_add,ha.size,hc]

end Queue
end ST
end
