import CG.Sharp
import ST.Double

/-! Explicit networks. A recipe keeps the inner edges and, for each
terminal, the point to which its pendant edge will be attached. The
operator 'twice' runs the old recipe on the pair midpoints, moves
inwards by exactly 1/(2√3) at unit side and joins both children. -/

noncomputable section
open scoped Classical
open Finset CG CG.Pairing
namespace ST

def appendEdges {ι : Type} [Fintype ι] {d : ℕ} (E : Finset (Edge d))
    (p q : ι → Point d) : Finset (Edge d) :=
  E ∪ univ.image (fun i => (p i,q i))

theorem appended {ι : Type} [Fintype ι] {d : ℕ} {E : Finset (Edge d)}
    {p : ι → Point d} (h : Linked E p) {q : ι → Point d} {r : ℝ}
    (hr : ∀ i, dist (p i) (q i) = r) :
    Linked (appendEdges E p q) q ∧ cost (appendEdges E p q) ≤ cost E + Fintype.card ι*r := by
  let f := fun i => (p i,q i)
  have hd : cost (univ.image f) ≤ Fintype.card ι * r := by
    calc
      cost (univ.image f) ≤ ∑ i, dist (p i) (q i) :=
        sum_image_le_of_nonneg (f := fun e : Edge d => dist e.1 e.2) (fun _ _ => dist_nonneg)
      _ = ∑ _i : ι, r := sum_congr rfl fun i _ => hr i
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  refine ⟨?_,(cost_union E (univ.image f)).trans (add_le_add_left hd _)⟩
  have l : ∀ i, (graph (appendEdges E p q)).Reachable (p i) (q i) := fun i =>
    Net.reach_edge (Or.inl (mem_union_right _ (mem_image_of_mem f (mem_univ i))))
  intro i j
  exact (l i).symm.trans (((h i j).mono (Net.graph_mono subset_union_left)).trans (l j))

inductive Recipe
  | three
  | four
  | twice (old : Recipe)

namespace Recipe
variable {d : ℕ}

def Idx : Recipe → Type
  | three => Option Bool
  | four => Bool × Bool
  | twice r => r.Idx × Bool

instance fin : (r : Recipe) → Fintype r.Idx
  | three => inferInstanceAs (Fintype (Option Bool))
  | four => inferInstanceAs (Fintype (Bool × Bool))
  | twice r => @instFintypeProd r.Idx Bool (fin r) inferInstance

def n (r : Recipe) := Fintype.card r.Idx

@[simp] theorem n_three : three.n = 3 := by
  change Fintype.card (Option Bool) = _
  simp

@[simp] theorem n_four : four.n = 4 := by
  change Fintype.card (Bool × Bool) = _
  simp

@[simp] theorem n_twice (r : Recipe) : r.twice.n = r.n * 2 := by
  change Fintype.card (r.Idx × Bool) = _
  rw [Fintype.card_prod,Fintype.card_bool]; rfl

def length : Recipe → ℝ
  | three => Real.sqrt 3
  | four => ρ + 2*R
  | twice r => ρ * r.length + r.n * R

def centroid (p : Option Bool → Point d) :=
  blend (2/3) (p none) (half (p (some false)) (p (some true)))

def central (p : Bool × Bool → Point d) (i : Bool) :=
  blend ρ (center p i) (blend b (center p i) (center p (!i)))

def cut {ι : Type} (p : ι × Bool → Point d) (q : ι → Point d) (i : ι) :=
  blend ρ (center p i) (q i)

def junction : (r : Recipe) → (r.Idx → Point d) → r.Idx → Point d
  | three, p, _ => centroid p
  | four, p, i => central p i.1
  | twice r, p, i => cut p (junction r (center p)) i.1

def innerEdges : (r : Recipe) → (r.Idx → Point d) → Finset (Edge d)
  | three, _ => ∅
  | four, p => {(central p false,central p true)}
  | twice r, p => appendEdges (innerEdges r (center p)) (junction r (center p))
      (cut p (junction r (center p)))

def network (r : Recipe) (p : r.Idx → Point d) : Finset (Edge d) :=
  appendEdges (r.innerEdges p) (r.junction p) p

end Recipe
end ST
end
