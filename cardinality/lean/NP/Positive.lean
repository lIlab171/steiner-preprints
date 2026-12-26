import NP.Circuit

noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

variable {V : Finset (Point d)} {c : Weights d} {a b : Point d}

variable {T : Finset (Edge d)}

def LeavesOnly (P : Finset (Point d)) (T : Finset (Edge d)) : Prop :=
  ∀ x ∈ P, ∀ y z, (graph T).Adj x y → (graph T).Adj x z → y = z

theorem leaf_link (hc : Connects P T) (hl : LeavesOnly P T) (ha : a ∈ P) (hb : b ∈ P) :
    Link P (vertices T ∪ P) (wire T) a b := by
  intro p hp hpa
  let L := allowed P a b
  let F (x : Point d) := (L x → p x) ∧ ∀ y, (graph T).Adj x y → L y → p y
  have hs {x y : Point d} (hxy : (graph T).Adj x y) (hx : L x) (hy : L y) :
      p x → p y := by
    obtain ⟨hi,hj,hu⟩ := wire_adj hxy
    exact (hp _ (mem_union_left _ hi) _ (mem_union_left _ hj) hx hy hu).mp
  have ha' : L a := Or.inr (Or.inl rfl)
  have hb' : L b := Or.inr (Or.inr rfl)
  have init : F a := ⟨fun _ => hpa,fun _ h h' => hs h ha' h' hpa⟩
  have step (x y : Point d) (h : (graph T).Adj x y) (hf : F x) : F y := by
    have hg := hf.2 y h
    refine ⟨hg,fun z hz hz' => ?_⟩
    by_cases hy : L y
    · exact hs hz hy hz' (hg hy)
    have hm : y ∈ P := by_contra fun hn => hy (Or.inl hn)
    have he := hl y hm z x hz h.symm
    subst z
    exact hf.1 hz'
  exact (reach_step step (hc a ha b hb) init).1 hb'

theorem circuit_positive (hc : Connects P T) (hl : LeavesOnly P T) (h : Circuit P T c)
    (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) : 0 < condW c a b :=
  h.pos a ha b hb hne (leaf_link hc hl ha hb)

#print axioms circuit_positive
end NP
