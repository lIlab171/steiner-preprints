import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Data.Real.Sqrt

noncomputable section
open scoped Classical
namespace CG

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Edge (d : ℕ) := Point d × Point d
variable {d : ℕ}

def graph (E : Finset (Edge d)) : SimpleGraph (Point d) :=
  SimpleGraph.fromEdgeSet
    ((fun e : Edge d => s(e.1, e.2)) '' (E : Set (Edge d)))

def Connects (P : Finset (Point d)) (E : Finset (Edge d)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, (graph E).Reachable x y

def Internal (P : Finset (Point d)) (E : Finset (Edge d)) : Prop :=
  ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P

def cost (E : Finset (Edge d)) : ℝ := ∑ e ∈ E, dist e.1 e.2

def M (P : Finset (Point d)) : ℝ :=
  sInf {r : ℝ | ∃ E : Finset (Edge d),
    Internal P E ∧ Connects P E ∧ cost E = r}

def S (P : Finset (Point d)) : ℝ :=
  sInf {r : ℝ | ∃ E : Finset (Edge d), Connects P E ∧ cost E = r}

def Optimal (P : Finset (Point d)) (T : Finset (Edge d)) : Prop :=
  Internal P T ∧ Connects P T ∧ cost T = M P

def C : ℝ := Real.sqrt 3 / (4 - Real.sqrt 2)

def ratios : Set ℝ :=
  {r | ∃ (k : ℕ) (P : Finset (Point k)), 2 ≤ P.card ∧ S P / M P = r}

def Lower : Prop :=
  ∀ (k : ℕ) (P : Finset (Point k)), 2 ≤ P.card →
    0 < M P ∧ C * M P ≤ S P

def Strong : Prop :=
  ∀ (k : ℕ) (P : Finset (Point k)), 2 ≤ P.card →
    (∃ T : Finset (Edge k), Optimal P T ∧ T.Nonempty) ∧
    (∀ T : Finset (Edge k), Optimal P T → ∀ e ∈ T,
      C * M P + (1 - C) * dist e.1 e.2 ≤ S P)

def Sharp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (P : Finset (Point k)),
    2 ≤ P.card ∧ S P / M P < C + ε

def Exact : Prop := IsGLB ratios C

end CG
end
