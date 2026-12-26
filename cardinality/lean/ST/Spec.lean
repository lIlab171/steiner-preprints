import CG.Spec
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Statements over the original Euclidean network model

N counts vertices, and the common side length is one. A competitor may
contain arbitrary extra vertices of the ambient Euclidean space.
-/
noncomputable section
open scoped Classical
open CG
namespace ST

variable {d : ℕ}

def UnitSimplex (N : ℕ) (P : Finset (Point d)) : Prop :=
  P.card = N ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → dist x y = 1

def Attained (P : Finset (Point d)) (l : ℝ) : Prop :=
  M P = (P.card : ℝ) - 1 ∧ S P = l ∧
  (∀ E : Finset (Edge d), Connects P E → l ≤ cost E) ∧
  ∃ E : Finset (Edge d), Connects P E ∧ cost E = l

def Dyadic : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ (d : ℕ) (P : Finset (Point d)), UnitSimplex (2^m) P →
    Attained P (C * (2:ℝ)^m - (2*C-1) * Real.sqrt (2 / (2:ℝ)^m))

def Triple : Prop :=
  ∀ m : ℕ, ∀ (d : ℕ) (P : Finset (Point d)), UnitSimplex (3*2^m) P →
    Attained P (3*C * (2:ℝ)^m + (Real.sqrt 3 - 3*C) / Real.sqrt ((2:ℝ)^m))

def Eligible (n : ℕ) : Prop :=
  (∃ m : ℕ, n = 2^m) ∨ (∃ m : ℕ, n = 3*2^m)

def ε : ℝ := 1 / 1000000

/-- Index 0 of Fin n is vertex 1 in the paper. -/
def v {n : ℕ} (i : Fin n) : Point n :=
  EuclideanSpace.single i (1 / Real.sqrt 2)

def extra (n : ℕ) (hn : 0 < n) : Point n :=
  v (⟨0, hn⟩ : Fin n) + (WithLp.equiv 2 _).symm (fun _ : Fin n => ε / Real.sqrt n)

def Q (n : ℕ) (hn : 0 < n) : Finset (Point n) :=
  insert (extra n hn) (Finset.univ.image v)

def Separation (n : ℕ) (hn : 0 < n) : Prop :=
  (∃ P : Finset (Point n), UnitSimplex (n+1) P) ∧
  (Q n hn).card = n + 1 ∧
  AffineIndependent ℝ (fun x : ↥(Q n hn) => (x : Point n)) ∧
  M (Q n hn) = (n:ℝ) - 1 + ε ∧
  ∀ (d : ℕ) (P : Finset (Point d)), UnitSimplex (n+1) P →
    M P = n ∧ S P / M P - S (Q n hn) / M (Q n hn) > 8 / (100000 * (n:ℝ))

def Counterexamples : Prop :=
  ∀ (n : ℕ) (hn : 512 ≤ n), Eligible n → Separation n (lt_of_lt_of_le (by decide) hn)

def Example513 : Prop :=
  ∃ P Q' : Finset (Point 512),
    UnitSimplex 513 P ∧ Q' = Q 512 (by decide) ∧ Q'.card = 513 ∧
    AffineIndependent ℝ (fun x : ↥Q' => (x : Point 512)) ∧
    M P = 512 ∧ M Q' = 511 + 1 / 1000000 ∧
    S P / M P - S Q' / M Q' > 8 / (100000 * 512)

end ST
end
