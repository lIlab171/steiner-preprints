import NP.Cardinality

/-! The Euclidean Steiner ratio for 512 and 513 distinct terminals. -/
noncomputable section
open scoped Classical
open Finset CG ST
namespace NP

def Result : Prop :=
  rn 513 = rn 512 ∧
  rn 512 = (512 * C - (2*C - 1) / 16) / 511 ∧
  (∀ d (P : Finset (Point d)), P.card = 512 → (S P / M P = rn 512 ↔ Equidistant P)) ∧
  (∃ P : Finset (Point 511), P.card = 512 ∧ S P / M P = rn 512) ∧
  (∀ d (P : Finset (Point d)), P.card = 513 → rn 513 < S P / M P) ∧
  ∀ d : ℕ, 0 < d →
    (rnd 512 d = rn 512 ↔ 511 ≤ d) ∧ (rnd 513 d = rn 513 ↔ 511 ≤ d)

theorem exactRatio : Result := by
  refine ⟨exact513, ?_, fun _ _ h => min_iff (by decide) eligible512 h, ?_,
    fun _ _ h => not_attained513 h, fun _ h => dimension512_513 h⟩
  · have h := dyadic_min (j := 9) (by decide)
    have hs : Real.sqrt (2 / (2:ℝ)^9) = 1 / 16 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    rw [hs] at h
    norm_num at h
    rw [h]
    ring
  · have hf : firstSize 512 = 512 := first_record (by decide) eligible512
    obtain ⟨P,hp,_,he⟩ := first_attained (n := 512) (d := 511) (by decide) (by omega)
    exact ⟨P,hp.trans hf,he⟩

#print axioms exactRatio
end NP
end
