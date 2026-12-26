import NP.DimLimit
import NP.Restriction
import NP.Loss

/-! Statements for the two notes. For nonnegative integer t the window
480² t³ ≤ (m-1)² is exactly t ≤ ((m-1)/480)^(2/3). -/
noncomputable section
open scoped Classical Topology
open Finset CG CG.Pairing ST Filter Asymptotics
namespace NP

def Profiles (m t : ℕ) : Prop :=
  ∀ (D : ℕ → ℕ) (p : (k : ℕ) → Fin (m+t) → Point (D k)) (i : Fin (m+t)),
    (∀ k, Function.Injective (p k)) →
    Tendsto (fun k => S (pts (p k)) / M (pts (p k))) atTop (𝓝 (rn (m+t))) →
    ∃ (u : ℕ → Fin (m+t) → Point (m+t-1)) (q : Fin (m+t) → Point (m+t-1)) (φ : ℕ → ℕ),
      (∀ k j l, dist (u k j) (u k l) = dist (p k j) (p k l) / M (pts (p k))) ∧
      (∀ k, u k i = 0) ∧ (∀ k, M (pts (u k)) = 1) ∧
      StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 q) ∧
      q i = 0 ∧ M (pts q) = 1 ∧ (pts q).card = m ∧
      ∀ x ∈ pts q, ∀ y ∈ pts q, x ≠ y → dist x y = 1 / ((m:ℝ)-1)

def N001 : Prop :=
  (∀ j : ℕ, 1 ≤ j →
    rn (2^j) = (C * (2:ℝ)^j - (2*C-1) * Real.sqrt (2 / (2:ℝ)^j)) / ((2:ℝ)^j-1)) ∧
  (∀ j : ℕ, rn (3*2^j) = (C * (3*(2:ℝ)^j) - (3*C-Real.sqrt 3) *
      Real.sqrt (3 / (3*(2:ℝ)^j))) / (3*(2:ℝ)^j-1)) ∧
  (∀ m, 2 ≤ m → Eligible m → ∀ d (P : Finset (Point d)), P.card = m →
    (S P / M P = rn m ↔ Equidistant P)) ∧
  (∀ m t : ℕ, 512 ≤ m → Eligible m → 1 ≤ t → 480^2 * t^3 ≤ (m-1)^2 →
    rn (m+t) = rn m ∧
    (∀ d (P : Finset (Point d)), P.card = m+t → rn (m+t) < S P / M P) ∧ Profiles m t) ∧
  (∀ m d (q : Fin (m+1) → Point d), (pts q).card = m →
    ∃ i j, i ≠ j ∧ q i = q j ∧ ∀ k l, k ≠ l → q k = q l →
      (k = i ∧ l = j) ∨ (k = j ∧ l = i)) ∧
  remainder =O[atTop] unitError ∧ ¬ remainder =o[atTop] unitError ∧
  (∀ m t, 2 ≤ m → (rn (m+t) = rn m ↔ t ≤ duration m)) ∧
  (fun m : ℕ => (duration m : ℝ)) =Θ[atTop ⊓ principal {m | Eligible m}] scale

theorem cardinality : N001 := by
  refine ⟨fun _ hj => dyadic_min hj,triple_min,fun _ hn he _ _ hc => min_iff hn he hc,
    ?_,fun _ _ q => one_pair q,order_upper,order_sharp,fun _ _ hm => duration_iff hm,
    duration_order⟩
  intro m t hm he ht hw
  have h := (window_sq (n := m) (t := t) (by omega)).mpr hw
  have h₂ : 2 ≤ m := by omega
  exact ⟨plateau h₂ he h,fun _ _ hc => not_attained h₂ he ht h hc,varying_limit h₂ he h⟩

def N002 : Prop :=
  (∀ n, 2 ≤ n → ∀ d, 1 ≤ d → (rnd n d = rn n ↔ firstSize n - 1 ≤ d)) ∧
  (∀ n, 2 ≤ n → ∃ P : Finset (Point (firstSize n - 1)),
    P.card = firstSize n ∧ M P = 1 ∧ S P / M P = rn n) ∧
  (∀ n, 2 ≤ n → ∀ d (P : Finset (Point d)), P.card = firstSize n →
    S P / M P = rn (firstSize n) →
    Ultra P ∧ AffineIndependent ℝ (fun i : ↥P => (i : Point d))) ∧
  (∀ n, 2 ≤ n → IsGLB (ultraRatios n) (rn n)) ∧
  (∀ n, 2 ≤ n → IsLeast {d : ℕ | 0 < d ∧ rnd n d = rn n} (minDim n)) ∧
  saved =O[atTop] scale ∧
  (1/1800 ≤ limsup fraction atTop ∧ limsup fraction atTop ≤ 200) ∧
  Tendsto (fun n => (minDim n:ℝ) / n) atTop (𝓝 1) ∧
  ∀ a : ℝ, a < 1 → ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ a * n → rn n < rnd n d

theorem dimension : N002 :=
  ⟨fun _ hn _ hd => threshold hn hd,fun _ hn => first_attained hn (by omega),
    fun _ hn _ _ hc => first_geometry hn hc,fun _ hn => ultra_glb hn,
    fun _ hn => dimension_least hn,saved_order,savings_limsup,dimension_limit,
    fun _ ha => dimension_penalty ha⟩

def N002Loss : Prop :=
  ∀ d (P : Finset (Point d)), 2 ≤ P.card →
  ∃ T : Finset (Edge d), ∃ c : Weights d, Connects P T ∧ cost T = S P ∧ Circuit P T c ∧
    (S P ^ 2 - rn P.card ^ 2 * M P ^ 2 ≥ S P ^ 2 - S (P.image (modelU P)) ^ 2 ∧
     S P ^ 2 - S (P.image (modelU P)) ^ 2 ≥ loss P T c ∧ 0 ≤ loss P T c) ∧
    (LeavesOnly P T → ∀ i ∈ P, ∀ j ∈ P, i ≠ j → 0 < weight T c i j)

theorem quantitative : N002Loss := by
  intro d P hp
  obtain ⟨T,hc,ht⟩ := optimal_network hp
  obtain ⟨w,hw⟩ := circuit_exists P T
  exact ⟨T,w,hc,ht,hw,loss_bound hp hc ht hw,
    fun hl _ hi _ hj hn => weight_pos hp hc ht hw hl hi hj hn⟩

#print axioms cardinality
#print axioms dimension
#print axioms quantitative
end NP
