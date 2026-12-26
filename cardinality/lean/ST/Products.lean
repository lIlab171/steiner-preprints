import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A finite-product alternative to the log-determinant integral

For equal size lists of nonnegative numbers, product domination of
1 + t x² for every t > 0 implies domination of the sums of x.
Repeated difference of squares yields product domination for
(1+s x)^m + (1-s x)^m at even dyadic powers m. Its m-th root is
squeezed at 1+s x, including at zero. Finally compare slopes at 0.
-/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace ST.Products

def quad (c a b : ℝ) := a^2 + b^2 - 2*c*a*b

def wave (k : ℕ) (c z : ℝ) :=
  quad c ((1+z)^(2^k)) ((1-z)^(2^k))

theorem split {q c : ℝ} (hq : q^2 = (1+c)/2) (k : ℕ) (z : ℝ) :
    wave (k+1) c z = wave k q z * wave k (-q) z := by
  have he (a b : ℝ) :
      quad c (a^2) (b^2) = quad q a b * quad (-q) a b := by
    unfold quad
    linear_combination (4*a^2*b^2)*hq
  simp only [wave,pow_succ (2:ℕ) k,pow_mul,he]

theorem start {c : ℝ} (hc : c < 1) (s x : ℝ) :
    wave 0 c (s*x) = (2*(1-c)) * (1+((1+c)*s^2/(1-c))*x^2) := by
  have hn : 1-c ≠ 0 := (sub_pos.mpr hc).ne'
  simp only [wave,quad,pow_zero,pow_one]
  field_simp
  ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}

def Order (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → (∏ i, (1+t*(x i)^2)) ≤ ∏ i, (1+t*(y i)^2)

theorem iterate (hn : Fintype.card ι = Fintype.card κ) (h : Order x y)
    {s : ℝ} (hs : 0 < s) (k : ℕ) (c : ℝ) (hl : -1 < c) (hu : c < 1) :
    0 ≤ (∏ i, wave k c (s*x i)) ∧
    (∏ i, wave k c (s*x i)) ≤ ∏ i, wave k c (s*y i) := by
  induction k generalizing c with
  | zero =>
    have ha : 0 < 1-c := by linarith
    have hb : 0 < 1+c := by linarith
    have ht : 0 < (1+c)*s^2/(1-c) := by positivity
    simp only [start hu,prod_mul_distrib,prod_const,card_univ,hn]
    exact ⟨mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity),
      mul_le_mul_of_nonneg_left (h _ ht) (by positivity)⟩
  | succ k ih =>
    let q := Real.sqrt ((1+c)/2)
    have he : q^2 = (1+c)/2 := Real.sq_sqrt (by linarith)
    have hp : 0 ≤ q := Real.sqrt_nonneg _
    have hq : q < 1 := by nlinarith
    have h₁ := ih q (by linarith) hq
    have h₂ := ih (-q) (by linarith) (by linarith)
    simp only [split he k,prod_mul_distrib]
    exact ⟨mul_nonneg h₁.1 h₂.1,mul_le_mul h₁.2 h₂.2 h₂.1 (h₁.1.trans h₁.2)⟩

theorem squeeze (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (1+z)^(2^k*2) ≤ wave k 0 z ∧ wave k 0 z ≤ 2*(1+z)^(2^k*2) := by
  have hev : Even (2^k*2) := by rw [mul_comm]; exact even_two_mul _
  have hp := hev.pow_nonneg (1-z)
  have he : (1-z)^(2^k*2) ≤ (1+z)^(2^k*2) := by
    rw [← hev.pow_abs (1-z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩) _
  have eq : wave k 0 z = (1+z)^(2^k*2) + (1-z)^(2^k*2) := by
    simp only [wave,quad,pow_mul,mul_zero,zero_mul,sub_zero]
  rw [eq]
  constructor <;> linarith

theorem powers {a b c : ℝ} (hb : 0 < b)
    (h : ∀ k : ℕ, a^(2^k*2) ≤ c*b^(2^k*2)) : a ≤ b := by
  by_contra! he
  have ha : 1 < a/b := (one_lt_div hb).mpr he
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt c ha
  have hm : k ≤ 2^k*2 := by have := Nat.lt_two_pow_self (n := k); omega
  have hi := hk.trans_le (pow_le_pow_right₀ ha.le hm)
  rw [div_pow,lt_div_iff₀ (by positivity)] at hi
  exact (not_le.mpr hi) (h k)

theorem roots (hn : Fintype.card ι = Fintype.card κ) (h : Order x y)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {s : ℝ} (hs : 0 < s) : (∏ i, (1+s*x i)) ≤ ∏ i, (1+s*y i) := by
  have pos (i : κ) : 0 < 1+s*y i := by have := hy i; positivity
  apply powers (c := (2:ℝ)^Fintype.card κ) (prod_pos fun i _ => pos i)
  intro k
  calc
    _ = ∏ i, (1+s*x i)^(2^k*2) := (prod_pow ..).symm
    _ ≤ ∏ i, wave k 0 (s*x i) := prod_le_prod
      (fun i _ => by have := hx i; positivity)
      (fun i _ => (squeeze k (mul_nonneg hs.le (hx i))).1)
    _ ≤ ∏ i, wave k 0 (s*y i) := (iterate hn h hs k 0 (by norm_num) zero_lt_one).2
    _ ≤ ∏ i, (2*(1+s*y i)^(2^k*2)) := prod_le_prod
      (fun i _ => (pow_nonneg (pos i).le _).trans (squeeze k (mul_nonneg hs.le (hy i))).1)
      (fun i _ => (squeeze k (mul_nonneg hs.le (hy i))).2)
    _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,prod_pow]

omit [Fintype ι] in
theorem slope (x : ι → ℝ) (S : Finset ι) :
    Tendsto (fun t : ℝ => ((∏ i ∈ S, (1+t*x i))-1)/t) (𝓝[>] 0) (𝓝 (∑ i ∈ S, x i)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hf : Tendsto (fun t : ℝ => 1+t*x i) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add (ht.mul (tendsto_const_nhds (x := x i)))
    rw [sum_insert hi]
    have he := (tendsto_const_nhds (x := x i)).add (hf.mul ih)
    rw [one_mul] at he
    apply he.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht'
    have hp : 0 < t := ht'
    rw [prod_insert hi]
    field_simp
    ring

theorem sums (hn : Fintype.card ι = Fintype.card κ) (h : Order x y)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) : (∑ i, x i) ≤ ∑ i, y i := by
  apply le_of_tendsto_of_tendsto (slope x univ) (slope y univ)
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  exact div_le_div_of_nonneg_right (sub_le_sub (roots hn h hx hy hp) le_rfl) hp.le

end ST.Products
end
