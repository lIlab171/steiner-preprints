import ST.Construction

/-! From the initial segment, triangle and tetrahedron to the exact
formulae, with no restriction on the realization of the terminals. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing
namespace ST
variable {d n : ℕ} {L : ℝ} {P : Finset (Point d)}

theorem UnitSimplex.mst (hp : UnitSimplex n P) (hn : 0 < n) : M P = (P.card : ℝ)-1 := by
  have he : P.Nonempty := card_pos.mp (hp.1.symm ▸ hn)
  simpa only [mul_one] using equilateral_M he hp.2

theorem UnitSimplex.enumerate (hp : UnitSimplex n P) (ι : Type) [Fintype ι]
    (hn : Fintype.card ι = n) : ∃ p : ι → Point d, univ.image p = P ∧ Regular p 1 := by
  let e : ι ≃ ↥P := Fintype.equivOfCardEq (hn.trans (hp.1.symm.trans (Fintype.card_coe P).symm))
  refine ⟨fun i => e i,?_,?_⟩
  · ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (e i).property
    intro hx
    obtain ⟨i,he⟩ := e.surjective ⟨x,hx⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val he⟩
  · exact fun i j h => hp.2 _ (e i).property _ (e j).property
      fun he => h (e.injective (Subtype.ext he))

inductive Built : ℕ → ℝ → Prop where
  | two : Built 2 1
  | recipe (r : Recipe) : Built r.n r.length

namespace Built

theorem double (h : Built n L) : Built (n*2) (ρ*L + n*R) := by
  cases h with
  | two => simpa [Recipe.length] using recipe .four
  | recipe r => simpa [Recipe.length] using recipe r.twice

theorem design (h : Built n L) : Design n L := by
  cases h with
  | two => exact Design.two
  | recipe r => exact r.design

theorem witness (h : Built n L) (hp : UnitSimplex n P) :
    ∃ E, Connects P E ∧ cost E = L := by
  cases h with
  | two =>
    obtain ⟨p,rfl,hr⟩ := hp.enumerate Bool (by simp)
    let E : Finset (Edge d) := {(p false,p true)}
    refine ⟨E,?_,by rw [cost,sum_singleton]; exact hr false true (by decide)⟩
    have he : (graph E).Reachable (p false) (p true) :=
      Net.reach_edge (Or.inl (mem_singleton_self _))
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    cases i <;> cases j
    · exact .refl _
    · exact he
    · exact he.symm
    · exact .refl _
  | recipe r =>
    obtain ⟨p,rfl,hr⟩ := hp.enumerate r.Idx rfl
    obtain ⟨hc,he,_⟩ := Recipe.optimal one_pos hr
    exact ⟨_,hc,he.trans (mul_one _)⟩

theorem attained (h : Built n L) (hp : UnitSimplex n P) : Attained P L := by
  have hn := h.design.card
  obtain ⟨E,hc,he⟩ := h.witness hp
  exact ⟨hp.mst (by omega), (h.design.floor.lower hn hp).antisymm'
    ((S_le hc).trans_eq he),h.design.floor.network hn hp,E,hc,he⟩

theorem dyadic (m : ℕ) (hm : 1 ≤ m) : Built (2^m) (C*(2:ℝ)^m - saving (2^m)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    convert two using 1
    norm_num [saving]
    ring
  | succ m _ ih =>
    rw [Nat.pow_succ,saving_double,pow_succ]
    convert ih.double using 1
    push_cast
    linear_combination (2:ℝ)^m * balance

theorem triple (m : ℕ) :
    Built (3*2^m) (3*C*(2:ℝ)^m + (Real.sqrt 3-3*C)*ρ^m) := by
  induction m with
  | zero =>
    convert recipe .three using 1
    simp [Recipe.length]
  | succ m ih =>
    rw [Nat.pow_succ,← mul_assoc,pow_succ,pow_succ]
    convert ih.double using 1
    push_cast
    linear_combination 3*(2:ℝ)^m * balance

theorem eligible (hn : 2 ≤ n) (h : Eligible n) : ∃ L, Built n L := by
  rcases h with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · cases m with
    | zero => simp at hn
    | succ m => exact ⟨_,dyadic (m+1) (by omega)⟩
  · exact ⟨_,triple m⟩

end Built

theorem reciprocal (m : ℕ) : ρ^m = 1 / Real.sqrt ((2:ℝ)^m) := by
  apply (sq_eq_sq₀ (pow_nonneg rho_pos.le _) (by positivity)).mp
  rw [← pow_mul,mul_comm m,pow_mul,rho_sq,div_pow,one_pow,div_pow,one_pow,
    Real.sq_sqrt (by positivity)]

theorem dyadic : Dyadic := by
  intro m hm d P hp
  simpa only [saving,Nat.cast_pow,Nat.cast_ofNat] using (Built.dyadic m hm).attained hp

theorem triple : Triple := by
  intro m d P hp
  simpa only [reciprocal,mul_one_div] using (Built.triple m).attained hp

theorem base2 (hp : UnitSimplex 2 P) : Attained P 1 := Built.two.attained hp

theorem base3 (hp : UnitSimplex 3 P) : Attained P (Real.sqrt 3) :=
  (Built.recipe .three).attained hp

theorem base4 (hp : UnitSimplex 4 P) : Attained P (ρ + Real.sqrt 3) := by
  simpa only [Recipe.length,R_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
    (Built.recipe .four).attained hp

theorem base6 (hp : UnitSimplex 6 P) : Attained P (ρ * Real.sqrt 3 + 3*R) := by
  simpa only [Recipe.length,Recipe.n_three,Nat.cast_ofNat] using
    (Built.recipe (.twice .three)).attained hp

end ST
end
