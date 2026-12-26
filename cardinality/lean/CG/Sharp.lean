import CG.PairNet

/-! Equilateral terminal sets have exactly the stated MST cost. Take
arbitrarily large dyadic cardinalities, with the dimension growing too. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace CG
open Net.K
variable {d : ℕ} {P : Finset (Point d)}

theorem zero_groups (P : Finset (Point d)) : (groups P 0).card = P.card := by
  apply card_image_of_injOn
  intro x _ y _ he
  have j : J id (level (P ×ˢ P) len 0) x y := class_eq.mp he
  apply (j (fun a => x = a) ?_).mp rfl
  intro i hi
  have h : dist i.1 i.2 ≤ 0 := (level_mem.mp hi).2
  change x = i.1 ↔ x = i.2
  rw [dist_le_zero.mp h]

theorem MST.no_loop {A : Finset (Edge d)} (ha : MST P A) {e : Edge d} (he : e ∈ A) :
    e.1 ≠ e.2 := by
  intro h
  have hc := (ha.1.2.2 0).2
  change (groups P 0).card + _ = _ at hc
  rw [zero_groups] at hc
  have hi : e ∈ level A len 0 :=
    level_mem.mpr ⟨he,by rw [len,h,dist_self]⟩
  have hh := card_pos.mpr (show (level A len 0).Nonempty from ⟨_,hi⟩)
  omega

theorem equilateral_M {a : ℝ} (hn : P.Nonempty)
    (h : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → dist x y = a) :
    M P = (P.card - (1:ℝ)) * a := by
  obtain ⟨A,ha⟩ := exists_mst P
  have ho := ha.opt hn
  have eq : (A.card : ℝ) + 1 = P.card := by exact_mod_cast ha.1.card (full_spans P) hn
  rw [← ho.2.2]
  calc
    cost A = ∑ _e ∈ A, a := sum_congr rfl fun e he =>
      h _ (ho.1 _ he).1 _ (ho.1 _ he).2 (ha.no_loop he)
    _ = _ := by rw [sum_const,nsmul_eq_mul,← eq]; ring

namespace Pairing

variable {n : ℕ}

def vertex (i : Fin n) : Point n :=
  EuclideanSpace.single i ρ

theorem simplex_regular (n : ℕ) : Regular (vertex (n := n)) 1 := by
  intro i j hij
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [dist_eq_norm,norm_sub_sq_real,vertex,vertex,
    EuclideanSpace.norm_single,EuclideanSpace.norm_single,
    EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,
    if_neg hij,Real.norm_eq_abs,sq_abs,rho_sq]
  ring

theorem vertex_inj : Function.Injective (vertex (n := n)) := by
  intro i j h
  by_contra he
  have hd := simplex_regular n i j he
  rw [h,dist_self] at hd
  exact zero_ne_one hd

theorem dyadic_network (m : ℕ) (hm : 2 ≤ m)
    {p : Fin (2^m) → Point d} (hp : Regular p 1) :
    ∃ F, Connects (univ.image p) F ∧ cost F ≤ C * ((2^m : ℕ) : ℝ) - saving (2^m) := by
  obtain ⟨ι,f,hι,h⟩ := core_exists (m-2)
  rw [Nat.sub_add_cancel hm] at hι
  let e := Fintype.equivFinOfCardEq hι
  have reg : Regular (p ∘ e) 1 := fun i j hij => hp _ _ (e.injective.ne hij)
  have hnet := network h reg
  rw [← image_image,image_univ_equiv,hι] at hnet
  exact hnet

end Pairing

open Pairing

/-- The n vertices eᵢ/√2 in ℝⁿ. -/
def simplex (n : ℕ) : Finset (Point n) := univ.image vertex

/-- The finite bound of S120 §5, including the central edge correction.
No optimality claim is made for the exhibited network. -/
theorem dyadic_simplex (m : ℕ) (hm : 2 ≤ m) :
    let n := 2^m
    (simplex n).card = n ∧ M (simplex n) = (n : ℝ) - 1 ∧
      ∃ E, Connects (simplex n) E ∧ cost E ≤ C * n - (2*C-1) * Real.sqrt (2 / (n : ℝ)) := by
  let n := 2^m
  have hP : (simplex n).card = n :=
    (card_image_of_injective _ vertex_inj).trans (card_univ.trans (Fintype.card_fin _))
  have hn : (simplex n).Nonempty := card_pos.mp (hP.symm ▸ (show 0 < n by unfold n; positivity))
  have reg : ∀ x ∈ simplex n, ∀ y ∈ simplex n, x ≠ y → dist x y = 1 := by
    intro x hx y hy hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact simplex_regular n _ _ fun he => hne (congrArg vertex he)
  exact ⟨hP,by rw [equilateral_M hn reg,hP,mul_one],dyadic_network m hm (simplex_regular n)⟩

theorem sharp : Sharp := by
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (C / ε + 1)
  let n := 2^(m+2)
  have hpow : m+2 < n := Nat.lt_two_pow_self
  have hc : m < n := by omega
  have hlarge : C / ε + 1 < (n : ℝ) := hm.trans (Nat.cast_lt.mpr hc)
  have hn : 2 ≤ n := by omega
  obtain ⟨hP,hM,E,hE,hcost⟩ := dyadic_simplex (m+2) (by omega)
  have hpn : 2 ≤ (simplex n).card := hP.symm ▸ hn
  have hs : S (simplex n) ≤ C * n :=
    (S_le hE).trans (hcost.trans (sub_le_self _ (saving_nonneg n)))
  refine ⟨n,simplex n,hpn,(div_lt_iff₀ (M_pos hpn)).mpr ?_⟩
  have he : C < ((n : ℝ) - 1)*ε := (div_lt_iff₀ hε).mp (by linarith)
  change M (simplex n) = (n : ℝ) - 1 at hM
  rw [hM]
  linarith

end CG
