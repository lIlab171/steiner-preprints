import CG.PairGeometry

/-! Pairing construction with the finite-size correction for dyadic simplices. -/
noncomputable section
open scoped Classical
open Finset
namespace CG

variable {ι : Type} [Fintype ι] {d : ℕ}

def Linked (E : Finset (Edge d)) (p : ι → Point d) : Prop :=
  ∀ i j, (graph E).Reachable (p i) (p j)

theorem cost_union (E F : Finset (Edge d)) : cost (E ∪ F) ≤ cost E + cost F := by
  apply (le_add_of_nonneg_right (cost_nonneg (E ∩ F))).trans_eq
  exact sum_union_inter

theorem attach_links {E : Finset (Edge d)} {q : ι → Point d} (h : Linked E q)
    (p : ι → Point d) {r : ℝ} (hr : ∀ i, dist (q i) (p i) ≤ r) :
    ∃ F, Linked F p ∧ cost F ≤ cost E + Fintype.card ι * r := by
  let f := fun i => (q i,p i)
  let D := univ.image f
  have hd : cost D ≤ Fintype.card ι * r := by
    calc
      cost D ≤ ∑ i, dist (q i) (p i) :=
        sum_image_le_of_nonneg (f := fun e : Edge d => dist e.1 e.2) (fun _ _ => dist_nonneg)
      _ ≤ ∑ _i : ι, r := sum_le_sum fun i _ => hr i
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  refine ⟨E ∪ D, ?_, (cost_union E D).trans (add_le_add_left hd _)⟩
  have l : ∀ i, (graph (E ∪ D)).Reachable (q i) (p i) := fun i =>
    Net.reach_edge (Or.inl (mem_union_right _ (mem_image_of_mem f (mem_univ i))))
  intro i j
  exact (l i).symm.trans (((h i j).mono (Net.graph_mono subset_union_left)).trans (l j))

namespace Pairing

/-- The central edge saves this much at unit side length. -/
def saving (n : ℕ) := (2*C-1) * Real.sqrt (2 / (n : ℝ))

theorem saving_nonneg (n : ℕ) : 0 ≤ saving n :=
  mul_nonneg (by linarith [C_bounds.1]) (Real.sqrt_nonneg _)

theorem saving_four : saving 4 = (2*C-1)*ρ := by
  unfold saving
  congr 1
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) rho_pos.le).mp
  rw [Real.sq_sqrt (by norm_num),rho_sq]
  norm_num

theorem saving_double (n : ℕ) : saving (n*2) = saving n * ρ := by
  unfold saving
  rw [mul_assoc]
  congr 1
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) rho_pos.le)).mp
  rw [mul_pow,rho_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_div_div]
  ring

/-- Only the connected core is charged here. Each loose terminal can be
connected to the core for at most b*s. Carrying arbitrary affine constraints
through the construction preserves the perpendicular bisectors. -/
def Core (ι : Type) [Fintype ι] : Prop :=
  ∀ {d : ℕ} {s : ℝ} (p : ι → Point d), 0 < s → Regular p s →
  ∀ L : Point d → Prop, Stable L → (∀ i, L (p i)) →
  ∃ (q : ι → Point d) (E : Finset (Edge d)), (∀ i, L (q i)) ∧
    (∀ i, dist (p i) (q i) ≤ b*s) ∧ Linked E q ∧
    cost E ≤ Fintype.card ι * ((C-b)*s) - saving (Fintype.card ι)*s

/-- For four terminals the entire core consists of a single edge.
Its length is (ρ-b)*s. -/
theorem core_four : Core (Bool × Bool) := by
  intro d s p hs hp L hL hl
  let c := center p
  let q := fun i : Bool => blend b (c i) (c (!i))
  let z := fun i => blend ρ (c i) (q i)
  have good : ∀ i, L (c i) := fun _ => hL _ (hl _) _ (hl _) _
  have hd : ∀ i, dist (c i) (q i) ≤ b * (ρ*s) := by
    intro i
    unfold q
    rw [blend_first _ b_pos.le,centers_regular hp hs i (!i) (by cases i <;> decide)]
  have hb : ∀ i, dist (q i) (p (i,false)) ^ 2 = dist (q i) (p (i,true)) ^ 2 := fun i =>
    bisect_stable _ _ _ (centers_bisect hp i i) _ (centers_bisect hp (!i) i) _
  let E : Finset (Edge d) := {(z false,z true)}
  refine ⟨fun i => z i.1,E,fun i => hL _ (good i.1) _
    (hL _ (good i.1) _ (good (!i.1)) _) _,fun i => near_children hp hs (hb i.1) (hd i.1) i.2,
    ?_,?_⟩
  · have he : (graph E).Reachable (z false) (z true) :=
      Net.reach_edge (Or.inl (mem_singleton_self _))
    rintro ⟨i,_⟩ ⟨j,_⟩
    cases i <;> cases j
    · exact .refl _
    · exact he
    · exact he.symm
    · exact .refl _
  · have hsq : (2*ρ*b)^2 = 2/3 := by rw [mul_pow,mul_pow,rho_sq,b_sq]; norm_num
    have hnn : 0 ≤ 1 - 2*ρ*b := by nlinarith
    have heq : z false - z true = (1 - 2*ρ*b) • (c false - c true) := by
      simp only [z,q,blend,Bool.not_false,Bool.not_true]
      module
    simp only [cost,E,sum_singleton,Fintype.card_prod,Fintype.card_bool,show 2*2 = 4 by rfl,
      saving_four,Nat.cast_ofNat]
    rw [dist_eq_norm,heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg hnn,← dist_eq_norm,
      centers_regular hp hs false true (by decide)]
    linear_combination -2*s*coeff - 2*b*s*rho_sq

theorem core_double (ih : Core ι) : Core (ι × Bool) := by
  intro d s p hs hp L hL hl
  let L' := fun z => L z ∧ ∀ j, dist z (p (j,false)) ^ 2 = dist z (p (j,true)) ^ 2
  have stable : Stable L' := by
    intro x hx y hy r
    exact ⟨hL _ hx.1 _ hy.1 _,fun j => bisect_stable _ _ _ (hx.2 j) _ (hy.2 j) _⟩
  have good : ∀ i, L' (center p i) := fun i =>
    ⟨hL _ (hl _) _ (hl _) _,centers_bisect hp i⟩
  obtain ⟨q,E,hq,hnear,hlink,hcost⟩ :=
    ih (center p) (mul_pos rho_pos hs) (centers_regular hp hs) L' stable good
  let z := fun i => blend ρ (center p i) (q i)
  have distz : ∀ i, dist (q i) (z i) ≤ (1-ρ)*(b*(ρ*s)) := by
    intro i
    rw [show z i = _ from rfl,blend_last _ rho_lt.le]
    exact mul_le_mul_of_nonneg_left (hnear i) (sub_nonneg.mpr rho_lt.le)
  obtain ⟨F,linked,bd⟩ := attach_links hlink z distz
  refine ⟨fun i => z i.1,F,fun i => hL _ (good i.1).1 _ (hq i.1).1 _,
    fun i => near_children hp hs ((hq i.1).2 i.1) (hnear i.1) i.2,
    fun i j => linked i.1 j.1,?_⟩
  apply bd.trans
  apply (add_le_add_right hcost _).trans_eq
  rw [Fintype.card_prod,Fintype.card_bool,saving_double,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination (Fintype.card ι : ℝ)*s*budget

theorem core_exists (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = 2^(m+2) ∧ Core ι := by
  induction m with
  | zero => exact ⟨Bool × Bool,inferInstance,by simp,core_four⟩
  | succ m ih =>
    obtain ⟨ι,hι,hc,h⟩ := ih
    exact ⟨ι × Bool,inferInstance,by rw [Fintype.card_prod,hc,Fintype.card_bool,← pow_succ],
      core_double h⟩

theorem network (h : Core ι) {p : ι → Point d} (hp : Regular p 1) :
    ∃ F, Connects (univ.image p) F ∧ cost F ≤ C * Fintype.card ι - saving (Fintype.card ι) := by
  obtain ⟨q,E,_,hq,hl,hc⟩ :=
    h p one_pos hp (fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ => trivial)
  obtain ⟨F,hlF,hF⟩ := attach_links hl p (r := b*1) (fun i => by rw [dist_comm]; exact hq i)
  have hf : Connects (univ.image p) F := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hlF i j
  exact ⟨F,hf,hF.trans (by linarith)⟩
end Pairing
end CG
