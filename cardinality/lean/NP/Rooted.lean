import NP.First

/-! A rooted refinement of CG.Pairing.Core. The central vertex is preserved,
and its position is characterized by the sum of the terminals. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST
namespace NP
variable {ι : Type} [Fintype ι] {d : ℕ}

def Joined (E : Finset (Edge d)) (q : ι → Point d) (w : Point d) : Prop :=
  ∀ i, (graph E).Reachable w (q i)

theorem attach_root {E : Finset (Edge d)} {q : ι → Point d} {w : Point d}
    (h : Joined E q w) (p : ι → Point d) {r : ℝ} (hr : ∀ i, dist (q i) (p i) ≤ r) :
    ∃ F, Joined F p w ∧ cost F ≤ cost E + Fintype.card ι * r := by
  let f := fun i => (q i,p i)
  let D := univ.image f
  have hd : cost D ≤ Fintype.card ι * r := by
    calc
      cost D ≤ ∑ i, dist (q i) (p i) :=
        sum_image_le_of_nonneg (f := fun e : Edge d => dist e.1 e.2) (fun _ _ => dist_nonneg)
      _ ≤ ∑ _i : ι, r := sum_le_sum fun i _ => hr i
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  refine ⟨E ∪ D, ?_, (cost_union E D).trans (add_le_add_left hd _)⟩
  intro i
  apply ((h i).mono (Net.graph_mono subset_union_left)).trans
  exact Net.reach_edge (Or.inl (mem_union_right _ (mem_image_of_mem f (mem_univ i))))

theorem pair_sums (p : ι × Bool → Point d) :
    ∑ i, p i = (2:ℝ) • ∑ i, center p i := by
  rw [Fintype.sum_prod_type,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,center,half,blend]
  module

def Rooted (ι : Type) [Fintype ι] : Prop :=
  ∀ {d : ℕ} {s : ℝ} (p : ι → Point d), 0 < s → Regular p s →
  ∀ L : Point d → Prop, Stable L → (∀ i, L (p i)) →
  ∃ (q : ι → Point d) (E : Finset (Edge d)) (w : Point d), (∀ i, L (q i)) ∧
    (∀ i, dist (p i) (q i) ≤ b*s) ∧ Joined E q w ∧
    (∑ i, p i = (Fintype.card ι : ℝ) • w) ∧
    cost E ≤ Fintype.card ι * ((C-b)*s) - saving (Fintype.card ι)*s

theorem split_middle (x y : Point d) :
    ∃ F, Joined F (fun i : Bool => if i then y else x) (half x y) ∧ cost F ≤ dist x y := by
  let w := half x y
  let A : Finset (Edge d) := {(w,x)}
  let B : Finset (Edge d) := {(w,y)}
  refine ⟨A ∪ B,?_,(cost_union A B).trans ?_⟩
  · intro i
    cases i
    · exact Net.reach_edge (Or.inl (mem_union_left _ (mem_singleton_self _)))
    exact Net.reach_edge (Or.inl (mem_union_right _ (mem_singleton_self _)))
  simp only [cost,A,B,sum_singleton,w,half]
  rw [dist_comm _ x,dist_comm _ y,blend_first _ (by norm_num),blend_last _ (by norm_num)]
  linarith

theorem rooted_four : Rooted (Bool × Bool) := by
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
  obtain ⟨E,hE,hcost⟩ := split_middle (z false) (z true)
  refine ⟨fun i => z i.1,E,half (z false) (z true),fun i => hL _ (good i.1) _
    (hL _ (good i.1) _ (good (!i.1)) _) _,fun i => near_children hp hs (hb i.1) (hd i.1) i.2,
    ?_,?_,hcost.trans ?_⟩
  · rintro ⟨i,_⟩
    cases i
    · exact hE false
    exact hE true
  · rw [pair_sums,Fintype.sum_bool,Fintype.card_prod,Fintype.card_bool]
    simp only [z,q,c,half,blend,Bool.not_false,Bool.not_true,Nat.cast_mul,Nat.cast_ofNat]
    module
  · have hsq : (2*ρ*b)^2 = 2/3 := by rw [mul_pow,mul_pow,rho_sq,b_sq]; norm_num
    have hnn : 0 ≤ 1 - 2*ρ*b := by nlinarith
    have heq : z false - z true = (1 - 2*ρ*b) • (c false - c true) := by
      simp only [z,q,blend,Bool.not_false,Bool.not_true]
      module
    simp only [Fintype.card_prod,Fintype.card_bool,show 2*2 = 4 by rfl,
      saving_four,Nat.cast_ofNat]
    rw [dist_eq_norm,heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg hnn,← dist_eq_norm,
      centers_regular hp hs false true (by decide)]
    linear_combination -2*s*coeff - 2*b*s*rho_sq

theorem rooted_double (ih : Rooted ι) : Rooted (ι × Bool) := by
  intro d s p hs hp L hL hl
  let L' := fun z => L z ∧ ∀ j, dist z (p (j,false)) ^ 2 = dist z (p (j,true)) ^ 2
  have stable : Stable L' := by
    intro x hx y hy r
    exact ⟨hL _ hx.1 _ hy.1 _,fun j => bisect_stable _ _ _ (hx.2 j) _ (hy.2 j) _⟩
  have good : ∀ i, L' (center p i) := fun i =>
    ⟨hL _ (hl _) _ (hl _) _,centers_bisect hp i⟩
  obtain ⟨q,E,w,hq,hnear,hlink,hsum,hcost⟩ :=
    ih (center p) (mul_pos rho_pos hs) (centers_regular hp hs) L' stable good
  let z := fun i => blend ρ (center p i) (q i)
  have distz : ∀ i, dist (q i) (z i) ≤ (1-ρ)*(b*(ρ*s)) := by
    intro i
    rw [show z i = _ from rfl,blend_last _ rho_lt.le]
    exact mul_le_mul_of_nonneg_left (hnear i) (sub_nonneg.mpr rho_lt.le)
  obtain ⟨F,linked,bd⟩ := attach_root hlink z distz
  refine ⟨fun i => z i.1,F,w,fun i => hL _ (good i.1).1 _ (hq i.1).1 _,
    fun i => near_children hp hs ((hq i.1).2 i.1) (hnear i.1) i.2,
    fun i => linked i.1,?_,?_⟩
  · rw [pair_sums,hsum,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    module
  apply bd.trans
  apply (add_le_add_right hcost _).trans_eq
  rw [Fintype.card_prod,Fintype.card_bool,saving_double,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination (Fintype.card ι : ℝ)*s*budget

theorem rooted_exists (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = 2^(m+2) ∧ Rooted ι := by
  induction m with
  | zero => exact ⟨Bool × Bool,inferInstance,by simp,rooted_four⟩
  | succ m ih =>
    obtain ⟨ι,hι,hc,h⟩ := ih
    exact ⟨ι × Bool,inferInstance,by rw [Fintype.card_prod,hc,Fintype.card_bool,← pow_succ],
      rooted_double h⟩


#print axioms rooted_exists
end NP
end
