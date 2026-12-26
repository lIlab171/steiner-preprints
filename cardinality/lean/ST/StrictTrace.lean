import ST.Primitive
import ST.Rigidity

/-! Strict trace comparison and the equality case for the queue tree. -/
noncomputable section
open scoped Topology Classical
open Filter Finset Set Real
namespace ST.Primitive
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {x : ι → ℝ} {y : κ → ℝ}

def total (x : ι → ℝ) (s : ℝ) := ∑ i, F (x i) s

theorem total_zero (x : ι → ℝ) : Tendsto (total x) (𝓝[>] 0) (𝓝 0) := by
  simpa only [sum_const_zero] using tendsto_finset_sum univ (fun i _ => at_zero (x i))

theorem total_infty (hx : ∀ i, 0 ≤ x i) : Tendsto (total x) atTop (𝓝 (π*∑ i, x i)) := by
  rw [mul_sum]
  exact tendsto_finset_sum univ fun i _ => at_infty (hx i)

theorem total_deriv (x : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (total x) (log (∏ i, (1+s^2*(x i)^2))/s^2) s := by
  rw [Real.log_prod _ _ (fun i _ => by positivity),Finset.sum_div]
  simp only [← mul_pow]
  exact HasDerivAt.sum fun i _ => deriv (x i) hs

theorem sums_lt (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (h : ∀ t : ℝ, 0 < t → (∏ i, (1+t*(x i)^2)) < ∏ j, (1+t*(y j)^2)) :
    (∑ i, x i) < ∑ j, y j := by
  let f := total y - total x
  have hm : StrictMonoOn f (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · intro s hs
      exact ((total_deriv y hs).sub (total_deriv x hs)).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      intro s hs
      have hp : 0 < s := hs
      rw [show _root_.deriv f s = _ from ((total_deriv y hp).sub (total_deriv x hp)).deriv]
      exact sub_pos.mpr (div_lt_div_of_pos_right (log_lt_log (prod_pos (fun i _ => by positivity))
        (h _ (by positivity))) (by positivity))
  have h0 : 0 ≤ f 1 := by
    have hl : Tendsto f (𝓝[>] 0) (𝓝 (0-0)) := (total_zero y).sub (total_zero x)
    rw [sub_zero] at hl
    apply le_of_tendsto hl
    filter_upwards [eventually_mem_nhdsWithin,Eventually.filter_mono
      nhdsWithin_le_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with s hs hs'
    exact (hm hs (show (0:ℝ) < 1 by norm_num) hs').le
  have h1 : f 1 < f 2 := hm (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 2 by norm_num) one_lt_two
  have h2 : f 2 ≤ π*(∑ j, y j) - π*(∑ i, x i) := by
    apply ge_of_tendsto ((total_infty hy).sub (total_infty hx))
    filter_upwards [eventually_gt_atTop (2:ℝ)] with s hs
    exact (hm (show (0:ℝ) < 2 by norm_num) (show 0 < s by linarith) hs).le
  exact lt_of_mul_lt_mul_left (sub_pos.mp ((h0.trans_lt h1).trans_le h2)) pi_pos.le

end ST.Primitive

namespace ST
open CG CG.Tree CG.Pairing Queue
namespace Spectral
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {B K : ι → ι → ℝ} {D L : κ → κ → ℝ}

theorem trace_lt (hb : CG.Lap B) (hs : CG.Square K B)
    (hd : CG.Lap D) (ht : CG.Square L D)
    (h : ∀ t : ℝ, 0 < t → (1 + t • Matrix.of K).det < (1 + t • Matrix.of L).det) :
    CG.tr B < CG.tr D := by
  obtain ⟨x,hx,ex,dx⟩ := values hb hs
  obtain ⟨y,hy,ey,dy⟩ := values hd ht
  rw [ex,ey]
  apply Primitive.sums_lt hx hy
  intro t ht
  rw [← dx,← dy]
  exact h t ht

end Spectral

namespace Queue
variable {ι : Type} [Fintype ι] {n : ℕ} {a b : CG.Tree ι}
  {u v : CG.Tree (Fin n)} {D : ι → ι → ℝ}

theorem trace_eq_iff (hr : Run (seeds n) u v) (hf : Full a b)
    (hn : Fintype.card ι = n) (hd : Lap D) (hs : Square (gram a b) D) :
    ρ * tr D = E n ↔ Shape.Same a b u v := by
  obtain ⟨B,hb,ht⟩ := (gram_lap hr.full.all).root
  have h2 : 2 ≤ n := by simpa only [Fintype.card_fin] using hr.full.card
  have he : Energy n (ρ * tr B) := by
    rw [Energy,if_pos h2]
    exact ⟨u,v,B,hr,hb,ht,rfl⟩
  rw [← he.unique (energy n)]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    have hi : tr B < tr D := by
      apply Spectral.trace_lt hb ht hd hs
      intro t hp
      exact (determinant hr hf hn hp).lt_of_ne
        (Ne.symm (mt (determinant_eq_iff hr hf hn hp).mp hne))
    exact (mul_lt_mul_of_pos_left hi rho_pos).ne h.symm
  · intro h
    have hc : Fintype.card ι = Fintype.card (Fin n) := by simpa only [Fintype.card_fin]
    have hi : tr D ≤ tr B := by
      apply Spectral.trace_order hd hs hb ht hc
      intro t hp
      exact ((determinant_eq_iff hr hf hn hp).mpr h).le
    exact congrArg (ρ * ·) (hi.antisymm (Spectral.minimum hr.full hr.best hf hc hb ht hd hs))

end Queue
end ST
end
