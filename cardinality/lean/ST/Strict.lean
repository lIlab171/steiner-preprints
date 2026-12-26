import ST.Isom

/-! Strict exchange. If no cherry of the required weights occurs at
either end, both cross inequalities are strict, even when x = z.
They remain strict when the path is read backwards. -/
noncomputable section
open scoped Classical
open CG.Tree

namespace ST.Queue
variable {x y z w : ℝ}

theorem ev_lt {a : CG.Tree ℝ} (h : ∀ y ∈ bag a, 0 < y ∧ y ≤ x) (hne : a ≠ leaf x) :
    ∃ (d z : ℝ), 0 < d ∧ 0 < z ∧ z < x ∧ ev a = scale d (point z) := by
  cases a with
  | leaf z =>
    have hz := h z (by simp)
    exact ⟨1,z,one_pos,hz.1,hz.2.lt_of_ne (by rintro rfl; contradiction),by simp⟩
  | fork u v =>
    obtain ⟨d,y,hd,hy,hyx,ey⟩ := ev_range (a := u)
      fun t ht => h t (Multiset.mem_add.mpr (.inl ht))
    obtain ⟨e,z,he,hz,hzx,ez⟩ := ev_range (a := v)
      fun t ht => h t (Multiset.mem_add.mpr (.inr ht))
    have hs := step_mono hy hz hyx hzx
    have hx := hy.trans_le hyx
    rw [step_same hx] at hs
    refine ⟨d*e*factor y z,step y z,mul_pos (mul_pos hd he) (factor_pos hy hz),
      step_pos hy hz,hs.trans_lt (by linarith),?_⟩
    rw [ev,ey,ez,pair_scale,pair_point hy hz,scale_scale]

namespace Coeff

theorem exchange_lt {m : Coeff} (h : Good m) (ho : m.b ≤ m.c)
    (hy : 0 < y) (hyz : y < z) (hw : w < x) :
    m.score w y z x < m.score x y z w := by
  rw [← sub_pos,exchange_identity]
  have hz := hy.trans hyz
  have h₁ := sub_nonneg.mpr ho
  have h₂ : 0 < 4*m.a + 2*m.c - 6*m.b + m.d := by linarith only [h.hc,h.hd,h.bnd]
  have h₃ := sub_pos.mpr hyz
  exact mul_pos (sub_pos.mpr hw) (by positivity)

theorem Good.swap_lt {m : Coeff} (hm : m.Good) (ho : m.b ≤ m.c)
    {u v : CG.Tree ℝ} (hu : ∀ y ∈ bag u, 0 < y ∧ y ≤ z)
    (hv : ∀ w ∈ bag v, 0 < w ∧ w ≤ x) (heu : u ≠ leaf z) (hev : v ≠ leaf x) :
    m.eval (pair (ev v) (ev u)) (pair (point x) (point z)) <
      m.eval (pair (point x) (ev u)) (pair (ev v) (point z)) := by
  obtain ⟨s,y,hs,hy,hyz,ey⟩ := ev_lt hu heu
  obtain ⟨t,w,ht,hw,hwx,ew⟩ := ev_lt hv hev
  rw [ey,ew,pair_scale,pair_comm (point x),m.score_scale]
  have he : ∀ p q, m.eval (scale (t*s) p) q = (s*t) * m.eval p q := by
    intro p q
    simp only [eval,scale]
    ring
  rw [he]
  exact mul_lt_mul_of_pos_left (exchange_lt hm ho hy hyz hwx) (mul_pos hs ht)

end Coeff

theorem strict_path (u v : CG.Tree ℝ) (L : Spine)
    (h : ∀ y ∈ bag u + (side L + bag v), 0 < y ∧ y ≤ x ∧ y ≤ z)
    (heu : u ≠ leaf z) (hev : v ≠ leaf x) :
    ∃ t : CG.Tree ℝ, bag t = bag u + (side L + bag v) ∧
      top (fork (leaf x) (leaf z)) t <
        top (fork (leaf x) u) (chain L (fork v (leaf z))) := by
  have hu (y : ℝ) (hy : y ∈ bag u) := h y (Multiset.mem_add.mpr (.inl hy))
  have hv (y : ℝ) (hy : y ∈ bag v) := h y
    (Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inr hy))))
  obtain ⟨m,hm,he⟩ := Coeff.path_coeff L fun y hy =>
    (h y (Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl hy))))).1
  simp only [top,ev_chain,ev]
  rw [he]
  rcases le_total m.b m.c with ho | ho
  · refine ⟨chain L.reverse (fork v u),?_,?_⟩
    · rw [bag_chain,side_reverse,bag,← add_assoc,add_comm _ (bag u)]
    · rw [ev_chain,ev,walk_reverse,he]
      exact hm.swap_lt ho (fun y hy => ⟨(hu y hy).1,(hu y hy).2.2⟩)
        (fun y hy => ⟨(hv y hy).1,(hv y hy).2.1⟩) heu hev
  · refine ⟨chain L (fork u v),?_,?_⟩
    · rw [bag_chain,bag,add_left_comm]
    · rw [ev_chain,ev,he]
      have hi := hm.flip.swap_lt (x := z) (z := x) (u := v) (v := u) ho
        (fun y hy => ⟨(hv y hy).1,(hv y hy).2.1⟩)
        (fun y hy => ⟨(hu y hy).1,(hu y hy).2.2⟩) hev heu
      rw [Coeff.flip_eval,Coeff.flip_eval,pair_comm (point z) (point x),
        pair_comm (ev u) (point x),pair_comm (point z) (ev v)] at hi
      exact hi

open Shape

theorem cherry {a b : CG.Tree ℝ} {S : Multiset ℝ}
    (hne : S ≠ 0) (h : ∀ y ∈ S, 0 < y ∧ y ≤ x ∧ y ≤ z)
    (hab : bag a + bag b = x ::ₘ z ::ₘ S) (hmin : Lower (x ::ₘ z ::ₘ S) (top a b)) :
    ∃ t, bag t = S ∧ U a b (fork (leaf x) (leaf z)) t := by
  obtain ⟨q,hq,he⟩ := Shape.expose_top hab
  obtain ⟨L,hl,hv⟩ := Shape.follow (p := q) (z := z) (by rw [hq]; simp)
  have es := (Multiset.cons_inj_right z).mp (hl.symm.trans hq)
  subst S
  have hh := he.trans (.branches (.refl _) hv)
  cases L with
  | nil => exact (hne rfl).elim
  | cons u L =>
    rw [chain_cons] at hh
    have ht := hh.trans (U.slide ..).symm
    induction L using List.reverseRecOn with
    | nil =>
      exact ⟨u,by simp,hh.trans ((U.branches (.refl _) (.swap ..)).trans (U.slide ..).symm)⟩
    | append_singleton L v _ =>
      have e : side (u :: (L ++ [v])) = bag u + (side L + bag v) := by simp [side]
      rw [e] at h hmin ⊢
      rw [chain_append] at ht
      by_cases eu : u = leaf z
      · subst u
        refine ⟨chain L (fork v (leaf z)),?_,ht⟩
        simp only [bag_chain,bag,add_comm,add_left_comm,add_assoc]
      by_cases ev : v = leaf x
      · subst v
        refine ⟨chain L.reverse (fork (leaf x) u),?_,ht.trans (Shape.across L _ _)⟩
        simp only [bag_chain,side_reverse,bag,add_comm,add_left_comm,add_assoc]
      obtain ⟨t,hg,hs⟩ := strict_path u v L h eu ev
      have ht' : top a b = top (fork (leaf x) u) (chain L (fork v (leaf z))) := ht.top
      rw [← ht'] at hs
      exact (not_lt.mpr (hmin (fork (leaf x) (leaf z)) t (by simp [hg])) hs).elim

end ST.Queue
end
