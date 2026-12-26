import ST.Path

/-! Reroot a full tree at one specified leaf and follow the other
specified occurrence. Replace these two leaves by their merged weight
without increasing the normalized value. Multiplicities are essential. -/
noncomputable section
open scoped Classical
open CG.Tree
namespace ST.Queue

variable {x y z w : ℝ}

theorem expose {u : CG.Tree ℝ} (v : CG.Tree ℝ) (h : x ∈ bag u) :
    ∃ t, bag u + bag v = x ::ₘ bag t ∧ top u v = top (leaf x) t := by
  induction u generalizing v with
  | leaf y =>
    have e : x = y := by simpa using h
    subst y
    exact ⟨v,by simp,rfl⟩
  | fork a b ha hb =>
    rcases Multiset.mem_add.mp h with hx | hx
    · obtain ⟨t,ht,he⟩ := ha (fork b v) hx
      refine ⟨t,?_,?_⟩
      · rw [bag,add_assoc,← ht,bag]
      · rw [← he,top,top,ev,ev,turn]
    · obtain ⟨t,ht,he⟩ := hb (fork a v) hx
      refine ⟨t,?_,?_⟩
      · rw [bag,add_comm (bag a),add_assoc,← ht,bag]
      · rw [← he,top,top,ev,ev,pair_comm,turn]

theorem expose_top {u v : CG.Tree ℝ} {S : Multiset ℝ} (h : bag u + bag v = x ::ₘ S) :
    ∃ t, bag t = S ∧ top u v = top (leaf x) t := by
  have hm : x ∈ bag u + bag v := by rw [h]; simp
  rcases Multiset.mem_add.mp hm with hx | hx
  · obtain ⟨t,ht,he⟩ := expose v hx
    exact ⟨t,(Multiset.cons_inj_right x).mp (ht.symm.trans h),he⟩
  · obtain ⟨t,ht,he⟩ := expose u hx
    rw [add_comm] at ht
    exact ⟨t,(Multiset.cons_inj_right x).mp (ht.symm.trans h),(edge_comm ..).trans he⟩

theorem follow {u : CG.Tree ℝ} (h : z ∈ bag u) :
    ∃ L : Spine, bag u = z ::ₘ side L ∧ ev u = walk L (point z) := by
  induction u with
  | leaf y =>
    have e : z = y := by simpa using h
    subst y
    exact ⟨[],rfl,rfl⟩
  | fork a b ha hb =>
    rcases Multiset.mem_add.mp h with hz | hz
    · obtain ⟨L,hl,he⟩ := ha hz
      refine ⟨b::L,?_,?_⟩
      · rw [bag,add_comm,hl,Multiset.add_cons,side_cons]
      · rw [ev,pair_comm,he]; rfl
    · obtain ⟨L,hl,he⟩ := hb hz
      refine ⟨a::L,?_,?_⟩
      · rw [bag,hl,Multiset.add_cons,side_cons]
      · rw [ev,he]; rfl

theorem Coeff.Good.swap_scaled {m : Coeff} (hm : m.Good) (ho : m.b ≤ m.c)
    {u v : CG.Tree ℝ} (hu : ∀ y ∈ bag u, 0 < y ∧ y ≤ z)
    (hv : ∀ w ∈ bag v, 0 < w ∧ w ≤ x) :
    m.eval (pair (ev v) (ev u)) (pair (point x) (point z)) ≤
      m.eval (pair (point x) (ev u)) (pair (ev v) (point z)) := by
  obtain ⟨s,y,hs,hy,hyz,ey⟩ := ev_range hu
  obtain ⟨t,w,ht,hw,hwx,ew⟩ := ev_range hv
  rw [ey,ew,pair_scale,pair_comm (point x),m.score_scale]
  have he : ∀ p q, m.eval (scale (t*s) p) q = (s*t) * m.eval p q := by
    intro p q
    simp only [eval,scale]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (exchange hm ho hy hyz hwx) (mul_pos hs ht).le

theorem swap_path (hx : 0 < x) (hz : 0 < z) (u v : CG.Tree ℝ) (L : Spine)
    (h : ∀ y ∈ bag u + (side L + bag v), 0 < y ∧ y ≤ x ∧ y ≤ z) :
    ∃ t : CG.Tree ℝ, bag t = bag u + (side L + bag v) ∧
      factor x z * top (leaf (step x z)) t ≤
        edge (pair (point x) (ev u)) (walk L (pair (ev v) (point z))) := by
  have hu (y : ℝ) (hy : y ∈ bag u) := h y (Multiset.mem_add.mpr (.inl hy))
  have hv (y : ℝ) (hy : y ∈ bag v) := h y
    (Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inr hy))))
  obtain ⟨m,hm,he⟩ := Coeff.path_coeff L fun y hy =>
    (h y (Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl hy))))).1
  rw [he]
  rcases le_total m.b m.c with ho | ho
  · refine ⟨chain L.reverse (fork v u),?_,?_⟩
    · rw [bag_chain,side_reverse,bag,← add_assoc,add_comm _ (bag u)]
    · rw [top,ev,ev_chain,ev,← edge_scale,← pair_point hx hz,walk_reverse,he]
      exact hm.swap_scaled ho (fun y hy => ⟨(hu y hy).1,(hu y hy).2.2⟩)
        (fun y hy => ⟨(hv y hy).1,(hv y hy).2.1⟩)
  · refine ⟨chain L (fork u v),?_,?_⟩
    · rw [bag_chain,bag,add_left_comm]
    · rw [top,ev,ev_chain,ev,← edge_scale,← pair_point hx hz,he]
      have hi := hm.flip.swap_scaled (x := z) (z := x) (u := v) (v := u) ho
        (fun y hy => ⟨(hv y hy).1,(hv y hy).2.1⟩)
        (fun y hy => ⟨(hu y hy).1,(hu y hy).2.2⟩)
      rw [Coeff.flip_eval,Coeff.flip_eval,pair_comm (point z) (point x),
        pair_comm (ev u) (point x),pair_comm (point z) (ev v)] at hi
      exact hi

theorem contract {a b : CG.Tree ℝ} {S : Multiset ℝ}
    (hx : 0 < x) (hz : 0 < z) (hne : S ≠ 0)
    (h : ∀ y ∈ S, 0 < y ∧ y ≤ x ∧ y ≤ z)
    (hab : bag a + bag b = x ::ₘ z ::ₘ S) :
    ∃ t, bag t = S ∧ factor x z * top (leaf (step x z)) t ≤ top a b := by
  obtain ⟨q,hq,he⟩ := expose_top hab
  obtain ⟨L,hl,hv⟩ := follow (u := q) (z := z) (by rw [hq]; simp)
  have es := (Multiset.cons_inj_right z).mp (hl.symm.trans hq)
  subst S
  rw [he,top,ev,hv]
  cases L with
  | nil => exact (hne rfl).elim
  | cons u L =>
    induction L using List.reverseRecOn with
    | nil =>
      refine ⟨u,by simp,le_of_eq ?_⟩
      change factor x z * edge (point (step x z)) (ev u) = edge (point x) (pair (ev u) (point z))
      rw [← edge_scale,← pair_point hx hz,turn,pair_comm (point z)]
    | append_singleton L v _ =>
      have e : side (u :: (L ++ [v])) = bag u + (side L + bag v) := by
        simp [side]
      rw [e] at h ⊢
      have ew : walk (u :: (L ++ [v])) (point z) =
          pair (ev u) (walk L (pair (ev v) (point z))) := by simp [walk]
      rw [ew,← turn]
      exact swap_path hx hz u v L h

/-- A bound on every possible binary tree with this multiset of leaves. -/
def Lower (S : Multiset ℝ) (r : ℝ) : Prop :=
  ∀ a b, bag a + bag b = S → r ≤ top a b

theorem two (x z : ℝ) : Lower (x ::ₘ z ::ₘ 0) (edge (point x) (point z)) := by
  intro a b hab
  obtain ⟨u,hu,he⟩ := expose_top hab
  rw [he,bag_point hu]
  exact le_rfl

theorem merge {S : Multiset ℝ} {r : ℝ} (hx : 0 < x) (hz : 0 < z) (hne : S ≠ 0)
    (h : ∀ y ∈ S, 0 < y ∧ y ≤ x ∧ y ≤ z) (hr : Lower (step x z ::ₘ S) r) :
    Lower (x ::ₘ z ::ₘ S) (factor x z * r) := by
  intro a b he
  obtain ⟨t,ht,hle⟩ := contract hx hz hne h he
  refine (mul_le_mul_of_nonneg_left (hr (leaf (step x z)) t ?_) (factor_pos hx hz).le).trans hle
  simp [ht]

end ST.Queue
end
