import NP.Normalize

/-! Injective labels are dense even with the normalization imposed. -/
noncomputable section
open scoped Classical Topology
open Finset CG CG.Pairing ST Filter
namespace NP
variable {d e n t : ℕ} {ι : Type} [Fintype ι] {a : ℝ}

theorem approx_labels {q : ι → Point d} (hc : 2 ≤ (pts q).card) (ha : 0 < a) :
    ∃ p : ι → Point d, Function.Injective p ∧ dist p q ≤ a := by
  obtain ⟨x,_,y,_,hxy⟩ := Finset.one_lt_card.mp hc
  have aux (U : Finset ι) :
      ∃ p : ι → Point d, Set.InjOn p (↑U : Set ι) ∧ ∀ i ∈ U, dist (p i) (q i) ≤ a := by
    induction U using Finset.induction_on with
    | empty => exact ⟨q,by simp,by simp⟩
    | @insert i U hi ih =>
      obtain ⟨p,hp,hd⟩ := ih
      obtain ⟨v,hv⟩ : ∃ v, q i ≠ v := by
        by_cases h : q i = x
        · exact ⟨y,h ▸ hxy⟩
        exact ⟨x,h⟩
      obtain ⟨z,hz,hz'⟩ := fresh (U.image p) hv ha
      let u := Function.update p i z
      have hu (j : ι) (hj : j ∈ U) : u j = p j :=
        Function.update_of_ne (by rintro rfl; contradiction) _ _
      have hi' : u i = z := Function.update_self _ _ _
      refine ⟨u,?_,?_⟩
      · rw [coe_insert,Set.injOn_insert (show i ∉ (U : Set ι) from hi)]
        constructor
        · intro j hj k hk he
          rw [hu j hj,hu k hk] at he
          exact hp hj hk he
        rintro ⟨j,hj,he⟩
        rw [hi',hu j hj] at he
        exact hz (mem_image.mpr ⟨j,hj,he⟩)
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [hi']; exact hz'.le
      rw [hu _ hj]
      exact hd _ hj
  obtain ⟨p,hp,hd⟩ := aux univ
  exact ⟨p,fun _ _ => hp (mem_univ _) (mem_univ _),
    (dist_pi_le_iff ha.le).mpr fun i => hd i (mem_univ i)⟩

theorem spread (i : ι) {q : ι → Point d} (hz : q i = 0) (hm : M (pts q) = 1) :
    ∃ p : ℕ → ι → Point d, (∀ m, Function.Injective (p m)) ∧ (∀ m, p m i = 0) ∧
      (∀ m, M (pts (p m)) = 1) ∧ Tendsto p atTop (𝓝 q) ∧
      Tendsto (fun m => S (pts (p m)) / M (pts (p m))) atTop (𝓝 (S (pts q) / M (pts q))) := by
  letI : Nonempty ι := ⟨i⟩
  have hc : 2 ≤ (pts q).card := pos_card (by rw [hm]; norm_num)
  choose u hu hdu using fun m : ℕ => approx_labels hc (by positivity : 0 < 1/((m:ℝ)+1))
  have hl : Tendsto u atTop (𝓝 q) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hdu tendsto_one_div_add_atTop_nhds_zero_nat)
  have hM : Tendsto (fun m => M (pts (u m))) atTop (𝓝 (M (pts q))) :=
    (continuous_M.tendsto q).comp hl
  have hp (m : ℕ) : 0 < M (pts (u m)) := M_pos (by rw [pts_exact (hu m)]; exact hc.trans (pts_card q))
  have hn (m : ℕ) := normalized i (hp m)
  refine ⟨fun m => normal i (u m),?_,fun m => (hn m).1,fun m => (hn m).2.1,?_,?_⟩
  · intro m j k he
    change normal i (u m) j = normal i (u m) k at he
    have h := (hn m).2.2.2 j k
    rw [he,dist_self] at h
    exact hu m (dist_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (hp m).ne'))
  · apply tendsto_pi_nhds.mpr
    intro j
    have h := (hM.inv₀ (by simp [hm])).smul
      (((tendsto_pi_nhds.mp hl) j).sub ((tendsto_pi_nhds.mp hl) i))
    simpa only [hz,hm,inv_one,one_smul,sub_zero] using h
  simp_rw [fun m => (hn m).2.2.1]
  exact ((continuous_S.tendsto q).comp hl).div hM (by simp [hm])

#print axioms spread
end NP
end
