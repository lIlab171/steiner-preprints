import NP.Rooted

/-! Connect the barycenter of a dyadic group of coordinate vertices to zero. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Pairing ST
namespace NP
variable {ι : Type} [Fintype ι] {d m h : ℕ}

theorem sum_norm {p : ι → Fin d} (hi : Function.Injective p) :
    ‖∑ i, axis (p i)‖ ^ 2 = (Fintype.card ι : ℝ) / 2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  have he (i : ι) : ⟪axis (p i),∑ j, axis (p j)⟫ = 1 / 2 := by
    rw [inner_sum,sum_eq_single i,axis_inner,atom_self]
    · intro j _ hj
      rw [axis_inner,atom_of_ne (hi.ne hj),zero_div]
    simp
  simp only [he,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem center_size {p : ι → Fin d} (hi : Function.Injective p)
    (hc : 0 < Fintype.card ι) {w : Point d}
    (hw : ∑ i, axis (p i) = (Fintype.card ι : ℝ) • w) :
    dist (0 : Point d) w = ρ / Real.sqrt (Fintype.card ι) := by
  have h := sum_norm hi
  rw [hw,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),mul_pow] at h
  rw [dist_zero_left]
  apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg rho_pos.le (Real.sqrt_nonneg _))).mp
  rw [div_pow,rho_sq,Real.sq_sqrt (by positivity)]
  apply mul_left_cancel₀ (show (Fintype.card ι : ℝ)^2 ≠ 0 by positivity)
  rw [h]
  field_simp
  ring

def Hub (U : Finset (Fin d)) (r : ℝ) : Prop :=
  ∃ F : Finset (Edge d), (∀ i ∈ U, (graph F).Reachable 0 (axis i)) ∧
    cost F ≤ C * U.card + r

theorem dyadic_hub (U : Finset (Fin d)) (hc : U.card = 2^(m+2)) :
    Hub U (ρ / Real.sqrt U.card) := by
  obtain ⟨ι,hι,hn,hr⟩ := rooted_exists m
  let f : ι ≃ ↥U := Fintype.equivOfCardEq (by simp [hc,hn])
  let p (i : ι) : Fin d := f i
  have hp : Function.Injective p := Subtype.val_injective.comp f.injective
  have he : Regular (fun i => axis (p i)) 1 := fun _ _ hij => axis_dist (hp.ne hij)
  obtain ⟨q,E,w,_,hq,hl,hs,hcost⟩ :=
    hr _ one_pos he (fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ => trivial)
  have hw := center_size hp (by rw [hn]; positivity) hs
  obtain ⟨F,hlF,hF⟩ := attach_root hl (fun i => axis (p i))
    (r := b*1) (fun i => by rw [dist_comm]; exact hq i)
  let A : Finset (Edge d) := {(0,w)}
  refine ⟨A ∪ F,?_,(cost_union A F).trans ?_⟩
  · intro i hi
    have hz : (graph (A ∪ F)).Reachable 0 w :=
      Net.reach_edge (Or.inl (mem_union_left _ (mem_singleton_self _)))
    obtain ⟨j,hj⟩ := f.surjective ⟨i,hi⟩
    have hi' : p j = i := congrArg Subtype.val hj
    rw [← hi']
    exact hz.trans ((hlF j).mono (Net.graph_mono subset_union_right))
  have ha : cost A = ρ / Real.sqrt (Fintype.card ι) := by simpa [A,cost] using hw
  rw [ha,hc,← hn]
  linarith only [hF,hcost,saving_nonneg (Fintype.card ι)]

theorem hub_union {U V : Finset (Fin d)} {r s : ℝ} (h : Hub U r) (g : Hub V s)
    (hd : Disjoint U V) : Hub (U ∪ V) (r+s) := by
  obtain ⟨E,he,hE⟩ := h
  obtain ⟨F,hf,hF⟩ := g
  refine ⟨E ∪ F,?_,(cost_union E F).trans ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (he i hi).mono (Net.graph_mono subset_union_left)
    exact (hf i hi).mono (Net.graph_mono subset_union_right)
  rw [card_union_of_disjoint hd,Nat.cast_add]
  linarith

theorem Hub.mono {U : Finset (Fin d)} {r s : ℝ} (h : Hub U r) (hr : r ≤ s) : Hub U s := by
  obtain ⟨F,hf,hF⟩ := h
  exact ⟨F,hf,hF.trans (add_le_add_left hr _)⟩

#print axioms center_size
#print axioms dyadic_hub
end NP
end
