import NP.Embed

/-! Normalization preserves the ratio, in any ambient dimension. -/
noncomputable section
open scoped Classical Topology
open Finset CG CG.Pairing ST Filter
namespace NP
variable {d e n t : ℕ} {ι : Type} [Fintype ι] {a : ℝ}

theorem scale_le (P : Finset (Point d)) (ha : 0 < a) :
    S (P.image (a • ·)) ≤ a * S P ∧ M (P.image (a • ·)) ≤ a * M P := by
  rw [mul_comm a,mul_comm a,← div_le_iff₀ ha,← div_le_iff₀ ha]
  constructor
  · apply le_S
    intro T hc
    rw [div_le_iff₀ ha,mul_comm]
    exact (S_le (map_network (a • ·) hc)).trans (cost_scale ha _)
  apply le_M
  intro T hi hc
  rw [div_le_iff₀ ha,mul_comm]
  refine (M_le ?_ (map_network (a • ·) hc)).trans (cost_scale ha _)
  intro b hb
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  exact ⟨mem_image_of_mem _ (hi v hv).1,mem_image_of_mem _ (hi v hv).2⟩

theorem scale_eq (P : Finset (Point d)) (ha : 0 < a) :
    S (P.image (a • ·)) = a * S P ∧ M (P.image (a • ·)) = a * M P := by
  obtain ⟨hs,hm⟩ := scale_le (P.image (a • ·)) (inv_pos.mpr ha)
  have id' : (a⁻¹ • ·) ∘ (a • ·) = (id : Point d → Point d) := by
    ext x
    simp [smul_smul,ha.ne']
  rw [image_image,id',image_id,inv_mul_eq_div,le_div_iff₀ ha,mul_comm] at hs hm
  exact ⟨(scale_le P ha).1.antisymm hs,(scale_le P ha).2.antisymm hm⟩

def normal (i : ι) (p : ι → Point d) (j : ι) := (M (pts p))⁻¹ • (p j - p i)

theorem normalized (i : ι) {p : ι → Point d} (hm : 0 < M (pts p)) :
    normal i p i = 0 ∧ M (pts (normal i p)) = 1 ∧
    S (pts (normal i p)) / M (pts (normal i p)) = S (pts p) / M (pts p) ∧
    ∀ j k, dist (normal i p j) (normal i p k) = dist (p j) (p k) / M (pts p) := by
  let q j := p j - p i
  have h := Transport.congruent (p := q) (q := p) fun j k => dist_sub_right _ _ _
  obtain ⟨hS,hM⟩ := scale_eq (pts q) (inv_pos.mpr hm)
  unfold pts at *
  rw [image_image,h.1,inv_mul_eq_div] at hS
  rw [image_image,h.2,inv_mul_cancel₀ hm.ne'] at hM
  refine ⟨by simp [normal],hM,?_,?_⟩
  · change S (univ.image (((M (univ.image p))⁻¹ • ·) ∘ q)) / _ = _
    rw [hS,show M (univ.image (normal i p)) = 1 from hM,div_one]
  intro j k
  rw [normal,normal,pts,scale_dist (inv_pos.mpr hm).le,dist_sub_right,inv_mul_eq_div]

theorem normalize_into (p : ι → Point d) (i : ι) (he : Fintype.card ι ≤ e+1)
    (hm : 0 < M (pts p)) :
    ∃ q : ι → Point e, q i = 0 ∧ M (pts q) = 1 ∧
    S (pts q) / M (pts q) = S (pts p) / M (pts p) ∧
    ∀ j k, dist (q j) (q k) = dist (p j) (p k) / M (pts p) := by
  obtain ⟨u,_,hd⟩ := compress p i he
  obtain ⟨hs,hM⟩ := Transport.congruent hd
  change S (pts u) = S (pts p) at hs
  change M (pts u) = M (pts p) at hM
  obtain ⟨hz,hm',hr,hd'⟩ := normalized i (hM.symm ▸ hm : 0 < M (pts u))
  refine ⟨normal i u,hz,hm',hr.trans ?_,fun j k => (hd' j k).trans ?_⟩
  · rw [hs,hM]
  rw [hd,hM]

#print axioms scale_eq
#print axioms normalize_into
end NP
end
