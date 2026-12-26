import NP.First

/-! Sharp dimension threshold on both exact families and their plateaux. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST
namespace NP
variable {d n t : ℕ} {P : Finset (Point d)}

theorem affine_card (h₂ : 2 ≤ P.card)
    (ha : AffineIndependent ℝ (fun x : ↥P => (x : Point d))) : P.card ≤ d + 1 := by
  obtain ⟨x,hx⟩ := many_nonempty h₂
  let i : ↥P := ⟨x,hx⟩
  have hl := (affineIndependent_iff_linearIndependent_vsub ℝ _ i).mp ha
  have hc := hl.fintype_card_le_finrank
  have he : Fintype.card {j : ↥P // j ≠ i} = P.card - 1 := by
    rw [Fintype.card_subtype_compl (fun j => j = i)]
    simp
  rw [finrank_euclideanSpace_fin,he] at hc
  omega

theorem equi_card (h₂ : 2 ≤ P.card) (h : Equidistant P) : P.card ≤ d+1 := by
  obtain ⟨a,ha,hd⟩ := h
  let f (x : Point d) := a⁻¹ • x
  have hu : UnitSimplex P.card (P.image f) := by
    constructor
    · rw [card_image_of_injective _ (smul_right_injective _ (inv_ne_zero ha.ne'))]
    intro x hx y hy hh
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    rw [show dist (f p) (f q) = a⁻¹ * dist p q from scale_dist (inv_pos.mpr ha).le p q,
      hd _ hp _ hq (fun h' => hh (congrArg f h')),inv_mul_cancel₀ ha.ne']
  exact hu.1.symm.trans_le (affine_card (h₂.trans_eq hu.1.symm) hu.affine)

theorem window_dimension (hn : 2 ≤ n) (he : Eligible n) (hw : Window n t) (hd : 0 < d) :
    rnd (n+t) d = rn (n+t) ↔ n-1 ≤ d := by
  constructor
  · intro h
    obtain ⟨P,h₂,hc,_,hr⟩ := compact_rnd (show 2 ≤ n+t by omega) hd
    obtain ⟨heq,hs⟩ := limit_support hn he hw h₂ hc (hr.trans h)
    have := equi_card h₂ hs
    omega
  intro h
  exact sufficient_dim (by omega) (by rw [first_window hn he hw]; omega)

theorem dimension512_513 (hd : 0 < d) :
    (rnd 512 d = rn 512 ↔ 511 ≤ d) ∧ (rnd 513 d = rn 513 ↔ 511 ≤ d) :=
  ⟨window_dimension (by decide) eligible512 (t := 0) (by simp [Window]) hd,
   window_dimension (by decide) eligible512 (window_one (by decide)) hd⟩

#print axioms window_dimension
#print axioms dimension512_513
end NP
end
