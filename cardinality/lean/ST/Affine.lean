import ST.Points

/-! A functional normal to the face first eliminates the coefficient
of the extra point. The individual coordinates then give the rest. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Pairing
namespace ST
variable {n : ℕ}

def label (hn : 0 < n) : Option (Fin n) → Point n
  | none => extra n hn
  | some i => v i

theorem label_independent (hn : 0 < n) : AffineIndependent ℝ (label hn) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw he
  rw [weightedVSub_eq_linear_combination _ hw,Fintype.sum_option] at he
  rw [Fintype.sum_option] at hw
  simp only [label] at he
  let t := ε / Real.sqrt (n:ℝ)
  let a := diagonal n t
  have hpos : 0 < (n:ℝ)*t^2 := by have := eps_pos; unfold t; positivity
  have h₀ : w none = 0 := by
    have ht := congrArg (fun z => ⟪a,z⟫) he
    rw [extra_eq] at ht
    change ⟪a, w none • (v (first hn) + a) + ∑ i, w (some i) • v i⟫ = ⟪a,0⟫ at ht
    simp only [inner_add_right,inner_sum,real_inner_smul_right,inner_zero_right,a,d_inner,
      real_inner_self_eq_norm_sq,d_sq,← sum_mul] at ht
    apply (mul_eq_zero.mp (show w none * ((n:ℝ)*t^2) = 0 from ?_)).resolve_right hpos.ne'
    linear_combination ht - (t*ρ)*hw
  rw [h₀,zero_smul,zero_add] at he
  rintro (_ | i)
  · exact h₀
  have hi := congrArg (fun z => ⟪EuclideanSpace.single i (1:ℝ),z⟫) he
  simp only [inner_sum,real_inner_smul_right,inner_zero_right,v_eq,vertex,
    EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,map_one,one_mul] at hi
  have e : w (some i)*ρ = 0 := by simpa [mul_ite] using hi
  exact (mul_eq_zero.mp e).resolve_right rho_pos.ne'

theorem q_affine (hn : 0 < n) :
    AffineIndependent ℝ (fun x : ↥(Q n hn) => (x : Point n)) := by
  have h : (↑(Q n hn) : Set (Point n)) = Set.range (label hn) := by
    ext x
    change x ∈ insert (extra n hn) (univ.image v) ↔ _
    rw [mem_insert,mem_image]
    constructor
    · rintro (rfl | ⟨i,_,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some i,rfl⟩
    rintro ⟨(_ | i),rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,mem_univ _,rfl⟩
  change AffineIndependent ℝ (fun x : ↥(↑(Q n hn) : Set (Point n)) => (x : Point n))
  rw [h]
  exact (label_independent hn).range

end ST
end
