import ST.Images

/-! The coordinate split in Theorem 9 of Fleischmann et al.
The bijections allow any enumeration of the old and new axes.
Choosing consecutive pairs gives (x₁,x₁,…,xₙ,xₙ)/2. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Pairing
namespace ST.Recipe
variable {ι : Type} {d d' : ℕ} (a : ι ≃ Fin d) (h : ι × Bool ≃ Fin d')

def J : Point d →ₗ[ℝ] Point d' where
  toFun x := vec (fun j => x (a (h.symm j).1) / 2)
  map_add' x y := by
    ext j
    simp only [vec_apply,PiLp.add_apply,add_div]
  map_smul' r x := by
    ext j
    simp only [vec_apply,PiLp.smul_apply,RingHom.id_apply,smul_eq_mul,mul_div_assoc]

theorem J_pair (x : Point d) (i : ι) (t : Bool) :
    J a h x (h (i,t)) = x (a i)/2 := by
  change x (a (h.symm (h (i,t))).1) / 2 = _
  rw [h.symm_apply_apply]

theorem J_dist [Fintype ι] (x y : Point d) :
    dist (J a h x) (J a h y) = ρ * dist x y := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg rho_pos.le dist_nonneg)).mp
  rw [dist_eq_norm,dist_eq_norm,← map_sub,mul_pow,rho_sq,
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      euclidean_inner,euclidean_inner,← h.sum_comp,← a.sum_comp,
      Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,J_pair,J_pair]
  ring

def axis (s : ℝ) (i : ι) : Point d := EuclideanSpace.single (a i) (ρ*s)

theorem unit_axis (i : ι) : axis a 1 i = vertex (a i) := by rw [axis,mul_one,vertex]

theorem old_axis (i : ι) :
    axis a (Real.sqrt 2) i = EuclideanSpace.single (a i) (1:ℝ) := by
  have he : ρ*Real.sqrt 2 = 1 := by
    unfold ρ
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [axis,he]

theorem axis_regular {s : ℝ} (hs : 0 < s) : Regular (axis a s) s := by
  have eq (i : ι) : axis a s i = s • vertex (a i) := by
    ext j
    simp only [axis,vertex,PiLp.smul_apply,EuclideanSpace.single_apply,smul_eq_mul]
    split <;> ring
  intro i j hij
  rw [eq,eq,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hs,
      ← dist_eq_norm,simplex_regular _ _ _ (a.injective.ne hij),mul_one]

theorem J_center (s : ℝ) : center (axis h s) = J a h ∘ axis a s := by
  funext i
  apply PiLp.ext
  intro k
  obtain ⟨⟨j,t⟩,rfl⟩ := h.surjective k
  rw [Function.comp_apply,J_pair]
  cases t <;> by_cases hij : j = i <;>
    simp [axis,center,half,blend,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,
      EuclideanSpace.single_apply,hij] <;> ring

theorem J_orthogonal (s : ℝ) (x : Point d) (i : ι) :
    ⟪axis h s (i,false) - axis h s (i,true), J a h x⟫ = 0 := by
  rw [inner_sub_left,axis,axis,EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left,J_pair,J_pair,sub_self]

end ST.Recipe
end
