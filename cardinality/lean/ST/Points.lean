import ST.Lengths

/-! Two sets in exactly n coordinates. The last point of P is on the
normal through the centre. The last point of Q is on the parallel
line through terminal number one. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Pairing
namespace ST
variable {n : ℕ}

theorem eps_pos : 0 < ε := by norm_num [ε]

def face (n : ℕ) : Finset (Point n) := univ.image v
noncomputable def diagonal (n : ℕ) (r : ℝ) : Point n := vec fun _ => r
def first (hn : 0 < n) : Fin n := ⟨0,hn⟩

theorem v_eq (i : Fin n) : v i = vertex i := by
  have e : 1 / Real.sqrt 2 = ρ := by
    rw [div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)]
    unfold ρ
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [v,e,vertex]

theorem face_simplex (n : ℕ) : UnitSimplex n (face n) := by
  constructor
  · have hi : Function.Injective (v (n := n)) := by
      intro i j h
      rw [v_eq,v_eq] at h
      exact vertex_inj h
    rw [face,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  · intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [v_eq,v_eq]
    exact simplex_regular _ _ _ (fun he => h (congrArg v he))

theorem d_sq (n : ℕ) (r : ℝ) : ‖diagonal n r‖^2 = n*r^2 := by
  rw [← real_inner_self_eq_norm_sq,euclidean_inner]
  simp only [diagonal,vec_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sq]

theorem d_inner (r : ℝ) (i : Fin n) : ⟪diagonal n r,v i⟫ = r*ρ := by
  simp [v_eq,vertex,EuclideanSpace.inner_single_right,diagonal,mul_comm]

theorem v_sq (i : Fin n) : ‖v i‖^2 = 1/2 := by
  rw [v_eq,vertex,EuclideanSpace.norm_single,Real.norm_eq_abs,sq_abs,rho_sq]

/-- A simplex with n+1, rather than n, vertices in ℝⁿ. -/
theorem realize_simplex (hn : 0 < n) : ∃ P : Finset (Point n), UnitSimplex (n+1) P := by
  let t := Real.sqrt ((n:ℝ)+1)
  let r := ρ*(1+t)/n
  let x := diagonal n r
  have ht : t^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he : (n:ℝ)*r^2 - 2*(r*ρ) + 1/2 = 1 := by
    unfold r
    field_simp
    linear_combination (n:ℝ)^2 * (2*t^2-2)*rho_sq + (n:ℝ)^2 * ht
  have hd : ∀ y ∈ face n, dist x y = 1 := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rw [dist_eq_norm,norm_sub_sq_real,d_sq,d_inner,v_sq,one_pow,he]
  have hx : x ∉ face n := by
    intro h
    exact zero_ne_one ((dist_self x).symm.trans (hd x h))
  refine ⟨insert x (face n),by rw [card_insert_of_not_mem hx,(face_simplex n).1],?_⟩
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
  · exact (hab rfl).elim
  · exact hd b hb
  · exact (dist_comm _ _).trans (hd a ha)
  · exact (face_simplex n).2 _ ha _ hb hab

theorem extra_eq (hn : 0 < n) :
    extra n hn = v (first hn) + diagonal n (ε / Real.sqrt n) := rfl

theorem extra_dist (hn : 0 < n) (i : Fin n) :
    dist (extra n hn) (v i)^2 = dist (v i) (v (first hn))^2 + ε^2 := by
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [extra_eq,dist_eq_norm,dist_eq_norm,
    show v (first hn) + diagonal n (ε / Real.sqrt n) - v i =
      diagonal n (ε / Real.sqrt n) - (v i - v (first hn)) by abel,
    norm_sub_sq_real,inner_sub_right,d_inner,d_inner,d_sq,div_pow,Real.sq_sqrt hx.le]
  field_simp
  ring

theorem short (hn : 0 < n) : dist (extra n hn) (v (first hn)) = ε := by
  apply (sq_eq_sq₀ dist_nonneg eps_pos.le).mp
  rw [extra_dist,dist_self]
  ring

theorem extra_not_mem (hn : 0 < n) : extra n hn ∉ face n := by
  intro h
  obtain ⟨i,_,he⟩ := mem_image.mp h
  have hh := extra_dist hn i
  rw [← he,dist_self] at hh
  nlinarith only [hh,sq_nonneg (dist (v i) (v (first hn))),sq_pos_of_pos eps_pos]

theorem q_card (hn : 0 < n) : (Q n hn).card = n+1 := by
  change (insert (extra n hn) (face n)).card = _
  rw [card_insert_of_not_mem (extra_not_mem hn),(face_simplex n).1]

theorem other (hn : 0 < n) {y : Point n} (hy : y ∈ face n) (hne : y ≠ v (first hn)) :
    1 ≤ dist (extra n hn) y := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  apply (sq_le_sq₀ zero_le_one dist_nonneg).mp
  rw [extra_dist,(face_simplex n).2 _ (mem_image_of_mem _ (mem_univ _))
    _ (mem_image_of_mem _ (mem_univ _)) hne]
  exact le_add_of_nonneg_right (sq_nonneg _)

end ST
end
