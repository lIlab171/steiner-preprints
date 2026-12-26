import ST.Coordinates
import ST.Seed

/-! Identifying the finite edge sets, not just their lengths, for
the prescribed doubling. Each new junction minimizes the actual
three-distance objective with the indicated third neighbour. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing
namespace ST.Recipe
variable {d d' : ℕ} (r : Recipe) (a : r.Idx ≃ Fin d) (h : r.Idx × Bool ≃ Fin d')
  {s : ℝ}

def splitEdges (s : ℝ) : Finset (Edge d') :=
  let f := J a h
  let x := axis a s
  let y := axis h s
  let q := f ∘ r.junction x
  let z := cut y q
  let e := (r.innerEdges x).image (Prod.map f f)
  appendEdges (appendEdges e q z) (fun i => z i.1) y

theorem split_eq (s : ℝ) :
    splitEdges r a h s = r.twice.network (axis h s) := by
  unfold splitEdges network
  change _ = appendEdges (appendEdges (r.innerEdges (center (axis h s)))
    (r.junction (center (axis h s))) (cut (axis h s) (r.junction (center (axis h s)))))
    (fun i => cut (axis h s) (r.junction (center (axis h s))) i.1) (axis h s)
  rw [J_center a h,map_inner,map_junction]

theorem fgkmp (hs : 0 < s) :
    let f := J a h
    let x := axis a s
    let y := axis h s
    let q := f ∘ r.junction x
    let z := cut y q
    Connects (univ.image y) (splitEdges r a h s) ∧
    cost (splitEdges r a h s) = S (univ.image y) ∧
    S (univ.image y) = ρ * S (univ.image x) + r.n * R * s ∧
    ∀ i, dist (f (x i)) (z i) = b*s/2 ∧
      dist (y (i,false)) (z i) = b*s ∧ dist (y (i,true)) (z i) = b*s ∧
      IsFermat (y (i,false)) (y (i,true)) (q i) (z i) := by
  obtain ⟨hc,he,hl⟩ := optimal (r := r.twice) hs (axis_regular h hs)
  obtain ⟨_,_,hx⟩ := optimal (r := r) hs (axis_regular a hs)
  dsimp only
  rw [split_eq]
  refine ⟨hc,he.trans hl.symm,?_,fun i => ?_⟩
  · rw [hl,hx,length]
    ring
  · have hq := doubling r (axis_regular h hs) hs i
    dsimp only at hq
    rw [J_center a h,map_junction] at hq
    exact hq

theorem normalize (a : r.Idx ≃ Fin d) :
    let f : Point d →ₗ[ℝ] Point d := ρ • LinearMap.id
    r.network (axis a 1) = (r.network (axis a (Real.sqrt 2))).image (Prod.map f f) := by
  let g : Point d →ₗ[ℝ] Point d := ρ • LinearMap.id
  have eq : axis a 1 = g ∘ axis a (Real.sqrt 2) := by
    funext i
    rw [Function.comp_apply,old_axis,unit_axis]
    ext j
    simp only [g,LinearMap.smul_apply,LinearMap.id_apply,PiLp.smul_apply,
      vertex,EuclideanSpace.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [eq,map_network]

theorem normal_lengths :
    b * Real.sqrt 2 / 2 = 1 / Real.sqrt 6 ∧
    b * Real.sqrt 2 = Real.sqrt (2/3) ∧
    b / 2 = 1 / (2 * Real.sqrt 3) ∧ b = 1 / Real.sqrt 3 := by
  have hb := b_pos
  have he : b = 1 / Real.sqrt 3 := by
    rw [eq_div_iff (by positivity)]
    unfold b
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine ⟨?_,?_,by rw [he]; ring,he⟩
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,mul_pow,b_sq,div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,b_sq,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num

end ST.Recipe
end
