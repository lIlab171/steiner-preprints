import CG.Positions

/-! Optimality of the position map in S120 §2. The result holds for
all configurations of diameter at most one in the same force space.
The Laplacian identity reduces the comparison to individual pairs. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace CG
open Pairing
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K B z : ι → ι → ℝ} {G : ι → H}

theorem force_balance (hg : ∀ i j, ⟪G i,G j⟫ = K i j)
    (hs : Square K B) (hb : Lap B) (hz : Potential B z) (i : ι) :
    (∑ j, B i j • (ρ • lin G (z j))) = ρ • G i := by
  let Z := fun j => ρ • lin G (z j)
  let v := (∑ j, B i j • Z j) - ρ • G i
  have hv (k : ι) : ⟪G k,v⟫ = 0 := by
    simp only [v,Z,inner_sub_right,inner_sum,real_inner_smul_right,hg,sub_eq_zero]
    rw [← hs k i,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← real_inner_smul_right,force_pos hg hs hb hz]
    ring
  have hw (k : ι) : ⟪Z k,v⟫ = 0 := by
    simp only [Z,lin,real_inner_smul_left,sum_inner,hv,mul_zero,sum_const_zero]
  have hn : ⟪v,v⟫ = 0 := by
    change ⟪(∑ j, B i j • Z j) - ρ • G i,v⟫ = 0
    simp only [inner_sub_left,sum_inner,real_inner_smul_left,hw,hv,mul_zero,
      sum_const_zero,sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hn)

theorem Lap.pairing (hb : Lap B) (Z Y : ι → H) :
    ∑ i, ∑ j, -B i j * ⟪Z i - Z j,Y i - Y j⟫ =
    2 * ∑ i, ⟪∑ j, B i j • Z j,Y i⟫ := by
  have hz : (∑ i, ∑ j, B i j * ⟪Z j,Y j⟫) = 0 := by
    rw [sum_comm]
    simp only [← sum_mul,hb.col,zero_mul,sum_const_zero]
  have hswap : (∑ i, ∑ j, B i j * ⟪Z i,Y j⟫) = ∑ i, ∑ j, B i j * ⟪Z j,Y i⟫ := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hb.sym j i]
  calc
    _ = ∑ i, ∑ j, (B i j * ⟪Z j,Y i⟫ + B i j * ⟪Z i,Y j⟫ -
        B i j * ⟪Z i,Y i⟫ - B i j * ⟪Z j,Y j⟫) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [inner_sub_left,inner_sub_right]
      ring
    _ = _ := by
      simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,hb.zero,zero_mul,
        sum_const_zero,sub_zero,hswap,hz,sum_inner,real_inner_smul_left,two_mul]

theorem pos_max (hg : ∀ i j, ⟪G i,G j⟫ = K i j)
    (hs : Square K B) (hb : Lap B) (hz : Potential B z)
    (Y : ι → H) (hy : ∀ i j, dist (Y i) (Y j) ≤ 1) :
    ∑ i, ⟪G i,Y i⟫ ≤ ρ * tr B := by
  let Z := fun j => ρ • lin G (z j)
  have he (X : ι → H) :
      ∑ i, ∑ j, -B i j * ⟪Z i - Z j,X i - X j⟫ =
      2 * (ρ * ∑ i, ⟪G i,X i⟫) := by
    rw [hb.pairing,mul_sum]
    simp only [Z,force_balance hg hs hb hz,real_inner_smul_left,mul_sum]
  rw [← pos_work hg hs hb hz]
  have hm : 2 * (ρ * ∑ i, ⟪G i,Y i⟫) ≤ 2 * (ρ * ∑ i, ⟪G i,Z i⟫) := by
    rw [← he,← he]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    have hd : ‖Z i - Z j‖ = 1 := by
      rw [← dist_eq_norm]
      exact pos_dist hg hs hb hz hij
    refine mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans ?_)
      (neg_nonneg.mpr (hb.neg i j hij).le)
    rw [real_inner_self_eq_norm_sq,hd,one_mul,one_pow,← dist_eq_norm]
    exact hy i j
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hm (by norm_num)) rho_pos

/-- Work attains its maximum ρ tr B on the unit simplex. -/
theorem maximum_work (hg : ∀ i j, ⟪G i,G j⟫ = K i j)
    (hs : Square K B) (hb : Lap B) :
    IsGreatest {r : ℝ | ∃ Y : ι → H, (∀ i j, dist (Y i) (Y j) ≤ 1) ∧
      ∑ i, ⟪G i,Y i⟫ = r} (ρ * tr B) := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    letI := he
    constructor
    · refine ⟨fun _ => 0,fun i _ => isEmptyElim i,?_⟩
      simp [tr]
    · rintro _ ⟨Y,_,rfl⟩
      simp [tr]
  | inr hn =>
    letI := hn
    obtain ⟨z,hz⟩ := hb.potential
    constructor
    · refine ⟨fun i => ρ • lin G (z i),?_,pos_work hg hs hb hz⟩
      intro i j
      by_cases h : i = j
      · rw [h,dist_self]; exact zero_le_one
      exact (pos_dist hg hs hb hz h).le
    · rintro _ ⟨Y,hy,rfl⟩
      exact pos_max hg hs hb hz Y hy

end CG
