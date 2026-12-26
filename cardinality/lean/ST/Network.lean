import ST.Spec
import ST.Spectrum
import CG.Maximum
import CG.TraceComparison
import CG.Lower

/-!
# From a weighted comparison to all Euclidean networks

The tree obtained from a network need not be a minimizer or even free
of repeated colours. Pruning below is performed for its own potential.
The test frame in the comparison tree need only have the right Gram
matrix. In particular a rotation of its columns is allowed.
-/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Tree CG.Pairing
namespace ST

def TraceFloor (N : ℕ) (l : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] (r s : CG.Tree α) (D : α → α → ℝ),
    Fintype.card α = N → r.tips ∪ s.tips = univ →
    Lap D → Square (gram r s) D → l ≤ ρ * tr D

variable {ι : Type} [Fintype ι] {u v : CG.Tree ι} {B F : ι → ι → ℝ}
  {N d : ℕ} {l : ℝ} {P : Finset (Point d)}

theorem Full.lower (hf : Full u v) (ho : Queue.Best u v) (hb : Lap B)
    (hs : Square (gram u v) B) : TraceFloor (Fintype.card ι) (ρ * tr B) := by
  intro α _ r s D hn hall hd ht
  obtain ⟨i,_⟩ := r.tips_nonempty
  letI : Nonempty α := ⟨i⟩
  obtain ⟨z,hz⟩ := hd.potential
  obtain ⟨a,b,ha,hu,he⟩ := prune hd hz (hn.symm ▸ hf.card) r s hall
  obtain ⟨E,hE,hE'⟩ := (gram_lap ha).root
  apply mul_le_mul_of_nonneg_left _ rho_pos.le
  refine (Spectral.minimum hf ho (⟨ha,hu⟩ : Full a b) hn hb hs hE hE').trans ?_
  rw [energy_trace hall hd ht hz] at he
  linarith only [he,trace_le_energy hd hz hE hE']

theorem TraceFloor.weaken (h : TraceFloor N l) {k : ℝ} (hl : k ≤ l) : TraceFloor N k :=
  fun _ _ _ _ _ he ha hd hs => hl.trans (h _ _ _ _ he ha hd hs)

theorem Full.frame (hf : Full u v) (ho : Queue.Best u v)
    (hs : Square (gram u v) F) : TraceFloor (Fintype.card ι) (ρ * tr F) := by
  obtain ⟨B,hb,hb'⟩ := (gram_lap hf.all).root
  have hg (i j : ι) : ⟪vec (F i),vec (F j)⟫ = gram u v i j := by
    rw [euclidean_inner]
    exact hs i j
  apply (hf.lower ho hb hb').weaken
  apply (maximum_work hg hb' hb).2
  refine ⟨fun i => EuclideanSpace.single i ρ,?_,?_⟩
  · intro i j
    by_cases hij : i = j
    · simp [hij]
    change dist (EuclideanSpace.single i ρ : EuclideanSpace ℝ ι) (EuclideanSpace.single j ρ) ≤ 1
    apply le_of_eq
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rw [dist_eq_norm,norm_sub_sq_real,EuclideanSpace.norm_single,EuclideanSpace.norm_single,
      EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,
      if_neg hij,Real.norm_eq_abs,sq_abs,rho_sq]
    ring
  · simp only [tr,mul_sum,EuclideanSpace.inner_single_right,vec_apply]
    exact sum_congr rfl fun i _ => by simp [mul_comm]

theorem TraceFloor.side (h : TraceFloor N l) (hn : 2 ≤ N) (hcP : P.card = N)
    {s : ℝ} (hs : 0 < s) (hp : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → dist i j = s)
    (E : Finset (Edge d)) (hc : Connects P E) : l * s ≤ cost E := by
  have hn' : 2 ≤ P.card := hcP.symm ▸ hn
  obtain ⟨x,t,c,hr,hroute,ht,hcost⟩ := realize hc hn'
  have he : (fork t (leaf x)).tips = P := by
    ext i
    by_cases hi : i = x
    · subst i; simp [hr]
    simp [ht,hi]
  have hd : Disjoint t.tips (leaf x).tips := by simp [ht]
  obtain ⟨G,hG⟩ := forces (u := t) (v := leaf x) he (many_nonempty hn')
  let p (y : Point d) : ↥P := if hy : y ∈ P then ⟨y,hy⟩ else ⟨x,hr⟩
  have hsur : ∀ i, ∃ y ∈ P, p y = i :=
    fun i => ⟨i.val,i.property,by simp only [p,dif_pos i.property]⟩
  have hall := full_map hG.full hsur
  obtain ⟨D,hD,hD'⟩ := (gram_lap hall).root
  obtain ⟨Y,hY,hw⟩ := (maximum_work (hG.gather_gram p) hD' hD).1
  have hshort : CG.Ext.Short P (fun y => s • Y (p y)) := by
    intro i hi j hj
    by_cases hij : i = j
    · simp [hij]
    rw [hp i hi j hj hij,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos hs,← dist_eq_norm]
    exact mul_le_of_le_one_right hs.le (hY _ _)
  rw [gather_work] at hw
  have e : ∑ z ∈ P, ⟪G z,s • Y (p z)⟫ = ρ * tr D * s := by
    simp only [real_inner_smul_right,← mul_sum,hw]
    rw [mul_comm s]
  exact (mul_le_mul_of_nonneg_right
    (h _ _ _ _ ((Fintype.card_coe P).trans hcP) hall hD hD') hs.le).trans
    (e.symm.le.trans ((work_bound hroute hshort hG hd).trans hcost))

theorem TraceFloor.network (h : TraceFloor N l) (hn : 2 ≤ N) (hp : UnitSimplex N P)
    (E : Finset (Edge d)) (hc : Connects P E) : l ≤ cost E := by
  simpa only [mul_one] using h.side hn hp.1 one_pos hp.2 E hc

theorem TraceFloor.lower (h : TraceFloor N l) (hn : 2 ≤ N) (hp : UnitSimplex N P) :
    l ≤ S P := le_S (h.network hn hp)

end ST
end
