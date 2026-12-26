import ST.Blocks
import CG.Root

/-!
The homogeneous second coordinate is (3t/2) pᵀr, where Ar = det(A)p.
At a fork the new scaled solution is
((D₂+Y₂)r₁ + (D₁+Y₁)r₂)/2. This makes the update polynomial.
-/
noncomputable section
open scoped Classical
open Finset Matrix CG.Tree
namespace ST.Det
open Queue
variable {ι : Type*} [Fintype ι] {t : ℝ} {u v : CG.Tree ι}
  {p q : ι → ℝ} {a b : Msg}

structure Witness (t : ℝ) (u : CG.Tree ι) (a : Msg) (p : ι → ℝ) : Prop where
  loc : Local u p
  dpos : 0 < a.d
  ypos : 0 < a.y
  det : (block t u).det = a.d
  solve : block t u *ᵥ p = a.d • prob u
  resp : 3*t/2 * (prob u ⬝ᵥ p) = a.y

theorem initial (ht : 0 < t) (i : ι) :
    Witness t (leaf i) (point (3*t/2)) (prob (leaf i)) := by
  have he : block t (leaf i) = 1 := by
    ext j k
    simp [block,piece]
  refine ⟨prob_local _,one_pos,by simp only [point]; positivity,
    by rw [he,det_one]; rfl,by simp [he,point],?_⟩
  have hp : prob (leaf i) = CG.atom i := funext fun j => CG.atom_sym j i
  rw [hp,dotProduct,CG.sum_atom_left,CG.atom_self,mul_one]
  rfl

namespace Witness

theorem on_left (ha : Witness t u a p) (hd : Disjoint u.tips v.tips) :
    (block t u * block t v) *ᵥ p = a.d • prob u := by
  rw [← mulVec_mulVec,ha.loc.outside hd,ha.solve]

theorem on_right (hb : Witness t v b q) (hd : Disjoint u.tips v.tips) :
    (block t u * block t v) *ᵥ q = b.d • prob v := by
  rw [combine_comm t hd,hb.on_left hd.symm]

theorem update (ha : Witness t u a p) (hb : Witness t v b q)
    (hd : Disjoint u.tips v.tips) (c : ℝ) :
    (block t u * block t v + bump c (prob u - prob v)).det =
      a.d*b.d + c*(b.d*(prob u ⬝ᵥ p)+a.d*(prob v ⬝ᵥ q)) := by
  have he : (block t u * block t v).det = a.d*b.d := by
    rw [det_mul,ha.det,hb.det]
  have es : (block t u * block t v) *ᵥ (b.d • p - a.d • q) =
      (a.d*b.d) • (prob u - prob v) := by
    rw [mulVec_sub,mulVec_smul,mulVec_smul,ha.on_left hd,hb.on_right hd,
      smul_smul,smul_smul,mul_comm b.d,smul_sub]
  rw [bump_det he (mul_pos ha.dpos hb.dpos).ne' es,sub_dotProduct,dotProduct_sub,
    dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    (prob_local u).cross hb.loc hd,(prob_local v).cross ha.loc hd.symm]
  simp only [smul_eq_mul]
  ring

theorem combine (ha : Witness t u a p) (hb : Witness t v b q)
    (hd : Disjoint u.tips v.tips) : Witness t (fork u v) (pair a b)
      (((b.d+b.y)/2) • p + ((a.d+a.y)/2) • q) := by
  have ae := ha.resp
  have be := hb.resp
  have hp : prob (fork u v) = (1/2 : ℝ) • (prob u + prob v) := by
    funext i
    simp only [prob,mean,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have h₁ := ha.dpos
  have h₂ := ha.ypos
  have h₃ := hb.dpos
  have h₄ := hb.ypos
  constructor
  · intro i hi
    rw [tips,mem_union,not_or] at hi
    simp only [Pi.add_apply,Pi.smul_apply,ha.loc i hi.1,hb.loc i hi.2,smul_zero,zero_add]
  · simp only [pair]; positivity
  · simp only [pair]; positivity
  · rw [block_fork t hd,ha.update hb hd]
    simp only [pair]
    linear_combination (b.d/2)*ae + (a.d/2)*be
  · rw [block_fork t hd,add_mulVec,bump_apply,mulVec_add,mulVec_smul,mulVec_smul,
      ha.on_left hd,hb.on_right hd,sub_dotProduct,dotProduct_add,dotProduct_add,
      dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul,
      (prob_local u).cross hb.loc hd,(prob_local v).cross ha.loc hd.symm,hp]
    funext i
    simp only [pair,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    linear_combination ((b.d+b.y)/4 * (prob u i - prob v i))*ae -
      ((a.d+a.y)/4 * (prob u i - prob v i))*be
  · rw [hp,smul_dotProduct,add_dotProduct,dotProduct_add,dotProduct_add,
      dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul,
      (prob_local u).cross hb.loc hd,(prob_local v).cross ha.loc hd.symm]
    simp only [pair,smul_eq_mul]
    linear_combination ((b.d+b.y)/4)*ae + ((a.d+a.y)/4)*be

theorem finish (ha : Witness t u a p) (hb : Witness t v b q)
    (hd : Disjoint u.tips v.tips) : (whole t u v).det = edge a b := by
  rw [whole_pair t hd,ha.update hb hd,edge]
  linear_combination (2*b.d/3)*ha.resp + (2*a.d/3)*hb.resp

end Witness

theorem recursion (ht : 0 < t) (hu : u.Unique) :
    ∃ p, Witness t u (ev (u.map (fun _ => 3*t/2))) p := by
  induction u with
  | leaf i => exact ⟨_,initial ht i⟩
  | fork u v ih jh =>
    obtain ⟨p,hp⟩ := ih hu.1
    obtain ⟨q,hq⟩ := jh hu.2.1
    exact ⟨_,hp.combine hq hu.2.2⟩

theorem formula (ht : 0 < t) (hu : (fork u v).Unique) :
    (whole t u v).det = value u v (fun _ => 3*t/2) := by
  obtain ⟨p,hp⟩ := recursion ht hu.1
  obtain ⟨q,hq⟩ := recursion ht hu.2.1
  exact hp.finish hq hu.2.2

theorem compare {κ : Type*} [Fintype κ] {r s : CG.Tree κ}
    (hf : Full u v) (hb : Best u v) (hg : Full r s)
    (hn : Fintype.card κ = Fintype.card ι) (ht : 0 < t) :
    (whole t u v).det ≤ (whole t r s).det := by
  rw [formula ht hf.once,formula ht hg.once]
  exact hb.compare hg hn (by positivity)

end ST.Det
end
