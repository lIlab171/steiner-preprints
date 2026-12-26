import ST.Realization
import ST.AnyLeaf
import ST.Separation

/-! A fixed realization has at least the energy of its own shape.
Consequently equality in either length formula forces the queue
shape, including when the ambient space is larger than needed. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset CG CG.Tree CG.Pairing
namespace ST

theorem e_gain {n : ℕ} (hn : 4 ≤ n) (he : Eligible n) :
    E n + C + 0.0014 < E (n+1) := by
  obtain ⟨L,hl⟩ := Built.eligible (by omega) he
  obtain ⟨l,hf,hg⟩ := hl.design.split hn
  rw [hl.value]
  exact hg.trans_le ((energy _).sharp (by omega) hf)

namespace Realized
variable {d n : ℕ} {P : Finset (Point d)} {u v : CG.Tree (Point d)} {c : ℝ}
  {ι : Type} [Fintype ι] {p : Point d → ι}

theorem full (h : Realized P u v c) (hp : ∀ i, ∃ x ∈ P, p x = i)
    (hn : Fintype.card ι = P.card) : Full (u.map p) (v.map p) := by
  have ha := full_map (u := u) (v := v) h.all hp
  have e (t : CG.Tree (Point d)) : (t.map p).num = t.num := by
    induction t with
    | leaf => rfl
    | fork _ _ i j => exact congrArg₂ Nat.add i j
  refine ⟨ha,?_⟩
  rw [unique_iff,tips,ha,card_univ,hn,← h.all,unique_iff.mp h.unique,num,num,e,e]

theorem trace (h : Realized P u v c) (hu : UnitSimplex n P) (hn : 2 ≤ n)
    {D : ι → ι → ℝ} (hb : Lap D) (hs : Square (gram (u.map p) (v.map p)) D) :
    ρ * tr D ≤ c := by
  obtain ⟨F,hf⟩ := forces (u := u) (v := v) h.all (many_nonempty (hn.trans_eq hu.1.symm))
  obtain ⟨Y,hy,hw⟩ := (maximum_work (hf.gather_gram p) hs hb).1
  rw [gather_work] at hw
  rw [← hw]
  apply h.work hf
  intro i hi j hj
  by_cases he : i = j
  · rw [he,dist_self,dist_self]
  · rw [hu.2 i hi j hj he]
    exact hy _ _

theorem optimal_shape (h : Realized P u v c) (hu : UnitSimplex n P) (hn : 2 ≤ n)
    (he : Eligible n) (hc : c = S P) (hp : ∀ i, ∃ x ∈ P, p x = i)
    (hi : Fintype.card ι = n) {a b : CG.Tree (Fin n)} (hr : Queue.Run (Queue.seeds n) a b) :
    ∃ f : ι ≃ Fin n, Shape.U ((u.map p).map f) ((v.map p).map f) a b := by
  obtain ⟨L,hL⟩ := Built.eligible hn he
  have hf := h.full hp (hi.trans hu.1.symm)
  obtain ⟨D,hb,hs⟩ := (gram_lap hf.all).root
  have hlow := E_floor hn _ _ _ _ hi hf.all hb hs
  have hhigh : ρ * tr D ≤ E n := by
    rw [hL.value,← (hL.attained hu).2.1,← hc]
    exact h.trace hu hn hb hs
  exact ((Queue.trace_eq_iff hr hf hi hb hs).mp (hhigh.antisymm hlow)).relabel hf hr.full

end Realized
end ST
end
