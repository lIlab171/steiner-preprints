import ST.StrictTrace

/-! Grafting a cherry at every leaf and, separately, at the
distinguished leaf. The resulting unlabelled shapes are exactly
those of the corresponding queues. -/
noncomputable section
open scoped Classical
open CG CG.Tree CG.Pairing Finset
namespace ST.Queue
variable {ι : Type} [Fintype ι] {n : ℕ} {u v : CG.Tree ι} {a b : CG.Tree (Fin n)}

theorem Best.double (h : Best u v) (hf : Full u v) :
    Best (graft twoKids u) (graft twoKids v) := by
  intro x hx
  have he (j : ι) :
      ev ((twoKids j).map (fun _ => x)) = scale (factor x x) (point (x/2)) := by
    simpa [twoKids,step_same hx] using pair_point hx hx
  have hn := hf.card
  have hs := h (x/2) (by positivity)
  have ht := round (k := Fintype.card ι-1) (y := x) (by omega) hx (by linarith) le_rfl
    (by rw [step_same hx,← Multiset.replicate_succ,show Fintype.card ι - 1 + 1 =
      Fintype.card ι by omega]; exact hs :
      Lower _ (value u v (fun _ => x/2)))
  rw [substitute hf twoKids _ (fun _ => factor x x) (fun _ => x/2) he,
    prod_const,card_univ,Fintype.card_prod,Fintype.card_bool]
  rw [← Multiset.replicate_succ,← pow_succ,show 2*(Fintype.card ι-1)+1+1 =
      Fintype.card ι*2 by omega,show Fintype.card ι-1+1 = Fintype.card ι by omega] at ht
  exact ht

theorem Best.same (h : Best u v) (hf : Full u v) (hn : Fintype.card ι = n)
    (hr : Run (seeds n) a b) : Shape.Same u v a b := by
  have hc : Fintype.card (Fin n) = Fintype.card ι := (Fintype.card_fin _).trans hn.symm
  exact hr.unique hf hn one_pos ((h.compare hr.full hc one_pos).antisymm
    (hr.best.compare hf hc.symm one_pos))

theorem Marked.split_shape {i : ι} (h : Marked u v i) (hf : Full u v)
    (hn : Fintype.card ι+1 = n) (hr : Run (seeds n) a b) :
    Shape.Same (graft (oneSplit i) u) (graft (oneSplit i) v) a b :=
  (h.split hf).same (hf.split i) ((Fintype.card_option.trans hn)) hr

theorem Best.twice_shape (h : Best u v) (hf : Full u v)
    (hn : Fintype.card ι*2 = n) (hr : Run (seeds n) a b) :
    Shape.Same (graft twoKids u) (graft twoKids v) a b :=
  (h.double hf).same hf.double (by rw [Fintype.card_prod,Fintype.card_bool,hn]) hr

theorem Best.energy {B : ι → ι → ℝ} (h : Best u v) (hf : Full u v)
    (hn : Fintype.card ι = n) (hb : Lap B) (hs : Square (gram u v) B) :
    ρ * tr B = E n := by
  obtain ⟨a,b,hr⟩ := output (hf.card.trans_eq hn)
  exact (trace_eq_iff hr hf hn hb hs).mpr (h.same hf hn hr)

end ST.Queue
end
