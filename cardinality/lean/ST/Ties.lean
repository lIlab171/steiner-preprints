import ST.FIFO
import ST.Isom

/-! At each stage of a uniform queue a single decoder recovers the
ordered unlabelled branch from its response. Equality at insertion
can only be caused by halving two equal maximal entries. -/
noncomputable section
open scoped Classical
open CG.Tree
namespace ST.Queue
variable {x y z : ℝ}

theorem step_strict (hx : 0 < x) (hy : 0 < y) (h : x < z) : step x y < step z y := by
  have hz := hx.trans h
  unfold step
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < (1+y)^2 by positivity)]

abbrev Decoder := ℝ → CG.Tree Unit

def Halves (k : Decoder) (l : List ℝ) : Prop :=
  ∀ r ∈ l, r/2 ∈ l → k (r/2) = fork (k r) (k r)

theorem decoder_step {l : List ℝ} {k : Decoder} (ho : Ordered (x::y::l))
    (hk : Halves k (x::y::l)) :
    ∃ g : Decoder, (∀ r ∈ l, g r = k r) ∧ g (step x y) = fork (k x) (k y) ∧
      Halves g (l ++ [step x y]) := by
  obtain ⟨hx,hy,hl,_⟩ := advance ho
  obtain ⟨hs,m,hm,hb⟩ := ho
  have hyx : y ≤ x := (List.pairwise_cons.mp hs).1 _ List.mem_cons_self
  have hxm : x ≤ m := (hb x (by simp)).2
  have he (h : y < x) : y/2 < step x y ∧ step x y < x/2 := by
    rw [← step_same hy,← step_same hx]
    exact ⟨step_strict hy hy h,by rw [step_comm x y]; exact step_strict hy hx h⟩
  have hw (r : ℝ) (hr : r ∈ l) : x/2 ≤ r := by
    linarith only [hxm,(hb r (by simp [hr])).1]
  let g : Decoder := fun r => if r = step x y then fork (k x) (k y) else k r
  have hg : g (step x y) = fork (k x) (k y) := if_pos rfl
  have hkeep (r : ℝ) (hr : r ∈ l) : g r = k r := by
    by_cases h : r = step x y
    · rw [h,hg]
      rcases hyx.eq_or_lt with e|e
      · subst y
        rw [step_same hx] at h ⊢
        exact (hk x (by simp) (by rw [← h]; simp [hr])).symm
      exfalso
      linarith only [(he e).2,h,hw r hr]
    exact if_neg h
  refine ⟨g,hkeep,hg,?_⟩
  intro r hr hr'
  rcases List.mem_append.mp hr with h|h
  · rw [hkeep _ h]
    rcases List.mem_append.mp hr' with h'|h'
    · rw [hkeep _ h']
      exact hk r (by simp [h]) (by simp [h'])
    · have e := List.mem_singleton.mp h'
      rw [e,hg]
      have hry := (hl r h).2.2
      rcases hyx.eq_or_lt with ey|ey
      · subst y
        rw [step_same hx] at e
        rw [show r = x by linarith]
      linarith only [hry,e,(he ey).1]
  · have e := List.mem_singleton.mp h
    have hp : 0 < r := e.symm ▸ step_pos hx hy
    have hu : r ≤ x/2 := by
      rw [e,← step_same hx]
      exact step_mono hx hy le_rfl hyx
    rcases List.mem_append.mp hr' with h'|h'
    · linarith only [hp,hu,hw _ h']
    linarith only [hp,e,List.mem_singleton.mp h']

theorem graft_eq {k g : Decoder} {t : CG.Tree ℝ} (h : ∀ x ∈ bag t, k x = g x) :
    graft k t = graft g t := by
  induction t with
  | leaf x => exact h x (by simp)
  | fork a b ih jh =>
    exact congrArg₂ fork (ih fun x hx => h x (Multiset.mem_add.mpr (.inl hx)))
      (jh fun x hx => h x (Multiset.mem_add.mpr (.inr hx)))

theorem graft_bare {ι : Type} (t : CG.Tree ι) (x : ℝ) :
    graft (fun _ => leaf ()) (t.map (fun _ => x)) = Shape.bare t := by
  induction t with
  | leaf => rfl
  | fork _ _ ih jh => exact congrArg₂ fork ih jh

end ST.Queue
end
