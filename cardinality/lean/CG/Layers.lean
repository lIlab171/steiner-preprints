/- Adapted from local/gilbert-pollak/verification-20261212/lean/GP/Layers.lean. -/
import CG.Kruskal

/-! Finite layer integration. For a finite set of breakpoints only a positive
linear functional exact on its step functions is needed. -/
noncomputable section
open scoped Classical
open Finset
namespace CG.Net.K

def pulse (r t : ℝ) : ℝ := if t < r then 1 else 0
abbrev Functional := (ℝ → ℝ) →ₗ[ℝ] ℝ

structure ExactOn (S : Finset ℝ) (L : Functional) : Prop where
  mono : ∀ {f g : ℝ → ℝ}, (∀ t : ℝ, 0 ≤ t → (∃ s ∈ S, t < s) → f t ≤ g t) → L f ≤ L g
  pulse_eq : ∀ r ∈ S, L (pulse r) = r

theorem ExactOn.congr {S : Finset ℝ} {L : Functional} (h : ExactOn S L)
    {f g : ℝ → ℝ} (he : ∀ t : ℝ, 0 ≤ t → (∃ s ∈ S, t < s) → f t = g t) :
    L f = L g :=
  le_antisymm (h.mono fun t ht hs => (he t ht hs).le)
    (h.mono fun t ht hs => (he t ht hs).ge)

theorem exact_exists (S : Finset ℝ) (hn : ∀ r ∈ S, 0 ≤ r) : ∃ L, ExactOn S L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0,fun _ => le_rfl,by simp⟩
    let r := S.max' hne
    have hr : r ∈ S := S.max'_mem hne
    have hmax : ∀ s ∈ S, s ≤ r := fun s hs => le_max' S s hs
    let T := S.erase r
    have ht : T ⊆ S := erase_subset _ _
    obtain ⟨L,hL⟩ := ih T (erase_ssubset hr) fun s hs => hn s (ht hs)
    let m := (insert 0 T).max' (insert_nonempty 0 T)
    have hm : m ∈ insert 0 T := max'_mem _ _
    have m0 : 0 ≤ m := le_max' _ _ (mem_insert_self 0 T)
    have top : ∀ s ∈ T, s ≤ m := fun s hs => le_max' _ s (mem_insert_of_mem hs)
    have mr : m ≤ r := by
      rcases mem_insert.mp hm with h | h
      · rw [h]; exact hn _ hr
      exact hmax _ (ht h)
    have em : L (pulse m) = m := by
      rcases mem_insert.mp hm with h | h
      · rw [h,← map_zero L]
        apply hL.congr
        intro t h0 _
        simp [pulse,not_lt.mpr h0]
      exact hL.pulse_eq _ h
    have er : L (pulse r) = m := by
      apply Eq.trans _ em
      apply hL.congr
      rintro t _ ⟨s,hs,hst⟩
      have htm := lt_of_lt_of_le hst (top _ hs)
      simp [pulse,htm,htm.trans_le mr]
    let M : Functional := L + (r-m) • (LinearMap.proj m : Functional)
    have formula : ∀ g, M g = L g + (r-m)*g m := fun _ => by
      simp [M,LinearMap.proj_apply]
    refine ⟨M,?_,?_⟩
    · intro f g hfg
      rw [formula,formula]
      refine add_le_add (hL.mono ?_) ?_
      · rintro t h0 ⟨s,hs,hts⟩
        exact hfg t h0 ⟨s,ht hs,hts⟩
      · rcases mr.eq_or_lt with he | he
        · simp [he]
        exact mul_le_mul_of_nonneg_left (hfg m m0 ⟨r,hr,he⟩) (sub_nonneg.mpr mr)
    · intro s hs
      rw [formula]
      by_cases he : s = r
      · rw [he,er]
        rcases mr.eq_or_lt with h | h
        · simp [h]
        simp [pulse,h]
      have hst : s ∈ T := mem_erase.mpr ⟨he,hs⟩
      rw [hL.pulse_eq s hst]
      simp [pulse,not_lt.mpr (top s hst)]

variable {α ι : Type*} [DecidableEq ι]
variable {f : ι → α × α} {V : Finset α} {E A B : Finset ι} {w : ι → ℝ}

def tailFn (A : Finset ι) (w : ι → ℝ) (t : ℝ) : ℝ := (heavy A w t).card

theorem tail_sum (A : Finset ι) (w : ι → ℝ) :
    tailFn A w = ∑ i ∈ A, pulse (w i) := by
  funext t
  rw [sum_apply]
  simp only [tailFn,heavy,level,← filter_not,not_le,pulse,sum_boole]

theorem ExactOn.integrate {S : Finset ℝ} {L : Functional} (h : ExactOn S L)
    (ha : ∀ i ∈ A, w i ∈ S) : L (tailFn A w) = ∑ i ∈ A, w i := by
  rw [tail_sum,map_sum]
  exact sum_congr rfl fun i hi => h.pulse_eq _ (ha i hi)

theorem Greedy.minimal (h : Greedy f V E A w) (hi : Inside f V E)
    (hn : ∀ i ∈ E, 0 ≤ w i) (hb : B ⊆ E) (hs : Spans f V B) (hv : V.Nonempty) :
    ∑ i ∈ A, w i ≤ ∑ i ∈ B, w i := by
  obtain ⟨L,hL⟩ := exact_exists (E.image w) (by
    intro r hr
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hr
    exact hn i hi')
  rw [← hL.integrate (A := A) (w := w) (fun i hi' => mem_image_of_mem _ (h.1 hi')),
    ← hL.integrate (A := B) (w := w) (fun i hi' => mem_image_of_mem _ (hb hi'))]
  exact hL.mono fun t _ _ => Nat.cast_le.mpr (h.tail_le hi hb hs hv t)

theorem Greedy.integral {S : Finset ℝ} {L : Functional} (h : Greedy f V E A w)
    (hL : ExactOn S L) (he : ∀ i ∈ E, w i ∈ S) (hc : Spans f V E) (hv : V.Nonempty) :
    ∑ i ∈ A, w i = L (fun t => (count f V (level E w t) : ℝ) - 1) := by
  rw [← hL.integrate (A := A) (w := w) (fun i hi => he i (h.1 hi))]
  congr 1
  funext t
  have heq := h.tail t
  rw [hc.count_one hv] at heq
  simp only [tailFn,← heq,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

end CG.Net.K
