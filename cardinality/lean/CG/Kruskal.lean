/- Adapted from local/gilbert-pollak/verification-20261212/lean/GP/Kruskal.lean. -/
import CG.Components

/-! Greedy forests simultaneously minimize for all weights sorted by
a given key. Loops and parallel edges are allowed. -/
noncomputable section
open scoped Classical
open Finset
namespace CG.Net.K

variable {α ι β : Type*}

def level (S : Finset ι) (w : ι → ℝ) (t : ℝ) := S.filter (fun i => w i ≤ t)

def Full (f : ι → α × α) (V : Finset α) (E A : Finset ι) : Prop :=
  Same f A E ∧ count f V E + A.card = V.card

def Greedy (f : ι → α × α) (V : Finset α) (E A : Finset ι) (w : ι → ℝ) : Prop :=
  A ⊆ E ∧ Full f V E A ∧ ∀ t : ℝ, Full f V (level E w t) (level A w t)

def Sorted [LE β] (E : Finset ι) (k : ι → β) (w : ι → ℝ) : Prop :=
  ∀ i ∈ E, ∀ j ∈ E, k i ≤ k j → w i ≤ w j

variable {f : ι → α × α} {V : Finset α} {E A B : Finset ι} {w : ι → ℝ}

theorem level_mem {i : ι} {t : ℝ} : i ∈ level E w t ↔ i ∈ E ∧ w i ≤ t := mem_filter

theorem level_mono (h : A ⊆ E) (w : ι → ℝ) (t : ℝ) : level A w t ⊆ level E w t :=
  filter_subset_filter _ h

theorem level_subset (A : Finset ι) (w : ι → ℝ) (t : ℝ) : level A w t ⊆ A := filter_subset _ _

theorem level_all {t : ℝ} (h : ∀ i ∈ A, w i ≤ t) : level A w t = A := filter_eq_self.mpr h

theorem Full.spans (h : Full f V E A) (hs : Spans f V E) : Spans f V A :=
  fun _ hx _ hy => (h.1 _ _).mpr (hs _ hx _ hy)

theorem Greedy.spans (h : Greedy f V E A w) (hs : Spans f V E) : Spans f V A :=
  h.2.1.spans hs

theorem Greedy.card (h : Greedy f V E A w) (hs : Spans f V E) (hv : V.Nonempty) :
    A.card + 1 = V.card := by
  have he := h.2.1.2
  rw [hs.count_one hv] at he
  omega

variable [DecidableEq ι]

theorem extend_full {i : ι} (hne : i ∉ E)
    (hi : (f i).1 ∈ V ∧ (f i).2 ∈ V) (h : Full f V E A) (ha : A ⊆ E) :
    ∃ B, A ⊆ B ∧ B ⊆ insert i A ∧ Full f V (insert i E) B := by
  by_cases hj : J f E (f i).1 (f i).2
  · have h' := same_insert hj
    exact ⟨A,Subset.rfl,subset_insert _ _,h.1.trans h',by rw [← h'.count_eq V]; exact h.2⟩
  · have hd := count_insert_drop hi.1 hi.2 hj
    have hn : i ∉ A := fun h' => hne (ha h')
    refine ⟨insert i A,subset_insert _ _,Subset.rfl,h.1.push i,?_⟩
    rw [card_insert_of_not_mem hn]
    have he := h.2
    omega

theorem greedy [LinearOrder β] (k : ι → β) (hi : Inside f V E) :
    ∃ A, A ⊆ E ∧ Full f V E A ∧ ∀ w, Sorted E k w → Greedy f V E A w := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl | hne
    · have h : Full f V ∅ ∅ := ⟨Same.refl _ _,by simp [count_empty]⟩
      exact ⟨∅,Subset.rfl,h,fun w _ => ⟨Subset.rfl,h,by simp [level,h]⟩⟩
    obtain ⟨i,hiE,hmax⟩ := exists_max_image E k hne
    obtain ⟨A,ha,hfull,hg⟩ := ih _ (erase_ssubset hiE) (hi.mono (erase_subset i E))
    obtain ⟨B,h₁,h₂,hb⟩ := extend_full (not_mem_erase i E) (hi i hiE) hfull ha
    rw [insert_erase hiE] at hb
    have haE : A ⊆ E := ha.trans (erase_subset _ _)
    have hbE := h₂.trans (insert_subset hiE haE)
    refine ⟨B,hbE,hb,fun w hw => ⟨hbE,hb,?_⟩⟩
    intro t
    by_cases ht : w i ≤ t
    · have hall : ∀ j ∈ E, w j ≤ t :=
        fun j hj => (hw j hj i hiE (hmax j hj)).trans ht
      rw [level_all hall,level_all (fun j hj => hall j (hbE hj))]
      exact hb
    have heq : level E w t = level (E.erase i) w t := by
      ext j
      simp only [level_mem,mem_erase]
      exact ⟨fun h => ⟨⟨by rintro rfl; exact ht h.2,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    have beq : level B w t = level A w t := by
      apply Subset.antisymm _ (level_mono h₁ _ _)
      intro j hj
      obtain ⟨h₃,h₄⟩ := level_mem.mp hj
      rcases mem_insert.mp (h₂ h₃) with rfl | hj'
      · exact (ht h₄).elim
      exact level_mem.mpr ⟨hj',h₄⟩
    rw [heq,beq]
    exact (hg w (fun a ha b hb => hw a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))).2.2 t

theorem greedy_for (w : ι → ℝ) (hi : Inside f V E) : ∃ A, Greedy f V E A w := by
  obtain ⟨A,_,_,h⟩ := greedy w hi
  exact ⟨A,h w (fun _ _ _ _ hle => hle)⟩

def heavy (E : Finset ι) (w : ι → ℝ) (t : ℝ) := E \ level E w t

theorem Greedy.tail (h : Greedy f V E A w) (t : ℝ) :
    (heavy A w t).card + count f V E = count f V (level E w t) := by
  have hc := card_sdiff_add_card_eq_card (level_subset A w t)
  have h₁ := h.2.1.2
  have h₂ := (h.2.2 t).2
  unfold heavy
  omega

theorem tail_lower (hi : Inside f V E) (hb : B ⊆ E) (hs : Spans f V B)
    (hv : V.Nonempty) (w : ι → ℝ) (t : ℝ) :
    count f V (level E w t) ≤ (heavy B w t).card + 1 := by
  have h := drop_at_most f (hi.mono hb) (level_subset B w t)
  rw [hs.count_one hv,add_comm] at h
  exact (count_mono (level_mono hb w t)).trans h

theorem Greedy.tail_le (h : Greedy f V E A w) (hi : Inside f V E)
    (hb : B ⊆ E) (hs : Spans f V B) (hv : V.Nonempty) (t : ℝ) :
    (heavy A w t).card ≤ (heavy B w t).card := by
  have ha := h.tail t
  rw [(hs.mono hb).count_one hv] at ha
  have hl := tail_lower hi hb hs hv w t
  omega

end CG.Net.K
