/- Adapted from local/gilbert-pollak/verification-20261212/lean/GP/Components.lean. -/
import CG.Join

/-! Elementary component counting for labelled multigraphs. -/
noncomputable section
open scoped Classical
open Finset
namespace CG.Net.K

variable {α ι : Type*} {f : ι → α × α} {S T : Finset ι} {V : Finset α}

/-- Refining a partition can only increase the number of labels. -/
theorem card_labels_le {β γ : Type*} [DecidableEq β] [DecidableEq γ] {l : α → β} {r : α → γ}
    (V : Finset α) (h : ∀ x ∈ V, ∀ y ∈ V, l x = l y → r x = r y) :
    (V.image r).card ≤ (V.image l).card := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert x V hx ih =>
    rw [image_insert,image_insert]
    have ih' := ih fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    by_cases hl : l x ∈ V.image l
    · have hr : r x ∈ V.image r := by
        obtain ⟨y,hy,hxy⟩ := mem_image.mp hl
        exact mem_image.mpr ⟨y,hy,h y (mem_insert_of_mem hy) x (mem_insert_self _ _) hxy⟩
      rw [insert_eq_of_mem hr,insert_eq_of_mem hl]
      exact ih'
    rw [card_insert_of_not_mem hl]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ih' 1)

theorem card_labels_eq {β γ : Type*} [DecidableEq β] [DecidableEq γ] {l : α → β} {r : α → γ}
    (V : Finset α) (h : ∀ x ∈ V, ∀ y ∈ V, l x = l y ↔ r x = r y) :
    (V.image r).card = (V.image l).card :=
  le_antisymm (card_labels_le V (fun x hx y hy => (h x hx y hy).mp))
    (card_labels_le V (fun x hx y hy => (h x hx y hy).mpr))

def count (f : ι → α × α) (V : Finset α) (S : Finset ι) : ℕ :=
  (V.image (J f S)).card

theorem Same.count_eq (h : Same f S T) (V : Finset α) : count f V S = count f V T := by
  unfold count
  apply card_labels_eq
  intro x _ y _
  rw [class_eq,class_eq]
  exact (h x y).symm

theorem count_mono {V : Finset α} (h : S ⊆ T) : count f V T ≤ count f V S := by
  unfold count
  apply card_labels_le
  intro x _ y _
  rw [class_eq,class_eq]
  exact fun ha => ha.mono h

theorem count_empty (f : ι → α × α) (V : Finset α) : count f V ∅ = V.card := by
  apply card_image_of_injOn
  intro x _ y _ h
  have j := class_eq.mp h
  exact (j (fun a => x = a) (by simp)).mp rfl

theorem Spans.count_one (h : Spans f V S) (hne : V.Nonempty) : count f V S = 1 := by
  obtain ⟨x,hx⟩ := hne
  have eq : V.image (J f S) = {J f S x} := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact mem_singleton.mpr (class_eq.mpr (h z hz x hx))
    · intro hy
      rw [mem_singleton.mp hy]
      exact mem_image_of_mem _ hx
  rw [count,eq,card_singleton]

def squashed (f : ι → α × α) (S : Finset ι) (i : ι) (x : α) : α → Prop :=
  if J f S x (f i).2 then J f S (f i).1 else J f S x

variable [DecidableEq ι]

theorem squash_iff (i : ι) (x y : α) :
    squashed f S i x = squashed f S i y ↔ J f (insert i S) x y := by
  have hi : J f (insert i S) (f i).1 (f i).2 := direct (mem_insert_self _ _)
  have lift : ∀ {a b}, J f S a b → J f (insert i S) a b := fun h => h.mono (subset_insert _ _)
  constructor
  · unfold squashed
    split_ifs with hx hy hy
    · intro _; exact (lift hx).trans (lift hy).symm
    · intro h; exact (lift hx).trans (hi.symm.trans (lift (class_eq.mp h)))
    · intro h; exact (lift (class_eq.mp h)).trans (hi.trans (lift hy).symm)
    · exact fun h => lift (class_eq.mp h)
  · intro h
    apply (h (fun a => squashed f S i x = squashed f S i a) ?_).mp rfl
    intro j hj
    suffices he : squashed f S i (f j).1 = squashed f S i (f j).2 by simp only [he]
    rcases mem_insert.mp hj with rfl | hj'
    · unfold squashed
      rw [if_pos (J.refl _ _ _)]
      split
      · rfl
      · rfl
    have he := class_eq.mpr (direct (f := f) hj')
    simp only [squashed,he]

theorem count_insert_drop {i : ι} (ha : (f i).1 ∈ V) (hb : (f i).2 ∈ V)
    (hne : ¬ J f S (f i).1 (f i).2) :
    count f V (insert i S) + 1 = count f V S := by
  have eq : count f V (insert i S) = (V.image (squashed f S i)).card := by
    unfold count
    apply card_labels_eq
    intro x _ y _
    exact (squash_iff _ _ _).trans class_eq.symm
  have hv : V.image (squashed f S i) = (V.image (J f S)).erase (J f S (f i).2) := by
    ext p
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      unfold squashed
      split
      · exact mem_erase.mpr ⟨fun h => hne (class_eq.mp h),mem_image_of_mem _ ha⟩
      · rename_i hn
        exact mem_erase.mpr ⟨fun h => hn (class_eq.mp h),mem_image_of_mem _ hx⟩
    · intro h
      obtain ⟨hn,hm⟩ := mem_erase.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨x,hx,if_neg (fun h' => hn (class_eq.mpr h'))⟩
  rw [eq,hv,count]
  exact card_erase_add_one (mem_image_of_mem _ hb)

theorem drop_at_most (f : ι → α × α) {S T : Finset ι} (hin : Inside f V T)
    (h : S ⊆ T) : count f V S ≤ count f V T + (T \ S).card := by
  suffices aux : ∀ F : Finset ι, Inside f V F →
      count f V S ≤ count f V (S ∪ F) + F.card by
    have h' := aux (T \ S) (hin.mono sdiff_subset)
    rwa [union_sdiff_of_subset h] at h'
  intro F
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hn ih =>
    intro hi
    have h' := ih (hi.mono (subset_insert _ _))
    obtain ⟨ha,hb⟩ := hi i (mem_insert_self _ _)
    rw [union_insert,card_insert_of_not_mem hn]
    by_cases he : J f (S ∪ F) (f i).1 (f i).2
    · rw [← (same_insert he).count_eq V]
      omega
    have hd := count_insert_drop ha hb he
    omega

end CG.Net.K
