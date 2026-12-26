/- Adapted from local/gilbert-pollak/verification-20261212/lean/GP/Join.lean. -/
import CG.Spanning

/-! Finite labelled multigraphs. We use a cut description of connectivity,
proved equivalent to the segment graph's reachability. -/
noncomputable section
open scoped Classical
open Finset
namespace CG.Net.K

variable {α ι : Type*} {f : ι → α × α} {S T : Finset ι} {x y z : α}

def J (f : ι → α × α) (S : Finset ι) (x y : α) : Prop :=
  ∀ p : α → Prop, (∀ i ∈ S, p (f i).1 ↔ p (f i).2) → (p x ↔ p y)

@[refl] theorem J.refl (f : ι → α × α) (S : Finset ι) (x : α) : J f S x x :=
  fun _ _ => Iff.rfl

@[symm] theorem J.symm (h : J f S x y) : J f S y x := fun p hp => (h p hp).symm

theorem J.trans (h : J f S x y) (h' : J f S y z) : J f S x z :=
  fun p hp => (h p hp).trans (h' p hp)

theorem J.mono (h : J f S x y) (hs : S ⊆ T) : J f T x y :=
  fun p hp => h p fun i hi => hp i (hs hi)

theorem direct {i : ι} (h : i ∈ S) : J f S (f i).1 (f i).2 := fun _ hp => hp _ h

theorem J.lift (h : J f S x y) {β κ : Type*} {g : κ → β × β}
    {T : Finset κ} (u : α → β)
    (hu : ∀ i ∈ S, J g T (u (f i).1) (u (f i).2)) :
    J g T (u x) (u y) :=
  fun p hp => h (fun a => p (u a)) fun i hi => hu i hi p hp

theorem J.replace (h : J f S x y) {κ : Type*} {g : κ → α × α} {F : Finset κ}
    (hu : ∀ i ∈ S, J g F (f i).1 (f i).2) : J g F x y :=
  h.lift id hu

theorem class_eq : J f S x = J f S y ↔ J f S x y := by
  constructor
  · intro h
    rw [h]
  · intro h
    funext z
    exact propext ⟨h.symm.trans,h.trans⟩

theorem join_iff [DecidableEq α] :
    J f S x y ↔ (graph (S.image f)).Reachable x y := by
  constructor
  · intro h
    have he : ∀ i ∈ S, (graph (S.image f)).Reachable (f i).1 (f i).2 :=
      fun i hi => reach_edge (Or.inl (by simpa using mem_image_of_mem f hi))
    exact (h (fun a => (graph (S.image f)).Reachable x a)
      (fun i hi => ⟨fun h' => h'.trans (he i hi),fun h' => h'.trans (he i hi).symm⟩)).mp .rfl
  · rintro ⟨p⟩
    induction p with
    | nil => exact J.refl _ _ _
    | @cons a b c ha _ ih =>
      apply J.trans _ ih
      rcases (adj_iff.mp ha).1 with h | h
      · obtain ⟨i,hi,hf⟩ := mem_image.mp h
        have hi' := direct (f := f) hi
        rwa [hf] at hi'
      · obtain ⟨i,hi,hf⟩ := mem_image.mp h
        have hi' := (direct (f := f) hi).symm
        rwa [hf] at hi'

def Same (f : ι → α × α) (S T : Finset ι) : Prop :=
  ∀ x y, J f S x y ↔ J f T x y

theorem Same.refl (f : ι → α × α) (S : Finset ι) : Same f S S := fun _ _ => Iff.rfl

theorem Same.symm (h : Same f S T) : Same f T S := fun x y => (h x y).symm

theorem Same.trans {U : Finset ι} (h : Same f S T) (h' : Same f T U) : Same f S U :=
  fun x y => (h x y).trans (h' x y)

theorem same_of_replace (hst : S ⊆ T)
    (h : ∀ i ∈ T, J f S (f i).1 (f i).2) : Same f S T :=
  fun _ _ => ⟨fun j => j.mono hst, fun j => j.replace h⟩

theorem same_insert [DecidableEq ι] {i : ι} (h : J f S (f i).1 (f i).2) :
    Same f S (insert i S) := by
  apply same_of_replace (subset_insert _ _)
  intro j hj
  rcases mem_insert.mp hj with rfl | h'
  · exact h
  exact direct h'

theorem Same.push [DecidableEq ι] (h : Same f S T) (i : ι) :
    Same f (insert i S) (insert i T) := by
  have aux : ∀ {A B}, Same f A B → ∀ j ∈ insert i A, J f (insert i B) (f j).1 (f j).2 := by
    intro A B ha j hj
    rcases mem_insert.mp hj with rfl | h'
    · exact direct (mem_insert_self _ _)
    exact ((ha _ _).mp (direct h')).mono (subset_insert _ _)
  exact fun _ _ => ⟨fun j => j.replace (aux h),fun j => j.replace (aux h.symm)⟩

def Inside (f : ι → α × α) (V : Finset α) (S : Finset ι) : Prop :=
  ∀ i ∈ S, (f i).1 ∈ V ∧ (f i).2 ∈ V

def Spans (f : ι → α × α) (V : Finset α) (S : Finset ι) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, J f S x y

theorem spans_iff [DecidableEq α] {V : Finset α} :
    Spans f V S ↔ Connects (S.image f) V := by
  simp only [Spans,Connects,join_iff]

theorem pair_spans {V : Finset α} {E : Finset (α × α)} :
    Spans id V E ↔ Connects E V := by rw [spans_iff,image_id]

theorem Spans.mono {V : Finset α} (h : Spans f V S) (h' : S ⊆ T) : Spans f V T :=
  fun x hx y hy => (h x hx y hy).mono h'

theorem Inside.mono {V : Finset α} (h : Inside f V S) (h' : T ⊆ S) : Inside f V T :=
  fun i hi => h i (h' hi)

end CG.Net.K
