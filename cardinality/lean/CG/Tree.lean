import CG.Basic
/-! Full binary branches. Leaves carry labels, not embeddings of internal
vertices. Distinctness is a separate property, not assumed for colors. -/
noncomputable section
open scoped Classical
open Finset
namespace CG

inductive Tree (α : Type*) where
  | leaf (x : α)
  | fork (u v : Tree α)

namespace Tree
variable {α β : Type*}

@[simp] def tips : Tree α → Finset α
  | leaf x => {x}
  | fork u v => u.tips ∪ v.tips

@[simp] def num : Tree α → ℕ
  | leaf _ => 1
  | fork u v => u.num + v.num

@[simp] def map (f : α → β) : Tree α → Tree β
  | leaf x => leaf (f x)
  | fork u v => fork (u.map f) (v.map f)

@[simp] theorem tips_map (t : Tree α) (f : α → β) :
    (t.map f).tips = t.tips.image f := by
  induction t <;> simp_all [image_union]

theorem tips_nonempty (t : Tree α) : t.tips.Nonempty := by
  induction t with
  | leaf x => exact singleton_nonempty _
  | fork u v hu _ => exact hu.mono subset_union_left

theorem num_pos (t : Tree α) : 0 < t.num := by
  induction t <;> simp only [num] <;> omega

theorem card_le (t : Tree α) : t.tips.card ≤ t.num := by
  induction t with
  | leaf x => simp
  | fork u v hu hv => exact (card_union_le _ _).trans (Nat.add_le_add hu hv)

@[simp] def Unique : Tree α → Prop
  | leaf _ => True
  | fork u v => u.Unique ∧ v.Unique ∧ Disjoint u.tips v.tips

theorem unique_iff {t : Tree α} : t.Unique ↔ t.tips.card = t.num := by
  induction t with
  | leaf x => simp
  | fork u v hu hv =>
    rw [Unique,hu,hv,tips,num,← card_union_eq_card_add_card]
    have h := card_union_le u.tips v.tips
    have h₁ := u.card_le
    have h₂ := v.card_le
    omega

theorem split_disjoint {s t : Finset α} (h : Disjoint s t) {a : α} (ha : a ∈ s) :
    a ∉ t := disjoint_left.mp h ha

end Tree
end CG
