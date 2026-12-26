import NP.Eliminate

noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

variable {V : Finset (Point d)} {c : Weights d} {a b : Point d}

def allowed (P : Finset (Point d)) (a b u : Point d) : Prop :=
  u ∉ P ∨ u = a ∨ u = b

def Link (P V : Finset (Point d)) (c : Weights d) (a b : Point d) : Prop :=
  ∀ p : Point d → Prop,
    (∀ i ∈ V, ∀ j ∈ V, allowed P a b i → allowed P a b j →
      0 < condW c i j → (p i ↔ p j)) → p a → p b

theorem Valid.clique (h : Valid (insert x V) c) (ha : a ∈ V) (hb : b ∈ V)
    (h₁ : 0 < condW c x a) (h₂ : 0 < condW c x b) :
    0 < condW (dropW V c x) a b := by
  have ht := sum_pos' h.arm ⟨a,ha,h₁⟩
  have hm : 0 < meshC V (condW c x) a b :=
    div_pos (mul_pos h₁ h₂) (mul_pos (by norm_num) ht)
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (h.rest _ ha _ hb) hm)
    (h.drop _ hb _ ha)

theorem Valid.keep (h : Valid (insert x V) c) (ha : a ∈ V) (hb : b ∈ V)
    (h₁ : 0 < condW c a b) : 0 < condW (dropW V c x) a b := by
  have he (i j : Point d) (hi : i ∈ V) (hj : j ∈ V) : c i j ≤ dropW V c x i j :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (h.arm _ hi) (h.arm _ hj))
      (mul_nonneg (by norm_num) (sum_nonneg h.arm)))
  exact h₁.trans_le (add_le_add (he _ _ ha hb) (he _ _ hb ha))

theorem Link.drop (hl : Link P (insert x V) c a b)
    (h : Valid (insert x V) c) (hx : x ∉ V) (ha : a ∈ V) (hb : b ∈ V) :
    Link P V (dropW V c x) a b := by
  intro p hp hpa
  let q (i : Point d) := if i = x then
      ∃ j ∈ V, allowed P a b j ∧ 0 < condW c x j ∧ p j else p i
  have hq (i : Point d) (hi : i ∈ V) : q i ↔ p i := by
    have hn : i ≠ x := fun he => hx (he ▸ hi)
    simp only [q,if_neg hn]
  have eqx (j : Point d) (hj : j ∈ V) (hj' : allowed P a b j)
      (hc : 0 < condW c x j) : q x ↔ q j := by
    rw [hq _ hj]
    simp only [q,if_pos rfl]
    constructor
    · rintro ⟨i,hi,hi',ht,hpi⟩
      exact (hp _ hi _ hj hi' hj' (h.clique hi hj ht hc)).mp hpi
    exact fun h' => ⟨j,hj,hj',hc,h'⟩
  refine (hq _ hb).mp (hl q ?_ ((hq _ ha).mpr hpa))
  intro i hi j hj hi' hj' hc
  rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with he|hj
  · subst j
    exact Iff.rfl
  · exact eqx j hj hj' hc
  · subst j
    rw [cond_comm] at hc
    exact (eqx i hi hi' hc).symm
  rw [hq i hi,hq j hj]
  exact hp _ hi _ hj hi' hj' (h.keep hi hj hc)

theorem Link.final (hl : Link P P c a b) (hne : a ≠ b) : 0 < condW c a b := by
  by_contra h
  refine hne (hl (fun u => a = u) ?_ rfl)
  intro i hi j hj hi' hj' hc
  rcases (Or.resolve_left hi' (not_not.mpr hi)) with rfl|rfl <;>
    rcases (Or.resolve_left hj' (not_not.mpr hj)) with he|he <;> subst j
  · exact Iff.rfl
  · exact (h hc).elim
  · rw [cond_comm] at hc
    exact (h hc).elim
  exact Iff.rfl

#print axioms Link.drop
#print axioms Link.final
end NP
