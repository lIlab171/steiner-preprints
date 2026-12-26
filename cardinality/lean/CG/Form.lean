import CG.Tree
/-! Scalar force Gram form. The term at a fork is the product of
the two Haar differences times 3/4. The central edge has coefficient 1.
This specifies the full Gram matrix without choosing axes. -/
noncomputable section
open scoped Classical
open Finset
namespace CG.Tree
variable {α β ι : Type*}

@[simp] def mean : Tree α → (α → ℝ) → ℝ
  | leaf x, f => f x
  | fork u v, f => (u.mean f + v.mean f)/2

@[simp] def phi : Tree α → (α → ℝ) → (α → ℝ) → ℝ
  | leaf _, _, _ => 0
  | fork u v, f, g =>
      u.phi f g + v.phi f g + 3/4 * (u.mean f - v.mean f) * (u.mean g - v.mean g)

def Q (u v : Tree α) (f g : α → ℝ) :=
  u.phi f g + v.phi f g + (u.mean f - v.mean f) * (u.mean g - v.mean g)

theorem Q_swap (u v : Tree α) (f g : α → ℝ) : Q u v f g = Q v u f g := by
  unfold Q
  ring

theorem Q_turn (u v w : Tree α) (f g : α → ℝ) :
    Q (fork u v) w f g = Q u (fork v w) f g := by
  simp only [Q,mean,phi]
  ring

theorem Q_flip (u v w : Tree α) (f g : α → ℝ) :
    Q (fork u v) w f g = Q (fork v u) w f g := by
  simp only [Q,mean,phi]
  ring

theorem phi_sym (t : Tree α) (f g : α → ℝ) : t.phi f g = t.phi g f := by
  induction t with
  | leaf => rfl
  | fork u v hu hv => rw [phi,phi,hu,hv]; ring

theorem Q_sym (u v : Tree α) (f g : α → ℝ) : Q u v f g = Q u v g f := by
  rw [Q,Q,phi_sym _ f,phi_sym v f]
  ring

theorem mean_const {t : Tree α} {f : α → ℝ} {c : ℝ}
    (h : ∀ x ∈ t.tips, f x = c) : t.mean f = c := by
  induction t with
  | leaf x => exact h _ (mem_singleton_self x)
  | fork u v hu hv =>
    rw [mean,hu (fun _ hx => h _ (mem_union_left _ hx)),
      hv (fun _ hx => h _ (mem_union_right _ hx))]
    ring

theorem phi_const {t : Tree α} {f : α → ℝ} {c : ℝ}
    (h : ∀ x ∈ t.tips, f x = c) (g : α → ℝ) : t.phi f g = 0 := by
  induction t with
  | leaf => rfl
  | fork u v hu hv =>
    have h₁ : ∀ x ∈ u.tips, f x = c := fun _ hx => h _ (mem_union_left _ hx)
    have h₂ : ∀ x ∈ v.tips, f x = c := fun _ hx => h _ (mem_union_right _ hx)
    rw [phi,hu h₁,hv h₂,mean_const h₁,mean_const h₂]
    ring

theorem Q_const {u v : Tree α} {f : α → ℝ} {c : ℝ}
    (h : ∀ x ∈ u.tips ∪ v.tips, f x = c) (g : α → ℝ) : Q u v f g = 0 := by
  have h₁ : ∀ x ∈ u.tips, f x = c := fun _ hx => h _ (mem_union_left _ hx)
  have h₂ : ∀ x ∈ v.tips, f x = c := fun _ hx => h _ (mem_union_right _ hx)
  rw [Q,phi_const h₁,phi_const h₂,mean_const h₁,mean_const h₂]
  ring

theorem mean_map (t : Tree α) (l : α → β) (f : β → ℝ) :
    (t.map l).mean f = t.mean (fun i => f (l i)) := by
  induction t <;> simp_all

theorem phi_map (t : Tree α) (l : α → β) (f g : β → ℝ) :
    (t.map l).phi f g = t.phi (fun i => f (l i)) (fun i => g (l i)) := by
  induction t <;> simp_all [mean_map]

theorem Q_map (u v : Tree α) (l : α → β) (f g : β → ℝ) :
    Q (u.map l) (v.map l) f g = Q u v (fun i => f (l i)) (fun i => g (l i)) := by
  simp only [Q,mean_map,phi_map]

theorem mean_sum {t : Tree α} (s : Finset ι) {f : α → ℝ} (a : ι → ℝ)
    (p : ι → α → ℝ) (h : ∀ x ∈ t.tips, f x = ∑ i ∈ s, a i * p i x) :
    t.mean f = ∑ i ∈ s, a i * t.mean (p i) := by
  induction t with
  | leaf x => exact h _ (mem_singleton_self x)
  | fork u v hu hv =>
    rw [mean,hu (fun _ hx => h _ (mem_union_left _ hx)),
      hv (fun _ hx => h _ (mem_union_right _ hx)),← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro i _
    rw [mean]
    ring

theorem phi_sum {t : Tree α} (s : Finset ι) {f : α → ℝ} (a : ι → ℝ)
    (p : ι → α → ℝ) (h : ∀ x ∈ t.tips, f x = ∑ i ∈ s, a i * p i x)
    (g : α → ℝ) : t.phi f g = ∑ i ∈ s, a i * t.phi (p i) g := by
  induction t with
  | leaf => simp
  | fork u v hu hv =>
    have h₁ : ∀ x ∈ u.tips, f x = ∑ i ∈ s, a i * p i x :=
      fun _ hx => h _ (mem_union_left _ hx)
    have h₂ : ∀ x ∈ v.tips, f x = ∑ i ∈ s, a i * p i x :=
      fun _ hx => h _ (mem_union_right _ hx)
    rw [phi,hu h₁,hv h₂,mean_sum s a p h₁,mean_sum s a p h₂,← sum_sub_distrib,
      mul_sum,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [phi]
    ring

theorem Q_sum {u v : Tree α} (s : Finset ι) {f : α → ℝ} (a : ι → ℝ)
    (p : ι → α → ℝ) (h : ∀ x ∈ u.tips ∪ v.tips, f x = ∑ i ∈ s, a i * p i x)
    (g : α → ℝ) : Q u v f g = ∑ i ∈ s, a i * Q u v (p i) g := by
  have h₁ : ∀ x ∈ u.tips, f x = ∑ i ∈ s, a i * p i x :=
    fun _ hx => h _ (mem_union_left _ hx)
  have h₂ : ∀ x ∈ v.tips, f x = ∑ i ∈ s, a i * p i x :=
    fun _ hx => h _ (mem_union_right _ hx)
  rw [Q,phi_sum s a p h₁,phi_sum s a p h₂,mean_sum s a p h₁,mean_sum s a p h₂,
    ← sum_sub_distrib,sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Q]
  ring

end CG.Tree
