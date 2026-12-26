import ST.Greedy

/-! Equal pairs and a single exceptional leaf. A complete round sends
x to x/2 and y in [x/2,x] to a weight in [x/4,x/2]. This invariant
allows the same proof to handle one split leaf. -/
noncomputable section
open scoped Classical
open CG.Tree
open Multiset (replicate)
namespace ST.Queue

variable {x y r : ℝ}

theorem pairs (hx : 0 < x) (k : ℕ) (S : Multiset ℝ) (hs : S ≠ 0)
    (h : ∀ z ∈ S, 0 < z ∧ z ≤ x)
    (hr : Lower (replicate k (x/2) + S) r) :
    Lower (replicate (2*k) x + S) (factor x x ^ k * r) := by
  induction k generalizing S with
  | zero => simpa using hr
  | succ k ih =>
    rw [Multiset.replicate_succ,Multiset.cons_add,← Multiset.add_cons] at hr
    have hi := ih ((x/2) ::ₘ S) Multiset.cons_ne_zero (by
      intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hm
      · constructor <;> linarith
      exact h _ hm) hr
    rw [Multiset.add_cons,← step_same hx] at hi
    rw [show 2*(k+1) = 2*k+1+1 by omega,Multiset.replicate_succ,Multiset.replicate_succ,
      Multiset.cons_add,Multiset.cons_add,pow_succ',mul_assoc]
    apply merge hx hx _ _ hi
    · intro he
      have hc := congrArg Multiset.card he
      rw [Multiset.card_add,Multiset.card_zero] at hc
      exact hs (Multiset.card_eq_zero.mp (by omega))
    · intro z hz
      rcases Multiset.mem_add.mp hz with hm | hm
      · rw [Multiset.eq_of_mem_replicate hm]
        exact ⟨hx,le_rfl,le_rfl⟩
      · exact ⟨(h z hm).1,(h z hm).2,(h z hm).2⟩

theorem next_weight (hx : 0 < x) (hl : x/2 ≤ y) (hu : y ≤ x) :
    0 < x/2 ∧ x/2/2 ≤ step x y ∧ step x y ≤ x/2 := by
  have hh : 0 < x/2 := by positivity
  have h₁ := step_mono hh hh (show x/2 ≤ x by linarith) hl
  have h₂ := step_mono hx (hh.trans_le hl) le_rfl hu
  rw [step_same hh] at h₁
  rw [step_same hx] at h₂
  exact ⟨hh,h₁,h₂⟩

theorem round {k : ℕ} (hk : 0 < k) (hx : 0 < x) (hl : x/2 ≤ y) (hu : y ≤ x)
    (hr : Lower (step x y ::ₘ replicate k (x/2)) r) :
    Lower (y ::ₘ replicate (2*k+1) x) (factor x x ^ k * factor x y * r) := by
  have hh : 0 < x/2 := by positivity
  have hy := hh.trans_le hl
  have h := merge (S := replicate k (x/2)) hx hy
    (fun he => by
      have eq := congrArg Multiset.card he
      rw [Multiset.card_replicate,Multiset.card_zero] at eq
      omega)
    (by
      intro z hz
      rw [Multiset.eq_of_mem_replicate hz]
      exact ⟨hh,by linarith,hl⟩) hr
  have hp := pairs hx k (x ::ₘ y ::ₘ 0) Multiset.cons_ne_zero
    (r := factor x y * r) (by
      intro z hz
      simp at hz
      rcases hz with rfl | rfl
      · exact ⟨hx,le_rfl⟩
      · exact ⟨hy,hu⟩) (by rw [Multiset.add_cons,Multiset.add_cons,add_zero]; exact h)
  rw [Multiset.add_cons,Multiset.add_cons,add_zero,Multiset.cons_swap] at hp
  rw [Multiset.replicate_succ,mul_assoc]
  exact hp

theorem split_one {k : ℕ} (hk : 0 < k) (hx : 0 < x)
    (hr : Lower ((x/2) ::ₘ replicate k x) r) :
    Lower (replicate (k+2) x) (factor x x * r) := by
  rw [Multiset.replicate_succ,Multiset.replicate_succ]
  rw [← step_same hx] at hr
  apply merge hx hx _ _ hr
  · intro he
    have eq := congrArg Multiset.card he
    rw [Multiset.card_replicate,Multiset.card_zero] at eq
    omega
  · intro z hz
    rw [Multiset.eq_of_mem_replicate hz]
    exact ⟨hx,le_rfl,le_rfl⟩

end ST.Queue
end
