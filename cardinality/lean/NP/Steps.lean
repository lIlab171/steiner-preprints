import NP.Beta

noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d e n : ℕ} {P : Finset (Point d)} {x y z : Point d}

variable {R : Finset ℝ} {a r : ℝ}

def prevR (R : Finset ℝ) (a : ℝ) :=
  (insert 0 (R.filter (· < a))).max' (insert_nonempty _ _)

theorem prevR_zero (R : Finset ℝ) (a : ℝ) : 0 ≤ prevR R a :=
  le_max' _ _ (mem_insert_self _ _)

theorem prevR_max (hr : r ∈ R) (hl : r < a) : r ≤ prevR R a :=
  le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hr,hl⟩))

theorem prevR_cases (R : Finset ℝ) (a : ℝ) :
    prevR R a = 0 ∨ prevR R a ∈ R ∧ prevR R a < a := by
  simpa only [mem_insert,mem_filter] using
    (show prevR R a ∈ insert 0 (R.filter (· < a)) from max'_mem _ _)

theorem prevR_lt (R : Finset ℝ) (ha : 0 < a) : prevR R a < a := by
  rcases prevR_cases R a with he|h
  · exact he.trans_lt ha
  exact h.2

def stepSq (R : Finset ℝ) (r : ℝ) := r^2 - prevR R r ^ 2

theorem step_pos (R : Finset ℝ) (hr : 0 < r) : 0 < stepSq R r :=
  sub_pos.mpr (pow_lt_pow_left₀ (prevR_lt R hr) (prevR_zero R r) (by decide))

theorem step_zero (R : Finset ℝ) : stepSq R 0 = 0 := by
  have h : prevR R 0 = 0 := (prevR_cases R 0).resolve_right
    (fun h => (not_lt.mpr (prevR_zero _ _)) h.2)
  simp [stepSq,h]

theorem step_sum (hz : 0 ∈ R) (hn : ∀ r ∈ R, 0 ≤ r) (ha : a ∈ R) :
    ∑ r ∈ R.filter (· ≤ a), stepSq R r = a^2 := by
  suffices ∀ U : Finset ℝ, ∀ b ∈ R, U = R.filter (· ≤ b) →
      ∑ r ∈ U, stepSq R r = b^2 from this _ _ ha rfl
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro b hb hu
    rcases (hn b hb).eq_or_lt with h|h
    · subst b
      rw [hu,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact sum_eq_zero (fun r hr => by
        obtain ⟨hr',he⟩ := mem_filter.mp hr
        rw [le_antisymm he (hn r hr'),step_zero])
    have hm : b ∈ U := hu.symm ▸ mem_filter.mpr ⟨hb,le_rfl⟩
    have hp : prevR R b ∈ R := by
      rcases prevR_cases R b with he|he
      · rwa [he]
      exact he.1
    have he : U.erase b = R.filter (· ≤ prevR R b) := by
      rw [hu]
      ext r
      simp only [mem_erase,mem_filter]
      constructor
      · rintro ⟨hne,hr,hl⟩
        exact ⟨hr,prevR_max hr (lt_of_le_of_ne hl hne)⟩
      rintro ⟨hr,hl⟩
      have ht := hl.trans_lt (prevR_lt R h)
      exact ⟨ht.ne,hr,ht.le⟩
    rw [← sum_erase_add _ _ hm,ih _ (erase_ssubset hm) _ hp he,stepSq]
    ring

#print axioms step_sum
end NP
