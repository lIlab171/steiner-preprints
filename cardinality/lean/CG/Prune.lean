import CG.Energy

/-! Reroot the unrooted tree at a repeated color and suppress the
resulting degree-two vertex. Multiplicities track coverage of the colors. -/
noncomputable section
open scoped Classical
open Finset
namespace CG.Tree
variable {ι : Type*}

@[simp] def freq : Tree ι → ι → ℕ
  | leaf i, j => if i = j then 1 else 0
  | fork u v, j => u.freq j + v.freq j

theorem freq_pos {t : Tree ι} {i : ι} : 0 < t.freq i ↔ i ∈ t.tips := by
  induction t with
  | leaf x => by_cases h : x = i <;> simp [h,Ne.symm]
  | fork u v hu hv => simp only [freq,tips,mem_union,← hu,← hv]; omega

variable [Fintype ι]
theorem sum_freq (t : Tree ι) : ∑ i, t.freq i = t.num := by
  induction t <;> simp_all [sum_add_distrib]

variable (B z : ι → ι → ℝ)

theorem expose {x : ι} {u : Tree ι} (v : Tree ι) (hx : x ∈ u.tips) :
    ∃ w, energy B z u v = energy B z (leaf x) w ∧
      ∀ i, u.freq i + v.freq i = (leaf x).freq i + w.freq i := by
  induction u generalizing v with
  | leaf y =>
    rw [tips,mem_singleton] at hx
    subst y
    exact ⟨v,rfl,fun _ => rfl⟩
  | fork s t hs ht =>
    rcases mem_union.mp hx with h | h
    · obtain ⟨w,he,hf⟩ := hs (fork t v) h
      refine ⟨w,(energy_turn ..).trans he,fun i => ?_⟩
      rw [← hf,freq,freq,add_assoc]
    · obtain ⟨w,he,hf⟩ := ht (fork s v) h
      refine ⟨w,(energy_flip ..).trans ((energy_turn ..).trans he),fun i => ?_⟩
      rw [← hf,freq,freq,add_comm (s.freq i),add_assoc]

theorem expose_either {x : ι} {u v : Tree ι} (hx : x ∈ u.tips ∪ v.tips) :
    ∃ w, energy B z u v = energy B z (leaf x) w ∧
      ∀ i, u.freq i + v.freq i = (leaf x).freq i + w.freq i := by
  rcases mem_union.mp hx with h | h
  · exact expose B z v h
  obtain ⟨w,he,hf⟩ := expose B z u h
  exact ⟨w,(energy_swap ..).trans he,fun i => (add_comm _ _).trans (hf i)⟩

theorem repeat_exists {u v : Tree ι} (hn : Fintype.card ι < u.num + v.num) :
    ∃ x, 2 ≤ u.freq x + v.freq x := by
  by_contra! he
  have ht : (∑ i, (u.freq i + v.freq i)) ≤ ∑ _ : ι, 1 :=
    sum_le_sum fun i _ => Nat.le_of_lt_succ (he i)
  rw [sum_add_distrib,sum_freq,sum_freq,sum_const,card_univ,smul_eq_mul,mul_one] at ht
  exact (not_le_of_gt hn) ht

variable {B z}
theorem prune (hb : Lap B) (hz : Potential B z) (hn : 2 ≤ Fintype.card ι)
    (u v : Tree ι) (h : u.tips ∪ v.tips = univ) :
    ∃ s t : Tree ι, s.tips ∪ t.tips = univ ∧ (fork s t).Unique ∧
      energy B z s t ≤ energy B z u v := by
  by_cases he : (fork u v).Unique
  · exact ⟨u,v,h,he,le_rfl⟩
  have hlt : Fintype.card ι < u.num + v.num := by
    have hc := (fork u v).card_le
    rw [unique_iff,tips,h,card_univ,num] at he
    rw [tips,h,card_univ,num] at hc
    omega
  obtain ⟨x,hx⟩ := repeat_exists hlt
  obtain ⟨w,hw,hf⟩ := expose_either B z (x := x) (u := u) (v := v) (by simp only [h,mem_univ])
  have hall : w.tips = univ := by
    ext i
    simp only [mem_univ,iff_true,← freq_pos]
    have hm := hf i
    by_cases hi : x = i
    · subst i
      simp only [freq,if_true] at hm
      omega
    have ha : 0 < (fork u v).freq i := freq_pos.mpr (by rw [tips,h]; exact mem_univ _)
    simp only [freq,if_neg hi] at hm ha
    omega
  have hd : (leaf x).num + w.num = u.num + v.num := by
    simp only [← sum_freq,← sum_add_distrib,hf]
  cases w with
  | leaf y =>
    have hc := congrArg card hall
    rw [tips,card_singleton,card_univ] at hc
    omega
  | fork a b =>
    rw [tips] at hall
    obtain ⟨s,t,hst,hu,he'⟩ := prune hb hz hn a b hall
    exact ⟨s,t,hst,hu,he'.trans ((energy_delete hb hz x a b).trans_eq hw.symm)⟩
termination_by u.num + v.num
decreasing_by
  simp only [num] at hd
  omega

end CG.Tree
