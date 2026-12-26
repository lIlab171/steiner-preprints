import ST.Peak
import ST.Minimum

/-! A repeated color can be deleted without increasing the determinant
at any positive parameter. All colors are counted, including those on
both sides of the new edge. -/
noncomputable section
open scoped Classical
open Matrix Finset CG CG.Tree
namespace ST.Deletion
open Det
variable {ι : Type} {t : ℝ}

theorem update (x : ι) (u v : CG.Tree ι) (t : ℝ) :
    whole t u v = whole t (leaf x) (fork u v) + (rows x u v)ᴴ * (J (t/2) * rows x u v) := by
  ext i j
  simp only [whole,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,gram,
    CG.Tree.Q,phi,mean,Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,Fin.sum_univ_two]
  norm_num [rows,J,diff,prob]
  ring

variable [Fintype ι]
theorem delete (x : ι) (u v : CG.Tree ι) (h : u.tips ∪ v.tips = univ) (ht : 0 < t) :
    (whole t u v).det ≤ (whole t (leaf x) (fork u v)).det := by
  have hk := gram_lap (u := leaf x) (v := fork u v) (by simp [h])
  rw [update x]
  exact rank_two (pos_def hk ht) _ (half_pos ht).le (mixed hk ht x u v)

omit [Fintype ι] in
theorem expose {x : ι} {u : CG.Tree ι} (v : CG.Tree ι) (hx : x ∈ u.tips) :
    ∃ w, gram u v = gram (leaf x) w ∧
      ∀ i, u.freq i + v.freq i = (leaf x).freq i + w.freq i := by
  induction u generalizing v with
  | leaf y =>
    rw [tips,mem_singleton] at hx
    subst y
    exact ⟨v,rfl,fun _ => rfl⟩
  | fork s t hs ht =>
    rcases mem_union.mp hx with h | h
    · obtain ⟨w,he,hf⟩ := hs (fork t v) h
      refine ⟨w,(show gram (fork s t) v = gram s (fork t v) by funext i j; exact Q_turn ..).trans he,fun i => ?_⟩
      rw [← hf,freq,freq,add_assoc]
    · obtain ⟨w,he,hf⟩ := ht (fork s v) h
      have e₁ : gram (fork s t) v = gram (fork t s) v := by funext i j; exact Q_flip ..
      have e₂ : gram (fork t s) v = gram t (fork s v) := by funext i j; exact Q_turn ..
      refine ⟨w,e₁.trans (e₂.trans he),fun i => ?_⟩
      rw [← hf,freq,freq,add_comm (s.freq i),add_assoc]

omit [Fintype ι] in
theorem expose_either {x : ι} {u v : CG.Tree ι} (hx : x ∈ u.tips ∪ v.tips) :
    ∃ w, gram u v = gram (leaf x) w ∧
      ∀ i, u.freq i + v.freq i = (leaf x).freq i + w.freq i := by
  rcases mem_union.mp hx with h | h
  · exact expose v h
  obtain ⟨w,he,hf⟩ := expose u h
  exact ⟨w,(show gram u v = gram v u by funext i j; exact Q_swap ..).trans he,fun i => (add_comm _ _).trans (hf i)⟩

theorem prune (hn : 2 ≤ Fintype.card ι) (u v : CG.Tree ι) (h : u.tips ∪ v.tips = univ) :
    ∃ a b : CG.Tree ι, Full a b ∧ ∀ t : ℝ, 0 < t → (whole t a b).det ≤ (whole t u v).det := by
  by_cases he : (fork u v).Unique
  · exact ⟨u,v,⟨h,he⟩,fun _ _ => le_rfl⟩
  have hlt : Fintype.card ι < u.num + v.num := by
    have hc := (fork u v).card_le
    rw [unique_iff,tips,h,card_univ,num] at he
    rw [tips,h,card_univ,num] at hc
    omega
  obtain ⟨x,hx⟩ := repeat_exists hlt
  obtain ⟨w,hw,hf⟩ := ST.Deletion.expose_either (x := x) (u := u) (v := v) (by simp only [h,mem_univ])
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
    obtain ⟨c,d,hcd,hle⟩ := prune hn a b hall
    refine ⟨c,d,hcd,fun t ht => (hle t ht).trans ((delete x a b hall ht).trans_eq ?_)⟩
    rw [whole,whole,hw]
termination_by u.num + v.num
decreasing_by
  simp only [num] at hd
  omega

theorem all_colors {n : ℕ} {a b : CG.Tree (Fin n)} (hr : Queue.Run (Queue.seeds n) a b)
    (u v : CG.Tree ι) (hn : Fintype.card ι = n) (h : u.tips ∪ v.tips = univ) (ht : 0 < t) :
    Queue.determinantAt t a b ≤ Queue.determinantAt t u v := by
  have hc : 2 ≤ Fintype.card ι := by rw [hn]; simpa only [Fintype.card_fin] using hr.full.card
  obtain ⟨c,d,hcd,hle⟩ := prune hc u v h
  exact (Queue.determinant hr hcd hn ht).trans (hle t ht)

end ST.Deletion
end
