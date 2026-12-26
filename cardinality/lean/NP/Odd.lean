import NP.Record

/-! A sibling pair crossing an arbitrary odd cut in the doubled design. -/
noncomputable section
open scoped Classical
open Finset CG CG.Tree CG.Pairing ST
namespace NP
variable {ι : Type} [Fintype ι] {n t : ℕ} {F : ι → ι → ℝ} {a : ℝ}

theorem crosses (s : Finset (ι × Bool)) (ho : Odd s.card)
    (hd : ∀ k, ρ * F k k = a) :
    ∃ i ∈ s, ∃ j ∉ s, ρ * Double.frame F i j = (ρ*a+R)/2 - R ∧
      ρ * Double.frame F j i = (ρ*a+R)/2 - R := by
  by_contra h
  let A := univ.filter (fun k : ι => (k,false) ∈ s)
  have he : s = A ×ˢ univ := by
    ext ⟨k,b⟩
    rw [mem_product]
    simp only [A,mem_filter,mem_univ,true_and,and_true]
    cases b with
    | false => rfl
    | true =>
      constructor
      · intro hi
        by_contra hj
        exact h ⟨_,hi,_,hj, (Double.sibling hd k).2,(Double.sibling hd k).1⟩
      · intro hj
        by_contra hi
        exact h ⟨_,hj,_,hi,Double.sibling hd k⟩
  rw [he,card_product,card_univ,Fintype.card_bool] at ho
  obtain ⟨k,hk⟩ := ho
  omega

theorem many_gain {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∉ s)
    (hd : ∀ k, ρ * F k k = a) (ha : a < C)
    (h₁ : ρ * F i j = a-R) (h₂ : ρ * F j i = a-R) :
    Fintype.card ι * a + C * s.card + 0.0014 <
      ρ * tr (Split.rotate i j F) +
      ∑ k ∈ s, (R - (1-ρ)*(ρ * Split.rotate i j F k k)) := by
  have hji : j ≠ i := by rintro rfl; contradiction
  have he := Split.work hji hd h₁ h₂
  rw [split_work] at he
  have hu : C < R - (1-ρ)*a := by
    linarith only [ST.balance,mul_lt_mul_of_pos_left ha (sub_pos.mpr rho_lt)]
  have hh : ∑ k ∈ s.erase i, (R - (1-ρ)*(ρ*Split.rotate i j F k k)) =
      ((s.erase i).card:ℝ) * (R-(1-ρ)*a) := by
    calc
      _ = ∑ _k ∈ s.erase i, (R-(1-ρ)*a) := by
        apply sum_congr rfl
        intro k hk
        obtain ⟨hne,hk'⟩ := mem_erase.mp hk
        have hk'' : k ≠ j := by rintro rfl; contradiction
        simp [Split.rotate,hne,hk'',hd]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hs : ((s.erase i).card:ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hi
  rw [← sum_erase_add _ _ hi,hh,← hs]
  linarith only [he,Split.improved ha,
    mul_le_mul_of_nonneg_left hu.le (show 0 ≤ ((s.erase i).card:ℝ) by positivity)]

theorem odd_gain (hn : 2 ≤ n) (hel : Eligible n) (ht : t < 2*n) (ho : Odd t) :
    E (2*n) + C*t + 0.0014 < E (2*n+t) := by
  obtain ⟨L,hL⟩ := Built.eligible hn hel
  obtain ⟨i,a,F,hc,hf,hm,hs,hd,hl,ha,_⟩ := hL.design
  obtain ⟨s,hc',hh⟩ := split_bound hf.double (hm.best.double hf)
    (by rw [Fintype.card_prod,Fintype.card_bool,hc,mul_comm]) ht
  obtain ⟨p,hp,q,hq,h₁,h₂⟩ := crosses s (hc' ▸ ho) hd
  have hne : q ≠ p := by rintro rfl; contradiction
  have ha' : (ρ*a+R)/2 < C := by
    linarith only [ST.balance,mul_lt_mul_of_pos_left ha rho_pos]
  have h := (many_gain hp hq (Double.diag hd) ha' h₁ h₂).trans_le
    (hh _ (Split.rotate_square hne (Double.square hf hs)))
  rw [Fintype.card_prod,Fintype.card_bool,hc,hc'] at h
  rw [E_double hn,hL.value,hl]
  push_cast at h
  linarith only [h]

#print axioms odd_gain
end NP
end
