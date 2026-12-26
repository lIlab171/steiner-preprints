import NP.Queue

/-! The lower chord for all intermediate cardinalities (N001, §2). -/
noncomputable section
open scoped Classical
open Finset CG CG.Tree CG.Pairing ST
namespace NP
variable {ι : Type} [Fintype ι] {u v : CG.Tree ι} {n j : ℕ}

theorem split_bound (hf : Full u v) (hb : Queue.Best u v)
    (hc : Fintype.card ι = n) (hj : j < n) :
    ∃ s : Finset ι, s.card = j ∧ ∀ F, Square (gram u v) F →
      ρ * tr F + ∑ i ∈ s, (R - (1-ρ)*(ρ*F i i)) ≤ E (n+j) := by
  obtain ⟨s,hs,hp⟩ := choose_suffix hf hb hc hj
  refine ⟨s,hs,?_⟩
  intro F hF
  obtain ⟨κ,inst,f,G,hk,ht,hg,hw,hm,hl⟩ := many hf hF s
  rw [hc,hs] at hk
  have he : Pattern s f := by
    refine ⟨hm,?_⟩
    intro i hi
    obtain ⟨x,hx,_⟩ := hl i hi
    exact ⟨x,hx⟩
  have hy := ht.frame (hp f hk he) hg
  rw [hk,hw] at hy
  exact (energy _).sharp (by have := hf.card; omega) hy

def slope (n : ℕ) : ℝ := R - (1-ρ)*(E n / n)

theorem endpoint (hn : 2 ≤ n) : E (2*n) = E n + (n:ℝ) * slope n := by
  rw [E_double hn,slope]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem chord (hn : 2 ≤ n) (he : Eligible n) (hj : j ≤ n) :
    E n + (j:ℝ)*slope n ≤ E (n+j) := by
  rcases hj.eq_or_lt with rfl|hj
  · rw [← two_mul,endpoint hn]
  obtain ⟨L,hL⟩ := Built.eligible hn he
  obtain ⟨i,a,F,hc,hf,hm,hs,hd,hl,_,_⟩ := hL.design
  obtain ⟨s,hj',h⟩ := split_bound hf hm.best hc hj
  have h' := h F hs
  rw [tr,mul_sum] at h'
  simp only [hd,sum_const,card_univ,hc,hj',nsmul_eq_mul] at h'
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [slope,hL.value,hl,mul_div_cancel_left₀ _ hn']
  exact h'

#print axioms chord
end NP
end
