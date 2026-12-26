import NP.Infimum

/-! A quantitative first layer, and rigidity of the remaining layers. -/
noncomputable section
open scoped Classical
open Finset CG CG.Net.K ST
namespace NP
variable {d n : ℕ} {P : Finset (Point d)} {c : ℝ}

def Floors (n : ℕ) (c : ℝ) :=
  ∀ k : ℕ, 2 ≤ k → k < n → c * ((k:ℝ)-1) ≤ E k
def StrictFloors (n : ℕ) (c : ℝ) :=
  ∀ k : ℕ, 2 ≤ k → k < n → c * ((k:ℝ)-1) < E k

theorem tail_layers (hf : Floors n c) (l : List ℝ) (r : ℝ)
    (hl : l.length + 1 < n) (hs : l.Pairwise (· ≤ ·)) (hr : ∀ x ∈ l, r ≤ x) :
    c * (l.sum - (l.length:ℝ)*r) ≤ amounts r l ∧
    (StrictFloors n c → amounts r l ≤ c * (l.sum - (l.length:ℝ)*r) →
      l.sum = (l.length:ℝ)*r) := by
  induction l generalizing r with
  | nil => simp [amounts]
  | cons y l ih =>
    obtain ⟨hy,ht⟩ := List.pairwise_cons.mp hs
    rw [List.length_cons] at hl
    have hlen : l.length + 2 < n := by omega
    have hpos := hr y (by simp)
    have hh := mul_le_mul_of_nonneg_left (hf _ (by omega) hlen) (sub_nonneg.mpr hpos)
    obtain ⟨hi,he⟩ := ih y (by omega) ht hy
    rw [List.sum_cons,List.length_cons,amounts]
    push_cast at hh ⊢
    refine ⟨by linarith only [hh,hi],?_⟩
    intro hlt h
    obtain rfl : r = y := by
      by_contra hne
      have hd := mul_lt_mul_of_pos_left (hlt _ (by omega) hlen)
        (sub_pos.mpr (lt_of_le_of_ne hpos hne))
      push_cast at hd
      linarith only [h,hd,hi]
    have := he hlt (by linarith only [h])
    linarith

def MinSide (P : Finset (Point d)) (a : ℝ) :=
  (∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = a) ∧
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → a ≤ dist x y

theorem first_layer (hn : 2 ≤ n) (hc : P.card = n) (hf : Floors n c) :
    ∃ a : ℝ, 0 < a ∧ MinSide P a ∧
      c * M P + (E n - c * ((n:ℝ)-1)) * a ≤ S P ∧
      (StrictFloors n c → S P ≤ c * M P + (E n - c * ((n:ℝ)-1)) * a →
        M P = ((n:ℝ)-1)*a) := by
  obtain ⟨T,hT⟩ := exists_mst P
  have h₂ : 2 ≤ P.card := by omega
  have hp := many_nonempty h₂
  have ho := hT.opt hp
  have ht := hT.1.card (full_spans _) hp
  obtain ⟨hs,he⟩ := ST.Sorted.entries T
  have hl := ST.Sorted.length_eq he
  have hS := ST.Sorted.lower h₂ ho hs he
  have hM : (ST.Sorted.lengths T).sum = M P := by
    rw [← ho.2.2, ← Multiset.sum_coe, he]
    rfl
  generalize ST.Sorted.lengths T = l at hs he hl hS hM
  cases l with
  | nil => simp at hl; omega
  | cons y l =>
    rw [List.length_cons] at hl
    have hk : l.length + 2 = n := by omega
    obtain ⟨hy,hs'⟩ := List.pairwise_cons.mp hs
    have hm : y ∈ (↑(y :: l) : Multiset ℝ) := by simp
    rw [he] at hm
    obtain ⟨e,he',hey⟩ := Multiset.mem_map.mp hm
    have hpos : 0 < y := hey ▸ dist_pos.mpr (hT.no_loop he')
    refine ⟨y,hpos,⟨⟨_,(ho.1 e he').1,_,(ho.1 e he').2,hT.no_loop he',hey⟩,?_⟩,?_⟩
    · intro x hx z hz hxz
      obtain ⟨a,_,b,_,hed⟩ := Net.cut_edge (ho.bottleneck hx hz)
        (mem_singleton_self x) (show z ∉ ({x} : Finset (Point d)) by simp [hxz.symm])
      have hb (f : Edge d) (h : f ∈ level T len (dist x z)) : y ≤ dist x z := by
        obtain ⟨h₁,h₂⟩ := level_mem.mp h
        have hh : len f ∈ (↑(y :: l) : Multiset ℝ) := by
          rw [he]
          exact Multiset.mem_map.mpr ⟨f,h₁,rfl⟩
        have hh' : len f ∈ y :: l := hh
        rcases List.mem_cons.mp hh' with heq|hm'
        · exact heq ▸ h₂
        exact (hy _ hm').trans h₂
      exact hed.elim (hb (a,b)) (hb (b,a))
    obtain ⟨h₁,h₂⟩ := tail_layers hf l y (by omega) hs' hy
    have hlen : (l.length:ℝ)+2 = n := by exact_mod_cast hk
    rw [amounts,hk,sub_zero] at hS
    rw [List.sum_cons] at hM
    rw [← hlen]
    constructor
    · linarith only [h₁,hS,congrArg (fun a => c*a) hM]
    intro hh hh'
    have hl' := h₂ hh (by linarith only [hS,hh',congrArg (fun a => c*a) hM])
    linarith only [hl',hM]

theorem at_record (hn : 2 ≤ n) (he : Eligible n) (hc : P.card = n) :
    rate n * M P ≤ S P ∧
      (S P ≤ rate n * M P → ∃ a : ℝ, 0 < a ∧ MinSide P a ∧ M P = ((n:ℝ)-1)*a) := by
  have hs : StrictFloors n (rate n) := record hn he
  obtain ⟨a,ha,hmin,h,h'⟩ := first_layer (c := rate n) hn hc fun k hk hl => (hs k hk hl).le
  simp only [rate_mul hn,sub_self,zero_mul,add_zero] at h h'
  exact ⟨h,fun hle => ⟨a,ha,hmin,h' hs hle⟩⟩

theorem exact_eligible (hn : 2 ≤ n) (he : Eligible n) : rn n = rate n :=
  (rn_le_rate hn he).antisymm (le_rn hn fun _ _ hc => (at_record hn he hc).1)

theorem quantitative513 (hc : P.card = 513) :
    ∃ a, MinSide P a ∧ (0.0014 - 0.67/511)*a < S P - rn 512 * M P := by
  have hf : Floors 513 Review.c := by
    intro k hk hl
    by_cases h : k = 512
    · rw [h,Review.c]; norm_num
    exact earlier512 k hk (by omega)
  obtain ⟨a,ha,hm,hs,_⟩ := first_layer (by decide) hc hf
  refine ⟨a,hm,?_⟩
  have hg := ST.e_gain (by decide) eligible512
  obtain ⟨_,hL⟩ := Built.eligible (by decide) eligible512
  have hu := hL.design.lt_bound
  rw [← hL.value] at hu
  norm_num at hu
  have hl : 0.0014 - 0.67/511 < E 513 - Review.c * ((513:ℝ)-1) := by
    unfold Review.c
    linarith only [hg,hu,Split.C_bound]
  rw [exact512]
  change _ < S P - Review.c * M P
  push_cast at hs
  linarith only [hs,mul_lt_mul_of_pos_right hl ha]

#print axioms exact_eligible
#print axioms quantitative513
end NP
end
