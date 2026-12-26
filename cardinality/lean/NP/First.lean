import NP.Fixed

/-! The first cardinality of a value and the forward construction in N002. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST
namespace NP
variable {d n k t : ℕ} {P : Finset (Point d)}

def firstSize (n : ℕ) := sInf {k : ℕ | 2 ≤ k ∧ rn k = rn n}

theorem first_spec (hn : 2 ≤ n) :
    2 ≤ firstSize n ∧ rn (firstSize n) = rn n :=
  Nat.sInf_mem (s := {k : ℕ | 2 ≤ k ∧ rn k = rn n}) ⟨n,hn,rfl⟩

theorem first_le (hk : 2 ≤ k) (he : rn k = rn n) : firstSize n ≤ k :=
  Nat.sInf_le (s := {j : ℕ | 2 ≤ j ∧ rn j = rn n}) (show k ∈ _ from ⟨hk,he⟩)

theorem first_self (hn : 2 ≤ n) : firstSize n ≤ n := first_le hn rfl

theorem lower_card (h₂ : 2 ≤ P.card) (hc : P.card ≤ n) (hr : S P / M P = rn n) :
    firstSize n ≤ P.card :=
  first_le h₂ (((rn_le h₂ rfl).trans_eq hr).antisymm (rn_anti h₂ hc))

theorem first_attained (hn : 2 ≤ n) (hd : firstSize n ≤ d+1) :
    ∃ P : Finset (Point d), P.card = firstSize n ∧ M P = 1 ∧ S P / M P = rn n := by
  obtain ⟨hk,he⟩ := first_spec hn
  obtain ⟨P,h₂,hc,hm,hr⟩ := compact_rnd hk (show 0 < d by omega)
  rw [full_dim hk hd,he] at hr
  exact ⟨P,hc.antisymm (lower_card h₂ (hc.trans (first_self hn)) hr),hm,hr⟩

theorem sufficient_dim (hn : 2 ≤ n) (hd : firstSize n ≤ d+1) : rnd n d = rn n := by
  obtain ⟨hk,he⟩ := first_spec hn
  have hd' : 0 < d := by omega
  exact ((rnd_anti hk (first_self hn) hd').trans_eq ((full_dim hk hd).trans he)).antisymm
    (rn_le_rnd hn hd')

theorem first_window (hn : 2 ≤ n) (he : Eligible n) (hw : Window n t) :
    firstSize (n+t) = n := by
  have hl := plateau hn he hw
  apply le_antisymm (first_le hn hl.symm)
  obtain ⟨hk,ha⟩ := first_spec (show 2 ≤ n+t by omega)
  exact le_of_not_gt fun h => (strict_before hn he hk h).ne (ha.trans hl).symm

theorem first_record (hn : 2 ≤ n) (he : Eligible n) : firstSize n = n :=
  first_window hn he (t := 0) (by simp [Window]; omega)

def MinimalAt (P : Finset (Point d)) (n : ℕ) : Prop :=
  2 ≤ P.card ∧ P.card ≤ n ∧ S P / M P = rn n ∧
    ∀ Q : Finset (Point d), 2 ≤ Q.card → Q.card < P.card → rn n < S Q / M Q

theorem is_minimal (hn : 2 ≤ n) (hc : P.card = firstSize n)
    (hr : S P / M P = rn n) : MinimalAt P n := by
  obtain ⟨hk,_⟩ := first_spec hn
  have hle := first_self hn
  refine ⟨by omega,by omega,hr,?_⟩
  intro Q h₂ hq
  have hl := (rn_anti h₂ (show Q.card ≤ n by omega)).trans (rn_le h₂ rfl)
  exact lt_of_le_of_ne hl fun he => (not_le.mpr hq) (hc.trans_le (lower_card h₂ (by omega) he.symm))

theorem exists_minimal (hn : 2 ≤ n) (hd : 0 < d) (he : rnd n d = rn n) :
    ∃ P : Finset (Point d), MinimalAt P n := by
  obtain ⟨P,h₂,hc,_,hr⟩ := compact_rnd hn hd
  rw [he] at hr
  let A := {k : ℕ | 2 ≤ k ∧ k ≤ n ∧ ∃ Q : Finset (Point d), Q.card = k ∧ S Q / M Q = rn n}
  have hne : A.Nonempty := ⟨_,h₂,hc,P,rfl,hr⟩
  obtain ⟨hk,hl,Q,hq,hs⟩ := Nat.sInf_mem hne
  refine ⟨Q,by omega,by omega,hs,?_⟩
  intro U hu ht
  have hb := (rn_anti hu (show U.card ≤ n by omega)).trans (rn_le hu rfl)
  apply lt_of_le_of_ne hb
  intro he'
  have h := Nat.sInf_le (show U.card ∈ A from ⟨hu,by omega,U,rfl,he'.symm⟩)
  omega

#print axioms first_attained
#print axioms sufficient_dim
#print axioms first_window
#print axioms exists_minimal
end NP
end
