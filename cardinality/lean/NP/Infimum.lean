import NP.Transport
import NP.Record

/-! The infimum ranges over all positive finite ambient dimensions. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing ST
namespace NP
variable {n k d : ℕ} {P : Finset (Point d)} {a : ℝ}

def ratiosAt (n : ℕ) : Set ℝ :=
  {r | ∃ (d : ℕ) (_ : 0 < d) (P : Finset (Point d)), P.card = n ∧ S P / M P = r}

def rn (n : ℕ) : ℝ := sInf (ratiosAt n)

theorem ambient_pos (hn : 2 ≤ P.card) : 0 < d := by
  by_contra! hd
  obtain rfl := Nat.eq_zero_of_le_zero hd
  obtain ⟨x,_,y,_,hxy⟩ := Finset.one_lt_card.mp hn
  exact hxy (Subsingleton.elim _ _)

theorem rn_glb (hn : 2 ≤ n) : IsGLB (ratiosAt n) (rn n) := by
  have hb : C ∈ lowerBounds (ratiosAt n) := by
    rintro _ ⟨d,_,P,hc,rfl⟩
    obtain ⟨hM,hS⟩ := CG.lower d P (by omega)
    exact (le_div_iff₀ hM).mpr hS
  have hne : (ratiosAt n).Nonempty :=
    ⟨_,n,by omega,face n,(face_simplex n).1,rfl⟩
  exact isGLB_csInf hne ⟨C,hb⟩

theorem rn_le (hn : 2 ≤ n) (hc : P.card = n) : rn n ≤ S P / M P :=
  (rn_glb hn).1 (show S P / M P ∈ ratiosAt n from ⟨d,ambient_pos (P := P) (by omega),P,hc,rfl⟩)

theorem le_rn (hn : 2 ≤ n)
    (h : ∀ d (P : Finset (Point d)), P.card = n → a * M P ≤ S P) : a ≤ rn n := by
  apply (rn_glb hn).2
  rintro _ ⟨d,_,P,hc,rfl⟩
  exact (le_div_iff₀ (M_pos (by omega))).mpr (h d P hc)

theorem C_le_rn (hn : 2 ≤ n) : C ≤ rn n :=
  le_rn hn fun d P hc => (CG.lower d P (by omega)).2

theorem next_le (hn : 2 ≤ n) : rn (n+1) ≤ rn n := by
  apply le_rn hn
  intro d P hc
  obtain ⟨x,hx,y,_,hxy⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
  let b := rn (n+1)
  have hb : 0 < b := C_pos.trans_le (C_le_rn (by omega))
  by_contra! hh
  change S P < b * M P at hh
  have hd : 0 < b * (P.card:ℝ) * 2 + 1 := by positivity
  obtain ⟨z,hz,hdz⟩ := fresh P hxy (div_pos (sub_pos.mpr hh) hd)
  rw [lt_div_iff₀ hd] at hdz
  have hcard : (insert z P).card = n + 1 := by rw [card_insert_of_not_mem hz,hc]
  have hM : 0 < M (insert z P) := M_pos (by omega)
  have hq : b * M (insert z P) ≤ S (insert z P) :=
    (le_div_iff₀ hM).mp (rn_le (by omega) hcard)
  linarith only [mul_le_mul_of_nonneg_left (append_M hx hz) hb.le,
    append_S hx z,hq,hdz]

theorem rn_anti (hk : 2 ≤ k) (h : k ≤ n) : rn n ≤ rn k := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (next_le (by omega)).trans ih

theorem simplex_rate (hn : 2 ≤ n) (he : Eligible n) (hp : UnitSimplex n P) :
    S P / M P = rate n := by
  obtain ⟨L,hL⟩ := Built.eligible hn he
  obtain ⟨hM,hS,_⟩ := hL.attained hp
  rw [hS,hM,hp.1,rate,hL.value]

theorem rn_le_rate (hn : 2 ≤ n) (he : Eligible n) : rn n ≤ rate n :=
  (rn_le hn (face_simplex n).1).trans_eq (simplex_rate hn he (face_simplex n))

theorem exact512 : rn 512 = E 512 / 511 := by
  apply le_antisymm
  · have h := rn_le_rate (by decide) eligible512
    norm_num [rate] at h
    exact h
  · exact le_rn (by decide) fun _ P hc => (bounds512_513 P (.inl hc)).1

theorem exact513 : rn 513 = rn 512 := by
  apply le_antisymm (next_le (by decide))
  rw [exact512]
  exact le_rn (by decide) fun _ P hc => (bounds512_513 P (.inr hc)).1

theorem sharp512 (hp : UnitSimplex 512 P) : S P / M P = rn 512 := by
  rw [simplex_rate (by decide) eligible512 hp,exact512]
  norm_num [rate]

theorem not_attained513 (hc : P.card = 513) : rn 513 < S P / M P := by
  rw [exact513,exact512,lt_div_iff₀ (M_pos (by omega))]
  exact (bounds512_513 P (.inr hc)).2 hc

#print axioms rn_anti
#print axioms exact512
#print axioms exact513
#print axioms sharp512
#print axioms not_attained513
end NP
end
