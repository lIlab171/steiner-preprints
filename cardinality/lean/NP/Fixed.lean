import NP.Profile

/-! The infimum with a fixed ambient dimension, and compact limits. -/
noncomputable section
open scoped Classical Topology
open Finset CG CG.Pairing ST Filter
namespace NP
variable {d n k : ℕ} {P : Finset (Point d)} {a : ℝ}

def ratiosIn (n d : ℕ) : Set ℝ :=
  {r | ∃ P : Finset (Point d), P.card = n ∧ S P / M P = r}

def rnd (n d : ℕ) := sInf (ratiosIn n d)

theorem inhabitedIn (n : ℕ) (hd : 0 < d) : (ratiosIn n d).Nonempty := by
  let f (i : Fin n) : Point d := vec (fun _ => (i.val : ℝ))
  have hi : Function.Injective f := by
    intro i j h
    have hv : (i.val:ℝ) = j.val := congrArg (fun x : Point d => x ⟨0,hd⟩) h
    exact Fin.ext (by exact_mod_cast hv)
  exact ⟨_,pts f,by rw [pts_exact hi,Fintype.card_fin],rfl⟩

theorem rnd_glb (hn : 2 ≤ n) (hd : 0 < d) : IsGLB (ratiosIn n d) (rnd n d) := by
  apply isGLB_csInf (inhabitedIn n hd)
  refine ⟨rn n,?_⟩
  rintro _ ⟨P,hc,rfl⟩
  exact rn_le hn hc

theorem rn_le_rnd (hn : 2 ≤ n) (hd : 0 < d) : rn n ≤ rnd n d := by
  apply (rnd_glb hn hd).2
  rintro _ ⟨P,hc,rfl⟩
  exact rn_le hn hc

theorem rnd_le (hn : 2 ≤ n) (hc : P.card = n) : rnd n d ≤ S P / M P :=
  (rnd_glb hn (ambient_pos (P := P) (by omega))).1
    (show S P / M P ∈ ratiosIn n d from ⟨P,hc,rfl⟩)

theorem rnd_next (hn : 2 ≤ n) (hd : 0 < d) : rnd (n+1) d ≤ rnd n d := by
  apply (rnd_glb hn hd).2
  rintro _ ⟨P,hc,rfl⟩
  obtain ⟨x,hx,y,_,hxy⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
  let b := rnd (n+1) d
  have hb : 0 < b := C_pos.trans_le ((C_le_rn (by omega)).trans (rn_le_rnd (by omega) hd))
  rw [le_div_iff₀ (M_pos (by omega))]
  by_contra! hh
  change S P < b * M P at hh
  have hpos : 0 < b * (P.card:ℝ) * 2 + 1 := by positivity
  obtain ⟨z,hz,hdz⟩ := fresh P hxy (div_pos (sub_pos.mpr hh) hpos)
  rw [lt_div_iff₀ hpos] at hdz
  have hcard : (insert z P).card = n + 1 := by rw [card_insert_of_not_mem hz,hc]
  have hM : 0 < M (insert z P) := M_pos (by omega)
  have hq : b * M (insert z P) ≤ S (insert z P) :=
    (le_div_iff₀ hM).mp (rnd_le (by omega) hcard)
  linarith only [mul_le_mul_of_nonneg_left (append_M hx hz) hb.le,append_S hx z,hq,hdz]

theorem rnd_anti (hk : 2 ≤ k) (h : k ≤ n) (hd : 0 < d) : rnd n d ≤ rnd k d := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (rnd_next (by omega) hd).trans ih

theorem full_dim (hn : 2 ≤ n) (h : n ≤ d+1) : rnd n d = rn n := by
  apply le_antisymm _ (rn_le_rnd hn (by omega))
  apply (rn_glb hn).2
  rintro _ ⟨e,_,P,hc,rfl⟩
  obtain ⟨p,hp,rfl⟩ := enumerate hc
  obtain ⟨q,_,hq⟩ := compress p ⟨0,by omega⟩ (show Fintype.card (Fin n) ≤ d+1 by simpa)
  have hi : Function.Injective q := by
    intro i j hij
    exact hp (dist_eq_zero.mp (by rw [← hq,hij,dist_self]))
  obtain ⟨hs,hm⟩ := Transport.congruent hq
  unfold pts
  rw [← hs,← hm]
  exact rnd_le hn (P := pts q) (by rw [pts_exact hi,Fintype.card_fin])

theorem compact_rnd (hn : 2 ≤ n) (hd : 0 < d) :
    ∃ P : Finset (Point d), 2 ≤ P.card ∧ P.card ≤ n ∧ M P = 1 ∧ S P / M P = rnd n d := by
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨u,_,_,hl,hu⟩ := (rnd_glb hn hd).exists_seq_antitone_tendsto (inhabitedIn n hd)
  have hv (m : ℕ) : ∃ q : Fin n → Point d, q i = 0 ∧ M (pts q) = 1 ∧
      S (pts q) / M (pts q) = u m := by
    obtain ⟨P,hc,hr⟩ := hu m
    obtain ⟨p,_,rfl⟩ := enumerate hc
    obtain ⟨hz,hm,he,_⟩ := normalized i (M_pos (P := pts p) (by omega))
    exact ⟨normal i p,hz,hm,he.trans hr⟩
  choose p hz hm hr using hv
  obtain ⟨q,_,_,_,_,hM,hS⟩ := compact_normalized p i hz hm
    (c := rnd n d) (by simp_rw [hr]; exact hl)
  exact ⟨pts q,pos_card (by simp [hM]),by simpa using pts_card q,hM,hS⟩

#print axioms rnd_anti
#print axioms full_dim
#print axioms compact_rnd
end NP
end
