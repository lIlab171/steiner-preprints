import NP.Spread

/-! Both directions of the description of normalized limits. -/
noncomputable section
open scoped Classical Topology
open Finset CG CG.Pairing ST Filter
namespace NP
variable {n t d : ℕ}

theorem varying_limit (hn : 2 ≤ n) (he : Eligible n) (hw : Window n t)
    (D : ℕ → ℕ) (p : (m : ℕ) → Fin (n+t) → Point (D m)) (i : Fin (n+t))
    (hp : ∀ m, Function.Injective (p m))
    (hs : Tendsto (fun m => S (pts (p m)) / M (pts (p m))) atTop (𝓝 (rn (n+t)))) :
    ∃ (u : ℕ → Fin (n+t) → Point (n+t-1)) (q : Fin (n+t) → Point (n+t-1)) (φ : ℕ → ℕ),
      (∀ m j k, dist (u m j) (u m k) = dist (p m j) (p m k) / M (pts (p m))) ∧
      (∀ m, u m i = 0) ∧ (∀ m, M (pts (u m)) = 1) ∧
      StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 q) ∧
      q i = 0 ∧ M (pts q) = 1 ∧ (pts q).card = n ∧
      ∀ x ∈ pts q, ∀ y ∈ pts q, x ≠ y → dist x y = 1 / ((n:ℝ)-1) := by
  have hm (m : ℕ) := M_pos (P := pts (p m)) (by rw [pts_exact (hp m),Fintype.card_fin]; omega)
  choose u hz hM hr hd using fun m => normalize_into (p m) i
    (show Fintype.card (Fin (n+t)) ≤ n+t-1+1 by rw [Fintype.card_fin]; omega) (hm m)
  obtain ⟨q,φ,hq⟩ := plateau_limit hn he hw u i hz hM (by simp_rw [hr]; exact hs)
  exact ⟨u,q,φ,hd,hz,hM,hq⟩

theorem limit_iff (hn : 2 ≤ n) (he : Eligible n) (hw : Window n t)
    (q : Fin (n+t) → Point d) (i : Fin (n+t)) (hz : q i = 0) (hm : M (pts q) = 1) :
    ((pts q).card = n ∧ Equidistant (pts q)) ↔
    ∃ p : ℕ → Fin (n+t) → Point d, (∀ m, Function.Injective (p m)) ∧
      (∀ m, p m i = 0) ∧ (∀ m, M (pts (p m)) = 1) ∧ Tendsto p atTop (𝓝 q) ∧
      Tendsto (fun m => S (pts (p m)) / M (pts (p m))) atTop (𝓝 (rn (n+t))) := by
  constructor
  · rintro ⟨hc,hs⟩
    rw [plateau hn he hw,← equidistant_min hn he hc hs]
    exact spread i hz hm
  rintro ⟨p,_,_,_,hl,hr⟩
  letI : Nonempty (Fin (n+t)) := ⟨i⟩
  apply limit_support hn he hw (pos_card (by simp [hm])) (by simpa using pts_card q)
  exact tendsto_nhds_unique (((continuous_S.tendsto q).comp hl).div
    ((continuous_M.tendsto q).comp hl) (by simp [hm])) hr

#print axioms varying_limit
#print axioms limit_iff
end NP
end
