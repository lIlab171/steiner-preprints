import ST.Junction
import ST.Design

/-! Each explicit recipe has matching Euclidean length and work,
for every labelling and every positive side length. -/
noncomputable section
open scoped Classical
open Finset CG CG.Pairing
namespace ST.Recipe

theorem core (r : Recipe) {d : ℕ} {s : ℝ} {p : r.Idx → Point d}
    (hs : 0 < s) (hp : Regular p s) (L : Point d → Prop) (hL : Stable L) (hl : ∀ i, L (p i)) :
    (∀ i, L (r.junction p i)) ∧
    (∀ i, dist (p i) (r.junction p i) = b*s) ∧ Linked (r.innerEdges p) (r.junction p) ∧
    cost (r.innerEdges p) ≤ (r.length - r.n*b)*s := by
  induction r generalizing s L with
  | three =>
    change Option Bool → Point d at p
    refine ⟨fun _ => hL _ (hl none) _ (hL _ (hl _) _ (hl _) _) _,
      centroid_dist hp hs, fun _ _ => .refl _, ?_⟩
    simp only [innerEdges,cost,sum_empty,n_three,length,Nat.cast_ofNat,b]
    apply le_of_eq; ring
  | four =>
    change Bool × Bool → Point d at p
    have good (i : Bool) : L (center p i) := hL _ (hl _) _ (hl _) _
    refine ⟨fun i => hL _ (good i.1) _ (hL _ (good i.1) _ (good (!i.1)) _) _,
      fun i => central_dist hp hs i.1 i.2,?_,?_⟩
    · have he : (graph (four.innerEdges p)).Reachable (central p false) (central p true) :=
        Net.reach_edge (Or.inl (mem_singleton_self _))
      rintro ⟨i,_⟩ ⟨j,_⟩
      cases i <;> cases j
      · exact .refl _
      · exact he
      · exact he.symm
      · exact .refl _
    · simp only [innerEdges,cost,sum_singleton,n_four,length,Nat.cast_ofNat,central_length hp hs,R]
      apply le_of_eq; ring
  | twice r ih =>
    change r.Idx × Bool → Point d at p
    let L' := fun z => L z ∧ ∀ j, dist z (p (j,false)) ^ 2 = dist z (p (j,true)) ^ 2
    have stable : Stable L' := by
      intro x hx y hy a
      exact ⟨hL _ hx.1 _ hy.1 _,fun j => bisect_stable _ _ _ (hx.2 j) _ (hy.2 j) _⟩
    have good : ∀ i, L' (center p i) := fun i =>
      ⟨hL _ (hl _) _ (hl _) _,centers_bisect hp i⟩
    obtain ⟨hq,hnear,hlink,hcost⟩ := ih (mul_pos rho_pos hs) (centers_regular hp hs) L' stable good
    let q := r.junction (center p)
    have distz : ∀ i, dist (q i) (cut p q i) = (1-ρ)*(b*(ρ*s)) := by
      intro i
      rw [cut,blend_last _ rho_lt.le,show dist (center p i) (q i) = _ from hnear i]
    obtain ⟨linked,bd⟩ := appended hlink distz
    refine ⟨fun i => hL _ (good i.1).1 _ (hq i.1).1 _,
      fun i => children hp hs ((hq i.1).2 i.1) (hnear i.1) i.2,
      fun i j => linked i.1 j.1,?_⟩
    apply bd.trans
    apply (add_le_add_right hcost _).trans_eq
    rw [n_twice,length,Nat.cast_mul,Nat.cast_ofNat,R,n]
    linear_combination -(Fintype.card r.Idx : ℝ)*b*s*rho_sq

theorem design (r : Recipe) : Design r.n r.length := by
  induction r with
  | three => rw [n_three,length]; exact Design.three
  | four =>
    rw [n_four,length]
    simpa using Design.two.double
  | twice r ih => rw [n_twice,length]; exact ih.double

variable {d : ℕ} {s : ℝ} {r : Recipe} {p : r.Idx → Point d}

theorem upper (hs : 0 < s) (hp : Regular p s) :
    Connects (univ.image p) (r.network p) ∧ cost (r.network p) ≤ r.length*s := by
  obtain ⟨_,hq,hl,hc⟩ := r.core hs hp (fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ => trivial)
  obtain ⟨he,hm⟩ := appended hl (q := p) (r := b*s) (fun i => by rw [dist_comm]; exact hq i)
  refine ⟨?_,hm.trans ?_⟩
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact he i j
  · unfold n at hc; linarith only [hc]

theorem optimal (hs : 0 < s) (hp : Regular p s) :
    Connects (univ.image p) (r.network p) ∧
    cost (r.network p) = r.length*s ∧ S (univ.image p) = r.length*s := by
  have hi : Function.Injective p := by
    intro i j e
    by_contra ne
    have hd := hp i j ne
    rw [e,dist_self] at hd
    exact hs.ne hd
  have hcard : (univ.image p).card = r.n := (card_image_of_injective _ hi).trans card_univ
  have hr : ∀ i ∈ univ.image p, ∀ j ∈ univ.image p, i ≠ j → dist i j = s := by
    intro i hi j hj h
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    exact hp k l (fun e => h (congrArg p e))
  have lower := le_S (r.design.floor.side r.design.card hcard hs hr)
  obtain ⟨hc,hb⟩ := upper hs hp
  exact ⟨hc,hb.antisymm (lower.trans (S_le hc)),((S_le hc).trans hb).antisymm lower⟩

end ST.Recipe
end
