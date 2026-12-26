import ST.Ties
import ST.Strict
import ST.Minimum

/-! Rigidity of the determinant minimum at a single positive parameter.
We retain the shape through every contraction, with no assumption that
a specified pair of labelled leaves is a cherry. -/
noncomputable section
open scoped Classical
open CG.Tree
namespace ST.Queue
open Shape
variable {ι : Type} {l : List (CG.Tree ι)} {a b : CG.Tree ι} {x z : ℝ}

theorem smaller {t : CG.Tree ℝ} {S : Multiset ℝ} (hx : 0 < x) (hz : 0 < z)
    (hmin : Lower (x ::ₘ z ::ₘ S) (top (fork (leaf x) (leaf z)) t)) :
    Lower (step x z ::ₘ S) (top (leaf (step x z)) t) := by
  intro a b hab
  obtain ⟨u,hu,he⟩ := Queue.expose_top hab
  have h := hmin (fork (leaf x) (leaf z)) u (by simp [hu])
  simp only [top,ev,pair_point hx hz,edge_scale] at h
  rw [he]
  exact le_of_mul_le_mul_left h (factor_pos hx hz)

theorem Run.rigid (hr : Run l a b) (ho : Ordered (l.map (response x)))
    {k : Decoder} (hh : Halves k (l.map (response x)))
    (hk : ∀ u ∈ l, k (response x u) = bare u)
    {p q : CG.Tree ℝ} (hp : bag p + bag q = ↑(l.map (response x)))
    (hm : Lower (l.map (response x)) (top p q)) :
    U (graft k p) (graft k q) (bare a) (bare b) := by
  induction hr generalizing p q k with
  | finish a b =>
    have hb : bag p + bag q = response x a ::ₘ response x b ::ₘ 0 := hp
    obtain ⟨t,ht,he⟩ := Shape.expose_top hb
    rw [bag_point ht] at he
    have hs := he.subst k
    simpa only [graft,hk a (by simp),hk b (by simp)] using hs
  | @pop a b u v l hn hr ih =>
    let r := response x u
    let s := response x v
    let W := l.map (response x)
    obtain ⟨hr₁,hr₂,hw,ho'⟩ := advance (x := r) (y := s) (l := W) ho
    obtain ⟨g,hg,he,hh'⟩ := decoder_step (x := r) (y := s) (l := W) ho hh
    have ne : (↑W : Multiset ℝ) ≠ 0 := by simpa [W] using hn
    obtain ⟨t,ht,hc⟩ := cherry (x := r) (z := s) ne hw hp hm
    rw [hc.top] at hm
    have hq := smaller (t := t) (S := ↑W) hr₁ hr₂ hm
    have e : (l ++ [fork u v]).map (response x) = W ++ [step r s] := by
      rw [List.map_append]; rfl
    have en : (↑((l ++ [fork u v]).map (response x)) : Multiset ℝ) =
        step r s ::ₘ ↑W := by rw [e,← Multiset.coe_add,add_comm]; rfl
    have hd : ∀ w ∈ l ++ [fork u v], g (response x w) = bare w := by
      intro w h
      rcases List.mem_append.mp h with h|h
      · rw [hg _ (List.mem_map_of_mem h),hk w (by simp [h])]
      rw [List.mem_singleton.mp h]
      change g (step r s) = fork (bare u) (bare v)
      rw [he,hk u (by simp),hk v (by simp)]
    have hrec := ih (p := leaf (step r s)) (q := t) (k := g)
      (by rw [e]; exact ho') (by rw [e]; exact hh') hd
      (by rw [en,ht]; simp) (by rw [en]; exact hq)
    have ht' : graft g t = graft k t := graft_eq fun r h =>
      hg r (show r ∈ (↑W : Multiset ℝ) from ht ▸ h)
    rw [ht'] at hrec
    change U (g (step r s)) _ _ _ at hrec
    rw [he] at hrec
    exact (hc.subst k).trans hrec

variable {n : ℕ} {u v : CG.Tree (Fin n)}

theorem Run.unique (hr : Run (seeds n) u v) [Fintype ι] (hf : Full a b)
    (hn : Fintype.card ι = n) (hx : 0 < x)
    (h : value a b (fun _ => x) = value u v (fun _ => x)) : Same a b u v := by
  have e : (seeds n).map (response x) = List.replicate n x := by
    simp only [seeds,List.map_map,Function.comp_def,response,List.map_const',List.length_finRange]
  have hd : Halves (fun _ => leaf ()) ((seeds n).map (response x)) := by
    rw [e]
    intro z hz hz'
    linarith only [(List.mem_replicate.mp hz).2,(List.mem_replicate.mp hz').2,hx]
  have hw : ∀ w ∈ seeds n, (leaf () : CG.Tree Unit) = bare w := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    rfl
  have he : U (graft (fun _ => leaf ()) (a.map (fun _ => x)))
      (graft (fun _ => leaf ()) (b.map (fun _ => x))) (bare u) (bare v) := by
    apply hr.rigid (by rw [e]; exact start n hx) hd hw
    · rw [e,Multiset.coe_replicate,same_bag,same_bag,← Multiset.replicate_add,hf.size,hn]
    · rw [e,Multiset.coe_replicate,← value,h]
      simpa only [Fintype.card_fin] using hr.best x hx
  rw [graft_bare,graft_bare] at he
  exact he

theorem determinant_eq_iff (hr : Run (seeds n) u v) [Fintype ι] (hf : Full a b)
    (hn : Fintype.card ι = n) {t : ℝ} (ht : 0 < t) :
    determinantAt t a b = determinantAt t u v ↔ Same a b u v := by
  rw [determinantAt,determinantAt,Det.formula ht hf.once,Det.formula ht hr.full.once]
  exact ⟨hr.unique hf hn (by positivity),fun h => h.score _⟩

end ST.Queue
end
