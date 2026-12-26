import ST.Messages

/-! Exchange on an arbitrary path. Both orientations are retained, so
no rule for breaking equal weights is needed. -/
noncomputable section
open scoped Classical
open CG.Tree
namespace ST.Queue

/-- Subtrees attached at the interior vertices of an oriented path. -/
abbrev Spine := List (CG.Tree ℝ)

noncomputable def chain (L : Spine) (v : CG.Tree ℝ) : CG.Tree ℝ := L.foldr fork v
noncomputable def side (L : Spine) : Multiset ℝ := (L.map bag).sum
def walk (L : Spine) (b : Msg) : Msg := L.foldr (fun t a => pair (ev t) a) b

@[simp] theorem chain_cons (u v : CG.Tree ℝ) (L : Spine) :
    chain (u :: L) v = fork u (chain L v) := rfl

@[simp] theorem side_cons (u : CG.Tree ℝ) (L : Spine) :
    side (u :: L) = bag u + side L := by simp [side]

@[simp] theorem side_nil : side [] = 0 := rfl

theorem chain_append (L M : Spine) (v : CG.Tree ℝ) :
    chain (L ++ M) v = chain L (chain M v) := by simp [chain]

theorem bag_chain (L : Spine) (v : CG.Tree ℝ) :
    bag (chain L v) = side L + bag v := by
  induction L with
  | nil => simp [chain]
  | cons t L ih => rw [chain_cons,bag,ih,side_cons,add_assoc]

theorem ev_chain (L : Spine) (v : CG.Tree ℝ) : ev (chain L v) = walk L (ev v) := by
  induction L with
  | nil => rfl
  | cons t L ih => rw [chain_cons,ev,ih]; rfl

theorem walk_reverse (L : Spine) (a b : Msg) :
    edge a (walk L.reverse b) = edge b (walk L a) := by
  induction L generalizing a b with
  | nil => exact edge_comm _ _
  | cons t L ih =>
    rw [List.reverse_cons]
    have e : walk (L.reverse ++ [t]) b = walk L.reverse (pair (ev t) b) := by
      simp [walk]
    rw [e,ih,pair_comm,turn]
    rfl

theorem side_reverse (L : Spine) : side L.reverse = side L := by
  simp [side]

structure Coeff where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Coeff
def eval (m : Coeff) (p q : Msg) :=
  m.a*p.d*q.d + m.b*p.d*q.y + m.c*p.y*q.d + m.d*p.y*q.y

def push (p : Msg) (m : Coeff) : Coeff :=
  ⟨(p.d+p.y/2)*m.a+p.y/4*m.c, (p.d+p.y/2)*m.b+p.y/4*m.d,
    p.d/2*m.a+(p.d+2*p.y)/4*m.c, p.d/2*m.b+(p.d+2*p.y)/4*m.d⟩

def flip (m : Coeff) : Coeff := ⟨m.a,m.c,m.b,m.d⟩

theorem push_eval (m : Coeff) (p q t : Msg) :
    (push t m).eval p q = m.eval (pair p t) q := by
  simp only [eval,push,pair]
  ring

theorem flip_eval (m : Coeff) (p q : Msg) : m.flip.eval p q = m.eval q p := by
  simp only [eval,flip]
  ring

structure Good (m : Coeff) : Prop where
  ha : 0 < m.a
  hb : 0 < m.b
  hc : 0 < m.c
  hd : 0 ≤ m.d
  bnd : 3*m.b ≤ 2*m.a
  cnd : 3*m.c ≤ 2*m.a
  db : 3*m.d ≤ 2*m.b
  dc : 3*m.d ≤ 2*m.c

theorem Good.flip {m : Coeff} (h : Good m) : Good m.flip :=
  ⟨h.ha,h.hc,h.hb,h.hd,h.cnd,h.bnd,h.dc,h.db⟩

theorem Good.push {m : Coeff} (h : Good m) (p : Msg) (hp : 0 < p.d) (hq : 0 < p.y) :
    Good (push p m) := by
  obtain ⟨a,b,c,d,e,f,g,k⟩ := h
  constructor <;> simp only [Coeff.push]
  · positivity
  · positivity
  · positivity
  · positivity
  · linarith only [mul_le_mul_of_nonneg_left e hp.le,mul_le_mul_of_nonneg_left e hq.le,
      mul_le_mul_of_nonneg_left k hq.le]
  · linarith only [mul_le_mul_of_nonneg_left f hp.le,mul_le_mul_of_nonneg_left f hq.le,
      mul_pos hq a]
  · linarith only [mul_le_mul_of_nonneg_left g hp.le,mul_le_mul_of_nonneg_left g hq.le,
      mul_pos hq b]
  · linarith only [mul_le_mul_of_nonneg_left e hp.le,mul_le_mul_of_nonneg_left k hq.le,
      mul_le_mul_of_nonneg_left k hp.le]

theorem path_coeff (L : Spine) (h : ∀ x ∈ side L, 0 < x) :
    ∃ m : Coeff, Good m ∧ ∀ p q, edge p (walk L q) = m.eval p q := by
  induction L with
  | nil =>
    refine ⟨⟨1,2/3,2/3,0⟩,by constructor <;> norm_num,?_⟩
    intro p q
    change edge p q = _
    simp only [edge,eval]
    ring
  | cons u L ih =>
    rw [side_cons] at h
    obtain ⟨m,hm,he⟩ := ih fun x hx => h x (Multiset.mem_add.mpr (.inr hx))
    obtain ⟨hp,hq⟩ := ev_pos (a := u) fun x hx => h x (Multiset.mem_add.mpr (.inl hx))
    refine ⟨push (ev u) m,hm.push _ hp hq,fun p q => ?_⟩
    rw [push_eval,← he,turn]
    rfl

def score (m : Coeff) (x y z w : ℝ) :=
  m.eval (pair (point x) (point y)) (pair (point z) (point w))

set_option maxHeartbeats 600000 in
theorem exchange_identity (m : Coeff) (x y z w : ℝ) :
    m.score x y z w - m.score w y z x =
      (x-w) * ((m.c-m.b)/4 * (1+2*y+y*z) +
        (4*m.a + 2*m.c - 6*m.b + m.d)/16 * (z-y)) := by
  simp only [score,eval,pair,point]
  ring

theorem exchange {m : Coeff} (h : Good m) (ho : m.b ≤ m.c)
    {x y z w : ℝ} (hy : 0 < y) (hyz : y ≤ z) (hw : w ≤ x) :
    m.score w y z x ≤ m.score x y z w := by
  rw [← sub_nonneg,exchange_identity]
  have hz := hy.trans_le hyz
  have h₁ := sub_nonneg.mpr ho
  have h₂ : 0 < 4*m.a + 2*m.c - 6*m.b + m.d := by linarith only [h.hc,h.hd,h.bnd]
  have h₃ := sub_nonneg.mpr hyz
  exact mul_nonneg (sub_nonneg.mpr hw) (by positivity)

theorem score_scale (m : Coeff) (x y z w s t : ℝ) :
    m.eval (pair (point x) (scale s (point y))) (pair (scale t (point w)) (point z)) =
      (s*t)*m.score x y z w := by
  have e (a b : Msg) (r : ℝ) : pair a (scale r b) = scale r (pair a b) := by
    simpa only [scale_one,one_mul] using pair_scale 1 r a b
  rw [pair_comm (scale t _),e,e]
  simp only [eval,score,scale]
  ring

end Coeff
end ST.Queue
end
