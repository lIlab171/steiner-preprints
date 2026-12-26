import CG.Tree
import Mathlib.Tactic.FieldSimp

/-!
Two homogeneous branch coordinates. The first is a determinant, the
second is the determinant times the scalar response. In this file the
calculation is purely algebraic. Bare leaves have arbitrary weights.
-/
noncomputable section
open scoped Classical
open CG CG.Tree
namespace ST.Queue

@[ext] structure Msg where
  d : ℝ
  y : ℝ

def point (x : ℝ) : Msg := ⟨1,x⟩
def scale (r : ℝ) (a : Msg) : Msg := ⟨r*a.d,r*a.y⟩
def pair (a b : Msg) : Msg :=
  ⟨a.d*b.d + (a.y*b.d + a.d*b.y)/2,
   (a.y*b.d + a.d*b.y + 2*a.y*b.y)/4⟩
def edge (a b : Msg) : ℝ := a.d*b.d + 2*(a.y*b.d + a.d*b.y)/3

def factor (x y : ℝ) : ℝ := 1 + (x+y)/2
def step (x y : ℝ) : ℝ := (x+y+2*x*y)/(4+2*(x+y))

theorem pair_comm (a b : Msg) : pair a b = pair b a := by
  ext <;> simp only [pair] <;> ring

theorem edge_comm (a b : Msg) : edge a b = edge b a := by
  unfold edge
  ring

theorem turn (a b c : Msg) : edge (pair a b) c = edge a (pair b c) := by
  simp only [edge,pair]
  ring

theorem edge_scale (s : ℝ) (a b : Msg) : edge (scale s a) b = s * edge a b := by
  simp only [edge,scale]
  ring

theorem pair_scale (s t : ℝ) (a b : Msg) :
    pair (scale s a) (scale t b) = scale (s*t) (pair a b) := by
  ext <;> simp only [pair,scale] <;> ring

theorem scale_scale (s t : ℝ) (a : Msg) : scale s (scale t a) = scale (s*t) a := by
  ext <;> simp only [scale,mul_assoc]

@[simp] theorem scale_one (a : Msg) : scale 1 a = a := by
  ext <;> simp [scale]

variable {x y z w : ℝ}

theorem factor_pos (hx : 0 < x) (hy : 0 < y) : 0 < factor x y := by
  unfold factor
  positivity

theorem pair_point (hx : 0 < x) (hy : 0 < y) :
    pair (point x) (point y) = scale (factor x y) (point (step x y)) := by
  have hp : 0 < 4+2*(x+y) := by positivity
  ext <;> simp only [pair,point,scale,factor,step]
  · ring
  · field_simp
    ring

theorem step_pos (hx : 0 < x) (hy : 0 < y) : 0 < step x y := by
  unfold step
  positivity

theorem step_comm (x y : ℝ) : step x y = step y x := by
  unfold step
  rw [add_comm x y, mul_right_comm (2:ℝ) x y]

theorem step_same (hx : 0 < x) : step x x = x/2 := by
  unfold step
  rw [div_eq_iff (by positivity : 4+2*(x+x) ≠ 0)]
  ring

theorem step_mono_left (hx : 0 < x) (hy : 0 < y) (h : x ≤ z) : step x y ≤ step z y := by
  have hz := hx.trans_le h
  unfold step
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (1+y))]

theorem step_mono (hx : 0 < x) (hy : 0 < y) (h : x ≤ z) (k : y ≤ w) :
    step x y ≤ step z w := by
  refine (step_mono_left hx hy h).trans ?_
  rw [step_comm z,step_comm z]
  exact step_mono_left hy (hx.trans_le h) k

@[simp] def ev : CG.Tree ℝ → Msg
  | leaf x => point x
  | fork a b => pair (ev a) (ev b)

@[simp] def bag : CG.Tree ℝ → Multiset ℝ
  | leaf x => x ::ₘ 0
  | fork a b => bag a + bag b

def top (a b : CG.Tree ℝ) := edge (ev a) (ev b)

theorem bag_card (a : CG.Tree ℝ) : (bag a).card = a.num := by
  induction a <;> simp_all

theorem bag_ne (a : CG.Tree ℝ) : bag a ≠ 0 := by
  intro h
  have hp := a.num_pos
  rw [← bag_card,h,Multiset.card_zero] at hp
  exact (lt_irrefl 0) hp

theorem bag_point {a : CG.Tree ℝ} (h : bag a = x ::ₘ 0) : a = leaf x := by
  cases a with
  | leaf t => simp only [bag,Multiset.cons_inj_left] at h; rw [h]
  | fork u v =>
    have hp := u.num_pos
    have hq := v.num_pos
    have he := bag_card (fork u v)
    rw [h,Multiset.card_cons,Multiset.card_zero,num] at he
    omega

theorem ev_range {a : CG.Tree ℝ} (h : ∀ y ∈ bag a, 0 < y ∧ y ≤ x) :
    ∃ (d z : ℝ), 0 < d ∧ 0 < z ∧ z ≤ x ∧ ev a = scale d (point z) := by
  induction a with
  | leaf z =>
    have hz := h z (by simp)
    exact ⟨1,z,one_pos,hz.1,hz.2,by simp⟩
  | fork u v hu hv =>
    obtain ⟨d,y,hd,hy,hyx,ey⟩ := hu fun t ht => h t (Multiset.mem_add.mpr (.inl ht))
    obtain ⟨e,z,he,hz,hzx,ez⟩ := hv fun t ht => h t (Multiset.mem_add.mpr (.inr ht))
    have hs := step_mono hy hz hyx hzx
    have hx := hy.trans_le hyx
    rw [step_same hx] at hs
    refine ⟨d*e*factor y z,step y z,mul_pos (mul_pos hd he) (factor_pos hy hz),
      step_pos hy hz,hs.trans (by linarith),?_⟩
    rw [ev,ey,ez,pair_scale,pair_point hy hz,scale_scale]

theorem ev_pos {a : CG.Tree ℝ} (h : ∀ y ∈ bag a, 0 < y) :
    0 < (ev a).d ∧ 0 < (ev a).y := by
  induction a with
  | leaf z => exact ⟨one_pos,h z (by simp)⟩
  | fork u v hu hv =>
    obtain ⟨d,y⟩ := hu fun t ht => h t (Multiset.mem_add.mpr (.inl ht))
    obtain ⟨e,z⟩ := hv fun t ht => h t (Multiset.mem_add.mpr (.inr ht))
    simp only [ev,pair]
    constructor <;> positivity

end ST.Queue
end
