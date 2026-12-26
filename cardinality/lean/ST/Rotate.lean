import ST.Design

/-! A rational orthogonal transformation, followed by an isometry and
the addition of one new, perpendicular coordinate. -/
noncomputable section
open scoped Classical
open Finset CG CG.Tree CG.Pairing
namespace ST.Split
variable {ι : Type} [Fintype ι] {i j : ι} {F K : ι → ι → ℝ}

def c : ℝ := 1599 / 1601
def s : ℝ := 80 / 1601

theorem unit : c^2 + s^2 = 1 := by norm_num [c,s]

def rotate (i j : ι) (F : ι → ι → ℝ) (k l : ι) : ℝ :=
  if l = i then c * F k i + s * F k j
  else if l = j then c * F k j - s * F k i
  else F k l

theorem replace₂ (hij : j ≠ i) (f g : ι → ℝ)
    (h : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    ∑ k, f k = ∑ k, g k + (f i + f j - (g i + g j)) := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij,mem_univ _⟩
  have eq : ∑ k ∈ (univ.erase i).erase j, f k = ∑ k ∈ (univ.erase i).erase j, g k := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hk',hk''⟩ := mem_erase.mp hk
    exact h k (mem_erase.mp hk'').1 hk'
  rw [← sum_erase_add _ f (mem_univ i),← sum_erase_add _ g (mem_univ i),
    ← sum_erase_add _ f hj,← sum_erase_add _ g hj,eq]
  ring

theorem rotate_square (hij : j ≠ i) (h : Square K F) :
    Square K (rotate i j F) := by
  intro x y
  rw [← h x y,replace₂ hij _ (fun k => F x k * F y k)
    (by intro k hi hj; simp [rotate,hi,hj])]
  simp only [rotate,if_true,if_neg hij]
  linear_combination (F x i*F y i + F x j*F y j) * unit

def extend (i : ι) (v : ι → ℝ) (t : ℝ) : Option ι → ℝ
  | none => ρ*(v i - t)
  | some k => if k = i then ρ * (v i + t) else v k

theorem isometry (i : ι) (v w : ι → ℝ) (t u : ℝ) :
    ∑ x, extend i v t x * extend i w u x = (∑ k, v k * w k) + t*u := by
  rw [Fintype.sum_option,← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ (fun k => v k * w k) (mem_univ i)]
  have e : ∑ k ∈ univ.erase i, extend i v t (some k) * extend i w u (some k) =
      ∑ k ∈ univ.erase i, v k * w k :=
    sum_congr rfl fun k hk => by simp [extend,(mem_erase.mp hk).1]
  rw [e]
  simp only [extend,if_true]
  linarith only [ortho (v i) (w i) t u]

def parent (i : ι) (x : Option ι) := x.getD i
def weight (i : ι) (x : Option ι) : ℝ := if parent i x = i then 1/2 else 1
def sign (i : ι) : Option ι → ℝ
  | none => -1
  | some k => atom i k

def lifted (i : ι) (G : ι → ι → ℝ) (x : Option ι) : Option ι → ℝ :=
  extend i (fun k => weight i x * G (parent i x) k) (R * sign i x)

omit [Fintype ι] in
theorem avg (i k : ι) (x : Option ι) :
    (oneSplit i k).mean (atom x) = weight i x * atom (parent i x) k := by
  cases x with
  | none => by_cases hk : k = i <;> simp [oneSplit,weight,parent,hk,atom]
  | some l =>
    by_cases hk : k = i
    · subst k; by_cases hl : i = l <;> simp [oneSplit,atom,weight,parent,hl,Ne.symm]
    by_cases hl : k = l
    · subst l; simp [oneSplit,atom,weight,parent,hk]
    simp [oneSplit,atom,weight,parent,hk,hl]

theorem detail (i : ι) (x y : Option ι) :
    ∑ k, (oneSplit i k).phi (atom x) (atom y) = R*sign i x * (R*sign i y) := by
  rw [sum_eq_single i]
  · have he (z : Option ι) : atom z (some i) - atom z none = sign i z := by
      cases z with
      | none => simp [sign,atom]
      | some k =>
        rw [sign,atom_sym i k]
        simp [atom]
    simp only [oneSplit,if_true,phi,mean,he]
    linear_combination -(sign i x * sign i y)*R_sq
  · intro k _ h; simp [oneSplit,h]
  · simp

theorem square {u v : CG.Tree ι} (i : ι) (hf : Full u v) (hs : Square (gram u v) F) :
    Square (gram (graft (oneSplit i) u) (graft (oneSplit i) v)) (lifted i F) := by
  intro x y
  rw [gram,hf.form]
  simp only [lifted,isometry,avg,scaled_form,detail]
  rw [← hs,Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => by ring

end ST.Split
end
