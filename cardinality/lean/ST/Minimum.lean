import ST.FIFO
import ST.Points

/-! The uniform inequality and the scalar E_N for every N. The trace
does not depend on how the queue tree is labelled or diagonalized. -/
noncomputable section
open scoped Classical
open CG CG.Tree CG.Pairing Finset
namespace ST
namespace Queue
variable {ι : Type} {l : List (CG.Tree ι)} {u v : CG.Tree ι}

theorem Run.cover (hr : Run l u v) (i : ι) :
    i ∈ u.tips ∪ v.tips ↔ ∃ a ∈ l, i ∈ a.tips := by
  induction hr with
  | finish a b => simp
  | pop _ _ ih =>
    rw [ih]
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_and_right,
      exists_or,exists_eq_left,tips,mem_union]
    simp only [or_assoc,or_left_comm,or_comm]

theorem Run.total (hr : Run l u v) : u.num+v.num = (l.map num).sum := by
  induction hr with
  | finish a b => simp
  | pop _ _ ih =>
    rw [ih,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,num]
    omega

noncomputable def seeds (n : ℕ) : List (CG.Tree (Fin n)) := (List.finRange n).map leaf

variable {n : ℕ} {a b : CG.Tree (Fin n)}

theorem Run.full (hr : Run (seeds n) a b) : Full a b := by
  have h : (fork a b).tips = univ := by
    ext i
    rw [tips,hr.cover]
    exact iff_of_true ⟨leaf i, List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,by simp⟩ (mem_univ _)
  refine ⟨h,unique_iff.mpr ?_⟩
  rw [h,card_univ,Fintype.card_fin,num,hr.total]
  simp only [seeds,List.map_map,Function.comp_def,num,List.map_const',List.length_finRange,
    List.sum_replicate,smul_eq_mul,mul_one]

theorem Run.best (hr : Run (seeds n) a b) : Best a b := by
  intro x hx
  have ho : Ordered ((seeds n).map (response x)) := by
    simp only [seeds,List.map_map,Function.comp_def,response,List.map_const',List.length_finRange]
    exact start n hx
  obtain ⟨r,hl,he⟩ := hr.bound hx ho
  simp only [seeds,List.map_map,Function.comp_def,response,weight,List.map_const',List.length_finRange,
    Multiset.coe_replicate,List.prod_replicate,one_pow,one_mul] at hl he
  rw [he,Fintype.card_fin]
  exact hl

theorem output (hn : 2 ≤ n) : ∃ a b, Run (seeds n) a b :=
  run_exists _ (by simpa [seeds] using hn)

def determinantAt [Fintype ι] (t : ℝ) (a b : CG.Tree ι) := (Det.whole t a b).det

theorem determinant (hr : Run (seeds n) a b) [Fintype ι] (hf : Full u v)
    (hc : Fintype.card ι = n) {t : ℝ} (ht : 0 < t) :
    determinantAt t a b ≤ determinantAt t u v :=
  Det.compare hr.full hr.best hf (by simpa using hc) ht

end Queue

/-- E_N for N≥2 and zero below that range. -/
def Energy (n : ℕ) (l : ℝ) : Prop :=
  if 2 ≤ n then ∃ a b B, Queue.Run (Queue.seeds n) a b ∧ Lap B ∧
    Square (gram a b) B ∧ l = ρ*tr B else l = 0

namespace Energy
variable {n : ℕ} {l k : ℝ}

theorem exists_val (n : ℕ) : ∃ l, Energy n l := by
  by_cases hn : 2 ≤ n
  · obtain ⟨a,b,hr⟩ := Queue.output hn
    obtain ⟨B,hb,hs⟩ := (gram_lap hr.full.all).root
    refine ⟨ρ*tr B,?_⟩
    rw [Energy,if_pos hn]
    exact ⟨a,b,B,hr,hb,hs,rfl⟩
  · exact ⟨0,by rw [Energy,if_neg hn]⟩

theorem lower (h : Energy n l) (hn : 2 ≤ n) : TraceFloor n l := by
  rw [Energy,if_pos hn] at h
  obtain ⟨a,b,B,hr,hb,hs,rfl⟩ := h
  simpa only [Fintype.card_fin] using hr.full.lower hr.best hb hs

theorem sharp (h : Energy n l) (hn : 2 ≤ n) (ht : TraceFloor n k) : k ≤ l := by
  rw [Energy,if_pos hn] at h
  obtain ⟨a,b,B,hr,hb,hs,rfl⟩ := h
  exact ht _ _ _ _ (Fintype.card_fin _) hr.full.all hb hs

theorem unique (h : Energy n l) (g : Energy n k) : l = k := by
  by_cases hn : 2 ≤ n
  · exact (g.sharp hn (h.lower hn)).antisymm (h.sharp hn (g.lower hn))
  · simp only [Energy,if_neg hn] at h g
    exact h.trans g.symm

end Energy

def E (n : ℕ) : ℝ := (Energy.exists_val n).choose

theorem energy (n : ℕ) : Energy n (E n) := (Energy.exists_val n).choose_spec

theorem E_small {n : ℕ} (hn : n < 2) : E n = 0 := by
  simpa only [Energy,if_neg (not_le.mpr hn)] using energy n

theorem E_floor {n : ℕ} (hn : 2 ≤ n) : TraceFloor n (E n) :=
  (energy n).lower hn

theorem E_simplex {n d : ℕ} {P : Finset (Point d)} (hn : 2 ≤ n) (hp : UnitSimplex n P) :
    E n ≤ S P := (E_floor hn).lower hn hp

theorem Built.value {n : ℕ} {L : ℝ} (h : Built n L) : E n = L := by
  have hn := h.design.card
  refine le_antisymm ?_ ((energy n).sharp hn h.design.floor)
  have hp := face_simplex n
  exact (E_simplex hn hp).trans_eq (h.attained hp).2.1

end ST
end
