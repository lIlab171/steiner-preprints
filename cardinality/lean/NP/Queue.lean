import NP.Frame

/-! Grafting cherries on a suffix of the FIFO input. -/
noncomputable section
open scoped Classical
open Finset CG CG.Tree CG.Pairing ST ST.Queue
namespace NP
variable {ι κ : Type} {n j : ℕ}

noncomputable def suffixSet (n j : ℕ) := univ.filter (fun i : Fin n => n ≤ i.val + j)

@[simp] theorem suffix_mem (i : Fin n) : i ∈ suffixSet n j ↔ n ≤ i.val + j := by
  simp [suffixSet]

theorem suffix_card (hj : j ≤ n) : (suffixSet n j).card = j := by
  have he : suffixSet n j = univ.image
      (fun i : Fin j => (⟨n-j+i.val,by omega⟩ : Fin n)) := by
    ext i
    rw [suffix_mem,mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val-(n-j),by omega⟩,mem_univ _,Fin.ext (by simp; omega)⟩
    · rintro ⟨k,_,rfl⟩
      simp; omega
  rw [he,card_image_of_injective,card_univ,Fintype.card_fin]
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem graft_run {l : List (CG.Tree ι)} {u v : CG.Tree ι} (h : Run l u v)
    (f : ι → CG.Tree κ) : Run (l.map (graft f)) (graft f u) (graft f v) := by
  induction h with
  | finish => exact .finish _ _
  | pop hn _ ih =>
    rw [List.map_cons,List.map_cons]
    apply Run.pop (by simpa using hn)
    simpa only [List.map_append,List.map_cons,List.map_nil,graft] using ih

theorem read_pattern (hj : j ≤ n) {f : Fin n → CG.Tree κ}
    (hp : Pattern (suffixSet n j) f) (w : CG.Tree κ → ℝ) (a b : ℝ)
    (ha : ∀ i, w (leaf i) = a) (hb : ∀ i k, w (fork (leaf i) (leaf k)) = b) :
    ((List.finRange n).map f).map w =
      List.replicate (n-j) a ++ List.replicate j b := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h₁ (i : Fin m) : w (f (Fin.castAdd j i)) = a := by
    obtain ⟨x,hx⟩ := hp.2 (Fin.castAdd j i) (by simp)
    rw [hx,ha]
  have h₂ (i : Fin j) : w (f (Fin.natAdd m i)) = b := by
    obtain ⟨x,y,hx⟩ := hp.1 (Fin.natAdd m i) (by simp)
    rw [hx,hb]
  rw [List.finRange,List.map_ofFn,List.map_ofFn,List.ofFn_add]
  simp only [Function.comp_apply,h₁,h₂,List.ofFn_const,Nat.add_sub_cancel]

theorem ordered_pairs {x : ℝ} (hx : 0 < x) (m j : ℕ) :
    Ordered (List.replicate m x ++ List.replicate j (x/2)) := by
  refine ⟨List.pairwise_append.mpr ⟨(start m hx).1,(start j (half_pos hx)).1,?_⟩,x,hx,?_⟩
  · intro a ha b hb
    rw [(List.mem_replicate.mp ha).2,(List.mem_replicate.mp hb).2]
    linarith
  · intro a ha
    rcases List.mem_append.mp ha with h|h <;> rw [(List.mem_replicate.mp h).2] <;>
      constructor <;> linarith

theorem suffix_best [Fintype κ] {u v : CG.Tree (Fin n)} {f : Fin n → CG.Tree κ}
    (hr : Run (seeds n) u v) (hj : j < n) (hp : Pattern (suffixSet n j) f)
    (hc : Fintype.card κ = n+j) : Best (graft f u) (graft f v) := by
  intro x hx
  have h := graft_run hr f
  simp only [seeds,List.map_map,Function.comp_def,graft] at h
  have he := read_pattern hj.le hp (response x) x (x/2) (fun _ => rfl)
    (fun _ _ => by simp [step_same hx])
  have hw := read_pattern hj.le hp (weight x) 1 (factor x x) (fun _ => rfl)
    (fun _ _ => by simp)
  obtain ⟨r,hl,hv⟩ := h.bound hx (by rw [he]; exact ordered_pairs hx _ _)
  rw [he,← Multiset.coe_add,Multiset.coe_replicate,Multiset.coe_replicate,add_comm] at hl
  rw [hv,hw,List.prod_append,List.prod_replicate,List.prod_replicate,one_pow,one_mul,
    hc,show n+j = 2*j+(n-j) by omega,Multiset.replicate_add]
  apply pairs hx j _ _ _ hl
  · intro hz
    have ht := congrArg Multiset.card hz
    rw [Multiset.card_replicate,Multiset.card_zero] at ht
    omega
  · intro z hz
    rw [Multiset.eq_of_mem_replicate hz]
    exact ⟨hx,le_rfl⟩

theorem pull_graft (e : ι ≃ Fin n) (f : ι → CG.Tree κ) (u : CG.Tree ι) :
    graft (f ∘ e.symm) (u.map e) = graft f u := by
  induction u <;> simp [graft, *]

theorem choose_suffix [Fintype ι] {u v : CG.Tree ι} (hf : Full u v) (hb : Best u v)
    (hc : Fintype.card ι = n) (hj : j < n) :
    ∃ s : Finset ι, s.card = j ∧ ∀ {κ : Type} [Fintype κ] (f : ι → CG.Tree κ),
      Fintype.card κ = n + j → Pattern s f → Best (graft f u) (graft f v) := by
  obtain ⟨p,q,hr⟩ := output (show 2 ≤ n by rw [← hc]; exact hf.card)
  obtain ⟨e,hu⟩ := (hb.same hf hc hr).relabel hf hr.full
  refine ⟨(suffixSet n j).map e.symm.toEmbedding,by rw [card_map,suffix_card hj.le],?_⟩
  intro κ inst f hk hp
  have hm (i : Fin n) : e.symm i ∈ (suffixSet n j).map e.symm.toEmbedding ↔
      i ∈ suffixSet n j := by simp
  have h : Pattern (suffixSet n j) (f ∘ e.symm) :=
    ⟨fun i hi => hp.1 _ ((hm i).mpr hi), fun i hi => hp.2 _ (mt (hm i).mp hi)⟩
  have hs := hu.subst (f ∘ e.symm)
  rw [pull_graft,pull_graft] at hs
  intro x hx
  rw [hs.score]
  exact suffix_best hr hj h hk x hx

#print axioms choose_suffix
end NP
end
