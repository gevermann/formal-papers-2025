module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08554.ChordalTreeDP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Complexity Certificate for Induced Trees (Corollary 1.5)

This module certifies multi-tape Turing machine polynomial-time computability
(`ComputableInPolyTime` and membership in `Cslib.Complexity.P encWeightedGraph`) for greedy PEO
recognition, vertex reindexing, elimination-forest queries, and the maximum-weight induced tree
dynamic program on chordal graphs with arbitrary signed vertex and edge weights:

* **Corollary 1.5 (`cor:inducedpathchordal`)**: maximum-weight induced tree in a chordal graph.

## Main results

* `computableInPolyTime_maxWeightInducedTreeOpt`: multi-tape TM polynomial-time computability of
  `maxWeightInducedTreeOpt`.
* `maxWeightedInducedTreeChordal_mem_P`: **Corollary 1.5** (`MaxWeightedInducedTreeChordal ∈ P`).
-/

public section

namespace Papers.arxiv_2512_08554

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Auxiliary Encodings and Encoding-Size Bounds -/


private abbrev encTreeDPState : TreeDPState ↪ List Bool :=
  encPair (encPair (encList encIntBin) Cslib.encIntTable) (encList Cslib.encIntTable)


private abbrev encPEOState : List ℕ × List ℕ ↪ List Bool :=
  encPair (encList encUnary) (encList encUnary)


theorem length_encIntBin_le_of_natAbs_le {z : ℤ} {B : ℕ} (h : z.natAbs ≤ B) :
    (encIntBin z).length ≤ B.size + 1 := by
  rw [length_encIntBin]
  exact Nat.add_le_add_right (Nat.size_le_size h) 1

private theorem length_encIntTable_le (mat : List (List ℤ)) {r c b : ℕ}
    (hr : mat.length ≤ r) (hc : ∀ row ∈ mat, row.length ≤ c)
    (hb : ∀ row ∈ mat, ∀ z ∈ row, (encIntBin z).length ≤ b) :
    (Cslib.encIntTable mat).length ≤ r * (2 * (c * (2 * b + 1)) + 1) := by
  refine (length_encList_le (encList encIntBin) mat (b := c * (2 * b + 1)) fun row hrow ↦ ?_).trans
    (Nat.mul_le_mul_right _ hr)
  exact (length_encList_le encIntBin row fun z hz ↦ hb row hrow z hz).trans
    (Nat.mul_le_mul_right _ (hc row hrow))


/-! ### Input-Length and `totalAbsWeight` Bitlength Bounds -/

private theorem ugraph_encode_length_le (inst : WeightedGraphInstance) :
    inst.g.encode.length ≤ (encWeightedGraph inst).length := by
  simp only [encWeightedGraph_apply, WeightedGraphInstance.toTuple_eq,
    length_encPair, encUGraph_apply]
  omega

private theorem vWeightList_enc_length_le (inst : WeightedGraphInstance) :
    (encList encIntBin inst.vWeightList).length ≤ (encWeightedGraph inst).length := by
  simp only [encWeightedGraph_apply, WeightedGraphInstance.toTuple_eq,
    length_encPair]
  omega

private theorem eWeightTable_enc_length_le (inst : WeightedGraphInstance) :
    (Cslib.encIntTable inst.eWeightTable).length ≤ (encWeightedGraph inst).length := by
  simp only [encWeightedGraph_apply, WeightedGraphInstance.toTuple_eq,
    length_encPair]
  omega

theorem n_le_encWeightedGraph (inst : WeightedGraphInstance) :
    inst.g.n ≤ (encWeightedGraph inst).length := by
  have h1 := ugraph_encode_length_le inst
  rw [inst.g.length_encode] at h1
  omega

private theorem n_add_sq_le_encWeightedGraph (inst : WeightedGraphInstance) :
    inst.g.n + inst.g.n * inst.g.n ≤ (encWeightedGraph inst).length := by
  have h1 := ugraph_encode_length_le inst
  rw [inst.g.length_encode] at h1
  omega

theorem totalAbsWeight_size_le (inst : WeightedGraphInstance) :
    (totalAbsWeight inst).size ≤ 2 * (encWeightedGraph inst).length := by
  set L := (encWeightedGraph inst).length
  have hv_mem : ∀ v : Fin inst.g.n, (inst.vWeight v).natAbs.size ≤ L := by
    intro v
    have hmem : inst.vWeight v ∈ inst.vWeightList := inst.mem_vWeightList_of_fin v
    have hlen := (SizedListEncoding.length_elem_le (encA := encIntBin)
      (encL := encList encIntBin) inst.vWeightList _ hmem).trans (vWeightList_enc_length_le inst)
    rw [length_encIntBin] at hlen
    omega
  have he_mem : ∀ u v : Fin inst.g.n, (inst.eWeight u v).natAbs.size ≤ L := by
    intro u v
    obtain ⟨row, hrow, hel⟩ := inst.exists_row_mem_eWeightTable u v
    have h1 := SizedListEncoding.length_elem_le (encA := encIntBin)
      (encL := encList encIntBin) row _ hel
    have h2 := SizedListEncoding.length_elem_le (encA := encList encIntBin)
      (encL := Cslib.encIntTable) inst.eWeightTable row hrow
    have h3 := (h1.trans h2).trans (eWeightTable_enc_length_le inst)
    rw [length_encIntBin] at h3
    omega
  let vals : List ℕ :=
    (List.finRange inst.g.n).map (fun v ↦ (inst.vWeight v).natAbs) ++
    (List.finRange inst.g.n).flatMap fun u ↦
      (List.finRange inst.g.n).map fun v ↦ (inst.eWeight u v).natAbs
  have hflat : ∀ {α : Type} (l : List α) (g : α → List ℕ),
      (l.flatMap g).sum = (l.map fun a ↦ (g a).sum).sum := by
    intro α l g
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hsum_eq : vals.sum = totalAbsWeight inst := by
    rw [totalAbsWeight_eq]
    simp only [vals, List.sum_append, hflat, ← Fin.sum_univ_def]
  have hlen_vals : vals.length = inst.g.n + inst.g.n * inst.g.n := by
    simp [vals, List.length_flatMap]
  have hle_b : ∀ x ∈ vals, x.size ≤ L := by
    intro x hx
    simp only [vals, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
      true_and] at hx
    rcases hx with ⟨v, rfl⟩ | ⟨u, v, rfl⟩
    · exact hv_mem v
    · exact he_mem u v
  have hsz := Nat.size_sum_le (l := vals) (b := L) hle_b
  rw [hsum_eq, hlen_vals] at hsz
  have hns : (inst.g.n + inst.g.n * inst.g.n).size ≤ inst.g.n + inst.g.n * inst.g.n :=
    Nat.size_le_self _
  have hL := n_add_sq_le_encWeightedGraph inst
  omega

theorem totalAbsWeight_reindex (inst : WeightedGraphInstance)
    (σ : Fin inst.g.n ≃ Fin inst.g.n) :
    totalAbsWeight (reindexInstance inst σ) = totalAbsWeight inst := by
  rw [totalAbsWeight_eq, totalAbsWeight_eq]
  congr 1
  · exact Fintype.sum_equiv σ _ _ (fun _ ↦ rfl)
  · refine Fintype.sum_equiv σ _ _ fun u ↦ ?_
    exact Fintype.sum_equiv σ _ _ (fun _ ↦ rfl)

/-! ### Polynomial-Time Projections from `WeightedGraphInstance` -/

private theorem computableInPolyTime_toTuple :
    ComputableInPolyTime WeightedGraphInstance.toTuple encWeightedGraph
      (encPair (encPair (encPair encUGraph (encList encIntBin)) Cslib.encIntTable) encIntBin) :=
  of_eq fun _ ↦ rfl

private theorem computableInPolyTime_gEncode :
    ComputableInPolyTime (fun inst : WeightedGraphInstance ↦ inst.g.encode)
      encWeightedGraph encBits :=
  (of_eq (encIn := encUGraph) (encOut := encBits) fun _ ↦ rfl).comp
    ((fst encUGraph (encList encIntBin)).comp
      ((fst _ Cslib.encIntTable).comp
        ((fst _ encIntBin).comp computableInPolyTime_toTuple)))

private theorem computableInPolyTime_vWeightList :
    ComputableInPolyTime WeightedGraphInstance.vWeightList
      encWeightedGraph (encList encIntBin) :=
  (snd encUGraph (encList encIntBin)).comp
    ((fst _ Cslib.encIntTable).comp
      ((fst _ encIntBin).comp computableInPolyTime_toTuple))

private theorem computableInPolyTime_eWeightTable :
    ComputableInPolyTime WeightedGraphInstance.eWeightTable
      encWeightedGraph Cslib.encIntTable :=
  (snd _ Cslib.encIntTable).comp ((fst _ encIntBin).comp computableInPolyTime_toTuple)

theorem computableInPolyTime_target :
    ComputableInPolyTime WeightedGraphInstance.target encWeightedGraph encIntBin :=
  (snd _ encIntBin).comp computableInPolyTime_toTuple

/-- Count leading `true` bits in a bitstring; equals `G.n` on `G.encode`. -/
private def countLeadingTrues (bs : List Bool) : ℕ :=
  (bs.foldl (fun (acc : ℕ × Bool) b ↦
    if acc.2 && b then (acc.1 + 1, true) else (acc.1, false)) (0, true)).1

private theorem countLeadingTrues_encode (G : UGraphInstance) :
    countLeadingTrues G.encode = G.n := by
  have hsplit : G.encode = List.replicate G.n true ++ false :: G.encode.drop (G.n + 1) := by
    have hlen : G.n + 1 ≤ G.encode.length := by rw [G.length_encode]; omega
    apply List.ext_getElem
    · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_drop]
      omega
    · intro i hi1 hi2
      by_cases hlt : i < G.n
      · have hg := G.getElem?_encode_n (le_of_lt hlt)
        rw [List.getElem?_eq_getElem hi1, Option.some.injEq, decide_eq_true hlt] at hg
        rw [hg, List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
      · by_cases heq : i = G.n
        · subst heq
          have hg := G.getElem?_encode_n le_rfl
          rw [List.getElem?_eq_getElem hi1, Option.some.injEq,
            decide_eq_false (lt_irrefl _)] at hg
          rw [hg, List.getElem_append_right (by simp)]
          simp
        · have hgt : G.n + 1 ≤ i := by omega
          rw [List.getElem_append_right (by simp; omega)]
          have hsub : i - G.n = (i - (G.n + 1)) + 1 := by omega
          simp only [List.length_replicate, hsub, List.getElem_cons_succ, List.getElem_drop]
          congr 1; omega
  have hrep : ∀ k : ℕ, (List.replicate k true).foldl
      (fun (acc : ℕ × Bool) b ↦ if acc.2 && b then (acc.1 + 1, true) else (acc.1, false))
      (0, true) = (k, true) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ', List.foldl_append, ih]
      rfl
  have hfalse : ∀ (l : List Bool) (c : ℕ), l.foldl
      (fun (acc : ℕ × Bool) b ↦ if acc.2 && b then (acc.1 + 1, true) else (acc.1, false))
      (c, false) = (c, false) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b l ih => intro c; exact ih c
  unfold countLeadingTrues
  rw [hsplit, List.foldl_append, hrep, List.foldl_cons]
  have hstep0 :
      (if (true && false) = true then (G.n + 1, true) else (G.n, false)) = (G.n, false) := rfl
  rw [hstep0, hfalse]

private theorem computableInPolyTime_countLeadingTrues :
    ComputableInPolyTime countLeadingTrues encBits encUnary := by
  have hfold : ComputableInPolyTime
      (fun bs : List Bool ↦ bs.foldl
        (fun (acc : ℕ × Bool) b ↦ if acc.2 && b then (acc.1 + 1, true) else (acc.1, false))
        (0, true)) encBits (encPair encUnary encBool) := by
    refine foldl_of_bounded_growth (encA := encBool) (encL := encBits)
      (encB := encPair encUnary encBool) id' (const (0, true)) ?_ (growth := 4) ?_
    · have hcond : ComputableInPolyTime (fun p : (ℕ × Bool) × Bool ↦ p.1.2 && p.2)
          (encPair (encPair encUnary encBool) encBool) encBool := by fun_prop
      have hthen : ComputableInPolyTime (fun p : (ℕ × Bool) × Bool ↦ (p.1.1 + 1, true))
          (encPair (encPair encUnary encBool) encBool) (encPair encUnary encBool) := by fun_prop
      have helse : ComputableInPolyTime (fun p : (ℕ × Bool) × Bool ↦ (p.1.1, false))
          (encPair (encPair encUnary encBool) encBool) (encPair encUnary encBool) := by fun_prop
      exact hcond.ite hthen helse
    · intro state b
      split_ifs
      · simp [encUnary_apply, encBool_apply]; omega
      · simp [encUnary_apply, encBool_apply]
  exact (fst encUnary encBool).comp hfold

theorem computableInPolyTime_gn :
    ComputableInPolyTime (fun inst : WeightedGraphInstance ↦ inst.g.n)
      encWeightedGraph encUnary :=
  (computableInPolyTime_countLeadingTrues.comp computableInPolyTime_gEncode).of_enc_eq fun inst ↦
    congrArg encUnary (countLeadingTrues_encode inst.g).symm

theorem computableInPolyTime_adjBits :
    ComputableInPolyTime WeightedGraphInstance.adjBits encWeightedGraph encBits :=
  bitsDropWithInput computableInPolyTime_gEncode
    (unary_add.comp (computableInPolyTime_gn.prod (const 1)))

/-! ### Generic Max-Fold Polynomial-Time Combinator -/

private theorem computableInPolyTime_intMax {α : Type} {encIn : α ↪ List Bool}
    {f g : α → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin)
    (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x ↦ max (f x) (g x)) encIn encIntBin := by
  have h : ComputableInPolyTime (fun x ↦ if decide (f x ≤ g x) then g x else f x)
      encIn encIntBin := (intBin_le' hf hg).ite hg hf
  refine h.of_enc_eq fun x ↦ ?_
  by_cases hle : f x ≤ g x
  · rw [decide_eq_true hle, ite_eq_left rfl, max_eq_right hle]
  · rw [decide_eq_false hle, ite_eq_right (by decide), max_eq_left (le_of_not_ge hle)]

theorem computableInPolyTime_foldl_max {γ α π : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encP : π ↪ List Bool}
    {par : γ → π} {list : γ → List α} {init : γ → ℤ} {val : π → α → ℤ}
    (hpar : ComputableInPolyTime par encIn encP)
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hinit : ComputableInPolyTime init encIn encIntBin)
    (hval : ComputableInPolyTime (fun p : π × α ↦ val p.1 p.2) (encPair encP encA) encIntBin) :
    ComputableInPolyTime
      (fun x ↦ (list x).foldl (fun acc a ↦ max acc (val (par x) a)) (init x))
      encIn encIntBin := by
  have hstep : ComputableInPolyTime
      (fun p : (π × ℤ) × α ↦ max p.1.2 (val p.1.1 p.2))
      (encPair (encPair encP encIntBin) encA) encIntBin :=
    computableInPolyTime_intMax
      ((snd encP encIntBin).comp (fst (encPair encP encIntBin) encA))
      (hval.comp (((fst encP encIntBin).comp (fst (encPair encP encIntBin) encA)).prod (snd _ _)))
  have hmap : ComputableInPolyTime (fun x ↦ (list x).map (fun a ↦ val (par x) a))
      encIn (encList encIntBin) := mapWith hval hpar hlist
  have hsize : PolyBounded (fun x ↦ (encIn x).length)
      (fun x ↦
        (encIntBin (init x)).length +
          (encList encIntBin ((list x).map (val (par x)))).length) :=
    hinit.polyBounded_length.add hmap.polyBounded_length
  refine (foldlWith_spec (encA := encA) (encL := encList encA) (encB := encIntBin) (encP := encP)
    (step := fun p acc a ↦ max acc (val p a))
    hpar hlist hinit hstep
    (fun x consumed acc ↦ acc = init x ∨ ∃ a ∈ consumed, acc = val (par x) a)
    (fun _ ↦ Or.inl rfl)
    (fun x consumed acc a _ hinv ↦ by
      rcases max_choice acc (val (par x) a) with hm | hm
      · rw [hm]
        rcases hinv with rfl | ⟨b, hb, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b, List.mem_append_left _ hb, rfl⟩
      · rw [hm]; exact Or.inr ⟨a, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
    hsize
    (fun x consumed acc hpref hinv ↦ by
      rcases hinv with rfl | ⟨a, ha, rfl⟩
      · exact Nat.le_add_right _ _
      · have haL : a ∈ list x := hpref.subset ha
        have hmem : val (par x) a ∈ (list x).map (val (par x)) := List.mem_map_of_mem haL
        exact le_trans (SizedListEncoding.length_elem_le (encA := encIntBin)
          (encL := encList encIntBin) _ _ hmem) (Nat.le_add_left _ _))).1

/-! ### Polynomial-Time Greedy PEO Recognition and Reindexing -/

theorem computableInPolyTime_adjAt {α : Type} {encIn : α ↪ List Bool}
    {bits : α → List Bool} {n u v : α → ℕ}
    (hbits : ComputableInPolyTime bits encIn encBits)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x ↦ adjAt (bits x) (n x) (u x) (v x)) encIn encBool := by
  have hlt : ComputableInPolyTime (fun x ↦ decide (u x < n x ∧ v x < n x)) encIn encBool := by
    have h1 : ComputableInPolyTime (fun x ↦ decide (u x < n x) && decide (v x < n x))
        encIn encBool := bool_and' (unary_lt' hu hn) (unary_lt' hv hn)
    exact h1.of_enc_eq fun x ↦ by simp
  have hbit : ComputableInPolyTime (fun x ↦ (bits x).getD (u x * n x + v x) false)
      encIn encBool :=
    bitsGetDWithInput hbits (unary_add.comp ((unary_mul.comp (hu.prod hn)).prod hv)) false
  exact bool_and' hlt hbit

private theorem computableInPolyTime_isSimplicialIn :
    ComputableInPolyTime
      (fun p : ((List Bool × ℕ) × List ℕ) × ℕ ↦
        isSimplicialIn p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encBits encUnary) (encList encUnary)) encUnary) encBool := by
  simp_rw [isSimplicialIn_formula]
  refine allWithInput ((snd _ _).comp (fst _ _)) ?_
  let encQ := encPair (encPair (encPair (encPair encBits encUnary) (encList encUnary)) encUnary)
    encUnary
  let encR := encPair encQ encUnary
  have h1 : ComputableInPolyTime
      (fun q : (((List Bool × ℕ) × List ℕ) × ℕ) × ℕ ↦
        !adjAt q.1.1.1.1 q.1.1.1.2 q.1.2 q.2) encQ encBool :=
    bool_not.comp (computableInPolyTime_adjAt (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop))
  have h2 : ComputableInPolyTime
      (fun q : (((List Bool × ℕ) × List ℕ) × ℕ) × ℕ ↦
        q.1.1.2.all fun w ↦
          !(decide (q.2 ≠ w) && adjAt q.1.1.1.1 q.1.1.1.2 q.1.2 w) ||
            adjAt q.1.1.1.1 q.1.1.1.2 q.2 w) encQ encBool := by
    refine allWithInput (by fun_prop) ?_
    have hne : ComputableInPolyTime
        (fun r : ((((List Bool × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ decide (r.1.2 ≠ r.2))
        encR encBool :=
      (bool_not.comp (unary_beq (input := encR)
        (left := fun r : ((((List Bool × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.2)
        (right := fun r ↦ r.2) (by fun_prop) (by fun_prop))).of_enc_eq fun r ↦ by
        by_cases h : r.1.2 = r.2 <;> simp [h]
    have ha1 := computableInPolyTime_adjAt (encIn := encR)
      (bits := fun r : ((((List Bool × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1.1)
      (n := fun r ↦ r.1.1.1.1.2)
      (u := fun r ↦ r.1.1.2) (v := fun r ↦ r.2)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have ha2 := computableInPolyTime_adjAt (encIn := encR)
      (bits := fun r : ((((List Bool × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1.1)
      (n := fun r ↦ r.1.1.1.1.2)
      (u := fun r ↦ r.1.2) (v := fun r ↦ r.2)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    exact bool_or' (bool_not.comp (bool_and' hne ha1)) ha2
  exact bool_or' h1 h2

private theorem computableInPolyTime_peoStep :
    ComputableInPolyTime
      (fun p : (List Bool × ℕ) × (List ℕ × List ℕ) ↦ peoStep p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encUnary) encPEOState) encPEOState := by
  let encQ := encPair (encPair (encPair encBits encUnary) encPEOState) encUnary
  let encR := encPair encQ encUnary
  have hfind : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × (List ℕ × List ℕ) ↦
        p.2.1.find? (isSimplicialIn p.1.1 p.1.2 p.2.1))
      (encPair (encPair encBits encUnary) encPEOState) (encOption encUnary) :=
    findWithInput (by fun_prop) <|
      computableInPolyTime_isSimplicialIn.comp
        ((((fst _ _).comp (fst _ _)).prod ((fst _ _).comp ((snd _ _).comp (fst _ _)))).prod
          (snd _ _))
  have hfilt : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × (List ℕ × List ℕ)) × ℕ ↦
        (q.1.2.1.filter (fun x ↦ decide (x ≠ q.2)), q.2 :: q.1.2.2))
      encQ encPEOState := by
    have hf : ComputableInPolyTime
        (fun q : ((List Bool × ℕ) × (List ℕ × List ℕ)) × ℕ ↦
          q.1.2.1.filter (fun x ↦ decide (x ≠ q.2))) encQ (encList encUnary) :=
      filterWithInput (by fun_prop) <|
        (bool_not.comp (unary_beq (input := encR)
          (left := fun r : (((List Bool × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦ r.2)
          (right := fun r ↦ r.1.2) (by fun_prop) (by fun_prop))).of_enc_eq fun r ↦ by
          by_cases h : r.2 = r.1.2 <;> simp [h]
    have hc : ComputableInPolyTime
        (fun q : ((List Bool × ℕ) × (List ℕ × List ℕ)) × ℕ ↦ q.2 :: q.1.2.2)
        encQ (encList encUnary) :=
      (cons encUnary).comp ((snd _ _).prod (by fun_prop))
    exact hf.prod hc
  have helim := optionElimWithInput
    (body := fun (p : (List Bool × ℕ) × (List ℕ × List ℕ)) (v : ℕ) ↦
      (p.2.1.filter (fun x ↦ decide (x ≠ v)), v :: p.2.2))
    hfind (snd (encPair encBits encUnary) encPEOState) hfilt
  refine helim.of_enc_eq fun p ↦ ?_
  rw [peoStep_formula]
  cases p.2.1.find? (isSimplicialIn p.1.1 p.1.2 p.2.1) <;> rfl

theorem computableInPolyTime_findPEO :
    ComputableInPolyTime (fun p : List Bool × ℕ ↦ findPEO p.1 p.2)
      (encPair encBits encUnary) (encList encUnary) := by
  have hiter := iterateWith_spec (encIn := encPair encBits encUnary) (encState := encPEOState)
    (encPar := encPair encBits encUnary)
    (par := id) (count := Prod.snd) (init := fun p ↦ (List.range p.2, []))
    (step := fun p st ↦ peoStep p.1 p.2 st)
    id' (snd encBits encUnary)
    ((range.comp (snd encBits encUnary)).prod (const []))
    computableInPolyTime_peoStep
    (fun p i st ↦ st.1.length + st.2.length ≤ p.2 ∧
      (∀ x ∈ st.1, x < p.2) ∧ (∀ x ∈ st.2, x < p.2))
    (fun p ↦ ⟨by simp, fun x hx ↦ List.mem_range.mp hx, fun _ h ↦ nomatch h⟩)
    (fun p i st _ ⟨hlen, h1, h2⟩ ↦ by
      dsimp only [id]
      rw [peoStep_formula]
      cases hf : st.1.find? (isSimplicialIn p.1 p.2 st.1) with
      | none => exact ⟨hlen, h1, h2⟩
      | some v =>
        have hv_mem : v ∈ st.1 := List.mem_of_find?_eq_some hf
        have hlt_len : (st.1.filter fun x ↦ decide (x ≠ v)).length < st.1.length := by
          have hle := List.length_filter_le (fun x ↦ decide (x ≠ v)) st.1
          have hne : (st.1.filter fun x ↦ decide (x ≠ v)).length ≠ st.1.length := by
            intro heq
            have hall := List.length_filter_eq_length_iff.mp heq v hv_mem
            simp at hall
          omega
        refine ⟨by simp only [List.length_cons]; omega,
          fun x hx ↦ h1 x (List.mem_of_mem_filter hx),
          fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h1 x hv_mem
        · exact h2 x hx')
    (size := fun p ↦ 4 * (p.2 * (2 * p.2 + 1)) + 4)
    (PolyBounded.of_forall_le 20 2 fun p ↦ by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      have hm : p.2 + 1 ≤ 2 * (encBits p.1).length + 1 + p.2 + 1 := by omega
      have hsq : (p.2 + 1) ^ 2 ≤ (2 * (encBits p.1).length + 1 + p.2 + 1) ^ 2 :=
        Nat.pow_le_pow_left hm 2
      nlinarith)
    (fun p _ st _ ⟨hlen, h1, h2⟩ ↦ by
      have hb1 : (encList encUnary st.1).length ≤ p.2 * (2 * p.2 + 1) :=
        (length_encList_le encUnary st.1 (b := p.2) fun x hx ↦ by
          have := h1 x hx; simp [encUnary_apply]; omega).trans (Nat.mul_le_mul_right _ (by omega))
      have hb2 : (encList encUnary st.2).length ≤ p.2 * (2 * p.2 + 1) :=
        (length_encList_le encUnary st.2 (b := p.2) fun x hx ↦ by
          have := h2 x hx; simp [encUnary_apply]; omega).trans (Nat.mul_le_mul_right _ (by omega))
      simp only [length_encPair]
      omega)
  exact (listReverse encUnary).comp ((snd (encList encUnary) (encList encUnary)).comp hiter.1)

private theorem computableInPolyTime_reindexAdjBits :
    ComputableInPolyTime
      (fun p : (List Bool × ℕ) × List ℕ ↦ reindexAdjBits p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encUnary) (encList encUnary)) encBits := by
  have hlist : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × List ℕ ↦ reindexAdjBits p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encUnary) (encList encUnary)) (encList encBool) := by
    simp_rw [reindexAdjBits_formula]
    refine flatMapWithInput (range.comp (by fun_prop)) ?_
    refine mapWithInput (range.comp (by fun_prop)) ?_
    exact computableInPolyTime_adjAt (by fun_prop) (by fun_prop)
      (listGetDWithInput (by fun_prop) (by fun_prop) 0)
      (listGetDWithInput (by fun_prop) (by fun_prop) 0)
  exact (bits_encList_polyTime encBool).2.comp hlist

private theorem computableInPolyTime_reindexVWeight :
    ComputableInPolyTime
      (fun p : (List ℤ × ℕ) × List ℕ ↦ reindexVWeight p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encIntBin) encUnary) (encList encUnary)) (encList encIntBin) := by
  simp_rw [reindexVWeight_formula]
  refine mapWithInput (range.comp (by fun_prop)) ?_
  exact listGetDWithInput (by fun_prop) (listGetDWithInput (by fun_prop) (by fun_prop) 0) 0

private theorem computableInPolyTime_reindexEWeight :
    ComputableInPolyTime
      (fun p : (List (List ℤ) × ℕ) × List ℕ ↦ reindexEWeight p.1.1 p.1.2 p.2)
      (encPair (encPair Cslib.encIntTable encUnary) (encList encUnary)) Cslib.encIntTable := by
  simp_rw [reindexEWeight_formula]
  exact Cslib.computableInPolyTime_tabulateTable (by fun_prop) (by fun_prop) <|
    Cslib.computableInPolyTime_rowEntry (by fun_prop)
      (listGetDWithInput (by fun_prop) (by fun_prop) 0)
      (listGetDWithInput (by fun_prop) (by fun_prop) 0)

/-! ### Polynomial-Time Elimination-Forest Queries (`parentNat`, `childrenList`, `rootsList`) -/

private theorem computableInPolyTime_parentNat {α : Type} {encIn : α ↪ List Bool}
    {bits : α → List Bool} {n c : α → ℕ}
    (hbits : ComputableInPolyTime bits encIn encBits)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x ↦ parentNat (bits x) (n x) (c x)) encIn (encOption encUnary) := by
  simp_rw [parentNat_formula]
  refine (head? encUnary).comp (filterWithInput (range.comp hn) ?_)
  exact bool_and' (unary_lt' (hc.comp (fst _ _)) (snd _ _))
    (computableInPolyTime_adjAt (hbits.comp (fst _ _)) (hn.comp (fst _ _))
      (hc.comp (fst _ _)) (snd _ _))

theorem computableInPolyTime_childrenList {α : Type} {encIn : α ↪ List Bool}
    {bits : α → List Bool} {n j : α → ℕ}
    (hbits : ComputableInPolyTime bits encIn encBits)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x ↦ childrenList (bits x) (n x) (j x)) encIn (encList encUnary) := by
  simp_rw [childrenList_formula]
  refine filterWithInput (range.comp hj) ?_
  have hp := computableInPolyTime_parentNat (hbits.comp' (fst _ _)) (hn.comp' (fst _ _)) (snd _ _)
  have hbody : ComputableInPolyTime
      (fun r : (α × ℕ) × ℕ ↦ decide (r.2 = j r.1.1))
      (encPair (encPair encIn encUnary) encUnary) encBool :=
    (unary_beq (snd (encPair encIn encUnary) encUnary)
      (hj.comp' ((fst encIn encUnary).comp' (fst (encPair encIn encUnary) encUnary)))).of_enc_eq
      fun r ↦ by
        by_cases h : r.2 = j r.1.1
        · simp [h]
        · simp [beq_eq_false_iff_ne.mpr h, h]
  have heq : ComputableInPolyTime
      (fun q : α × ℕ ↦ (parentNat (bits q.1) (n q.1) q.2).elim false
        (fun p ↦ decide (p = j q.1))) (encPair encIn encUnary) encBool :=
    optionElimWithInput (body := fun q p ↦ decide (p = j q.1)) hp (const false) hbody
  refine heq.of_enc_eq fun q ↦ ?_
  cases parentNat (bits q.1) (n q.1) q.2 with
  | none => rfl
  | some p =>
    by_cases h : p = j q.1
    · simp [h]
    · simp [beq_eq_false_iff_ne.mpr h, h]

theorem computableInPolyTime_rootsList {α : Type} {encIn : α ↪ List Bool}
    {bits : α → List Bool} {n : α → ℕ}
    (hbits : ComputableInPolyTime bits encIn encBits)
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x ↦ rootsList (bits x) (n x)) encIn (encList encUnary) := by
  simp_rw [rootsList_formula]
  refine filterWithInput (range.comp hn) ?_
  have hp := computableInPolyTime_parentNat (hbits.comp (fst _ _)) (hn.comp (fst _ _)) (snd _ _)
  exact (bool_not.comp (optionIsSome hp)).of_enc_eq fun q ↦ by
    dsimp only [Function.comp_apply]
    cases h : parentNat (bits q.1) (n q.1) q.2 <;> rfl

/-! ### Polynomial-Time Tree DP (Corollary 1.5) -/

private theorem computableInPolyTime_treeChildSum1 {α : Type} {encIn : α ↪ List Bool}
    {bits : α → List Bool} {n : α → ℕ} {dp1 : α → List (List ℤ)} {j x : α → ℕ}
    (hbits : ComputableInPolyTime bits encIn encBits)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hdp1 : ComputableInPolyTime dp1 encIn Cslib.encIntTable)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun a ↦ treeChildSum1 (bits a) (n a) (dp1 a) (j a) (x a))
      encIn encIntBin := by
  simp_rw [treeChildSum1_formula]
  refine intBin_sum.comp (mapWithInput (computableInPolyTime_childrenList hbits hn hj) ?_)
  exact (computableInPolyTime_adjAt (hbits.comp (fst _ _)) (hn.comp (fst _ _)) (snd _ _)
      (hx.comp (fst _ _))).ite
    (Cslib.computableInPolyTime_rowEntry (hdp1.comp (fst _ _)) (snd _ _) (hx.comp (fst _ _)))
    (const 0)

private theorem computableInPolyTime_treeChildSum2 {α : Type} {encIn : α ↪ List Bool}
    {bits : α → List Bool} {n : α → ℕ} {dp1 : α → List (List ℤ)}
    {dp2 : α → List (List (List ℤ))} {j x y : α → ℕ}
    (hbits : ComputableInPolyTime bits encIn encBits)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hdp1 : ComputableInPolyTime dp1 encIn Cslib.encIntTable)
    (hdp2 : ComputableInPolyTime dp2 encIn (encList Cslib.encIntTable))
    (hj : ComputableInPolyTime j encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary)
    (hy : ComputableInPolyTime y encIn encUnary) :
    ComputableInPolyTime (fun a ↦ treeChildSum2 (bits a) (n a) (dp1 a) (dp2 a) (j a) (x a) (y a))
      encIn encIntBin := by
  simp_rw [treeChildSum2_formula]
  refine intBin_sum.comp (mapWithInput (computableInPolyTime_childrenList hbits hn hj) ?_)
  have hax := computableInPolyTime_adjAt (hbits.comp (fst _ _)) (hn.comp (fst _ _)) (snd _ _)
    (hx.comp (fst _ _))
  have hay := computableInPolyTime_adjAt (hbits.comp (fst _ _)) (hn.comp (fst _ _)) (snd _ _)
    (hy.comp (fst _ _))
  have h2 := Cslib.computableInPolyTime_rowEntry
    (listGetDWithInput (hdp2.comp (fst _ _)) (snd _ _) []) (hx.comp (fst _ _)) (hy.comp (fst _ _))
  have h1x := Cslib.computableInPolyTime_rowEntry (hdp1.comp (fst _ _)) (snd _ _)
    (hx.comp (fst _ _))
  have h1y := Cslib.computableInPolyTime_rowEntry (hdp1.comp (fst _ _)) (snd _ _)
    (hy.comp (fst _ _))
  exact (bool_and' hax hay).ite h2 (hax.ite h1x (hay.ite h1y (const 0)))

/-- Packed reindexed graph and weight-table parameters `((adjBits, n), (vWeights, eWeights))`
shared across the Tree DP and Path DP polynomial-time certificates. -/
abbrev TreeParam := (List Bool × ℕ) × (List ℤ × List (List ℤ))

/-- Canonical binary encoding of `TreeParam`. -/
abbrev encTreeParam : TreeParam ↪ List Bool :=
  encPair (encPair encBits encUnary) (encPair (encList encIntBin) Cslib.encIntTable)

private abbrev encTreeDPStepIn : ((TreeParam × TreeDPState) × ℕ) ↪ List Bool :=
  encPair (encPair encTreeParam encTreeDPState) encUnary

private theorem computableInPolyTime_treeDPStep_d2 :
    ComputableInPolyTime
      (fun p : (TreeParam × TreeDPState) × ℕ ↦
        Cslib.tabulateTable p.1.1.1.2 p.1.1.1.2 fun a b ↦
          if decide (p.2 < a ∧ p.2 < b ∧ a ≠ b) &&
              adjAt p.1.1.1.1 p.1.1.1.2 p.2 a && adjAt p.1.1.1.1 p.1.1.1.2 p.2 b then
            treeChildSum2 p.1.1.1.1 p.1.1.1.2 p.1.2.1.2 p.1.2.2 p.2 a b
          else 0) encTreeDPStepIn Cslib.encIntTable := by
  let encQ := encPair (encPair encTreeDPStepIn encUnary) encUnary
  refine Cslib.computableInPolyTime_tabulateTable (by fun_prop) (by fun_prop) ?_
  have hlt1 : ComputableInPolyTime
      (fun q : Cslib.TableIndex ((TreeParam × TreeDPState) × ℕ) ↦
        decide (q.ctx.2 < q.row) && decide (q.ctx.2 < q.col) && !(q.row == q.col))
      encQ encBool :=
    bool_and' (bool_and' (unary_lt' (by fun_prop) (by fun_prop))
      (unary_lt' (by fun_prop) (by fun_prop)))
      (bool_not.comp (unary_beq (by fun_prop) (by fun_prop)))
  have hcond : ComputableInPolyTime
      (fun q : Cslib.TableIndex ((TreeParam × TreeDPState) × ℕ) ↦
        decide (q.ctx.2 < q.row ∧ q.ctx.2 < q.col ∧ q.row ≠ q.col) &&
          adjAt q.ctx.1.1.1.1 q.ctx.1.1.1.2 q.ctx.2 q.row &&
          adjAt q.ctx.1.1.1.1 q.ctx.1.1.1.2 q.ctx.2 q.col) encQ encBool :=
    bool_and' (bool_and' (hlt1.of_enc_eq fun q ↦ by
        by_cases h : q.row = q.col
        · simp [h]
        · simp [beq_eq_false_iff_ne.mpr h, h])
      (computableInPolyTime_adjAt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
      (computableInPolyTime_adjAt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  exact hcond.ite
    (computableInPolyTime_treeChildSum2 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop))
    (const 0)

private theorem computableInPolyTime_treeDPStep_d1 :
    ComputableInPolyTime
      (fun p : (TreeParam × TreeDPState) × ℕ ↦
        (List.range p.1.1.1.2).map fun a ↦
          if decide (p.2 < a) && adjAt p.1.1.1.1 p.1.1.1.2 p.2 a then
            max (treeChildSum1 p.1.1.1.1 p.1.1.1.2 p.1.2.1.2 p.2 a)
              (p.1.1.2.1.getD p.2 0 + Cslib.rowEntry p.1.1.2.2 p.2 a +
                treeChildSum2 p.1.1.1.1 p.1.1.1.2 p.1.2.1.2 p.1.2.2 p.2 p.2 a)
          else 0) encTreeDPStepIn (encList encIntBin) := by
  refine mapWithInput (range.comp (by fun_prop)) ?_
  let encQ1 := encPair encTreeDPStepIn encUnary
  have hcond : ComputableInPolyTime
      (fun q : ((TreeParam × TreeDPState) × ℕ) × ℕ ↦
        decide (q.1.2 < q.2) && adjAt q.1.1.1.1.1 q.1.1.1.1.2 q.1.2 q.2) encQ1 encBool :=
    bool_and' (unary_lt' (by fun_prop) (by fun_prop))
      (computableInPolyTime_adjAt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have hc1 : ComputableInPolyTime
      (fun q : ((TreeParam × TreeDPState) × ℕ) × ℕ ↦
        treeChildSum1 q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2.1.2 q.1.2 q.2) encQ1 encIntBin :=
    computableInPolyTime_treeChildSum1 (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)
  have hc2 : ComputableInPolyTime
      (fun q : ((TreeParam × TreeDPState) × ℕ) × ℕ ↦
        treeChildSum2 q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2.1.2 q.1.1.2.2 q.1.2 q.1.2 q.2)
      encQ1 encIntBin :=
    computableInPolyTime_treeChildSum2 (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hvw : ComputableInPolyTime
      (fun q : ((TreeParam × TreeDPState) × ℕ) × ℕ ↦ q.1.1.1.2.1.getD q.1.2 0)
      encQ1 encIntBin :=
    listGetDWithInput (by fun_prop) (by fun_prop) (0 : ℤ)
  have hew : ComputableInPolyTime
      (fun q : ((TreeParam × TreeDPState) × ℕ) × ℕ ↦ Cslib.rowEntry q.1.1.1.2.2 q.1.2 q.2)
      encQ1 encIntBin :=
    Cslib.computableInPolyTime_rowEntry (by fun_prop) (by fun_prop) (by fun_prop)
  exact hcond.ite (computableInPolyTime_intMax hc1 (intBin_add' (intBin_add' hvw hew) hc2))
    (const 0)

private theorem computableInPolyTime_treeDPStep_d0 :
    ComputableInPolyTime
      (fun p : (TreeParam × TreeDPState) × ℕ ↦
        (childrenList p.1.1.1.1 p.1.1.1.2 p.2).foldl
          (fun acc c ↦ max acc (p.1.2.1.1.getD c 0))
          (p.1.1.2.1.getD p.2 0 +
            treeChildSum1 p.1.1.1.1 p.1.1.1.2 p.1.2.1.2 p.2 p.2)) encTreeDPStepIn encIntBin :=
  computableInPolyTime_foldl_max
    (par := fun p : (TreeParam × TreeDPState) × ℕ ↦ p.1.2.1.1)
    (list := fun p ↦ childrenList p.1.1.1.1 p.1.1.1.2 p.2)
    (init := fun p ↦ p.1.1.2.1.getD p.2 0 + treeChildSum1 p.1.1.1.1 p.1.1.1.2 p.1.2.1.2 p.2 p.2)
    (val := fun (l : List ℤ) (c : ℕ) ↦ l.getD c 0)
    (by fun_prop)
    (computableInPolyTime_childrenList (by fun_prop) (by fun_prop) (by fun_prop))
    (intBin_add' (listGetDWithInput (by fun_prop) (by fun_prop) 0)
      (computableInPolyTime_treeChildSum1 (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop)))
    (listGetDWithInput (fst (encList encIntBin) encUnary) (snd (encList encIntBin) encUnary) 0)

private theorem computableInPolyTime_treeDPStep :
    ComputableInPolyTime
      (fun p : (TreeParam × TreeDPState) × ℕ ↦
        treeDPStep p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      encTreeDPStepIn encTreeDPState := by
  have hp0 := (listAppend encIntBin).comp'
    ((by fun_prop : ComputableInPolyTime
        (fun p : (TreeParam × TreeDPState) × ℕ ↦ p.1.2.1.1)
        encTreeDPStepIn (encList encIntBin)).prod
      ((cons encIntBin).comp' (computableInPolyTime_treeDPStep_d0.prod (const []))))
  have hp1 := (listAppend (encList encIntBin)).comp'
    ((by fun_prop : ComputableInPolyTime
        (fun p : (TreeParam × TreeDPState) × ℕ ↦ p.1.2.1.2) encTreeDPStepIn Cslib.encIntTable).prod
      ((cons (encList encIntBin)).comp' (computableInPolyTime_treeDPStep_d1.prod (const []))))
  have hp2 := (listAppend Cslib.encIntTable).comp'
    ((by fun_prop : ComputableInPolyTime
        (fun p : (TreeParam × TreeDPState) × ℕ ↦ p.1.2.2)
        encTreeDPStepIn (encList Cslib.encIntTable)).prod
      ((cons Cslib.encIntTable).comp' (computableInPolyTime_treeDPStep_d2.prod (const []))))
  exact ((hp0.prod hp1).prod hp2).of_enc_eq fun p ↦
    congrArg encTreeDPState (treeDPStep_formula _ _ _ _ _ _).symm

private theorem length_encTreeDPState_of_inv (inst inst' : WeightedGraphInstance)
    (hn : inst'.g.n = inst.g.n) (hW : totalAbsWeight inst' = totalAbsWeight inst)
    {k : ℕ} (hk : k ≤ inst.g.n) {st : TreeDPState} (hinv : TreeDPInv inst' k st) :
    (encTreeDPState st).length ≤ 100 * ((encWeightedGraph inst).length + 1) ^ 4 := by
  have hB : (totalAbsWeight inst').size ≤ 2 * (encWeightedGraph inst).length := by
    rw [hW]; exact totalAbsWeight_size_le inst
  have hnL : inst.g.n ≤ (encWeightedGraph inst).length := n_le_encWeightedGraph inst
  generalize (encWeightedGraph inst).length = L at hB hnL ⊢
  obtain ⟨hl0, hl1, hl2, hrow1, hmat2, hb0, hb1, hb2, _⟩ := hinv
  have hlen0 : (encList encIntBin st.1.1).length ≤ L * (2 * (2 * L + 1) + 1) := by
    have h1 := length_encList_le encIntBin st.1.1 (b := 2 * L + 1) fun z hz ↦
      (length_encIntBin_le_of_natAbs_le (hb0 z hz)).trans (by omega)
    have : st.1.1.length ≤ L := by omega
    nlinarith
  have hlen1 : (Cslib.encIntTable st.1.2).length ≤ L * (2 * (L * (2 * (2 * L + 1) + 1)) + 1) :=
    length_encIntTable_le st.1.2 (r := L) (c := L) (b := 2 * L + 1)
      (by omega) (fun row hr ↦ by rw [hrow1 row hr, hn]; exact hnL)
      (fun row hr z hz ↦ (length_encIntBin_le_of_natAbs_le (hb1 row hr z hz)).trans (by omega))
  have hlen2 : (encList Cslib.encIntTable st.2).length ≤
      L * (2 * (L * (2 * (L * (2 * (2 * L + 1) + 1)) + 1)) + 1) := by
    have h1 := length_encList_le Cslib.encIntTable st.2
      (b := L * (2 * (L * (2 * (2 * L + 1) + 1)) + 1)) fun mat hm ↦
      length_encIntTable_le mat (r := L) (c := L) (b := 2 * L + 1)
        (by rw [(hmat2 mat hm).1, hn]; exact hnL)
        (fun row hr ↦ by rw [(hmat2 mat hm).2 row hr, hn]; exact hnL)
        (fun row hr z hz ↦
          (length_encIntBin_le_of_natAbs_le (hb2 mat hm row hr z hz)).trans (by omega))
    have : st.2.length ≤ L := by omega
    nlinarith
  simp only [length_encPair]
  have hpow : 100 * (L + 1) ^ 4 = 100 + 400 * L + 600 * L ^ 2 + 400 * L ^ 3 + 100 * L ^ 4 := by
    ring
  nlinarith

/-- Reindexed graph + weight tuple computed from a `WeightedGraphInstance` via `findPEO`. -/
def reindexedParam (inst : WeightedGraphInstance) : TreeParam :=
  let n := inst.g.n
  let bits := inst.adjBits
  let ord := findPEO bits n
  ((reindexAdjBits bits n ord, n),
    (reindexVWeight inst.vWeightList n ord, reindexEWeight inst.eWeightTable n ord))

theorem reindexedParam_eq (inst : WeightedGraphInstance) :
    reindexedParam inst =
      ((reindexAdjBits inst.adjBits inst.g.n (findPEO inst.adjBits inst.g.n), inst.g.n),
        (reindexVWeight inst.vWeightList inst.g.n (findPEO inst.adjBits inst.g.n),
         reindexEWeight inst.eWeightTable inst.g.n (findPEO inst.adjBits inst.g.n))) := by
  rfl

theorem computableInPolyTime_reindexedParam :
    ComputableInPolyTime reindexedParam encWeightedGraph encTreeParam := by
  have hord : ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦ findPEO inst.adjBits inst.g.n)
      encWeightedGraph (encList encUnary) :=
    (ComputableInPolyTime.comp' (f := fun p : List Bool × ℕ ↦ findPEO p.1 p.2)
      computableInPolyTime_findPEO
      (computableInPolyTime_adjBits.prod computableInPolyTime_gn)).of_enc_eq fun _ ↦ rfl
  have hrb : ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦
        reindexAdjBits inst.adjBits inst.g.n (findPEO inst.adjBits inst.g.n))
      encWeightedGraph encBits :=
    (ComputableInPolyTime.comp'
      (f := fun p : (List Bool × ℕ) × List ℕ ↦ reindexAdjBits p.1.1 p.1.2 p.2)
      computableInPolyTime_reindexAdjBits
      ((computableInPolyTime_adjBits.prod computableInPolyTime_gn).prod hord)).of_enc_eq
      fun _ ↦ rfl
  have hrv : ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦
        reindexVWeight inst.vWeightList inst.g.n (findPEO inst.adjBits inst.g.n))
      encWeightedGraph (encList encIntBin) :=
    (ComputableInPolyTime.comp'
      (f := fun p : (List ℤ × ℕ) × List ℕ ↦ reindexVWeight p.1.1 p.1.2 p.2)
      computableInPolyTime_reindexVWeight
      ((computableInPolyTime_vWeightList.prod computableInPolyTime_gn).prod hord)).of_enc_eq
      fun _ ↦ rfl
  have hre : ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦
        reindexEWeight inst.eWeightTable inst.g.n (findPEO inst.adjBits inst.g.n))
      encWeightedGraph Cslib.encIntTable :=
    (ComputableInPolyTime.comp'
      (f := fun p : (List (List ℤ) × ℕ) × List ℕ ↦ reindexEWeight p.1.1 p.1.2 p.2)
      computableInPolyTime_reindexEWeight
      ((computableInPolyTime_eWeightTable.prod computableInPolyTime_gn).prod hord)).of_enc_eq
      fun _ ↦ rfl
  exact ((hrb.prod computableInPolyTime_gn).prod (hrv.prod hre)).of_enc_eq fun _ ↦ by
    unfold reindexedParam; rfl

theorem exists_reindexed_peo (inst : WeightedGraphInstance)
    (hlen : (findPEO inst.adjBits inst.g.n).length = inst.g.n) :
    ∃ (σ : Fin inst.g.n ≃ Fin inst.g.n),
      let inst' := reindexInstance inst σ
      IsIdentityPEO inst'.g.graph ∧
      reindexedParam inst =
        ((inst'.adjBits, inst'.g.n), (inst'.vWeightList, inst'.eWeightTable)) := by
  obtain ⟨_, _, σ0, hσ0, hpeo0⟩ := findPEO_isPerfectElimination inst.g hlen
  let σ : Fin inst.g.n ≃ Fin inst.g.n := (finCongr (Fintype.card_fin inst.g.n).symm).trans σ0
  have hσ : ∀ i : Fin inst.g.n, (σ i).val = (findPEO inst.adjBits inst.g.n).getD i.val 0 :=
    fun i ↦ hσ0 i
  refine ⟨σ, ?_, ?_⟩
  · intro i j k hij hik hjk hadj1 hadj2
    exact SimpleGraph.isPerfectElimination_iff.mp hpeo0
      (i := i.cast (Fintype.card_fin inst.g.n).symm)
      (j := j.cast (Fintype.card_fin inst.g.n).symm)
      (k := k.cast (Fintype.card_fin inst.g.n).symm)
      hij hik
      (fun h' ↦ hjk (Fin.ext (congrArg (fun x : Fin (Fintype.card (Fin inst.g.n)) ↦ x.val) h')))
      hadj1 hadj2
  · simp only [reindexedParam, reindexAdjBits_eq_adjBits inst _ σ hσ,
      reindexVWeight_eq inst _ σ hσ, reindexEWeight_eq inst _ σ hσ]
    rfl

theorem prefix_range_eq_take {n : ℕ} {consumed : List ℕ} (h : consumed <+: List.range n) :
    consumed = List.range consumed.length ∧ consumed.length ≤ n := by
  obtain ⟨t, ht⟩ := h
  have hlen : consumed.length ≤ n := by
    have := congrArg List.length ht
    simp only [List.length_append, List.length_range] at this
    omega
  refine ⟨?_, hlen⟩
  have htake : (List.range n).take consumed.length = consumed := by
    rw [← ht, List.take_left]
  rw [← htake, List.take_range, Nat.min_eq_left hlen, List.length_range]

theorem computableInPolyTime_peoOk :
    ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦
        decide ((findPEO inst.adjBits inst.g.n).length = inst.g.n))
      encWeightedGraph encBool := by
  have hord : ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦ findPEO inst.adjBits inst.g.n)
      encWeightedGraph (encList encUnary) :=
    (ComputableInPolyTime.comp' (f := fun p : List Bool × ℕ ↦ findPEO p.1 p.2)
      computableInPolyTime_findPEO
      (computableInPolyTime_adjBits.prod computableInPolyTime_gn)).of_enc_eq fun _ ↦ rfl
  exact (unary_beq ((length_list encUnary).comp hord) computableInPolyTime_gn).of_enc_eq
    fun inst ↦ by
    by_cases h : (findPEO inst.adjBits inst.g.n).length = inst.g.n
    · simp [h]
    · simp [beq_eq_false_iff_ne.mpr h, h]

private theorem computableInPolyTime_treeDP_fold :
    ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦
        (if (findPEO inst.adjBits inst.g.n).length = inst.g.n then
          List.range inst.g.n else []).foldl
          (fun st k ↦
            treeDPStep (reindexedParam inst).1.1 (reindexedParam inst).1.2
              (reindexedParam inst).2.1 (reindexedParam inst).2.2 st k)
          (([], []), []))
      encWeightedGraph encTreeDPState := by
  have hiterList : ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦
        if (findPEO inst.adjBits inst.g.n).length = inst.g.n then List.range inst.g.n else [])
      encWeightedGraph (encList encUnary) :=
    (computableInPolyTime_peoOk.ite (range.comp computableInPolyTime_gn) (const [])).of_enc_eq
      fun inst ↦ by
        by_cases h : (findPEO inst.adjBits inst.g.n).length = inst.g.n <;> simp [h]
  refine (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (encB := encTreeDPState) (encP := encTreeParam)
    (step := fun p st k ↦ treeDPStep p.1.1 p.1.2 p.2.1 p.2.2 st k)
    computableInPolyTime_reindexedParam hiterList (const (([], []), []))
    computableInPolyTime_treeDPStep
    (fun inst consumed st ↦
      if (findPEO inst.adjBits inst.g.n).length = inst.g.n then
        ∃ σ : Fin inst.g.n ≃ Fin inst.g.n,
          let inst' := reindexInstance inst σ
          IsIdentityPEO inst'.g.graph ∧
          reindexedParam inst =
            ((inst'.adjBits, inst'.g.n), (inst'.vWeightList, inst'.eWeightTable)) ∧
          TreeDPInv inst' consumed.length st
      else st = (([], []), []))
    (fun inst ↦ by
      by_cases h : (findPEO inst.adjBits inst.g.n).length = inst.g.n
      · rw [ite_eq_left h]
        obtain ⟨σ, hpeo, hpar⟩ := exists_reindexed_peo inst h
        exact ⟨σ, hpeo, hpar, treeDPInv_take (reindexInstance inst σ) hpeo 0 (Nat.zero_le _)⟩
      · rw [ite_eq_right h])
    (fun inst consumed st val hpref hinv ↦ by
      by_cases h : (findPEO inst.adjBits inst.g.n).length = inst.g.n
      · rw [ite_eq_left h] at hpref hinv ⊢
        obtain ⟨σ, hpeo, hpar, hti⟩ := hinv
        obtain ⟨hcr, hlen_le⟩ := prefix_range_eq_take hpref
        have hval : val = consumed.length := by
          have := congrArg (fun l : List ℕ ↦ l[consumed.length]?) hcr
          simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_range (show consumed.length < (consumed ++ [val]).length by simp),
            Option.some.injEq] at this
          exact this
        have hk : consumed.length < (reindexInstance inst σ).g.n := by
          simp only [List.length_append, List.length_singleton] at hlen_le
          change consumed.length < inst.g.n; omega
        refine ⟨σ, hpeo, hpar, ?_⟩
        rw [hpar, hval, List.length_append, List.length_singleton]
        exact treeDPStep_preserves (reindexInstance inst σ) hpeo hk hti
      · rw [ite_eq_right h] at hpref
        obtain ⟨t, ht⟩ := hpref
        have := congrArg List.length ht; simp at this)
    (size := fun inst ↦ 100 * ((encWeightedGraph inst).length + 1) ^ 4)
    (PolyBounded.of_forall_le 100 4 fun _ ↦ le_rfl)
    (fun inst consumed st hpref hinv ↦ by
      by_cases h : (findPEO inst.adjBits inst.g.n).length = inst.g.n
      · rw [ite_eq_left h] at hpref hinv
        obtain ⟨σ, _, _, hti⟩ := hinv
        have hlen := (prefix_range_eq_take hpref).2
        exact length_encTreeDPState_of_inv inst (reindexInstance inst σ) rfl
          (totalAbsWeight_reindex inst σ) hlen hti
      · rw [ite_eq_right h] at hinv; rw [hinv]
        simp [encList_nil]
        have : 1 ≤ ((encWeightedGraph inst).length + 1) ^ 4 :=
          Nat.one_le_pow _ _ (Nat.succ_pos _)
        omega)).1

/-- Multi-tape Turing machine polynomial-time computability of `maxWeightInducedTreeOpt`. -/
theorem computableInPolyTime_maxWeightInducedTreeOpt :
    ComputableInPolyTime maxWeightInducedTreeOpt encWeightedGraph (encOption encIntBin) := by
  have hdp0 : ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦
        ((if (findPEO inst.adjBits inst.g.n).length = inst.g.n then
          List.range inst.g.n else []).foldl
          (fun st k ↦
            treeDPStep (reindexedParam inst).1.1 (reindexedParam inst).1.2
              (reindexedParam inst).2.1 (reindexedParam inst).2.2 st k)
          (([], []), [])).1.1)
      encWeightedGraph (encList encIntBin) :=
    (fst (encList encIntBin) Cslib.encIntTable).comp'
      ((fst (encPair (encList encIntBin) Cslib.encIntTable) (encList Cslib.encIntTable)).comp'
        computableInPolyTime_treeDP_fold)
  have hmax_roots :=
    computableInPolyTime_foldl_max
      (val := fun (l : List ℤ) (r : ℕ) ↦ l.getD r 0)
      hdp0
      (computableInPolyTime_rootsList
        ((fst encBits encUnary).comp' ((fst _ _).comp' computableInPolyTime_reindexedParam))
        ((snd encBits encUnary).comp' ((fst _ _).comp' computableInPolyTime_reindexedParam)))
      (listGetDWithInput hdp0
        (unary_sub.comp' (((snd encBits encUnary).comp'
          ((fst _ _).comp' computableInPolyTime_reindexedParam)).prod (const 1))) 0)
      (listGetDWithInput (fst (encList encIntBin) encUnary) (snd (encList encIntBin) encUnary) 0)
  have hpos : ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦ decide (0 < inst.g.n)) encWeightedGraph encBool :=
    unary_lt' (const 0) computableInPolyTime_gn
  have hfinal := (bool_and' computableInPolyTime_peoOk hpos).ite
    ((optionSome encIntBin).comp' hmax_roots) (const none)
  refine hfinal.of_enc_eq fun inst ↦ congrArg (encOption encIntBin) ?_
  rw [maxWeightInducedTreeOpt_formula]
  dsimp only
  simp_rw [treeDPMax_formula, treeDP_formula]
  unfold reindexedParam
  by_cases hlen : (findPEO inst.adjBits inst.g.n).length = inst.g.n
  · by_cases hn0 : inst.g.n = 0
    · simp [hn0]
    · have hpos' : 0 < inst.g.n := Nat.pos_of_ne_zero hn0
      simp [hlen, hn0, hpos']
  · simp [hlen]

/-- **Corollary 1.5 (`cor:inducedpathchordal`, `main.tex:435-437`)**:
Finding a maximum-weight induced tree in a chordal graph with arbitrary vertex and edge weights
(expressed as its standard decision language `MaxWeightedInducedTreeChordal`) belongs to `P`. -/
theorem maxWeightedInducedTreeChordal_mem_P :
    MaxWeightedInducedTreeChordal ∈ Cslib.Complexity.P encWeightedGraph := by
  rw [Cslib.Complexity.mem_P]
  let dec : WeightedGraphInstance → Bool := fun inst ↦
    (maxWeightInducedTreeOpt inst).elim false fun M ↦ decide (inst.target ≤ M)
  refine ⟨dec, ?_, fun inst ↦ ?_⟩
  · exact optionElimWithInput computableInPolyTime_maxWeightInducedTreeOpt (const false)
      (intBin_le' (computableInPolyTime_target.comp (fst _ _)) (snd _ _))
  · have hspec := maxWeightInducedTreeOpt_spec inst
    rw [mem_maxWeightedInducedTreeChordal_iff]
    dsimp only [dec]
    cases hres : maxWeightInducedTreeOpt inst with
    | none =>
      rw [hres] at hspec
      simp only [Option.elim_none, Bool.false_eq_true, iff_false]
      rintro ⟨hch, W, hWt, _⟩
      obtain ⟨v, _⟩ := hWt.nonempty
      exact hspec ⟨hch, Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨v⟩).ne'⟩
    | some M =>
      rw [hres] at hspec
      obtain ⟨hch, _, ⟨W₀, hW₀t, hW₀w⟩, hmax⟩ := hspec
      simp only [Option.elim_some, decide_eq_true_eq]
      constructor
      · rintro ⟨_, W, hWt, hle⟩
        exact le_trans hle (hmax W hWt)
      · intro hle
        exact ⟨hch, W₀, hW₀t, hW₀w.symm ▸ hle⟩


end Papers.arxiv_2512_08554
