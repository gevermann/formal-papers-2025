module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.Partial2BPPolyTime
import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# `NP`-Hardness of BPIS, Partial `2-BP` to `oaBP`, and Partial BP Compression (Corollary 28)

This module formalizes the `NP`-hardness results in Section 1.2.3 and Section 6 of
`lipics-itcs-2025-54`:

* `threeColoringToBPIS`, `bpis_npHard`: `BipartitePermutationIndependentSet` is `NP`-hard (by
  polynomial-time reduction from `ThreeColoring`).
* **Corollary 28** (`PartialBPToOaBP`, `PartialReadKBPToOaBP`, `partialRead2BPToOaBP_npHard`,
  `partialBPToOaBP_npHard`): checking whether a partial `2`-BP over `{0, 1, *}` has an extension
  computable by an `oaBP` is `NP`-hard.
* **Corollary 5 (`NP`-hardness part)** (`PartialBPCompression`, `partialBPCompression_npHard`):
  checking whether a partial BP over `{0, 1, *}` extends to a BP of non-sink size at most `s` is
  `NP`-hard.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib (BitString)
open Cslib.BranchingPrograms Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.PartialMCSP Turing.MultiTapeTM ComputableInPolyTime

public section

/-! ### `NP`-Hardness of `(2n × 2n)`-BPIS -/

/-- Explicit polynomial-time reduction from `ThreeColoring` (`Graph`) to
`BipartitePermutationIndependentSet` (`(3m × 3m)`-BPIS, where `m = H.distinctVertices.length`). -/
@[expose] def threeColoringToBPIS (H : Graph) : BipartitePermutationGraph :=
  let V := H.distinctVertices
  let m := V.length
  let n := 3 * m
  let idx := List.range m
  let cols := List.range n
  let edges := idx.flatMap fun u =>
    idx.flatMap fun v =>
      cols.flatMap fun k =>
        cols.flatMap fun k' =>
          if (decide (u = v) && !decide (k % 3 = k' % 3)) ||
              (H.adjBool (V.getD u 0) (V.getD v 0) && decide (k % 3 = k' % 3)) then
            [((3 * u, k), (3 * v, k'))]
          else []
  (n, edges)

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  change l[i]?.getD d = l[i]
  rw [List.getElem?_eq_getElem hi]
  rfl

private theorem list_getD_mem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d ∈ l := by
  rw [list_getD_eq_getElem l d hi]
  exact List.getElem_mem hi

private def colorPermAux (m : ℕ) (c : Fin m → Fin 3) (x : Fin (3 * m)) : Fin (3 * m) :=
  ⟨3 * (x.1 / 3) + (x.1 % 3 + (c ⟨x.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩).1) % 3, by
    have hlt := Nat.div_lt_of_lt_mul (show x.1 < 3 * m by omega)
    have hmod : (x.1 % 3 + (c ⟨x.1 / 3, hlt⟩).1) % 3 < 3 := Nat.mod_lt _ (by decide)
    omega⟩

private def colorPermInvAux (m : ℕ) (c : Fin m → Fin 3) (x : Fin (3 * m)) : Fin (3 * m) :=
  ⟨3 * (x.1 / 3) + (x.1 % 3 + (3 - (c ⟨x.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩).1)) % 3, by
    have hlt := Nat.div_lt_of_lt_mul (show x.1 < 3 * m by omega)
    have hmod : (x.1 % 3 + (3 - (c ⟨x.1 / 3, hlt⟩).1)) % 3 < 3 := Nat.mod_lt _ (by decide)
    omega⟩

private def colorPerm {m : ℕ} (c : Fin m → Fin 3) : Equiv.Perm (Fin (3 * m)) where
  toFun := colorPermAux m c
  invFun := colorPermInvAux m c
  left_inv x := by
    apply Fin.ext
    dsimp [colorPermAux, colorPermInvAux]
    set u := x.1 / 3
    set r := x.1 % 3
    have hr : r < 3 := Nat.mod_lt x.1 (by decide)
    have hu : u < m := Nat.div_lt_of_lt_mul (by omega)
    set cv := (c ⟨u, hu⟩).1
    have hcv : cv < 3 := (c ⟨u, hu⟩).isLt
    have hm1 : (3 * u + (r + cv) % 3) / 3 = u := by
      have : (r + cv) % 3 < 3 := Nat.mod_lt _ (by decide)
      omega
    have hm2 : (3 * u + (r + cv) % 3) % 3 = (r + cv) % 3 := by
      have : (r + cv) % 3 < 3 := Nat.mod_lt _ (by decide)
      omega
    have hcv2 : (c ⟨(3 * u + (r + cv) % 3) / 3, Nat.div_lt_of_lt_mul (by omega)⟩).1 = cv :=
      congrArg (fun k : Fin m => (c k).1) (Fin.ext hm1)
    rw [hcv2, hm1, hm2]
    omega
  right_inv x := by
    apply Fin.ext
    dsimp [colorPermAux, colorPermInvAux]
    set u := x.1 / 3
    set r := x.1 % 3
    have hr : r < 3 := Nat.mod_lt x.1 (by decide)
    have hu : u < m := Nat.div_lt_of_lt_mul (by omega)
    set cv := (c ⟨u, hu⟩).1
    have hcv : cv < 3 := (c ⟨u, hu⟩).isLt
    have hm1 : (3 * u + (r + (3 - cv)) % 3) / 3 = u := by
      have : (r + (3 - cv)) % 3 < 3 := Nat.mod_lt _ (by decide)
      omega
    have hm2 : (3 * u + (r + (3 - cv)) % 3) % 3 = (r + (3 - cv)) % 3 := by
      have : (r + (3 - cv)) % 3 < 3 := Nat.mod_lt _ (by decide)
      omega
    have hcv2 : (c ⟨(3 * u + (r + (3 - cv)) % 3) / 3,
        Nat.div_lt_of_lt_mul (by omega)⟩).1 = cv :=
      congrArg (fun k : Fin m => (c k).1) (Fin.ext hm1)
    rw [hcv2, hm1, hm2]
    omega

private theorem colorPerm_three_mul {m : ℕ} (c : Fin m → Fin 3) (u : Fin m) :
    (colorPerm c ⟨3 * u.1, by omega⟩).1 % 3 = (c u).1 := by
  dsimp [colorPerm, colorPermAux]
  have hm1 : (3 * u.1) / 3 = u.1 := by omega
  have hm2 : (3 * u.1) % 3 = 0 := by omega
  have hc : (c ⟨(3 * u.1) / 3, Nat.div_lt_of_lt_mul (by omega)⟩).1 = (c u).1 :=
    congrArg (fun k : Fin m => (c k).1) (Fin.ext hm1)
  rw [hc, hm1, hm2]
  have hcv : (c u).1 < 3 := (c u).isLt
  omega

theorem mem_threeColoring_iff_threeColoringToBPIS (H : Graph) :
    H ∈ ThreeColoring ↔ threeColoringToBPIS H ∈ BipartitePermutationIndependentSet := by
  set V := H.distinctVertices
  set m := V.length
  rw [ThreeColoring, mem_KColoring_iff]
  constructor
  · rintro ⟨col, hcol, hadj⟩
    let c : Fin m → Fin 3 := fun u =>
      ⟨col (V.getD u.1 0), hcol _ (Graph.mem_distinctVertices.mp (list_getD_mem V 0 u.isLt))⟩
    refine ⟨colorPerm c, colorPerm c, fun e he hu₁ hu₂ hv₁ hv₂ h1 h2 => ?_⟩
    dsimp only [threeColoringToBPIS] at he
    rw [List.mem_flatMap] at he; obtain ⟨u, hu, he⟩ := he
    rw [List.mem_flatMap] at he; obtain ⟨v, hv, he⟩ := he
    rw [List.mem_flatMap] at he; obtain ⟨k, hk, he⟩ := he
    rw [List.mem_flatMap] at he; obtain ⟨k', hk', he⟩ := he
    rw [List.mem_range] at hu hv hk hk'
    split_ifs at he with hcond
    · rw [List.mem_singleton] at he
      subst he
      have hu_lt : 3 * u < 3 * H.distinctVertices.length :=
        Nat.mul_lt_mul_of_pos_left hu (by decide)
      have hv_lt : 3 * v < 3 * H.distinctVertices.length :=
        Nat.mul_lt_mul_of_pos_left hv (by decide)
      have hk1 : k = (colorPerm c ⟨3 * u, by omega⟩).1 :=
        congrArg Fin.val h1.symm
      have hk2 : k' = (colorPerm c ⟨3 * v, by omega⟩).1 :=
        congrArg Fin.val h2.symm
      rw [hk1, hk2, colorPerm_three_mul c ⟨u, hu⟩, colorPerm_three_mul c ⟨v, hv⟩] at hcond
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not] at hcond
      rcases hcond with ⟨rfl, hne⟩ | ⟨hadj', heq⟩
      · exact hne rfl
      · rw [Graph.adjBool_eq_true_iff] at hadj'
        have hu_mem := Graph.mem_distinctVertices.mp (list_getD_mem H.distinctVertices 0 hu)
        have hv_mem := Graph.mem_distinctVertices.mp (list_getD_mem H.distinctVertices 0 hv)
        exact hadj _ hu_mem _ hv_mem hadj' heq
    · simp at he
  · rintro ⟨π₁, π₂, hSat⟩
    refine ⟨fun x => if hx : x ∈ V then
        (π₁ ⟨3 * V.idxOf x, by
          have := List.idxOf_lt_length_of_mem hx
          change 3 * V.idxOf x < 3 * m; omega⟩).1 % 3
      else 0, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · have hxV : x ∈ V := Graph.mem_distinctVertices.mpr hx
      simp only [hxV, ↓reduceDIte]
      exact Nat.mod_lt _ (by decide)
    · have hxV : x ∈ V := Graph.mem_distinctVertices.mpr hx
      have hyV : y ∈ V := Graph.mem_distinctVertices.mpr hy
      simp only [hxV, hyV, ↓reduceDIte]
      set u := V.idxOf x
      set v := V.idxOf y
      have hu : u < m := List.idxOf_lt_length_of_mem hxV
      have hv : v < m := List.idxOf_lt_length_of_mem hyV
      have hVu : V.getD u 0 = x := by
        rw [list_getD_eq_getElem _ _ hu, List.getElem_idxOf hu]
      have hVv : V.getD v 0 = y := by
        rw [list_getD_eq_getElem _ _ hv, List.getElem_idxOf hv]
      have hadjB : H.adjBool (H.distinctVertices.getD u 0) (H.distinctVertices.getD v 0) =
        true := by
        change H.adjBool (V.getD u 0) (V.getD v 0) = true
        rw [hVu, hVv, Graph.adjBool_eq_true_iff]; exact hxy
      have hu_lt : 3 * u < (threeColoringToBPIS H).1 := by
        dsimp [threeColoringToBPIS]; change 3 * u < 3 * m; omega
      have hv_lt : 3 * v < (threeColoringToBPIS H).1 := by
        dsimp [threeColoringToBPIS]; change 3 * v < 3 * m; omega
      let k₁ := π₁ ⟨3 * u, hu_lt⟩
      let k₂ := π₂ ⟨3 * v, hv_lt⟩
      let k₁v := π₁ ⟨3 * v, hv_lt⟩
      have hagree : k₁v.1 % 3 = k₂.1 % 3 := by
        by_contra hne
        have he_mem : ((3 * v, k₁v.1), (3 * v, k₂.1)) ∈ (threeColoringToBPIS H).2 := by
          dsimp only [threeColoringToBPIS]
          rw [List.mem_flatMap]; refine ⟨v, List.mem_range.mpr hv, ?_⟩
          rw [List.mem_flatMap]; refine ⟨v, List.mem_range.mpr hv, ?_⟩
          rw [List.mem_flatMap]; refine ⟨k₁v.1, List.mem_range.mpr k₁v.isLt, ?_⟩
          rw [List.mem_flatMap]; refine ⟨k₂.1, List.mem_range.mpr k₂.isLt, ?_⟩
          have h1 : decide (v = v) = true := decide_eq_true rfl
          have h2 : decide (k₁v.1 % 3 = k₂.1 % 3) = false := decide_eq_false hne
          have hcond : ((decide (v = v) && !decide (k₁v.1 % 3 = k₂.1 % 3)) ||
              (H.adjBool (H.distinctVertices.getD v 0) (H.distinctVertices.getD v 0) &&
                decide (k₁v.1 % 3 = k₂.1 % 3))) = true := by
            rw [h1, h2]; rfl
          split_ifs
          exact List.mem_singleton.mpr rfl
        exact hSat _ he_mem hv_lt k₁v.isLt hv_lt k₂.isLt (Fin.ext rfl) (Fin.ext rfl)
      intro hsame
      have hsame' : k₁.1 % 3 = k₁v.1 % 3 := hsame
      have hk12 : k₁.1 % 3 = k₂.1 % 3 := hsame'.trans hagree
      have he_mem : ((3 * u, k₁.1), (3 * v, k₂.1)) ∈ (threeColoringToBPIS H).2 := by
        dsimp only [threeColoringToBPIS]
        rw [List.mem_flatMap]; refine ⟨u, List.mem_range.mpr hu, ?_⟩
        rw [List.mem_flatMap]; refine ⟨v, List.mem_range.mpr hv, ?_⟩
        rw [List.mem_flatMap]; refine ⟨k₁.1, List.mem_range.mpr k₁.isLt, ?_⟩
        rw [List.mem_flatMap]; refine ⟨k₂.1, List.mem_range.mpr k₂.isLt, ?_⟩
        have h2 : decide (k₁.1 % 3 = k₂.1 % 3) = true := decide_eq_true hk12
        have hcond : ((decide (u = v) && !decide (k₁.1 % 3 = k₂.1 % 3)) ||
            (H.adjBool (H.distinctVertices.getD u 0) (H.distinctVertices.getD v 0) &&
              decide (k₁.1 % 3 = k₂.1 % 3))) = true := by
          rw [hadjB, h2]; simp
        split_ifs
        exact List.mem_singleton.mpr rfl
      exact hSat _ he_mem hu_lt k₁.isLt hv_lt k₂.isLt (Fin.ext rfl) (Fin.ext rfl)

private def tcBPISCell (H : Graph) (V : List ℕ) (u v k k' : ℕ) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  if (decide (u = v) && !decide (k % 3 = k' % 3)) ||
      (H.adjBool (V.getD u 0) (V.getD v 0) && decide (k % 3 = k' % 3)) then
    [((3 * u, k), (3 * v, k'))]
  else []

private theorem poly_tcBPISCell_comp {γ : Type} {encIn : γ ↪ List Bool}
    {H : γ → Graph} {V : γ → List ℕ} {u v k k' : γ → ℕ}
    (hH : ComputableInPolyTime H encIn encGraph)
    (hV : ComputableInPolyTime V encIn (encList encNat))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hk' : ComputableInPolyTime k' encIn encUnary) :
    ComputableInPolyTime (fun x => tcBPISCell (H x) (V x) (u x) (v x) (k x) (k' x))
      encIn (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) := by
  have hmodEq := (hk.unary_mod' (const 3)).decide_eq' (hk'.unary_mod' (const 3))
  have hadj := Graph.computableInPolyTime_adjBool_comp hH
    (listGetDWithInput hV hu 0) (listGetDWithInput hV hv 0)
  have hcond := ((hu.decide_eq' hv).bool_and' (bool_not.comp hmodEq)).bool_or'
    (hadj.bool_and' hmodEq)
  have hpair := (((const 3).unary_mul' hu).prod hk).prod (((const 3).unary_mul' hv).prod hk')
  have hsingle := (cons (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))).comp
    (hpair.prod (const []))
  exact (hcond.ite' hsingle (const [])).of_enc_eq fun _ => rfl

theorem computableInPolyTime_threeColoringToBPIS :
    ComputableInPolyTime threeColoringToBPIS encGraph encBipartitePermutationGraph := by
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hm : ComputableInPolyTime (fun p : Graph × List ℕ => p.2.length)
      (encPair encGraph (encList encNat)) encUnary :=
    (length_list encNat).comp (snd encGraph (encList encNat))
  have h3m : ComputableInPolyTime (fun p : Graph × List ℕ => 3 * p.2.length)
      (encPair encGraph (encList encNat)) encUnary :=
    (const 3).unary_mul' hm
  have hloop4 : ComputableInPolyTime
      (fun q : ((((Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        tcBPISCell q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary)
        encUnary) encUnary)
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) :=
    poly_tcBPISCell_comp
      ((fst encGraph (encList encNat)).comp
        ((fst _ encUnary).comp ((fst _ encUnary).comp ((fst _ encUnary).comp (fst _ encUnary)))))
      ((snd encGraph (encList encNat)).comp
        ((fst _ encUnary).comp ((fst _ encUnary).comp ((fst _ encUnary).comp (fst _ encUnary)))))
      ((snd _ encUnary).comp ((fst _ encUnary).comp ((fst _ encUnary).comp (fst _ encUnary))))
      ((snd _ encUnary).comp ((fst _ encUnary).comp (fst _ encUnary)))
      ((snd _ encUnary).comp (fst _ encUnary))
      (snd _ encUnary)
  have hloop3 : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ =>
        (List.range (3 * q.1.1.1.2.length)).flatMap fun k' =>
          tcBPISCell q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2 k')
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary) encUnary)
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) :=
    flatMapWithInput (unary_range' (h3m.comp ((fst _ encUnary).comp ((fst _ encUnary).comp
      (fst _ encUnary))))) hloop4
  have hloop2 : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
        (List.range (3 * q.1.1.2.length)).flatMap fun k =>
          (List.range (3 * q.1.1.2.length)).flatMap fun k' =>
            tcBPISCell q.1.1.1 q.1.1.2 q.1.2 q.2 k k')
      (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary)
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) :=
    flatMapWithInput (unary_range' (h3m.comp ((fst _ encUnary).comp (fst _ encUnary)))) hloop3
  have hloop1 : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ =>
        (List.range q.1.2.length).flatMap fun v =>
          (List.range (3 * q.1.2.length)).flatMap fun k =>
            (List.range (3 * q.1.2.length)).flatMap fun k' =>
              tcBPISCell q.1.1 q.1.2 q.2 v k k')
      (encPair (encPair encGraph (encList encNat)) encUnary)
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) :=
    flatMapWithInput (unary_range' (hm.comp (fst _ encUnary))) hloop2
  have hloop0 : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        (List.range p.2.length).flatMap fun u =>
          (List.range p.2.length).flatMap fun v =>
            (List.range (3 * p.2.length)).flatMap fun k =>
              (List.range (3 * p.2.length)).flatMap fun k' =>
                tcBPISCell p.1 p.2 u v k k')
      (encPair encGraph (encList encNat))
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) :=
    flatMapWithInput (unary_range' hm) hloop1
  have hres := (h3m.prod hloop0).comp (id'.prod hV)
  exact hres.of_enc_eq fun _ => rfl

theorem polyTimeReducible_threeColoring_bpis :
    PolyTimeReducible encGraph encBipartitePermutationGraph
      ThreeColoring BipartitePermutationIndependentSet :=
  ⟨threeColoringToBPIS, computableInPolyTime_threeColoringToBPIS,
    mem_threeColoring_iff_threeColoringToBPIS⟩

/-- `(2n × 2n)`-BPIS is `NP`-hard. -/
theorem bpis_npHard :
    NPHard encBipartitePermutationGraph BipartitePermutationIndependentSet :=
  ThreeColoring_npHard.trans polyTimeReducible_threeColoring_bpis

/-! ### Corollary 28: Partial `2-BP` Extension to an `oaBP` Is `NP`-Hard -/

/-- Partial branching program compression (`(arity, B, s)`): whether some total Boolean
function `f` agreeing with partial branching program `B` can be computed by a total BP of
non-sink size at most `s`. -/
@[expose] def PartialBPCompression : Set PartialBPCompressionInstance :=
  {x | ∃ B : BranchingProgram (Fin x.arity) Bool,
    nonSinkSize B ≤ x.threshold ∧ x.program.AgreesWith B.eval}

theorem mem_partialBPCompression_iff (x : PartialBPCompressionInstance) :
    x ∈ PartialBPCompression ↔
      ∃ B : BranchingProgram (Fin x.arity) Bool,
        nonSinkSize B ≤ x.threshold ∧ x.program.AgreesWith B.eval :=
  Iff.rfl

/-- Whether `x.threshold = x.arity` and some extension of `x.program` is computable by an oaBP. -/
@[expose] def PartialBPToOaBP : Set PartialBPCompressionInstance :=
  {x | x.threshold = x.arity ∧
    ∃ B : BranchingProgram (Fin x.arity) Bool, IsOnceAppearance B ∧ x.program.AgreesWith B.eval}

/-- Restriction of `PartialBPToOaBP` to read-`k` partial branching programs. -/
@[expose] def PartialReadKBPToOaBP (k : ℕ) : Set PartialBPCompressionInstance :=
  {x | x.program.IsReadK k ∧ x ∈ PartialBPToOaBP}

theorem nodesStepLt_ofFn {ι α : Type*} :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → BranchingProgram.Step ι α (Fin k))
      (k : ℕ) (hk : k < n),
      nodesStepLt (BranchingProgram.Nodes.ofFn f) ⟨k, hk⟩ = f k hk
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, k, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · change nodesStepLt (.node (.ofFn fun k hk => f k (Nat.lt_succ_of_lt hk)) _)
        (Fin.castSucc ⟨k, hlt⟩) = f k hk
      rw [nodesStepLt_node_castSucc]
      exact nodesStepLt_ofFn (fun k hk => f k (Nat.lt_succ_of_lt hk)) k hlt
    · change nodesStepLt (.node (.ofFn fun k hk => f k (Nat.lt_succ_of_lt hk)) _)
        (Fin.last k) = f k _
      rw [nodesStepLt_node_last]

/-- Step function for the 1-variable identity branching program `id1BP`. -/
@[expose] def id1StepFn (k : ℕ) (hk : k < 3) : BranchingProgram.Step (Fin 1) Bool (Fin k) :=
  match k, hk with
  | 0, _ => .sink false
  | 1, _ => .sink true
  | _ + 2, _ => .branch 0 fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- Step function for the 2-variable `XOR₂` decision-tree branching program `xor2BP`. -/
@[expose] def xor2StepFn (k : ℕ) (hk : k < 5) : BranchingProgram.Step (Fin 2) Bool (Fin k) :=
  match k, hk with
  | 0, _ => .sink false
  | 1, _ => .sink true
  | 2, _ => .branch 1 fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
  | 3, _ => .branch 1 fun b => if b then ⟨0, by omega⟩ else ⟨1, by omega⟩
  | _ + 4, _ => .branch 0 fun b => if b then ⟨3, by omega⟩ else ⟨2, by omega⟩

/-- The 1-variable identity BP (`nonSinkSize = 1`, `IsOnceAppearance`, `IsReadK 1`). -/
@[expose] def id1BP : BranchingProgram (Fin 1) Bool :=
  { nodes := BranchingProgram.Nodes.ofFn id1StepFn
    start := ⟨2, by omega⟩ }

/-- The 2-variable `XOR₂` decision-tree BP (`nonSinkSize = 3`, `IsReadK 1`). -/
@[expose] def xor2BP : BranchingProgram (Fin 2) Bool :=
  { nodes := BranchingProgram.Nodes.ofFn xor2StepFn
    start := ⟨4, by omega⟩ }

theorem id1BP_eval (x : BitString 1) : id1BP.eval x = x 0 := by
  dsimp only [BranchingProgram.eval, id1BP]
  rw [BranchingProgram.Nodes.eval_ofFn_branch x id1StepFn 2 (by omega) rfl]
  cases hx0 : x 0
  · exact BranchingProgram.Nodes.eval_ofFn_sink x id1StepFn 0 (by omega) rfl
  · exact BranchingProgram.Nodes.eval_ofFn_sink x id1StepFn 1 (by omega) rfl

theorem xor2BP_eval (x : BitString 2) : xor2BP.eval x = xor (x 0) (x 1) := by
  dsimp only [BranchingProgram.eval, xor2BP]
  rw [BranchingProgram.Nodes.eval_ofFn_branch x xor2StepFn 4 (by omega) rfl]
  cases hx0 : x 0
  · rw [show (Fin.castLE (Nat.le_of_lt (by omega : 4 < 5)) (if false = true then (⟨3, by omega⟩ :
        Fin 4) else ⟨2, by omega⟩)) = ⟨2, by omega⟩ from Fin.ext rfl,
      BranchingProgram.Nodes.eval_ofFn_branch x xor2StepFn 2 (by omega) rfl]
    cases hx1 : x 1
    · rw [show (Fin.castLE (Nat.le_of_lt (by omega : 2 < 5)) (if false = true then
          (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩)) = ⟨0, by omega⟩ from Fin.ext rfl]
      exact BranchingProgram.Nodes.eval_ofFn_sink x xor2StepFn 0 (by omega) rfl
    · rw [show (Fin.castLE (Nat.le_of_lt (by omega : 2 < 5)) (if true = true then
          (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩)) = ⟨1, by omega⟩ from Fin.ext rfl]
      exact BranchingProgram.Nodes.eval_ofFn_sink x xor2StepFn 1 (by omega) rfl
  · rw [show (Fin.castLE (Nat.le_of_lt (by omega : 4 < 5)) (if true = true then (⟨3, by omega⟩ :
        Fin 4) else ⟨2, by omega⟩)) = ⟨3, by omega⟩ from Fin.ext rfl,
      BranchingProgram.Nodes.eval_ofFn_branch x xor2StepFn 3 (by omega) rfl]
    cases hx1 : x 1
    · rw [show (Fin.castLE (Nat.le_of_lt (by omega : 3 < 5)) (if false = true then
          (⟨0, by omega⟩ : Fin 3) else ⟨1, by omega⟩)) = ⟨1, by omega⟩ from Fin.ext rfl]
      exact BranchingProgram.Nodes.eval_ofFn_sink x xor2StepFn 1 (by omega) rfl
    · rw [show (Fin.castLE (Nat.le_of_lt (by omega : 3 < 5)) (if true = true then
          (⟨0, by omega⟩ : Fin 3) else ⟨1, by omega⟩)) = ⟨0, by omega⟩ from Fin.ext rfl]
      exact BranchingProgram.Nodes.eval_ofFn_sink x xor2StepFn 0 (by omega) rfl

theorem id1BP_isOnceAppearance : IsOnceAppearance id1BP := by
  rintro ⟨u, huLt⟩ ⟨v, hvLt⟩ i ⟨nu, hu⟩ ⟨nv, hv⟩
  have hu3 : u < 3 := huLt
  have hv3 : v < 3 := hvLt
  have hu' : nodesStepLt (BranchingProgram.Nodes.ofFn id1StepFn) ⟨u, hu3⟩ = .branch i nu := hu
  have hv' : nodesStepLt (BranchingProgram.Nodes.ofFn id1StepFn) ⟨v, hv3⟩ = .branch i nv := hv
  rw [nodesStepLt_ofFn] at hu' hv'
  rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl
  · cases hu'
  · cases hu'
  · rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
    · cases hv'
    · cases hv'
    · rfl

theorem id1BP_isReadK1 : IsReadK 1 id1BP := by
  intro r hr i
  cases hr with
  | sink v _ hs =>
    dsimp only [id1BP] at hs
    rw [nodesStepLt_ofFn] at hs
    cases hs
  | branch v j next a r1 hs hnext =>
    dsimp only [id1BP] at hs
    rw [nodesStepLt_ofFn] at hs
    cases hs
    cases hnext with
    | sink _ _ _ => fin_cases i; simp
    | branch w _ _ _ _ hs1 _ =>
      dsimp only [id1BP] at hs1
      rw [nodesStepLt_ofFn] at hs1
      cases a <;> cases hs1

theorem xor2BP_isReadK1 : IsReadK 1 xor2BP := by
  intro r hr i
  cases hr with
  | sink v _ hs =>
    dsimp only [xor2BP] at hs
    rw [nodesStepLt_ofFn] at hs
    cases hs
  | branch v j next a r1 hs hnext =>
    dsimp only [xor2BP] at hs
    rw [nodesStepLt_ofFn] at hs
    cases hs
    cases hnext with
    | sink _ _ hs1 =>
      dsimp only [xor2BP] at hs1
      rw [nodesStepLt_ofFn] at hs1
      cases a <;> cases hs1
    | branch _ j1 next1 a1 r2 hs1 hnext1 =>
      have hj1 : j1 = 1 := by
        dsimp only [xor2BP] at hs1
        rw [nodesStepLt_ofFn] at hs1
        cases a <;> cases hs1 <;> rfl
      subst hj1
      have hv01 : (next1 a1).1 < 2 := by
        cases a
        · exact (next1 a1).isLt
        · have hs1' : nodesStepLt (BranchingProgram.Nodes.ofFn xor2StepFn) ⟨3, by decide⟩ =
              .branch 1 next1 := hs1
          rw [nodesStepLt_ofFn] at hs1'
          have hval := congrArg
            (fun s => match s with | .sink _ => 0 | .branch _ f => (f a1).1) hs1'
          dsimp only [xor2StepFn] at hval
          cases a1 <;> simp at hval <;> omega
      cases hnext1 with
      | sink _ _ _ =>
        simp only [List.count_cons, List.count_nil, Nat.zero_add]
        fin_cases i <;> simp
      | branch _ _ _ _ _ hs2 _ =>
        have hnot : ∀ {u : Fin xor2BP.size}, u.1 < 2 →
            isQueryStep (nodesStepLt xor2BP.nodes u) = false := by
          intro ⟨u, hu⟩ hu2
          dsimp only at hu2
          rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
          · change isQueryStep (nodesStepLt (BranchingProgram.Nodes.ofFn xor2StepFn)
              ⟨0, by decide⟩) = false
            rw [nodesStepLt_ofFn]; rfl
          · change isQueryStep (nodesStepLt (BranchingProgram.Nodes.ofFn xor2StepFn)
              ⟨1, by decide⟩) = false
            rw [nodesStepLt_ofFn]; rfl
        have hq := hnot (u := Fin.castLE (Nat.le_of_lt (Fin.isLt _)) (next1 a1))
          (by rw [Fin.val_castLE]; exact hv01)
        rw [hs2] at hq
        simp at hq

theorem IsReadK.mono {ι : Type*} [DecidableEq ι] {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    {P : PartialBP ι} (hp : P.IsReadK k₁) : P.IsReadK k₂ :=
  fun r hr i => (hp r hr i).trans h

theorem isReadK_mono {ι α : Type*} [DecidableEq ι] {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    {P : BranchingProgram ι α} (hp : IsReadK k₁ P) : IsReadK k₂ P :=
  fun r hr i => (hp r hr i).trans h

/-- Canonical `YES` partial `2`-BP instance (`id1BP`). -/
@[expose] def yesRead2Inst : PartialBPCompressionInstance :=
  ⟨1, PartialBP.ofTotal id1BP, 1⟩

/-- Canonical `NO` partial `2`-BP instance (`xor2BP` with threshold `2`). -/
@[expose] def noRead2Inst : PartialBPCompressionInstance :=
  ⟨2, PartialBP.ofTotal xor2BP, 2⟩

/-- Total polynomial-time reduction from `(2n × 2n)`-BPIS to partial `2-BP` compression / oaBP
extension (Corollary 28). -/
@[expose] def partial2BPReduction (G : BipartitePermutationGraph) :
    PartialBPCompressionInstance :=
  if G.1 < 2 then
    if decideSmallBPIS' G then yesRead2Inst else noRead2Inst
  else
    ilangoPartialInstance G

theorem isReadK_partial2BPReduction (G : BipartitePermutationGraph) :
    (partial2BPReduction G).program.IsReadK 2 := by
  by_cases hG : G.1 < 2
  · cases hsmall : decideSmallBPIS' G
    · have heq : partial2BPReduction G = noRead2Inst := by
        simp [partial2BPReduction, hG, hsmall]
      rw [heq]; dsimp only [noRead2Inst]
      exact (PartialBP.isReadK_ofTotal_iff 2 xor2BP).mpr (isReadK_mono (by decide) xor2BP_isReadK1)
    · have heq : partial2BPReduction G = yesRead2Inst := by
        simp [partial2BPReduction, hG, hsmall]
      rw [heq]; dsimp only [yesRead2Inst]
      exact (PartialBP.isReadK_ofTotal_iff 2 id1BP).mpr (isReadK_mono (by decide) id1BP_isReadK1)
  · have hn : 1 ≤ G.1 := by omega
    have heq : partial2BPReduction G = ilangoPartialInstance G := by
      unfold partial2BPReduction
      exact ite_eq_right hG
    rw [heq]
    rw [ilangoPartialInstance_of_le hn]
    exact isReadK_ilangoPartialBP G hn

private theorem yesRead2Inst_mem : yesRead2Inst ∈ PartialBPToOaBP :=
  ⟨rfl, id1BP, id1BP_isOnceAppearance, (PartialBP.agreesWith_ofTotal_iff id1BP _).mpr rfl⟩

private theorem noRead2Inst_notMem_compression :
    noRead2Inst ∉ PartialBPCompression := by
  rintro ⟨B, hle, hAg⟩
  dsimp only [noRead2Inst] at hAg hle
  rw [PartialBP.agreesWith_ofTotal_iff] at hAg
  have hx : B.eval = fun x : BitString 2 => xor (x 0) (x 1) :=
    hAg.trans (funext xor2BP_eval)
  have htriv : trivialNoBPInstance.AgreesWith B.eval := by
    intro (w : BitString 2) b hw
    change trivialNoBPInstance.table (BitString.equivFin 2 w) = some b at hw
    rw [congrFun hx w]
    have hw_eq : w = (BitString.equivFin 2).symm (BitString.equivFin 2 w) := by simp
    generalize hk : BitString.equivFin 2 w = k at hw hw_eq
    have hw' : w = fun j => ((BitString.equivFin 2).symm k) j := by rw [hw_eq]
    rw [hw']
    rw [trivialNoBPInstance_table] at hw
    fin_cases k <;> cases hw <;> decide
  exact trivialNoBPInstance_notMem collapsesToOaBP_bp ⟨B.eval, htriv, B, hle, rfl⟩

private theorem noRead2Inst_notMem_oaBP : noRead2Inst ∉ PartialBPToOaBP := by
  rintro ⟨_, B, hoa, hAg⟩
  exact noRead2Inst_notMem_compression ⟨B, nonSinkSize_le_of_isOnceAppearance B hoa, hAg⟩

theorem mem_bpis_iff_partial2BPReduction_oaBP (G : BipartitePermutationGraph) :
    G ∈ BipartitePermutationIndependentSet ↔ partial2BPReduction G ∈ PartialBPToOaBP := by
  unfold partial2BPReduction
  split_ifs with hG hsmall
  · exact iff_of_true ((decideSmallBPIS'_eq_true_iff hG).mp hsmall) yesRead2Inst_mem
  · have hno : G ∉ BipartitePermutationIndependentSet :=
      fun hm => hsmall ((decideSmallBPIS'_eq_true_iff hG).mpr hm)
    exact iff_of_false hno noRead2Inst_notMem_oaBP
  · have hn : 1 ≤ G.1 := by omega
    have hn2 : 2 ≤ G.1 := by omega
    rw [ilangoPartialInstance_of_le hn]
    simp only [PartialBPToOaBP, Set.mem_ofPred_eq, true_and]
    rw [theorem11_bpis_iff_oaBP hn2]
    refine exists_congr fun B => and_congr_right fun _ => ?_
    rw [PartialBP.agreesWith_iff, eval_ilangoPartialBP G hn]

theorem mem_bpis_iff_partial2BPReduction_compression (G : BipartitePermutationGraph) :
    G ∈ BipartitePermutationIndependentSet ↔
      partial2BPReduction G ∈ PartialBPCompression := by
  unfold partial2BPReduction
  split_ifs with hG hsmall
  · refine iff_of_true ?_ ⟨id1BP, by decide,
        (PartialBP.agreesWith_ofTotal_iff id1BP _).mpr rfl⟩
    exact (mem_bpis_iff_partial2BPReduction_oaBP G).mpr (by simp [partial2BPReduction, hG, hsmall,
      yesRead2Inst_mem])
  · exact iff_of_false (mt (mem_bpis_iff_partial2BPReduction_oaBP G).mp
      (by simp [partial2BPReduction, hG, hsmall, noRead2Inst_notMem_oaBP]))
      noRead2Inst_notMem_compression
  · have hn : 1 ≤ G.1 := by omega
    have hn2 : 2 ≤ G.1 := by omega
    rw [ilangoPartialInstance_of_le hn]
    simp only [PartialBPCompression, Set.mem_ofPred_eq]
    rw [theorem11_bpis_iff_bp_le hn2]
    refine exists_congr fun B => and_congr_right fun _ => ?_
    rw [PartialBP.agreesWith_iff, eval_ilangoPartialBP G hn]

theorem computableInPolyTime_partial2BPReduction :
    ComputableInPolyTime partial2BPReduction encBipartitePermutationGraph
      encPartialBPInstance := by
  have hlt2 : ComputableInPolyTime (fun G : BipartitePermutationGraph => decide (G.1 < 2))
      encBipartitePermutationGraph encBool := by
    unfold BipartitePermutationGraph encBipartitePermutationGraph
    fun_prop
  have hsmall : ComputableInPolyTime decideSmallBPIS' encBipartitePermutationGraph encBool := by
    rw [show decideSmallBPIS' = fun G => if G.1 == 0 then true else
      !(G.2.any fun e => e.1.1 == 0 && e.1.2 == 0 && e.2.1 == 0 && e.2.2 == 0) from
        funext decideSmallBPIS'_def]
    unfold BipartitePermutationGraph encBipartitePermutationGraph
    refine ite' (encC := encBool) (by fun_prop) (by fun_prop) (by fun_prop)
  refine (ite' hlt2 (ite' hsmall (const yesRead2Inst) (const noRead2Inst))
    computableInPolyTime_ilangoPartialInstance).of_enc_eq fun G => ?_
  unfold partial2BPReduction
  simp

/-- **Corollary 28** (explicit read-`2` predicate): checking whether any extension of a partial
function expressed by a `2`-BP over `{0, 1, *}` can be computed by an oaBP is `NP`-hard. -/
theorem partialRead2BPToOaBP_npHard :
    NPHard encPartialBPInstance (PartialReadKBPToOaBP 2) :=
  bpis_npHard.trans ⟨partial2BPReduction, computableInPolyTime_partial2BPReduction, fun G => by
    rw [PartialReadKBPToOaBP, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨isReadK_partial2BPReduction G,
      (mem_bpis_iff_partial2BPReduction_oaBP G).mp h⟩,
      fun h => (mem_bpis_iff_partial2BPReduction_oaBP G).mpr h.2⟩⟩

/-- **Corollary 28** (general partial BP to oaBP): checking whether a partial BP extends to an oaBP
is `NP`-hard. -/
theorem partialBPToOaBP_npHard : NPHard encPartialBPInstance PartialBPToOaBP :=
  bpis_npHard.trans ⟨partial2BPReduction, computableInPolyTime_partial2BPReduction,
    mem_bpis_iff_partial2BPReduction_oaBP⟩

/-- **Corollary 5 (`NP`-hardness part)**: checking whether a partial BP over `{0, 1, *}` extends to
a BP of non-sink size at most `s` is `NP`-hard. -/
theorem partialBPCompression_npHard : NPHard encPartialBPInstance PartialBPCompression :=
  bpis_npHard.trans ⟨partial2BPReduction, computableInPolyTime_partial2BPReduction,
    mem_bpis_iff_partial2BPReduction_compression⟩

end

end Papers.lipics_itcs_2025_54
