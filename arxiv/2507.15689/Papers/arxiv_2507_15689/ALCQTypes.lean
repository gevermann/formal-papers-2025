module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Christoph Jung, Jędrzej Kołodziejski,
   Frank Wolter, "Computation of Interpolants for Description Logic Concepts in Hard Cases",
   arXiv:2507.15689, https://arxiv.org/abs/2507.15689. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15689.ALCQQuery
public import Papers.arxiv_2507_15689.ALCQReach
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Executable ALCQ Type Elimination and Satisfiability Decision Procedure

This module implements a unified bitmask- and vector-reachability-based executable ALCQ type
elimination engine (`alcqTypeElimExec`) and ALCQ concept satisfiability oracle (`alcqSatExec`),
and proves exact soundness and completeness against `IsRealizableTypeALCQ` and `SatisfiableALCQ`.

## Main definitions

* `Papers.arxiv_2507_15689.RawALCQInst`, `Papers.arxiv_2507_15689.encRawALCQInst`: raw token
  representation `(cis, (C₁, C₂))` of an ALCQ subconcept-closure instance.
* `Papers.arxiv_2507_15689.subListGen`, `Papers.arxiv_2507_15689.allRolesGen`,
  `Papers.arxiv_2507_15689.reqsForRole`: executable subconcept closure and per-role cardinality
  requirements.
* `Papers.arxiv_2507_15689.reachVectors`: capped-sum reachability closure certifying ALCQ
  witnessing functions without mixed-radix arithmetic.
* `Papers.arxiv_2507_15689.alcqTypeElimExec`, `Papers.arxiv_2507_15689.alcqSatExec`: executable
  ALCQ type elimination and concept satisfiability checker.
* `Papers.arxiv_2507_15689.decodeTypeGen`, `Papers.arxiv_2507_15689.encodeTypeGen`: bijection
  between bitmasks `< 2 ^ |sub|` and subsets of `alcqSub O C₁ C₂`.

## Main results

* `Papers.arxiv_2507_15689.mem_alcqTypeElimExec_iff_realizable`: exact characterization of
  realizable ALCQ types via `alcqTypeElimExec`.
* `Papers.arxiv_2507_15689.alcqSatExec_eq_true_iff`: exact decision procedure for
  `SatisfiableALCQ O C` on padded inputs.
-/

public section

namespace Papers.arxiv_2507_15689

open Turing.MultiTapeTM

universe u

/-! ### Executable ALCQ Type Elimination and Satisfiability -/

/-- Raw token representation `(cis, (C₁, C₂))` of an ALCQ ontology and two concepts. -/
abbrev RawALCQInst : Type :=
  List (List ConceptToken × List ConceptToken) × (List ConceptToken × List ConceptToken)

/-- Canonical binary encoding of `RawALCQInst`. -/
abbrev encRawALCQInst : RawALCQInst ↪ List Bool :=
  encPair
    (encList (encPair (encList encToken) (encList encToken)))
    (encPair (encList encToken) (encList encToken))

/-- Raw subconcepts (as deduplicated prefix token lists) for `(cis, C₁, C₂)`. -/
def rawSubListGen (inst : RawALCQInst) : List (List ConceptToken) :=
  dedupList
    (rawSubTokens inst.2.1 ++ rawSubTokens inst.2.2 ++
      inst.1.flatMap (fun p => rawSubTokens p.1 ++ rawSubTokens p.2))

/-- Definitional unfolding of `rawSubListGen`. -/
theorem rawSubListGen_eq (inst : RawALCQInst) :
    rawSubListGen inst = dedupList
      (rawSubTokens inst.2.1 ++ rawSubTokens inst.2.2 ++
        inst.1.flatMap (fun p => rawSubTokens p.1 ++ rawSubTokens p.2)) := by
  rfl

/-- Negation-closed subconcept list `sub(O, C₁, C₂)` as deduplicated prefix token lists. -/
def subListGen (inst : RawALCQInst) : List (List ConceptToken) :=
  let r := rawSubListGen inst
  dedupList (r ++ r.map dotNegTokens)

/-- Definitional unfolding of `subListGen`. -/
theorem subListGen_eq (inst : RawALCQInst) :
    subListGen inst = dedupList (rawSubListGen inst ++ (rawSubListGen inst).map dotNegTokens) := by
  rfl

/-- All role names occurring in qualified number restrictions of `sub`. -/
def allRolesGen (sub : List (List ConceptToken)) : List ℕ :=
  dedupList (sub.flatMap fun w =>
    if (w.headD (0, 0, 0)).1 == 4 then [(w.headD (0, 0, 0)).2.2] else [])

/-- Definitional unfolding of `allRolesGen`. -/
theorem allRolesGen_eq (sub : List (List ConceptToken)) :
    allRolesGen sub = dedupList (sub.flatMap fun w =>
      if (w.headD (0, 0, 0)).1 == 4 then [(w.headD (0, 0, 0)).2.2] else []) := by
  rfl

/-- Executable local consistency check for a bitmask `mask` over `sub`. -/
def isLocConsGen (cis : List (List ConceptToken × List ConceptToken))
    (rawSub sub : List (List ConceptToken)) (mask : ℕ) : Bool :=
  let topOk :=
    if rawSub.contains [(0, 0, 0)] then mask.testBit (sub.idxOf [(0, 0, 0)]) else true
  let dotOk := rawSub.all fun w =>
    mask.testBit (sub.idxOf (dotNegTokens w)) == !(mask.testBit (sub.idxOf w))
  let andOk := rawSub.all fun w1 => rawSub.all fun w2 =>
    let conj := (3, 0, 0) :: (w1 ++ w2)
    if rawSub.contains conj then
      mask.testBit (sub.idxOf conj) == (mask.testBit (sub.idxOf w1) && mask.testBit (sub.idxOf w2))
    else true
  let ciOk := cis.all fun p =>
    !(mask.testBit (sub.idxOf p.1)) || mask.testBit (sub.idxOf p.2)
  topOk && dotOk && andOk && ciOk

/-- Definitional unfolding of `isLocConsGen`. -/
theorem isLocConsGen_eq (cis : List (List ConceptToken × List ConceptToken))
    (rawSub sub : List (List ConceptToken)) (mask : ℕ) :
    isLocConsGen cis rawSub sub mask =
      ((if rawSub.contains [(0, 0, 0)] then mask.testBit (sub.idxOf [(0, 0, 0)]) else true) &&
        (rawSub.all fun w =>
          mask.testBit (sub.idxOf (dotNegTokens w)) == !(mask.testBit (sub.idxOf w))) &&
        (rawSub.all fun w1 => rawSub.all fun w2 =>
          let conj := (3, 0, 0) :: (w1 ++ w2)
          if rawSub.contains conj then
            mask.testBit (sub.idxOf conj) ==
              (mask.testBit (sub.idxOf w1) && mask.testBit (sub.idxOf w2))
          else true) &&
        (cis.all fun p =>
          !(mask.testBit (sub.idxOf p.1)) || mask.testBit (sub.idxOf p.2))) := by
  rfl

/-- List of cardinality requirements `(n, fillerIdx, atLeastIdx)` for role `r` in `sub`. -/
def reqsForRole (sub : List (List ConceptToken)) (r : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range sub.length).flatMap fun i =>
    let w := sub.getD i []
    let hd := w.headD (0, 0, 0)
    if hd.1 == 4 && hd.2.2 == r then [(hd.2.1, sub.idxOf w.tail, i)] else []

/-- Definitional unfolding of `reqsForRole`. -/
theorem reqsForRole_eq (sub : List (List ConceptToken)) (r : ℕ) :
    reqsForRole sub r = ((List.range sub.length).flatMap fun i =>
      let w := sub.getD i []
      let hd := w.headD (0, 0, 0)
      if hd.1 == 4 && hd.2.2 == r then [(hd.2.1, sub.idxOf w.tail, i)] else []) := by
  rfl

/-- One round of executable ALCQ type elimination. -/
def alcqTypeElimStepExec (sub : List (List ConceptToken)) (roles : List ℕ) (pad : ℕ)
    (active : List ℕ) : List ℕ :=
  let reaches := roles.map fun r =>
    let reqs := reqsForRole sub r
    (reqs, reachVectors reqs active pad)
  active.filter fun tMask =>
    reaches.all fun p => matchesReach p.1 p.2 tMask

/-- Definitional unfolding of `alcqTypeElimStepExec`. -/
theorem alcqTypeElimStepExec_eq (sub : List (List ConceptToken)) (roles : List ℕ) (pad : ℕ)
    (active : List ℕ) :
    alcqTypeElimStepExec sub roles pad active =
      (let reaches := roles.map fun r =>
        let reqs := reqsForRole sub r
        (reqs, reachVectors reqs active pad)
      active.filter fun tMask =>
        reaches.all fun p => matchesReach p.1 p.2 tMask) := by
  rfl

/-- Executable ALCQ type elimination on `(inst, pad)`: returns all realizable type bitmasks
`< 2 ^ |sub|` whenever `2 ^ |sub| ≤ pad` and `∀ r, boxCard (reqsForRole sub r) ≤ pad`. -/
def alcqTypeElimExec (inst : RawALCQInst) (pad : ℕ) : List ℕ :=
  let rawSub := rawSubListGen inst
  let sub := subListGen inst
  let roles := allRolesGen sub
  let nSub := cappedTwoPow sub.length pad
  let init := (List.range nSub).filter (isLocConsGen inst.1 rawSub sub)
  (alcqTypeElimStepExec sub roles pad)^[init.length] init

/-- Definitional unfolding of `alcqTypeElimExec`. -/
theorem alcqTypeElimExec_eq (inst : RawALCQInst) (pad : ℕ) :
    alcqTypeElimExec inst pad =
      (let rawSub := rawSubListGen inst
      let sub := subListGen inst
      let roles := allRolesGen sub
      let nSub := cappedTwoPow sub.length pad
      let init := (List.range nSub).filter (isLocConsGen inst.1 rawSub sub)
      (alcqTypeElimStepExec sub roles pad)^[init.length] init) := by
  rfl

/-- Executable ALCQ concept satisfiability oracle: returns `true` iff `cToks` is satisfiable
under ontology `cis` when `pad` exceeds both `2 ^ |sub|` and the cardinality-box dimension. -/
def alcqSatExec (cis : List (List ConceptToken × List ConceptToken))
    (cToks : List ConceptToken) (pad : ℕ) : Bool :=
  let inst : RawALCQInst := (cis, (cToks, [(0, 0, 0)]))
  let sub := subListGen inst
  let cIdx := sub.idxOf cToks
  (alcqTypeElimExec inst pad).any fun m => m.testBit cIdx

/-- Definitional unfolding of `alcqSatExec`. -/
theorem alcqSatExec_eq (cis : List (List ConceptToken × List ConceptToken))
    (cToks : List ConceptToken) (pad : ℕ) :
    alcqSatExec cis cToks pad =
      (let inst : RawALCQInst := (cis, (cToks, [(0, 0, 0)]))
      let sub := subListGen inst
      let cIdx := sub.idxOf cToks
      (alcqTypeElimExec inst pad).any fun m => m.testBit cIdx) := by
  rfl

/-! ### Correctness of Subconcept Extraction and Bitmask Encoding -/

/-- Project a list of concept inclusions and two concepts to `RawALCQInst`. -/
def toRawInst (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ) : RawALCQInst :=
  (cis.map fun ci => (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens),
    (C₁.toPrefixTokens, C₂.toPrefixTokens))

/-- Definitional unfolding of `toRawInst`. -/
theorem toRawInst_eq (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ) :
    toRawInst cis C₁ C₂ =
      (cis.map fun ci => (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens),
        (C₁.toPrefixTokens, C₂.toPrefixTokens)) := by rfl

/-- Decode a bitmask `mask` over `subListGen (toRawInst cis C₁ C₂)` to a `Finset (Concept ℕ ℕ)`. -/
noncomputable def decodeTypeGen (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ)
    (mask : ℕ) : Finset (Concept ℕ ℕ) := by
  classical
  let sub := subListGen (toRawInst cis C₁ C₂)
  exact (alcqSub ⟨cis.toFinset⟩ C₁ C₂).filter (fun E => mask.testBit (sub.idxOf E.toPrefixTokens))

private noncomputable def hasEncMem (t : Finset (Concept ℕ ℕ)) (w : List ConceptToken) : Bool := by
  classical
  exact decide (∃ E ∈ t, E.toPrefixTokens = w)

private theorem hasEncMem_eq_true (t : Finset (Concept ℕ ℕ)) (w : List ConceptToken) :
    hasEncMem t w = true ↔ ∃ E ∈ t, E.toPrefixTokens = w := by
  classical
  simp [hasEncMem]

/-- Encode a type `t ⊆ alcqSub ⟨cis.toFinset⟩ C₁ C₂` as a bitmask `< 2 ^ |sub|`. -/
noncomputable def encodeTypeGen (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ)
    (t : Finset (Concept ℕ ℕ)) : ℕ :=
  let sub := subListGen (toRawInst cis C₁ C₂)
  (List.range sub.length).foldl
    (fun acc i => if hasEncMem t (sub.getD i []) then acc + 2 ^ i else acc) 0

private theorem getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, h]

theorem mem_rawSubListGen_iff (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ E : Concept ℕ ℕ) :
    E.toPrefixTokens ∈ rawSubListGen (toRawInst cis C₁ C₂) ↔
      E ∈ alcqRawSub ⟨cis.toFinset⟩ C₁ C₂ := by
  unfold rawSubListGen toRawInst
  rw [mem_dedupList_iff, alcqRawSub_eq]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_union,
    Finset.mem_biUnion, List.mem_toFinset]
  have h1 := mem_rawSubTokens_iff C₁ E
  have h2 := mem_rawSubTokens_iff C₂ E
  constructor
  · rintro ((h | h) | ⟨⟨l, r⟩, ⟨ci, hci, hEq⟩, h | h⟩)
    · exact Or.inl (Or.inl (h1.mp h))
    · exact Or.inl (Or.inr (h2.mp h))
    · simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
      exact Or.inr ⟨ci, hci, Or.inl ((mem_rawSubTokens_iff ci.lhs E).mp h)⟩
    · simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
      exact Or.inr ⟨ci, hci, Or.inr ((mem_rawSubTokens_iff ci.rhs E).mp h)⟩
  · rintro ((h | h) | ⟨ci, hci, h | h⟩)
    · exact Or.inl (Or.inl (h1.mpr h))
    · exact Or.inl (Or.inr (h2.mpr h))
    · exact Or.inr ⟨(ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens), ⟨ci, hci, rfl⟩,
        Or.inl ((mem_rawSubTokens_iff ci.lhs E).mpr h)⟩
    · exact Or.inr ⟨(ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens), ⟨ci, hci, rfl⟩,
        Or.inr ((mem_rawSubTokens_iff ci.rhs E).mpr h)⟩

theorem mem_rawSubListGen_exists (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ)
    {w : List ConceptToken} (hw : w ∈ rawSubListGen (toRawInst cis C₁ C₂)) :
    ∃ E ∈ alcqRawSub ⟨cis.toFinset⟩ C₁ C₂, E.toPrefixTokens = w := by
  unfold rawSubListGen toRawInst at hw
  rw [mem_dedupList_iff] at hw
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hw
  rcases hw with (h | h) | ⟨⟨l, r⟩, ⟨ci, hci, hEq⟩, h | h⟩
  · rcases mem_rawSubTokens_exists C₁ h with ⟨E, hE, rfl⟩
    exact ⟨E, by rw [alcqRawSub_eq]; simp [hE], rfl⟩
  · rcases mem_rawSubTokens_exists C₂ h with ⟨E, hE, rfl⟩
    exact ⟨E, by rw [alcqRawSub_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hE),
      rfl⟩
  · simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
    rcases mem_rawSubTokens_exists ci.lhs h with ⟨E, hE, rfl⟩
    refine ⟨E, ?_, rfl⟩
    rw [alcqRawSub_eq]; simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
    exact Or.inr ⟨ci, hci, Or.inl hE⟩
  · simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
    rcases mem_rawSubTokens_exists ci.rhs h with ⟨E, hE, rfl⟩
    refine ⟨E, ?_, rfl⟩
    rw [alcqRawSub_eq]; simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
    exact Or.inr ⟨ci, hci, Or.inr hE⟩

theorem mem_subListGen_iff (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ E : Concept ℕ ℕ) :
    E.toPrefixTokens ∈ subListGen (toRawInst cis C₁ C₂) ↔ E ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂ := by
  unfold subListGen
  rw [mem_dedupList_iff, List.mem_append, List.mem_map, alcqSub_eq, Concept.mem_negClosure_iff,
    mem_rawSubListGen_iff]
  constructor
  · rintro (h | ⟨w, hw, hEq⟩)
    · exact Or.inl h
    · rcases mem_rawSubListGen_exists cis C₁ C₂ hw with ⟨F, hF, rfl⟩
      rw [dotNegTokens_toPrefixTokens] at hEq
      exact Or.inr ⟨F, hF, Concept.toPrefixTokens_injective hEq⟩
  · rintro (h | ⟨F, hF, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨F.toPrefixTokens, (mem_rawSubListGen_iff cis C₁ C₂ F).mpr hF,
        dotNegTokens_toPrefixTokens F⟩

theorem mem_subListGen_exists (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ)
    {w : List ConceptToken} (hw : w ∈ subListGen (toRawInst cis C₁ C₂)) :
    ∃ E ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂, E.toPrefixTokens = w := by
  unfold subListGen at hw
  rw [mem_dedupList_iff, List.mem_append, List.mem_map] at hw
  rcases hw with h | ⟨w', hw', rfl⟩
  · rcases mem_rawSubListGen_exists cis C₁ C₂ h with ⟨E, hE, rfl⟩
    exact ⟨E, by rw [alcqSub_eq]; exact Concept.subset_negClosure _ hE, rfl⟩
  · rcases mem_rawSubListGen_exists cis C₁ C₂ hw' with ⟨F, hF, rfl⟩
    exact ⟨Concept.dotNeg F, by
      rw [alcqSub_eq]; exact Concept.mem_negClosure_iff.mpr (Or.inr ⟨F, hF, rfl⟩),
      (dotNegTokens_toPrefixTokens F).symm⟩

theorem nodup_subListGen (inst : RawALCQInst) : (subListGen inst).Nodup :=
  nodup_dedupList _

theorem length_subListGen_eq_card (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ) :
    (subListGen (toRawInst cis C₁ C₂)).length = (alcqSub ⟨cis.toFinset⟩ C₁ C₂).card := by
  have hnodup := nodup_subListGen (toRawInst cis C₁ C₂)
  rw [← List.toFinset_card_of_nodup hnodup]
  have hEq : (subListGen (toRawInst cis C₁ C₂)).toFinset =
      (alcqSub ⟨cis.toFinset⟩ C₁ C₂).image Concept.toPrefixTokens := by
    ext w
    simp only [List.mem_toFinset, Finset.mem_image]
    exact ⟨fun hw => mem_subListGen_exists cis C₁ C₂ hw,
      fun ⟨E, hE, hEq⟩ => hEq ▸ (mem_subListGen_iff cis C₁ C₂ E).mpr hE⟩
  rw [hEq, Finset.card_image_of_injective _ Concept.toPrefixTokens_injective]

theorem decodeTypeGen_mem_iff (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ)
    (mask : ℕ) (E : Concept ℕ ℕ) :
    E ∈ decodeTypeGen cis C₁ C₂ mask ↔
      E ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂ ∧
        mask.testBit ((subListGen (toRawInst cis C₁ C₂)).idxOf E.toPrefixTokens) = true := by
  classical
  simp [decodeTypeGen]

private theorem testBit_encodeList_gen (n : ℕ) (P : ℕ → Bool) :
    let m := (List.range n).foldl (fun acc i => if P i then acc + 2 ^ i else acc) 0
    m < 2 ^ n ∧ ∀ i < n, m.testBit i = P i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hlt, hbit⟩
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set m := (List.range n).foldl (fun acc i => if P i then acc + 2 ^ i else acc) 0
    by_cases hP : P n = true
    · simp only [hP, ↓reduceIte]
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      refine ⟨by omega, fun i hi => ?_⟩
      by_cases hin : i = n
      · subst hin
        rw [Nat.testBit_eq_decide_div_mod_eq, hP]
        have hdiv : (m + 2 ^ i) / 2 ^ i = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt]
        rw [hdiv]; rfl
      · have hlt' : i < n := by omega
        have hmul : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt')]
        have hdiv : (m + 2 ^ n) / 2 ^ i = m / 2 ^ i + 2 ^ (n - i) := by
          rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
        have heven : 2 ^ (n - i) % 2 = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
          rw [hk, Nat.pow_succ]; omega
        rw [← hbit i hlt', Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
        have hmod : (m / 2 ^ i + 2 ^ (n - i)) % 2 = (m / 2 ^ i) % 2 := by omega
        rw [hmod]
    · have hPf : P n = false := Bool.eq_false_iff.mpr hP
      simp only [hPf, Bool.false_eq_true, ↓reduceIte]
      have hpow : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
      refine ⟨hlt.trans_le hpow, fun i hi => ?_⟩
      by_cases hin : i = n
      · subst hin; rw [Nat.testBit_lt_two_pow hlt, hPf]
      · exact hbit i (by omega)

private theorem list_idxOf_getElem_gen {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnodup : l.Nodup) (i : ℕ) (hi : i < l.length) : l.idxOf l[i] = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    rw [List.nodup_cons] at hnodup
    cases i with
    | zero => simp
    | succ k =>
      have hk : k < as.length := by simpa using hi
      have hne : (a == as[k]) = false := by
        rw [beq_eq_false_iff_ne]
        intro hEq
        exact hnodup.1 (hEq ▸ List.getElem_mem hk)
      simp only [List.getElem_cons_succ, List.idxOf_cons, hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih hnodup.2 k hk]

theorem encodeTypeGen_lt (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ)
    (t : Finset (Concept ℕ ℕ)) :
    encodeTypeGen cis C₁ C₂ t < 2 ^ (subListGen (toRawInst cis C₁ C₂)).length := by
  unfold encodeTypeGen
  exact (testBit_encodeList_gen (subListGen (toRawInst cis C₁ C₂)).length
    (fun i => hasEncMem t ((subListGen (toRawInst cis C₁ C₂)).getD i []))).1

theorem testBit_encodeTypeGen_of_mem (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ)
    (t : Finset (Concept ℕ ℕ)) {E : Concept ℕ ℕ} (hES : E ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂) :
    (encodeTypeGen cis C₁ C₂ t).testBit
      ((subListGen (toRawInst cis C₁ C₂)).idxOf E.toPrefixTokens) = decide (E ∈ t) := by
  classical
  set sub := subListGen (toRawInst cis C₁ C₂)
  have hmem : E.toPrefixTokens ∈ sub := (mem_subListGen_iff cis C₁ C₂ E).mpr hES
  have hlt : sub.idxOf E.toPrefixTokens < sub.length := List.idxOf_lt_length_of_mem hmem
  have hbit := (testBit_encodeList_gen sub.length
    (fun i => hasEncMem t (sub.getD i []))).2 (sub.idxOf E.toPrefixTokens) hlt
  have hget : sub.getD (sub.idxOf E.toPrefixTokens) [] = E.toPrefixTokens := by
    rw [getD_eq_getElem _ _ _ hlt, List.getElem_idxOf hlt]
  change ((List.range sub.length).foldl
    (fun acc i => if hasEncMem t (sub.getD i []) then acc + 2 ^ i else acc) 0).testBit
      (sub.idxOf E.toPrefixTokens) = decide (E ∈ t)
  rw [hbit, hget]
  by_cases hEt : E ∈ t
  · rw [decide_eq_true hEt, hasEncMem_eq_true]
    exact ⟨E, hEt, rfl⟩
  · rw [decide_eq_false hEt, Bool.eq_false_iff]
    intro h
    rcases (hasEncMem_eq_true t E.toPrefixTokens).mp h with ⟨F, hFt, hEq⟩
    exact hEt (Concept.toPrefixTokens_injective hEq ▸ hFt)

theorem decodeTypeGen_encodeTypeGen (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ)
    {t : Finset (Concept ℕ ℕ)} (ht : t ⊆ alcqSub ⟨cis.toFinset⟩ C₁ C₂) :
    decodeTypeGen cis C₁ C₂ (encodeTypeGen cis C₁ C₂ t) = t := by
  classical
  ext E
  rw [decodeTypeGen_mem_iff]
  by_cases hES : E ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂
  · rw [testBit_encodeTypeGen_of_mem cis C₁ C₂ t hES]
    simp [hES]
  · exact ⟨fun h => False.elim (hES h.1), fun h => False.elim (hES (ht h))⟩

theorem encodeTypeGen_decodeTypeGen (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ)
    {mask : ℕ} (hLt : mask < 2 ^ (subListGen (toRawInst cis C₁ C₂)).length) :
    encodeTypeGen cis C₁ C₂ (decodeTypeGen cis C₁ C₂ mask) = mask := by
  classical
  apply Nat.eq_of_testBit_eq
  intro j
  set sub := subListGen (toRawInst cis C₁ C₂)
  by_cases hj : j < sub.length
  · rcases mem_subListGen_exists cis C₁ C₂ (List.getElem_mem hj) with ⟨E, hES, hEeq⟩
    have hidx : sub.idxOf E.toPrefixTokens = j := by
      rw [hEeq]
      exact list_idxOf_getElem_gen (nodup_subListGen _) j hj
    have htb := testBit_encodeTypeGen_of_mem cis C₁ C₂ (decodeTypeGen cis C₁ C₂ mask) hES
    rw [hidx] at htb
    rw [htb, Bool.eq_iff_iff, decide_eq_true_eq, decodeTypeGen_mem_iff]
    dsimp only [sub] at hidx
    simp [hES, hidx]
  · have hlt1 : encodeTypeGen cis C₁ C₂ (decodeTypeGen cis C₁ C₂ mask) < 2 ^ j :=
      (encodeTypeGen_lt cis C₁ C₂ _).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj))
    have hlt2 : mask < 2 ^ j :=
      hLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-! ### Exact Soundness and Completeness of `alcqTypeElimExec` and `alcqSatExec` -/

theorem boxCard_reqsForRole_le (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ) (r : ℕ) :
    boxCard (reqsForRole (subListGen (toRawInst cis C₁ C₂)) r) ≤
      ∏ E ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂, cardFactor E := by
  set sub := subListGen (toRawInst cis C₁ C₂)
  set S := alcqSub ⟨cis.toFinset⟩ C₁ C₂
  have hnodup := nodup_subListGen (toRawInst cis C₁ C₂)
  have hprod : boxCard (reqsForRole sub r) =
      ∏ i ∈ (Finset.range sub.length).filter (fun i =>
        let hd := (sub.getD i []).headD (0, 0, 0)
        hd.1 = 4 ∧ hd.2.2 = r), (((sub.getD i []).headD (0, 0, 0)).2.1 + 1) := by
    rw [boxCard_eq]
    unfold reqsForRole
    suffices h : ∀ (l : List ℕ), l.Nodup →
        ((l.flatMap fun i =>
            let w := sub.getD i []
            let hd := w.headD (0, 0, 0)
            if hd.1 == 4 && hd.2.2 == r then [(hd.2.1, sub.idxOf w.tail, i)] else []).map
          fun req => req.1 + 1).prod =
        ∏ i ∈ l.toFinset.filter (fun i =>
            let hd := (sub.getD i []).headD (0, 0, 0)
            hd.1 = 4 ∧ hd.2.2 = r), (((sub.getD i []).headD (0, 0, 0)).2.1 + 1) by
      simpa [List.toFinset_range] using h (List.range sub.length) List.nodup_range
    intro l
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro hl
      rw [List.nodup_cons] at hl
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.toFinset_cons,
        Finset.filter_insert]
      by_cases hc : ((sub.getD a []).headD (0, 0, 0)).1 = 4 ∧
          ((sub.getD a []).headD (0, 0, 0)).2.2 = r
      · have hcb : (((sub.getD a []).headD (0, 0, 0)).1 == 4 &&
            ((sub.getD a []).headD (0, 0, 0)).2.2 == r) = true := by
          rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact hc
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcb), ite_eq_left_of_eq_true _ _ (eq_true hc),
          List.map_singleton, List.prod_singleton, Finset.prod_insert (by simp [hl.1]), ih hl.2]
      · have hcb : ¬((((sub.getD a []).headD (0, 0, 0)).1 == 4 &&
            ((sub.getD a []).headD (0, 0, 0)).2.2 == r) = true) := by
          intro h; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h; exact hc h
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcb),
          ite_eq_right_of_eq_false _ _ (eq_false hc),
          List.map_nil, List.prod_nil, one_mul, ih hl.2]
  rw [hprod]
  let idxToC : ℕ → Concept ℕ ℕ := fun i =>
    if h : i < sub.length then (mem_subListGen_exists cis C₁ C₂ (List.getElem_mem h)).choose
    else Concept.top
  let filt := (Finset.range sub.length).filter fun i =>
    let hd := (sub.getD i []).headD (0, 0, 0)
    hd.1 = 4 ∧ hd.2.2 = r
  have hinj : Set.InjOn idxToC filt := by
    intro i hi j hj hEq
    have hiLt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjLt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    dsimp only [idxToC] at hEq
    simp only [hiLt, hjLt, dite_true] at hEq
    have hsi := (mem_subListGen_exists cis C₁ C₂ (List.getElem_mem hiLt)).choose_spec.2
    have hsj := (mem_subListGen_exists cis C₁ C₂ (List.getElem_mem hjLt)).choose_spec.2
    have hsubEq : sub[i] = sub[j] := by rw [← hsi, hEq, hsj]
    exact (List.Nodup.getElem_inj_iff hnodup).mp hsubEq
  have hval : ∀ i ∈ filt, ((sub.getD i []).headD (0, 0, 0)).2.1 + 1 = cardFactor (idxToC i) := by
    intro i hi
    have hiLt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hcond := (Finset.mem_filter.mp hi).2
    have hspec := (mem_subListGen_exists cis C₁ C₂ (List.getElem_mem hiLt)).choose_spec
    dsimp only [idxToC]; simp only [hiLt, dite_true]
    rw [getD_eq_getElem _ _ _ hiLt] at hcond ⊢
    generalize (mem_subListGen_exists cis C₁ C₂ (List.getElem_mem hiLt)).choose = E at hspec ⊢
    have hEeq := hspec.2
    cases E with
    | top => rw [← hEeq] at hcond; simp at hcond
    | atom _ => rw [← hEeq] at hcond; simp at hcond
    | neg _ => rw [← hEeq] at hcond; simp at hcond
    | and _ _ => rw [← hEeq] at hcond; simp at hcond
    | atLeast n s C => rw [← hEeq]; simp
  have hsubImg : filt.image idxToC ⊆ S := by
    intro E hE
    rcases Finset.mem_image.mp hE with ⟨i, hi, rfl⟩
    have hiLt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    dsimp only [idxToC]; simp only [hiLt, dite_true]
    exact (mem_subListGen_exists cis C₁ C₂ (List.getElem_mem hiLt)).choose_spec.1
  calc ∏ i ∈ filt, (((sub.getD i []).headD (0, 0, 0)).2.1 + 1)
      = ∏ i ∈ filt, cardFactor (idxToC i) := Finset.prod_congr rfl hval
    _ = ∏ E ∈ filt.image idxToC, cardFactor E := (Finset.prod_image hinj).symm
    _ ≤ ∏ E ∈ S, cardFactor E := Finset.prod_le_prod_of_subset_of_one_le hsubImg
        (fun E _ _ => cardFactor_pos E)

private theorem sum_wMod_eq_sum_wFin {α : Type*}
    {RTypes : Finset α} {n : ℕ} (dec : Fin n → α) (pred : Fin n → Bool)
    (P : α → Prop) [DecidablePred P] (wMod : α → ℕ∞) (wFin : Fin n → ℕ)
    (hDecInj : Function.Injective dec)
    (hPred : ∀ j, pred j = true ↔ P (dec j))
    (hSupp : ∀ t', 0 < wMod t' → t' ∈ RTypes ∧ ∃ j, dec j = t')
    (hFin : ∀ j, pred j = true → wMod (dec j) = (wFin j : ℕ∞)) :
    (∑ t' ∈ RTypes.filter P, wMod t') =
      ((∑ j : Fin n, if pred j then wFin j else 0 : ℕ) : ℕ∞) := by
  classical
  rw [Nat.cast_sum]
  have hRHS : (∑ j : Fin n, ((if pred j then wFin j else 0 : ℕ) : ℕ∞)) =
      ∑ j : Fin n, if pred j then wMod (dec j) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hp
    · exact (hFin j hp).symm
    · simp
  rw [hRHS]
  refine (Finset.sum_bij_ne_zero (fun j _ _ => dec j) ?_ ?_ ?_ ?_).symm
  · intro j _ hne
    have hp : pred j = true := by
      by_contra hf; simp only [Bool.not_eq_true] at hf; simp [hf] at hne
    have hpos : 0 < wMod (dec j) := by
      simp only [hp, ↓reduceIte] at hne; exact pos_iff_ne_zero.mpr hne
    exact Finset.mem_filter.mpr ⟨(hSupp _ hpos).1, (hPred j).mp hp⟩
  · intro j₁ _ _ j₂ _ _ hEq; exact hDecInj hEq
  · intro t' ht' ht'0
    obtain ⟨_, j, hjEq⟩ := hSupp t' (pos_iff_ne_zero.mpr ht'0)
    have hp : pred j = true := (hPred j).mpr (hjEq.symm ▸ (Finset.mem_filter.mp ht').2)
    exact ⟨j, Finset.mem_univ j, by simp [hp, hjEq, ht'0], hjEq⟩
  · intro j _ hne
    have hp : pred j = true := by
      by_contra hf; simp only [Bool.not_eq_true] at hf; simp [hf] at hne
    simp [hp]

/-- Exact soundness and completeness of `alcqTypeElimExec` against `IsRealizableTypeALCQ`. -/
theorem mem_alcqTypeElimExec_iff_realizable (cis : List (ConceptInclusion ℕ ℕ))
    (C₁ C₂ : Concept ℕ ℕ) {pad : ℕ}
    (hpad1 : 2 ^ (subListGen (toRawInst cis C₁ C₂)).length ≤ pad)
    (hpad2 : ∏ E ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂, cardFactor E ≤ pad) (mask : ℕ) :
    mask ∈ alcqTypeElimExec (toRawInst cis C₁ C₂) pad ↔
      mask < 2 ^ (subListGen (toRawInst cis C₁ C₂)).length ∧
        IsRealizableTypeALCQ.{u} ⟨cis.toFinset⟩ (alcqSub ⟨cis.toFinset⟩ C₁ C₂)
          (decodeTypeGen cis C₁ C₂ mask) := by
  classical
  let inst := toRawInst cis C₁ C₂
  let O : ALCQOntology ℕ ℕ := ⟨cis.toFinset⟩
  let R := alcqRawSub O C₁ C₂
  let S := alcqSub O C₁ C₂
  let rawSub := rawSubListGen inst
  let sub := subListGen inst
  let roles := allRolesGen sub
  have hRawToS : ∀ E ∈ R, E ∈ S := fun E hE => by
    dsimp only [S]; rw [alcqSub_eq]; exact Concept.subset_negClosure _ hE
  have hCap : cappedTwoPow sub.length pad = 2 ^ sub.length :=
    cappedTwoPow_eq_of_le hpad1
  unfold alcqTypeElimExec
  dsimp only
  rw [show rawSubListGen inst = rawSub from rfl, show subListGen inst = sub from rfl,
    show allRolesGen sub = roles from rfl, hCap]
  let init := (List.range (2 ^ sub.length)).filter (isLocConsGen inst.1 rawSub sub)
  let step := alcqTypeElimStepExec sub roles pad
  have hstep_sub : ∀ xs m, m ∈ step xs → m ∈ xs := fun xs m hm => (List.mem_filter.mp hm).1
  have hiter_sub : ∀ k m, m ∈ step^[k] init → m ∈ init := by
    intro k
    induction k with
    | zero => intro m hm; exact hm
    | succ k ih =>
      intro m hm; rw [Function.iterate_succ_apply'] at hm; exact ih m (hstep_sub _ _ hm)
  have hfixed : step (step^[init.length] init) = step^[init.length] init := by
    have hcard : ∀ k, (∀ j < k, (step^[j + 1] init).length < (step^[j] init).length) →
        (step^[k] init).length + k ≤ init.length := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hdec
        have h1 := ih fun j hj => hdec j (Nat.lt_succ_of_lt hj)
        have h2 := hdec k (Nat.lt_succ_self k)
        omega
    have hex : ∃ j ≤ init.length, step^[j + 1] init = step^[j] init := by
      by_contra hall
      push Not at hall
      have hdec : ∀ j < init.length + 1, (step^[j + 1] init).length < (step^[j] init).length := by
        intro j hj
        have hne := hall j (by omega)
        rw [Function.iterate_succ_apply'] at hne ⊢
        have hle : (step (step^[j] init)).length ≤ (step^[j] init).length :=
          List.length_filter_le _ _
        by_contra hge
        exact hne (List.Sublist.eq_of_length List.filter_sublist (by omega))
      have hle := hcard (init.length + 1) hdec
      omega
    rcases hex with ⟨j, hj, heq⟩
    have hconst : ∀ k, step^[j + k] init = step^[j] init := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show j + (k + 1) = (j + k) + 1 by omega, Function.iterate_succ_apply', ih,
          ← Function.iterate_succ_apply' step j]
        exact heq
    have h1 := hconst (init.length - j)
    rw [Nat.add_sub_cancel' hj] at h1
    rw [h1, ← Function.iterate_succ_apply' step j]
    exact heq
  -- Helper: any `.atLeast n r C ∈ S` yields a matching requirement entry in `reqsForRole sub r`.
  have hReqOfAtLeast : ∀ {n r : ℕ} {C : Concept ℕ ℕ}, Concept.atLeast n r C ∈ S →
      r ∈ roles ∧
      ∃ k < (reqsForRole sub r).length,
        (reqsForRole sub r).getD k (0, 0, 0) =
          (n, sub.idxOf C.toPrefixTokens, sub.idxOf (Concept.atLeast n r C).toPrefixTokens) := by
    intro n r C hAtS
    have hmemSub : (Concept.atLeast n r C).toPrefixTokens ∈ sub :=
      (mem_subListGen_iff cis C₁ C₂ _).mpr hAtS
    have hrMem : r ∈ roles := by
      simp only [roles, allRolesGen, mem_dedupList_iff, List.mem_flatMap]
      refine ⟨(Concept.atLeast n r C).toPrefixTokens, hmemSub, ?_⟩
      simp
    refine ⟨hrMem, ?_⟩
    let i := sub.idxOf (Concept.atLeast n r C).toPrefixTokens
    have hi : i < sub.length := List.idxOf_lt_length_of_mem hmemSub
    have hget : sub.getD i [] = (4, n, r) :: C.toPrefixTokens := by
      rw [getD_eq_getElem _ _ _ hi, List.getElem_idxOf hi, Concept.toPrefixTokens_atLeast]
    have hreqMem : (n, sub.idxOf C.toPrefixTokens, i) ∈ reqsForRole sub r := by
      simp only [reqsForRole, List.mem_flatMap, List.mem_range]
      refine ⟨i, hi, ?_⟩
      rw [hget]; simp
    obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem hreqMem
    exact ⟨k, hk, by rw [getD_eq_getElem _ _ _ hk, hkEq]⟩
  -- Helper: any requirement entry in `reqsForRole sub r` comes from some `.atLeast n r C ∈ S`.
  have hAtLeastOfReq : ∀ {r k : ℕ}, k < (reqsForRole sub r).length →
      ∃ n C, Concept.atLeast n r C ∈ S ∧
        (reqsForRole sub r).getD k (0, 0, 0) =
          (n, sub.idxOf C.toPrefixTokens, sub.idxOf (Concept.atLeast n r C).toPrefixTokens) := by
    intro r k hk
    have hmem : (reqsForRole sub r).getD k (0, 0, 0) ∈ reqsForRole sub r := by
      rw [getD_eq_getElem _ _ _ hk]; exact List.getElem_mem hk
    generalize hval : (reqsForRole sub r).getD k (0, 0, 0) = v at hmem ⊢
    simp only [reqsForRole, List.mem_flatMap, List.mem_range] at hmem
    rcases hmem with ⟨i, hi, hEq⟩
    have hget := getD_eq_getElem sub i [] hi
    rw [hget] at hEq
    rcases mem_subListGen_exists cis C₁ C₂ (List.getElem_mem hi) with ⟨E, hES, hEeq⟩
    rw [← hEeq] at hEq
    cases E with
    | top => simp at hEq
    | atom _ => simp at hEq
    | neg _ => simp at hEq
    | and _ _ => simp at hEq
    | atLeast n s C =>
      simp only [Concept.toPrefixTokens_atLeast, List.headD_cons, List.tail_cons,
        beq_self_eq_true, Bool.true_and] at hEq
      split_ifs at hEq with hs
      · simp only [beq_iff_eq] at hs; subst hs
        simp only [List.mem_singleton] at hEq
        have hidx : sub.idxOf (Concept.atLeast n s C).toPrefixTokens = i := by
          rw [hEeq]; exact list_idxOf_getElem_gen (nodup_subListGen _) i hi
        exact ⟨n, C, hES, by rw [hEq, hidx]⟩
      · cases hEq
  constructor
  · -- Soundness: build a canonical finite model on `ULift (Fin Tstar.length × Fin (m + 1))`.
    intro hMem
    set Tstar := step^[init.length] init
    have hInitMem : mask ∈ init := hiter_sub init.length mask hMem
    have hMaskLt : mask < 2 ^ sub.length := List.mem_range.mp (List.mem_filter.mp hInitMem).1
    refine ⟨hMaskLt, ?_⟩
    have hPos : 0 < Tstar.length := List.length_pos_of_mem hMem
    have hLocOf : ∀ x : Fin Tstar.length, isLocConsGen inst.1 rawSub sub Tstar[x.1] = true :=
      fun x => (List.mem_filter.mp (hiter_sub init.length _ (List.getElem_mem x.2))).2
    -- Extract a finite witnessing multiplicity `w` for each `x : Fin Tstar.length` and `r ∈ roles`.
    have hwEx : ∀ (x : Fin Tstar.length) (r : ℕ), r ∈ roles →
        ∃ w : Fin Tstar.length → ℕ,
          ∀ n C, Concept.atLeast n r C ∈ S →
            (Tstar[x.1].testBit (sub.idxOf (Concept.atLeast n r C).toPrefixTokens) = true ↔
              n ≤ ∑ y : Fin Tstar.length,
                if Tstar[y.1].testBit (sub.idxOf C.toPrefixTokens) then w y else 0) := by
      intro x r hr
      have hxFix : Tstar[x.1] ∈ step Tstar := by
        rw [hfixed]
        exact List.getElem_mem x.2
      have hall := (List.mem_filter.mp hxFix).2
      simp only [List.all_eq_true, List.mem_map] at hall
      have hmatch := hall (reqsForRole sub r, reachVectors (reqsForRole sub r) Tstar pad)
        ⟨r, hr, rfl⟩
      rw [matchesReach_eq_true_iff] at hmatch
      rcases hmatch with ⟨s, hsMem, hsOk⟩
      have hboxPad : boxCard (reqsForRole sub r) ≤ pad :=
        (boxCard_reqsForRole_le cis C₁ C₂ r).trans hpad2
      obtain ⟨w, rfl⟩ := (mem_reachVectors_iff _ _ _ hboxPad s).mp hsMem
      refine ⟨w, fun n C hAtS => ?_⟩
      obtain ⟨_, k, hk, hkEq⟩ := hReqOfAtLeast hAtS
      have hok := hsOk k hk
      rw [cappedSumVec_getD _ _ _ hk, hkEq] at hok
      rw [hok]
      simp
    let wFun (x : Fin Tstar.length) (r : ℕ) : Fin Tstar.length → ℕ :=
      if hr : r ∈ roles then (hwEx x r hr).choose else fun _ => 0
    have hwSpec (x : Fin Tstar.length) {r : ℕ} (hr : r ∈ roles) :
        ∀ n C, Concept.atLeast n r C ∈ S →
          (Tstar[x.1].testBit (sub.idxOf (Concept.atLeast n r C).toPrefixTokens) = true ↔
            n ≤ ∑ y : Fin Tstar.length,
              if Tstar[y.1].testBit (sub.idxOf C.toPrefixTokens) then wFun x r y else 0) := by
      simp only [wFun, hr, dite_true]; exact (hwEx x r hr).choose_spec
    let m := maxCardBound S
    let M := m + 1
    let I₀ : Interpretation.{0} ℕ ℕ :=
      { Domain := Fin Tstar.length × Fin M
        nonempty := ⟨(⟨0, hPos⟩, ⟨0, Nat.succ_pos m⟩)⟩
        interpC := fun A => {p | Concept.atom A ∈ decodeTypeGen cis C₁ C₂ Tstar[p.1.1]}
        interpR := fun r p q => q.2.val < min (wFun p.1 r q.1) M }
    -- Truth lemma on raw subconcepts `E ∈ R`.
    have hTruthRaw : ∀ E ∈ R, ∀ p : I₀.Domain,
        p ∈ E.eval I₀ ↔ E ∈ decodeTypeGen cis C₁ C₂ Tstar[p.1.1] := by
      intro E
      induction E with
      | top =>
        intro hRaw p
        have hloc := hLocOf p.1
        unfold isLocConsGen at hloc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hloc
        have htopMem : [(0, 0, 0)] ∈ rawSub := by
          rw [← Concept.toPrefixTokens_top]; exact (mem_rawSubListGen_iff cis C₁ C₂ .top).mpr hRaw
        have htopBit : Tstar[p.1.1].testBit (sub.idxOf [(0, 0, 0)]) = true := by
          have := hloc.1.1.1; simpa [htopMem] using this
        simp only [Concept.eval_top, Set.mem_univ, true_iff]
        exact (decodeTypeGen_mem_iff cis C₁ C₂ _ .top).mpr
          ⟨hRawToS .top hRaw, by rw [Concept.toPrefixTokens_top]; exact htopBit⟩
      | atom A =>
        intro _ p; simp [Concept.eval_atom, I₀]
      | neg C ih =>
        intro hRaw p
        have hCRaw : C ∈ R := alcqRawSub_sub hRaw (Concept.mem_rawSubconcepts_neg C)
        rw [Concept.eval_neg, Set.mem_compl_iff, ih hCRaw p]
        have hloc := hLocOf p.1
        unfold isLocConsGen at hloc
        simp only [Bool.and_eq_true, List.all_eq_true] at hloc
        have hdot := hloc.1.1.2 (Concept.neg C).toPrefixTokens
          ((mem_rawSubListGen_iff cis C₁ C₂ (.neg C)).mpr hRaw)
        rw [dotNegTokens_toPrefixTokens, Concept.dotNeg_neg, beq_iff_eq] at hdot
        rw [decodeTypeGen_mem_iff, decodeTypeGen_mem_iff]
        have hCS : C ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂ := hRawToS C hCRaw
        have hnCS : C.neg ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂ := hRawToS C.neg hRaw
        dsimp only [sub, inst] at hdot
        cases h1 : Tstar[p.1.1].testBit
            ((subListGen (toRawInst cis C₁ C₂)).idxOf C.neg.toPrefixTokens)
        · simp only [h1, Bool.not_false] at hdot; simp [hCS, hdot]
        · simp only [h1, Bool.not_true] at hdot; simp [hnCS, hdot]
      | and C D ihC ihD =>
        intro hRaw p
        have hCRaw := alcqRawSub_sub hRaw (Concept.mem_rawSubconcepts_and_left C D)
        have hDRaw := alcqRawSub_sub hRaw (Concept.mem_rawSubconcepts_and_right C D)
        rw [Concept.eval_and, Set.mem_inter_iff, ihC hCRaw p, ihD hDRaw p]
        have hloc := hLocOf p.1
        unfold isLocConsGen at hloc
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hloc
        have hand := hloc.1.2 C.toPrefixTokens ((mem_rawSubListGen_iff cis C₁ C₂ C).mpr hCRaw)
          D.toPrefixTokens ((mem_rawSubListGen_iff cis C₁ C₂ D).mpr hDRaw)
        have hconjMem : (3, 0, 0) :: (C.toPrefixTokens ++ D.toPrefixTokens) ∈ rawSub := by
          rw [← Concept.toPrefixTokens_and]; exact (mem_rawSubListGen_iff cis C₁ C₂ _).mpr hRaw
        simp only [hconjMem, ↓reduceIte, beq_iff_eq] at hand
        rw [← Concept.toPrefixTokens_and] at hand
        dsimp only [sub, inst] at hand
        rw [decodeTypeGen_mem_iff, decodeTypeGen_mem_iff, decodeTypeGen_mem_iff]
        have hCS : C ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂ := hRawToS C hCRaw
        have hDS : D ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂ := hRawToS D hDRaw
        have hCDS : Concept.and C D ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂ := hRawToS (.and C D) hRaw
        rw [hand]; simp [hCS, hDS, hCDS]
      | atLeast n r C ih =>
        intro hRaw p
        have hCRaw := alcqRawSub_sub hRaw (Concept.mem_rawSubconcepts_atLeast n r C)
        have hCS : C ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂ := hRawToS C hCRaw
        have hAtS := hRawToS (.atLeast n r C) hRaw
        have hrMem : r ∈ roles := (hReqOfAtLeast hAtS).1
        rw [Concept.mem_eval_atLeast, decodeTypeGen_mem_iff, and_iff_right hAtS,
          hwSpec p.1 hrMem n C hAtS]
        have hcardEq : ENat.card {q : I₀.Domain // I₀.interpR r p q ∧ q ∈ C.eval I₀} =
            ((∑ y : Fin Tstar.length,
              if Tstar[y.1].testBit (sub.idxOf C.toPrefixTokens) then
                min (wFun p.1 r y) M
              else 0 : ℕ) : ℕ∞) := by
          have heqSig : {q : I₀.Domain // I₀.interpR r p q ∧ q ∈ C.eval I₀} ≃
              Σ y : Fin Tstar.length,
                {k : Fin M // Tstar[y.1].testBit (sub.idxOf C.toPrefixTokens) = true ∧
                  k.val < min (wFun p.1 r y) M} :=
            { toFun := fun x =>
                ⟨x.1.1, ⟨x.1.2,
                  ((decodeTypeGen_mem_iff cis C₁ C₂ _ _).mp ((ih hCRaw x.1).mp x.2.2)).2,
                  x.2.1⟩⟩
              invFun := fun x =>
                ⟨(x.1, x.2.1), x.2.2.2,
                  (ih hCRaw (x.1, x.2.1)).mpr
                    ((decodeTypeGen_mem_iff cis C₁ C₂ _ _).mpr ⟨hCS, x.2.2.1⟩)⟩
              left_inv := fun x => Subtype.ext (Prod.ext rfl rfl)
              right_inv := fun x => Sigma.ext rfl (heq_of_eq (Subtype.ext rfl)) }
          rw [ENat.card_congr heqSig, ENat.card_eq_coe_fintype_card, Fintype.card_sigma]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hbit : Tstar[y.1].testBit (sub.idxOf C.toPrefixTokens) = true
          · simp only [hbit, true_and, ↓reduceIte]
            have hleM : min (wFun p.1 r y) M ≤ M := min_le_right _ _
            have heqK : {k : Fin M // k.val < min (wFun p.1 r y) M} ≃
                Fin (min (wFun p.1 r y) M) :=
              { toFun := fun x => ⟨x.1.val, x.2⟩
                invFun := fun j => ⟨⟨j.val, lt_of_lt_of_le j.isLt hleM⟩, j.isLt⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            simpa using Fintype.card_congr heqK
          · simp only [hbit, Bool.false_eq_true, false_and, ↓reduceIte]
            exact @Fintype.card_eq_zero _ _ ⟨fun x => x.2⟩
        rw [hcardEq, Nat.cast_le]
        have hnLe : n ≤ m := le_maxCardBound hAtS
        constructor
        · intro hle
          exact hle.trans (Finset.sum_le_sum fun y _ => by
            split_ifs
            · exact min_le_left _ _
            · exact le_rfl)
        · intro hle
          by_cases hbig : ∃ y : Fin Tstar.length,
              Tstar[y.1].testBit (sub.idxOf C.toPrefixTokens) = true ∧ M ≤ wFun p.1 r y
          · rcases hbig with ⟨y, hbit, hyM⟩
            have h1 : M ≤ if Tstar[y.1].testBit (sub.idxOf C.toPrefixTokens) then
                min (wFun p.1 r y) M else 0 := by
              simp [hbit, min_eq_right hyM]
            have h2 := Finset.single_le_sum
              (f := fun y : Fin Tstar.length =>
                if Tstar[y.1].testBit (sub.idxOf C.toPrefixTokens) then
                  min (wFun p.1 r y) M else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
            omega
          · push Not at hbig
            have hsumEq : (∑ y : Fin Tstar.length,
                if Tstar[y.1].testBit (sub.idxOf C.toPrefixTokens) then
                  min (wFun p.1 r y) M else 0) =
                ∑ y : Fin Tstar.length,
                  if Tstar[y.1].testBit (sub.idxOf C.toPrefixTokens) then wFun p.1 r y else 0 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              split_ifs with hbit
              · exact min_eq_left (Nat.le_of_lt (hbig y hbit))
              · rfl
            rwa [hsumEq]
    -- Extend truth lemma from `R` to `S = negClosure R`.
    have hTruth : ∀ E ∈ S, ∀ p : I₀.Domain,
        p ∈ E.eval I₀ ↔ E ∈ decodeTypeGen cis C₁ C₂ Tstar[p.1.1] := by
      intro E hES p
      have hE' := hES
      dsimp only [S] at hE'; rw [alcqSub_eq, Concept.mem_negClosure_iff] at hE'
      rcases hE' with hRaw | ⟨F, hFRaw, rfl⟩
      · exact hTruthRaw E hRaw p
      · rw [Concept.mem_eval_dotNeg, hTruthRaw F hFRaw p]
        have hloc := hLocOf p.1
        unfold isLocConsGen at hloc
        simp only [Bool.and_eq_true, List.all_eq_true] at hloc
        have hdot := hloc.1.1.2 F.toPrefixTokens ((mem_rawSubListGen_iff cis C₁ C₂ F).mpr hFRaw)
        rw [dotNegTokens_toPrefixTokens, beq_iff_eq] at hdot
        dsimp only [sub, inst] at hdot
        rw [decodeTypeGen_mem_iff, decodeTypeGen_mem_iff]
        have hFS : F ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂ := hRawToS F hFRaw
        have hdnS : F.dotNeg ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂ := hES
        cases h1 : Tstar[p.1.1].testBit ((subListGen (toRawInst cis C₁ C₂)).idxOf F.toPrefixTokens)
        · simp only [h1, Bool.not_false] at hdot; simp [hFS, hdnS, hdot]
        · simp only [h1, Bool.not_true] at hdot; simp [hFS, hdnS, hdot]
    -- Show `I₀.ModelsALCQ O`.
    have hI₀Mod : I₀.ModelsALCQ O := by
      refine ⟨fun ci hci => Interpretation.satisfiesCI_iff.mpr fun p hp => ?_⟩
      have hciL : ci ∈ cis := List.mem_toFinset.mp hci
      have hL : ci.lhs ∈ S := mem_alcqSub_ci_lhs hci
      have hR : ci.rhs ∈ S := mem_alcqSub_ci_rhs hci
      have hpL := (hTruth ci.lhs hL p).mp hp
      have hbitL : Tstar[p.1.1].testBit (sub.idxOf ci.lhs.toPrefixTokens) = true :=
        ((decodeTypeGen_mem_iff cis C₁ C₂ _ _).mp hpL).2
      have hloc := hLocOf p.1
      unfold isLocConsGen at hloc
      simp only [Bool.and_eq_true, List.all_eq_true] at hloc
      have hciOk := hloc.2 (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens)
        (List.mem_map.mpr ⟨ci, hciL, rfl⟩)
      simp only [hbitL, Bool.not_true, Bool.false_or] at hciOk
      exact (hTruth ci.rhs hR p).mpr ((decodeTypeGen_mem_iff cis C₁ C₂ _ _).mpr ⟨hR, hciOk⟩)
    obtain ⟨idx, hidx, hidxEq⟩ := List.getElem_of_mem hMem
    let Iu : Interpretation.{u} ℕ ℕ := Interpretation.ulift.{0, u} I₀
    refine isRealizableTypeALCQ_iff.mpr
      ⟨Iu, Interpretation.uliftPt.{0, u} I₀ (⟨idx, hidx⟩, ⟨0, Nat.succ_pos m⟩),
        Interpretation.modelsALCQ_ulift hI₀Mod, ?_⟩
    ext E
    rw [mem_typeOf_iff, Interpretation.mem_eval_uliftPt]
    by_cases hES : E ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂
    · rw [hTruth E hES, hidxEq]
      simp [hES]
    · simp [hES, (decodeTypeGen_mem_iff cis C₁ C₂ mask E).not.mpr (fun h => hES h.1)]
  · -- Completeness: every realizable type's bitmask survives every round of `step`.
    rintro ⟨hMaskLt, hReal⟩
    have hRealSurvives : ∀ k (t : Finset (Concept ℕ ℕ)),
        IsRealizableTypeALCQ.{u} O S t → encodeTypeGen cis C₁ C₂ t ∈ step^[k] init := by
      intro k
      induction k with
      | zero =>
        intro t ht
        rcases isRealizableTypeALCQ_iff.mp ht with ⟨I, d, hI, rfl⟩
        refine List.mem_filter.mpr ⟨List.mem_range.mpr (encodeTypeGen_lt cis C₁ C₂ _), ?_⟩
        have htb : ∀ E ∈ S, (encodeTypeGen cis C₁ C₂ (typeOf S I d)).testBit
            (sub.idxOf E.toPrefixTokens) = true ↔ d ∈ E.eval I := by
          intro E hES
          rw [testBit_encodeTypeGen_of_mem cis C₁ C₂ _ hES, decide_eq_true_eq, mem_typeOf_iff]
          exact ⟨And.right, fun hd => ⟨hES, hd⟩⟩
        unfold isLocConsGen
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · split_ifs with htop
          · have htopS : Concept.top ∈ S := hRawToS .top
              ((mem_rawSubListGen_iff cis C₁ C₂ .top).mp (by simpa using htop))
            have := (htb .top htopS).mpr (by rw [Concept.eval_top]; trivial)
            simpa [Concept.toPrefixTokens_top] using this
          · rfl
        · intro w hw
          rcases mem_rawSubListGen_exists cis C₁ C₂ hw with ⟨E, hERaw, rfl⟩
          have hES := hRawToS E hERaw
          have hdnS : Concept.dotNeg E ∈ S := by
            dsimp only [S]; rw [alcqSub_eq]
            exact Concept.mem_negClosure_iff.mpr (Or.inr ⟨E, hERaw, rfl⟩)
          rw [dotNegTokens_toPrefixTokens, beq_iff_eq]
          cases h1 : (encodeTypeGen cis C₁ C₂ (typeOf S I d)).testBit (sub.idxOf E.toPrefixTokens)
          · simp only [Bool.not_false]
            exact (htb _ hdnS).mpr (by
              rw [Concept.mem_eval_dotNeg]
              intro h; have h2 := (htb _ hES).mpr h; rw [h1] at h2; cases h2)
          · simp only [Bool.not_true]
            by_contra h2
            have h2' : (encodeTypeGen cis C₁ C₂ (typeOf S I d)).testBit
                (sub.idxOf (Concept.dotNeg E).toPrefixTokens) = true := by
              cases hb : (encodeTypeGen cis C₁ C₂ (typeOf S I d)).testBit
                  (sub.idxOf (Concept.dotNeg E).toPrefixTokens) <;> simp_all
            exact (Concept.mem_eval_dotNeg.mp ((htb _ hdnS).mp h2')) ((htb _ hES).mp h1)
        · intro w1 hw1 w2 hw2
          rcases mem_rawSubListGen_exists cis C₁ C₂ hw1 with ⟨E₁, hE1, rfl⟩
          rcases mem_rawSubListGen_exists cis C₁ C₂ hw2 with ⟨E₂, hE2, rfl⟩
          split_ifs with hconj
          · rw [← Concept.toPrefixTokens_and] at hconj ⊢
            have hAndR := (mem_rawSubListGen_iff cis C₁ C₂ (.and E₁ E₂)).mp hconj
            have hAndS := hRawToS _ hAndR
            have h1S := hRawToS _ hE1
            have h2S := hRawToS _ hE2
            rw [beq_iff_eq]
            cases hA : (encodeTypeGen cis C₁ C₂ (typeOf S I d)).testBit
                (sub.idxOf (Concept.and E₁ E₂).toPrefixTokens)
            · symm; rw [Bool.and_eq_false_iff]
              by_contra hboth
              push Not at hboth
              have h1t : (encodeTypeGen cis C₁ C₂ (typeOf S I d)).testBit
                  (sub.idxOf E₁.toPrefixTokens) = true := by
                cases hb : (encodeTypeGen cis C₁ C₂ (typeOf S I d)).testBit
                    (sub.idxOf E₁.toPrefixTokens) <;> simp_all
              have h2t : (encodeTypeGen cis C₁ C₂ (typeOf S I d)).testBit
                  (sub.idxOf E₂.toPrefixTokens) = true := by
                cases hb : (encodeTypeGen cis C₁ C₂ (typeOf S I d)).testBit
                    (sub.idxOf E₂.toPrefixTokens) <;> simp_all
              have hdAnd : d ∈ (Concept.and E₁ E₂).eval I := by
                rw [Concept.eval_and]; exact ⟨(htb _ h1S).mp h1t, (htb _ h2S).mp h2t⟩
              have := (htb _ hAndS).mpr hdAnd
              rw [hA] at this; cases this
            · symm; rw [Bool.and_eq_true]
              have hdAnd := (htb _ hAndS).mp hA
              rw [Concept.eval_and] at hdAnd
              exact ⟨(htb _ h1S).mpr hdAnd.1, (htb _ h2S).mpr hdAnd.2⟩
          · rfl
        · intro p hp
          rcases List.mem_map.mp hp with ⟨ci, hci, rfl⟩
          have hciM : ci ∈ O.cis := List.mem_toFinset.mpr hci
          have hL := mem_alcqSub_ci_lhs (C₀ := C₁) (D₀ := C₂) hciM
          have hR := mem_alcqSub_ci_rhs (C₀ := C₁) (D₀ := C₂) hciM
          cases h1 : (encodeTypeGen cis C₁ C₂ (typeOf S I d)).testBit
              (sub.idxOf ci.lhs.toPrefixTokens)
          · simp
          · simp only [Bool.not_true, Bool.false_or]
            exact (htb _ hR).mpr
              (Interpretation.satisfiesCI_iff.mp (hI.cis ci hciM) d ((htb _ hL).mp h1))
      | succ k ih =>
        intro t ht
        rw [Function.iterate_succ_apply']
        let active := step^[k] init
        refine List.mem_filter.mpr ⟨ih t ht, ?_⟩
        simp only [List.all_eq_true, List.mem_map]
        rintro _ ⟨r, hr, rfl⟩
        rcases isRealizableTypeALCQ_iff.mp ht with ⟨I, d, hI, rfl⟩
        let wMod := modelWitnessingFun S I r d
        have hwMod : IsWitnessingFunALCQ.{u} O S r (typeOf S I d) wMod :=
          modelWitnessingFun_isWitnessingFun (O := O) (C₀ := C₁) (D₀ := C₂) hI r d
        let m := maxCardBound S
        -- Define finite multiplicity function `wFin` on `Fin active.length`.
        let wFin : Fin active.length → ℕ := fun j =>
          let t' := decodeTypeGen cis C₁ C₂ active[j.1]
          if wMod t' = ⊤ then m else (wMod t').toNat
        have hboxPad : boxCard (reqsForRole sub r) ≤ pad :=
          (boxCard_reqsForRole_le cis C₁ C₂ r).trans hpad2
        rw [matchesReach_eq_true_iff]
        refine ⟨cappedSumVec (reqsForRole sub r) active wFin,
          (mem_reachVectors_iff _ _ _ hboxPad _).mpr ⟨wFin, rfl⟩, fun idx hidx => ?_⟩
        obtain ⟨n, C, hAtS, hreqEq⟩ := hAtLeastOfReq hidx
        rw [cappedSumVec_getD _ _ _ hidx, hreqEq]
        have hCS : C ∈ S := alcqSub_atLeast_sub hAtS
        have hnLe : n ≤ m := le_maxCardBound hAtS
        -- Show `(n : ℕ∞) ≤ ∑_{t' ∈ RTypes, C ∈ t'} wMod t' ↔ n ≤ ∑_{j, C ∈ active[j]} wFin j`.
        have hActiveNodup : active.Nodup := by
          have hsub : ∀ j, (step^[j] init).Sublist (List.range (2 ^ sub.length)) := by
            intro j
            induction j with
            | zero => exact List.filter_sublist
            | succ j' ihj => rw [Function.iterate_succ_apply']; exact List.filter_sublist.trans ihj
          exact List.Nodup.sublist (hsub k) List.nodup_range
        have hActiveLt : ∀ j : Fin active.length, active[j.1] < 2 ^ sub.length := fun j =>
          List.mem_range.mp (List.mem_filter.mp (hiter_sub k _ (List.getElem_mem j.2))).1
        have hFinSumEq :
            ((n : ℕ∞) ≤ ∑ t' ∈ (allRealizableTypesALCQ.{u} O S).filter (fun t' => C ∈ t'),
              wMod t') ↔
            n ≤ ∑ j : Fin active.length,
              if active[j.1].testBit (sub.idxOf C.toPrefixTokens) then wFin j else 0 := by
          have hSuppInActive : ∀ t', 0 < wMod t' →
              t' ∈ allRealizableTypesALCQ.{u} O S ∧
              ∃ j : Fin active.length, decodeTypeGen cis C₁ C₂ active[j.1] = t' := by
            intro t' hpos
            have ht'Real := hwMod.support_realizable t' hpos
            have hmem := ih t' ht'Real
            obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hmem
            refine ⟨mem_allRealizableTypesALCQ_iff.mpr ht'Real, ⟨j, hj⟩, ?_⟩
            rw [hjEq]
            exact decodeTypeGen_encodeTypeGen cis C₁ C₂ (isRealizableTypeALCQ_subset ht'Real)
          have hDecInj : Function.Injective (fun j : Fin active.length =>
              decodeTypeGen cis C₁ C₂ active[j.1]) := by
            intro j₁ j₂ hEq
            dsimp only at hEq
            have h1 := encodeTypeGen_decodeTypeGen cis C₁ C₂ (hActiveLt j₁)
            have h2 := encodeTypeGen_decodeTypeGen cis C₁ C₂ (hActiveLt j₂)
            rw [hEq] at h1
            exact Fin.ext ((List.Nodup.getElem_inj_iff hActiveNodup).mp (h1.symm.trans h2))
          by_cases htop : ∃ j : Fin active.length,
              active[j.1].testBit (sub.idxOf C.toPrefixTokens) = true ∧
              wMod (decodeTypeGen cis C₁ C₂ active[j.1]) = ⊤
          · rcases htop with ⟨j₀, hj0C, hj0Top⟩
            have h1 : (n : ℕ∞) ≤ ∑ t' ∈ (allRealizableTypesALCQ.{u} O S).filter
                (fun t' => C ∈ t'), wMod t' := by
              have ht'Real := hwMod.support_realizable (decodeTypeGen cis C₁ C₂ active[j₀.1])
                (by rw [hj0Top]; exact ENat.natCast_lt_top 0)
              have hmemF : decodeTypeGen cis C₁ C₂ active[j₀.1] ∈
                  (allRealizableTypesALCQ.{u} O S).filter (fun t' => C ∈ t') :=
                Finset.mem_filter.mpr ⟨mem_allRealizableTypesALCQ_iff.mpr ht'Real,
                  (decodeTypeGen_mem_iff cis C₁ C₂ _ _).mpr ⟨hCS, hj0C⟩⟩
              calc (n : ℕ∞) ≤ ⊤ := le_top
                _ = wMod (decodeTypeGen cis C₁ C₂ active[j₀.1]) := hj0Top.symm
                _ ≤ _ := Finset.single_le_sum (f := wMod) (fun _ _ => bot_le) hmemF
            have h2 : n ≤ ∑ j : Fin active.length,
                if active[j.1].testBit (sub.idxOf C.toPrefixTokens) then wFin j else 0 := by
              have hjw : wFin j₀ = m := by simp [wFin, hj0Top]
              have hle := Finset.single_le_sum
                (f := fun j : Fin active.length =>
                  if active[j.1].testBit (sub.idxOf C.toPrefixTokens) then wFin j else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
              simp only [hj0C, ↓reduceIte, hjw] at hle
              omega
            exact ⟨fun _ => h2, fun _ => h1⟩
          · push Not at htop
            have hCS' : C ∈ alcqSub ⟨cis.toFinset⟩ C₁ C₂ := hCS
            have hSumCast := sum_wMod_eq_sum_wFin
              (RTypes := allRealizableTypesALCQ.{u} O S)
              (dec := fun j : Fin active.length => decodeTypeGen cis C₁ C₂ active[j.1])
              (pred := fun j : Fin active.length =>
                active[j.1].testBit (sub.idxOf C.toPrefixTokens))
              (P := fun t' => C ∈ t') wMod wFin hDecInj
              (fun j => by rw [decodeTypeGen_mem_iff]; simp [hCS', sub, inst])
              hSuppInActive
              (fun j hbit => by
                dsimp only [wFin]
                simp only [htop j hbit, ↓reduceIte]
                exact (ENat.natCast_toNat (htop j hbit)).symm)
            rw [hSumCast, Nat.cast_le]
        have hLHS := hwMod.card_iff n C hAtS
        rw [hFinSumEq] at hLHS
        dsimp only
        rw [testBit_encodeTypeGen_of_mem cis C₁ C₂ _ hAtS]
        by_cases hcond : n ≤ ∑ j : Fin active.length,
            if active[j.1].testBit (sub.idxOf C.toPrefixTokens) then wFin j else 0
        · have hmem : Concept.atLeast n r C ∈ typeOf S I d := hLHS.mpr hcond
          simp [hmem, min_eq_right hcond]
        · have hnot : Concept.atLeast n r C ∉ typeOf S I d := fun h => hcond (hLHS.mp h)
          have hlt : (∑ j : Fin active.length,
              if active[j.1].testBit (sub.idxOf C.toPrefixTokens) then wFin j else 0) < n :=
            Nat.lt_of_not_ge hcond
          simp [hnot, min_eq_left (Nat.le_of_lt hlt), Nat.ne_of_lt hlt]
    have hEq := encodeTypeGen_decodeTypeGen cis C₁ C₂ hMaskLt
    rw [← hEq]
    exact hRealSurvives init.length (decodeTypeGen cis C₁ C₂ mask) hReal

/-- Exact decision procedure for `SatisfiableALCQ O C` via `alcqSatExec`. -/
theorem alcqSatExec_eq_true_iff (cis : List (ConceptInclusion ℕ ℕ)) (C : Concept ℕ ℕ) {pad : ℕ}
    (hpad1 : 2 ^ (subListGen (toRawInst cis C .top)).length ≤ pad)
    (hpad2 : ∏ E ∈ alcqSub ⟨cis.toFinset⟩ C .top, cardFactor E ≤ pad) :
    alcqSatExec (cis.map fun ci => (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens))
        C.toPrefixTokens pad = true ↔
      SatisfiableALCQ.{u} ⟨cis.toFinset⟩ C := by
  have hinst : (cis.map fun ci => (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens),
      (C.toPrefixTokens, ([(0, 0, 0)] : List ConceptToken))) = toRawInst cis C .top := by
    simp [toRawInst, Concept.toPrefixTokens_top]
  unfold alcqSatExec
  dsimp only
  rw [hinst, List.any_eq_true]
  have hCS : C ∈ alcqSub ⟨cis.toFinset⟩ C .top := mem_alcqSub_left _ C .top
  constructor
  · rintro ⟨mask, hMem, hBit⟩
    obtain ⟨_, hReal⟩ := (mem_alcqTypeElimExec_iff_realizable.{u} cis C .top hpad1 hpad2 mask).mp
      hMem
    rcases isRealizableTypeALCQ_iff.mp hReal with ⟨I, d, hI, hEq⟩
    have hCin : C ∈ typeOf (alcqSub ⟨cis.toFinset⟩ C .top) I d := by
      rw [← hEq]
      exact (decodeTypeGen_mem_iff cis C .top mask C).mpr ⟨hCS, hBit⟩
    exact satisfiableALCQ_iff.mpr ⟨I, hI, d, (mem_typeOf_iff.mp hCin).2⟩
  · intro hSat
    rcases satisfiableALCQ_iff.mp hSat with ⟨I, hI, d, hdC⟩
    let t := typeOf (alcqSub ⟨cis.toFinset⟩ C .top) I d
    let mask := encodeTypeGen cis C .top t
    have hReal : IsRealizableTypeALCQ.{u} ⟨cis.toFinset⟩ (alcqSub ⟨cis.toFinset⟩ C .top) t :=
      isRealizableTypeALCQ_iff.mpr ⟨I, d, hI, rfl⟩
    have hDec : decodeTypeGen cis C .top mask = t :=
      decodeTypeGen_encodeTypeGen cis C .top (isRealizableTypeALCQ_subset hReal)
    refine ⟨mask, (mem_alcqTypeElimExec_iff_realizable.{u} cis C .top hpad1 hpad2 mask).mpr
      ⟨encodeTypeGen_lt cis C .top t, hDec ▸ hReal⟩, ?_⟩
    rw [testBit_encodeTypeGen_of_mem cis C .top t hCS, decide_eq_true_eq]
    exact mem_typeOf_iff.mpr ⟨hCS, hdC⟩

theorem alcqTypeElimExec_sublist_range (inst : RawALCQInst) (pad : ℕ) :
    (alcqTypeElimExec inst pad).Sublist
      (List.range (cappedTwoPow (subListGen inst).length pad)) := by
  unfold alcqTypeElimExec
  dsimp only
  set step := alcqTypeElimStepExec (subListGen inst) (allRolesGen (subListGen inst)) pad
  set init := (List.range (cappedTwoPow (subListGen inst).length pad)).filter
    (isLocConsGen inst.1 (rawSubListGen inst) (subListGen inst))
  suffices h : ∀ k, (step^[k] init).Sublist
      (List.range (cappedTwoPow (subListGen inst).length pad)) from h init.length
  intro k
  induction k with
  | zero => exact List.filter_sublist
  | succ k ih => rw [Function.iterate_succ_apply']; exact List.filter_sublist.trans ih

theorem length_alcqTypeElimExec_le (inst : RawALCQInst) (pad : ℕ) :
    (alcqTypeElimExec inst pad).length ≤ cappedTwoPow (subListGen inst).length pad := by
  simpa using (alcqTypeElimExec_sublist_range inst pad).length_le

end Papers.arxiv_2507_15689
