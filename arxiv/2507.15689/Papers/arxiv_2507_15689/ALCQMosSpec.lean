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


public import Papers.arxiv_2507_15689.ALCQMosStep
public import Papers.arxiv_2507_15689.ALCQSep
import Mathlib.Tactic.Ring

/-!
# Step-Preservation Specifications for Executable ALCQ Mosaic Elimination

This module bridges the prefix-token builders (`typeConjTok`, `vPlusAtomTok`, `nablaTok`,
`deltaTok`, `satNabla`) from `ALCQMosStep` to their semantic `Concept ℕ ℕ` counterparts (with
indexing helper `getD_eq_getElem'`) and proves exact general-separator preservation and single-step
size bounds for `buildAtomicSepALCQ` and `buildExSepALCQ` (repaired Lemma 10).

## Main results

* `Papers.arxiv_2507_15689.sat_nablaC_iff_nablaRole`: semantic equivalence between executable
  `nablaC` and `ALCQSep.nablaRole`.
* `Papers.arxiv_2507_15689.satNabla_exact_of_size`: exact satisfiability equivalence for
  `satNabla` under 4-exponential padding.
* `Papers.arxiv_2507_15689.atomic_step_spec`, `Papers.arxiv_2507_15689.ex_step_spec`:
  soundness, signature preservation, and single-step AST size bounds for atomic and existential
  separator elimination steps.
-/

public section

namespace Papers.arxiv_2507_15689

universe u

open Turing.MultiTapeTM

/-! ### Semantic Correspondences for `typeConjTok`, `vPlusAtomTok`, `nablaTok`, and `deltaTok` -/

/-- `List.getD` equals indexed lookup when in bounds. -/
theorem getD_eq_getElem' {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, h]

private theorem testBit_lt_two_pow_iff_lt (n k : ℕ) (h : n < 2 ^ k) (j : ℕ) (hj : k ≤ j) :
    n.testBit j = false :=
  Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) hj))

private theorem toOntology_eq (q : ALCQQuery) : q.toOntology = ⟨q.cis.toFinset⟩ := by
  cases h : q.toOntology with
  | mk cis =>
    have hcis := q.toOntology_cis
    rw [h] at hcis
    exact congrArg ALCQOntology.mk hcis

private theorem testBit_encode_range (n : ℕ) (P : ℕ → Bool) :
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

/-- Concept-level counterpart of `typeConjTok`. -/
def typeConjC (sub : List (List ConceptToken)) (tMask : ℕ) : Concept ℕ ℕ :=
  foldBigAnd ((List.range sub.length).flatMap fun i =>
    if tMask.testBit i then [parseConcept (sub.getD i tokTop)] else [])

/-- Concept-level counterpart of `vPlusAtomTok`. -/
def vPlusAtomC (sepC : List (Concept ℕ ℕ)) (p : ℕ) : Concept ℕ ℕ :=
  foldBigAnd ((List.range sepC.length).map fun j =>
    if p.testBit j then sepC.getD j .top else .neg (sepC.getD j .top))

/-- Concept-level counterpart of `nablaTok`. -/
def nablaC (sepC : List (Concept ℕ ℕ)) (nVPlus r bMask : ℕ) : Concept ℕ ℕ :=
  let pos := foldBigAnd ((List.range nVPlus).flatMap fun p =>
    if bMask.testBit p then [Concept.existsRole r (vPlusAtomC sepC p)] else [])
  let neg := Concept.forallRole r (foldBigOr ((List.range nVPlus).flatMap fun p =>
    if bMask.testBit p then [vPlusAtomC sepC p] else []))
  Concept.and pos neg

private theorem typeConjC_toPrefixTokens (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ)
    (tMask : ℕ) :
    (typeConjC (subListGen (toRawInst cis C₁ C₂)) tMask).toPrefixTokens =
      typeConjTok (subListGen (toRawInst cis C₁ C₂)) tMask := by
  set sub := subListGen (toRawInst cis C₁ C₂)
  rw [typeConjC, toPrefixTokens_foldBigAnd, typeConjTok_eq]
  congr 1
  rw [List.map_flatMap]
  refine List.flatMap_congr fun i hi => ?_
  have hiLt := List.mem_range.mp hi
  split_ifs
  · simp only [List.map_singleton]
    rcases mem_subListGen_exists cis C₁ C₂ (List.getElem_mem hiLt) with ⟨E, _, hE⟩
    rw [getD_eq_getElem' _ _ _ hiLt, ← hE, parseConcept_toPrefixTokens]
  · simp

/-- `typeConjC` has the same evaluation as `typeConj (decodeTypeGen ...)`. -/
theorem mem_eval_typeConjC_iff (cis : List (ConceptInclusion ℕ ℕ)) (C₁ C₂ : Concept ℕ ℕ)
    (tMask : ℕ) (I : Interpretation.{u} ℕ ℕ) (d : I.Domain) :
    d ∈ (typeConjC (subListGen (toRawInst cis C₁ C₂)) tMask).eval I ↔
      d ∈ (typeConj (decodeTypeGen cis C₁ C₂ tMask)).eval I := by
  set sub := subListGen (toRawInst cis C₁ C₂)
  rw [typeConjC, mem_eval_foldBigAnd, mem_eval_typeConj]
  constructor
  · intro h E hEt
    rcases (decodeTypeGen_mem_iff cis C₁ C₂ tMask E).mp hEt with ⟨hES, hbit⟩
    have hmem : E.toPrefixTokens ∈ sub := (mem_subListGen_iff cis C₁ C₂ E).mpr hES
    have hlt : sub.idxOf E.toPrefixTokens < sub.length := List.idxOf_lt_length_of_mem hmem
    have hget : sub.getD (sub.idxOf E.toPrefixTokens) tokTop = E.toPrefixTokens := by
      rw [getD_eq_getElem' _ _ _ hlt, List.getElem_idxOf hlt]
    have hIn : E ∈ (List.range sub.length).flatMap fun i =>
        if tMask.testBit i then [parseConcept (sub.getD i tokTop)] else [] := by
      rw [List.mem_flatMap]
      refine ⟨sub.idxOf E.toPrefixTokens, List.mem_range.mpr hlt, ?_⟩
      change tMask.testBit (sub.idxOf E.toPrefixTokens) = true at hbit
      simp only [hbit, ↓reduceIte, List.mem_singleton]
      rw [hget, parseConcept_toPrefixTokens]
    exact h E hIn
  · intro h E hE
    rw [List.mem_flatMap] at hE
    rcases hE with ⟨i, hi, hIn⟩
    have hiLt := List.mem_range.mp hi
    split_ifs at hIn with hbit
    · simp only [List.mem_singleton] at hIn
      rcases mem_subListGen_exists cis C₁ C₂ (List.getElem_mem hiLt) with ⟨F, hFS, hFeq⟩
      rw [getD_eq_getElem' _ _ _ hiLt, ← hFeq, parseConcept_toPrefixTokens] at hIn
      rw [hIn]
      have hidx : sub.idxOf F.toPrefixTokens = i := by
        rw [hFeq]
        have hnd := nodup_subListGen (toRawInst cis C₁ C₂)
        exact List.Nodup.idxOf_getElem hnd i hiLt
      exact h F ((decodeTypeGen_mem_iff cis C₁ C₂ tMask F).mpr ⟨hFS, hidx ▸ hbit⟩)
    · cases hIn

private theorem typeConjC_wordSize_le (q : ALCQQuery) (tMask : ℕ) :
    (typeConjC (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)) tMask).wordSize ≤
      1 + (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)).length * (q.wordSize + 3) := by
  set sub := subListGen (toRawInst q.cis q.C₀ q.D₀.neg)
  refine (wordSize_foldBigAnd_le (L := q.wordSize + 2) fun E hE => ?_).trans ?_
  · rw [List.mem_flatMap] at hE
    rcases hE with ⟨i, hi, hIn⟩
    have hiLt := List.mem_range.mp hi
    split_ifs at hIn with hbit
    · simp only [List.mem_singleton] at hIn
      rcases mem_subListGen_exists q.cis q.C₀ q.D₀.neg (List.getElem_mem hiLt) with ⟨F, hFS, hFeq⟩
      rw [getD_eq_getElem' _ _ _ hiLt, ← hFeq, parseConcept_toPrefixTokens] at hIn
      rw [hIn]
      rw [← toOntology_eq q] at hFS
      exact wordSize_le_of_mem_alcqSub q hFS
    · cases hIn
  · have hlen : ((List.range sub.length).flatMap fun i =>
        if tMask.testBit i then [parseConcept (sub.getD i tokTop)] else []).length ≤
        sub.length := by
      have hsub : ∀ l : List ℕ, (l.flatMap fun i =>
          if tMask.testBit i then [parseConcept (sub.getD i tokTop)] else []).length ≤
          l.length := by
        intro l; induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega
      simpa using hsub (List.range sub.length)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) 1

private theorem vPlusAtomC_toPrefixTokens (sepC : List (Concept ℕ ℕ)) (p : ℕ) :
    (vPlusAtomC sepC p).toPrefixTokens = vPlusAtomTok (sepC.map Concept.toPrefixTokens) p := by
  rw [vPlusAtomC, toPrefixTokens_foldBigAnd, vPlusAtomTok_eq, List.length_map, List.map_map]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hjLt := List.mem_range.mp hj
  dsimp only [Function.comp_apply]
  have hget : (sepC.map Concept.toPrefixTokens).getD j tokTop =
      (sepC.getD j .top).toPrefixTokens := by
    rw [getD_eq_getElem' _ _ _ (by simp [hjLt]), getD_eq_getElem' _ _ _ hjLt, List.getElem_map]
  split_ifs <;> rw [hget]
  simp [tokNeg_eq]

private theorem nablaC_toPrefixTokens (sepC : List (Concept ℕ ℕ)) (nVPlus r bMask : ℕ) :
    (nablaC sepC nVPlus r bMask).toPrefixTokens =
      nablaTok (sepC.map Concept.toPrefixTokens) nVPlus r bMask := by
  rw [nablaC, Concept.toPrefixTokens_and, nablaTok_eq, tokAnd_eq]
  congr 1
  congr 1
  · rw [toPrefixTokens_foldBigAnd]
    congr 1
    rw [List.map_flatMap]
    refine List.flatMap_congr fun p _ => ?_
    split_ifs <;>
      simp [← Concept.atLeast_one_eq_existsRole, tokExists_eq, vPlusAtomC_toPrefixTokens]
  · simp only [Concept.forallRole_eq, ← Concept.atLeast_one_eq_existsRole,
      Concept.toPrefixTokens_neg, Concept.toPrefixTokens_atLeast, tokForall_eq, tokNeg_eq,
      tokExists_eq, toPrefixTokens_foldBigOr]
    congr 4
    rw [List.map_flatMap]
    refine List.flatMap_congr fun p _ => ?_
    split_ifs <;> simp [vPlusAtomC_toPrefixTokens]

private theorem vPlusAtomC_isALCSig {sig : Signature ℕ ℕ} {sepC : List (Concept ℕ ℕ)}
    (hSig : ∀ c ∈ sepC, c.IsALCSig sig) (p : ℕ) : (vPlusAtomC sepC p).IsALCSig sig := by
  refine isALCSig_foldBigAnd fun E hE => ?_
  rcases List.mem_map.mp hE with ⟨j, hj, rfl⟩
  have hjLt := List.mem_range.mp hj
  have hmem : sepC.getD j .top ∈ sepC := by
    rw [getD_eq_getElem' _ _ _ hjLt]; exact List.getElem_mem hjLt
  have hc := hSig _ hmem
  split_ifs
  · exact hc
  · exact ⟨Concept.isALC_neg.mpr hc.isALC, Concept.inSignature_neg.mpr hc.inSignature⟩

private theorem nablaC_isALCSig {sig : Signature ℕ ℕ} {sepC : List (Concept ℕ ℕ)}
    (hSig : ∀ c ∈ sepC, c.IsALCSig sig) {r : ℕ} (hr : r ∈ sig.roles) (nVPlus bMask : ℕ) :
    (nablaC sepC nVPlus r bMask).IsALCSig sig := by
  have hpos : (foldBigAnd ((List.range nVPlus).flatMap fun p =>
      if bMask.testBit p then [Concept.existsRole r (vPlusAtomC sepC p)]
      else [])).IsALCSig sig := by
    refine isALCSig_foldBigAnd fun E hE => ?_
    rw [List.mem_flatMap] at hE
    rcases hE with ⟨p, _, hp⟩
    split_ifs at hp
    · simp only [List.mem_singleton] at hp; subst hp
      have hv := vPlusAtomC_isALCSig hSig p
      exact ⟨Concept.isALC_existsRole.mpr hv.isALC,
        Concept.inSignature_existsRole_iff.mpr ⟨hr, hv.inSignature⟩⟩
    · cases hp
  have hneg : (Concept.forallRole r (foldBigOr ((List.range nVPlus).flatMap fun p =>
      if bMask.testBit p then [vPlusAtomC sepC p] else []))).IsALCSig sig := by
    have hdisj : (foldBigOr ((List.range nVPlus).flatMap fun p =>
        if bMask.testBit p then [vPlusAtomC sepC p] else [])).IsALCSig sig := by
      refine isALCSig_foldBigOr fun E hE => ?_
      rw [List.mem_flatMap] at hE
      rcases hE with ⟨p, _, hp⟩
      split_ifs at hp
      · simp only [List.mem_singleton] at hp; subst hp; exact vPlusAtomC_isALCSig hSig p
      · cases hp
    exact ⟨Concept.isALC_forallRole.mpr hdisj.isALC,
      Concept.inSignature_forallRole_iff.mpr ⟨hr, hdisj.inSignature⟩⟩
  exact ⟨Concept.isALC_and_iff.mpr ⟨hpos.isALC, hneg.isALC⟩,
    Concept.inSignature_and_iff.mpr ⟨hpos.inSignature, hneg.inSignature⟩⟩

private theorem vPlusAtomC_astSize_le {sepC : List (Concept ℕ ℕ)} {L : ℕ}
    (hL : ∀ c ∈ sepC, c.astSize ≤ L) (p : ℕ) :
    (vPlusAtomC sepC p).astSize ≤ 1 + sepC.length * (L + 2) := by
  refine (astSize_foldBigAnd_le (L := L + 1) fun E hE => ?_).trans ?_
  · rcases List.mem_map.mp hE with ⟨j, hj, rfl⟩
    have hjLt := List.mem_range.mp hj
    have hmem : sepC.getD j .top ∈ sepC := by
      rw [getD_eq_getElem' _ _ _ hjLt]; exact List.getElem_mem hjLt
    have hc := hL _ hmem
    split_ifs
    · omega
    · simp only [Concept.astSize_neg]; omega
  · simp only [List.length_map, List.length_range]; exact le_rfl

/-- Filtered singleton `flatMap` has length at most the input list length. -/
theorem flatMap_ite_singleton_length_le {α β : Type*} (l : List α) (P : α → Bool)
    (f : α → β) :
    (l.flatMap fun x => if P x then [f x] else []).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega

private theorem nablaC_astSize_le {sepC : List (Concept ℕ ℕ)} {L : ℕ}
    (hL : ∀ c ∈ sepC, c.astSize ≤ L) (nVPlus r bMask : ℕ) :
    (nablaC sepC nVPlus r bMask).astSize ≤
      (nVPlus + 1) * (4 * sepC.length + 17) * (L + 1) := by
  set A := 1 + sepC.length * (L + 2)
  have hpos : (foldBigAnd ((List.range nVPlus).flatMap fun p =>
      if bMask.testBit p then [Concept.existsRole r (vPlusAtomC sepC p)] else [])).astSize ≤
      1 + nVPlus * (A + 2) := by
    refine (astSize_foldBigAnd_le (L := A + 1) fun E hE => ?_).trans ?_
    · rw [List.mem_flatMap] at hE
      rcases hE with ⟨p, _, hp⟩
      split_ifs at hp
      · simp only [List.mem_singleton] at hp; subst hp
        have hv := vPlusAtomC_astSize_le hL p
        simp only [← Concept.atLeast_one_eq_existsRole, Concept.astSize_atLeast]; omega
      · cases hp
    · have hlen := flatMap_ite_singleton_length_le (List.range nVPlus)
        (fun p => bMask.testBit p) (fun p => Concept.existsRole r (vPlusAtomC sepC p))
      rw [List.length_range] at hlen
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) 1
  have hdisj : (foldBigOr ((List.range nVPlus).flatMap fun p =>
      if bMask.testBit p then [vPlusAtomC sepC p] else [])).astSize ≤
      2 + nVPlus * (A + 4) := by
    refine (astSize_foldBigOr_le (L := A) fun E hE => ?_).trans ?_
    · rw [List.mem_flatMap] at hE
      rcases hE with ⟨p, _, hp⟩
      split_ifs at hp
      · simp only [List.mem_singleton] at hp; subst hp
        exact vPlusAtomC_astSize_le hL p
      · cases hp
    · have hlen := flatMap_ite_singleton_length_le (List.range nVPlus)
        (fun p => bMask.testBit p) (fun p => vPlusAtomC sepC p)
      rw [List.length_range] at hlen
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) 2
  have hneg : (Concept.forallRole r (foldBigOr ((List.range nVPlus).flatMap fun p =>
      if bMask.testBit p then [vPlusAtomC sepC p] else []))).astSize ≤
      5 + nVPlus * (A + 4) := by
    simp only [Concept.forallRole_eq, ← Concept.atLeast_one_eq_existsRole, Concept.astSize_neg,
      Concept.astSize_atLeast]
    omega
  rw [nablaC, Concept.astSize_and]
  have hA : A ≤ (2 * sepC.length + 1) * (L + 1) := by dsimp only [A]; nlinarith
  nlinarith

private theorem mem_eval_vPlusAtomC_iff (sepC : List (Concept ℕ ℕ)) (p : ℕ)
    (I : Interpretation.{u} ℕ ℕ) (e : I.Domain) :
    e ∈ (vPlusAtomC sepC p).eval I ↔
      ∀ j < sepC.length,
        (p.testBit j = true → e ∈ (sepC.getD j .top).eval I) ∧
        (p.testBit j = false → e ∉ (sepC.getD j .top).eval I) := by
  rw [vPlusAtomC, mem_eval_foldBigAnd]
  constructor
  · intro h j hj
    have hmem := h _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    cases hp : p.testBit j
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Concept.eval_neg, Set.mem_compl_iff] at hmem
      exact ⟨(fun h1 => by cases h1), fun _ => hmem⟩
    · simp only [hp, ↓reduceIte] at hmem
      exact ⟨fun _ => hmem, (fun h1 => by cases h1)⟩
  · intro h E hE
    rcases List.mem_map.mp hE with ⟨j, hj, rfl⟩
    have hjLt := List.mem_range.mp hj
    cases hp : p.testBit j
    · simp only [Bool.false_eq_true, ↓reduceIte, Concept.eval_neg, Set.mem_compl_iff]
      exact (h j hjLt).2 hp
    · simp only [↓reduceIte]
      exact (h j hjLt).1 hp

private theorem vPlusAtomC_partition (sepC : List (Concept ℕ ℕ))
    (I : Interpretation.{u} ℕ ℕ) (e : I.Domain) :
    ∃ p < 2 ^ sepC.length, e ∈ (vPlusAtomC sepC p).eval I := by
  classical
  let P : ℕ → Bool := fun j => decide (e ∈ (sepC.getD j .top).eval I)
  let p : ℕ := (List.range sepC.length).foldl (fun acc j => if P j then acc + 2 ^ j else acc) 0
  have hspec : p < 2 ^ sepC.length ∧ ∀ j < sepC.length, p.testBit j = P j :=
    testBit_encode_range sepC.length P
  refine ⟨p, hspec.1, (mem_eval_vPlusAtomC_iff sepC p I e).mpr fun j hj => ?_⟩
  rw [hspec.2 j hj]
  dsimp only [P]
  by_cases hmem : e ∈ (sepC.getD j .top).eval I
  · simp only [hmem, decide_true, Bool.true_eq_false, imp_self, IsEmpty.forall_iff, and_self]
  · simp only [hmem, decide_false, Bool.false_eq_true, IsEmpty.forall_iff, not_false_eq_true,
      implies_true, and_self]

private theorem vPlusAtomC_disjoint (sepC : List (Concept ℕ ℕ)) {p₁ p₂ : ℕ}
    (hp₁ : p₁ < 2 ^ sepC.length) (hp₂ : p₂ < 2 ^ sepC.length)
    {I : Interpretation.{u} ℕ ℕ} {e : I.Domain}
    (h1 : e ∈ (vPlusAtomC sepC p₁).eval I) (h2 : e ∈ (vPlusAtomC sepC p₂).eval I) :
    p₁ = p₂ := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < sepC.length
  · have hm1 := (mem_eval_vPlusAtomC_iff sepC p₁ I e).mp h1 j hj
    have hm2 := (mem_eval_vPlusAtomC_iff sepC p₂ I e).mp h2 j hj
    cases hb1 : p₁.testBit j <;> cases hb2 : p₂.testBit j
    · rfl
    · exact False.elim (hm1.2 hb1 (hm2.1 hb2))
    · exact False.elim (hm2.2 hb2 (hm1.1 hb1))
    · rfl
  · rw [testBit_lt_two_pow_iff_lt p₁ sepC.length hp₁ j (by omega),
        testBit_lt_two_pow_iff_lt p₂ sepC.length hp₂ j (by omega)]

private theorem mem_eval_nablaC_iff (sepC : List (Concept ℕ ℕ)) (r bMask : ℕ)
    (I : Interpretation.{u} ℕ ℕ) (d : I.Domain) :
    d ∈ (nablaC sepC (2 ^ sepC.length) r bMask).eval I ↔
      (∀ p < 2 ^ sepC.length, bMask.testBit p = true →
        ∃ e : I.Domain, I.interpR r d e ∧ e ∈ (vPlusAtomC sepC p).eval I) ∧
      (∀ e : I.Domain, I.interpR r d e →
        ∃ p < 2 ^ sepC.length, bMask.testBit p = true ∧ e ∈ (vPlusAtomC sepC p).eval I) := by
  rw [nablaC, Concept.eval_and, Set.mem_inter_iff, mem_eval_foldBigAnd, Concept.mem_eval_forallRole]
  constructor
  · rintro ⟨hpos, hneg⟩
    refine ⟨fun p hp hbp => ?_, fun e hre => ?_⟩
    · have hmem : Concept.existsRole r (vPlusAtomC sepC p) ∈
          (List.range (2 ^ sepC.length)).flatMap fun p' =>
            if bMask.testBit p' then [Concept.existsRole r (vPlusAtomC sepC p')] else [] := by
        rw [List.mem_flatMap]
        exact ⟨p, List.mem_range.mpr hp, by simp [hbp]⟩
      exact Concept.mem_eval_existsRole.mp (hpos _ hmem)
    · have he := hneg e hre
      rw [mem_eval_foldBigOr] at he
      rcases he with ⟨E, hE, heE⟩
      rw [List.mem_flatMap] at hE
      rcases hE with ⟨p, hp, hIn⟩
      split_ifs at hIn with hbp
      · simp only [List.mem_singleton] at hIn; subst hIn
        exact ⟨p, List.mem_range.mp hp, hbp, heE⟩
      · cases hIn
  · rintro ⟨hpos, hneg⟩
    refine ⟨fun E hE => ?_, fun e hre => ?_⟩
    · rw [List.mem_flatMap] at hE
      rcases hE with ⟨p, hp, hIn⟩
      split_ifs at hIn with hbp
      · simp only [List.mem_singleton] at hIn; subst hIn
        exact Concept.mem_eval_existsRole.mpr (hpos p (List.mem_range.mp hp) hbp)
      · cases hIn
    · rw [mem_eval_foldBigOr]
      obtain ⟨p, hp, hbp, heP⟩ := hneg e hre
      refine ⟨vPlusAtomC sepC p, ?_, heP⟩
      rw [List.mem_flatMap]
      exact ⟨p, List.mem_range.mpr hp, by simp [hbp]⟩

/-! ### Decoding Mosaics and Bridging Executable `nablaC` to `ALCQSep.nablaRole` -/

/-- Decode a mosaic bitmask over `rTypes` to a finite set of types. -/
noncomputable def decodeMosALCQ (q : ALCQQuery) (rTypes : List ℕ) (mMask : ℕ) :
    Finset (Finset (Concept ℕ ℕ)) := by
  classical
  exact ((Finset.range rTypes.length).filter fun j => mMask.testBit j).image
    fun j => decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0)

/-- Lift a separator concept list `sepC` to a function on types. -/
noncomputable def sepFunOfList (q : ALCQQuery) (rTypes : List ℕ)
    (sepC : List (Concept ℕ ℕ)) : Finset (Concept ℕ ℕ) → Concept ℕ ℕ := by
  classical
  exact fun t =>
    if t ⊆ alcqSub q.toOntology q.C₀ q.D₀.neg then
      let idx := rTypes.idxOf (encodeTypeGen q.cis q.C₀ q.D₀.neg t)
      if idx < sepC.length then sepC.getD idx .top else .top
    else .top

/-- Every member of `decodeMosALCQ` is decoded from some active bit index `j < rTypes.length`. -/
theorem mem_decodeMosALCQ_exists (q : ALCQQuery) (rTypes : List ℕ) (mMask : ℕ)
    {t : Finset (Concept ℕ ℕ)} (ht : t ∈ decodeMosALCQ q rTypes mMask) :
    ∃ j < rTypes.length, mMask.testBit j = true ∧
      decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) = t := by
  classical
  unfold decodeMosALCQ at ht
  rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
  have hjf := Finset.mem_filter.mp hj
  exact ⟨j, Finset.mem_range.mp hjf.1, hjf.2, rfl⟩

/-- `sepFunOfList` for the constant-`⊤` list evaluates to `⊤` on every type. -/
theorem sepFunOfList_const_top (q : ALCQQuery) (rTypes : List ℕ) (t : Finset (Concept ℕ ℕ)) :
    sepFunOfList q rTypes ((List.range rTypes.length).map fun _ => .top) t = .top := by
  classical
  unfold sepFunOfList
  by_cases h1 : t ⊆ alcqSub q.toOntology q.C₀ q.D₀.neg
  · simp only [h1, ↓reduceIte]
    by_cases h2 : rTypes.idxOf (encodeTypeGen q.cis q.C₀ q.D₀.neg t) <
        ((List.range rTypes.length).map fun _ => (Concept.top : Concept ℕ ℕ)).length
    · simp only [h2, ↓reduceIte]
      rw [getD_eq_getElem' _ _ _ h2]; simp
    · simp only [h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]

/-- `sepFunOfList` agrees with `sepC.getD j .top` on the `j`-th decoded type. -/
theorem sepFunOfList_getD (q : ALCQQuery) {rTypes : List ℕ} {sepC : List (Concept ℕ ℕ)}
    (hNd : rTypes.Nodup)
    (hLt : ∀ j < rTypes.length, rTypes.getD j 0 <
      2 ^ (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)).length)
    (hLen : sepC.length = rTypes.length) {j : ℕ} (hj : j < rTypes.length) :
    sepFunOfList q rTypes sepC (decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0)) =
      sepC.getD j .top := by
  classical
  unfold sepFunOfList
  have hsub : decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) ⊆
      alcqSub q.toOntology q.C₀ q.D₀.neg := fun E hE => by
    rw [toOntology_eq q]
    exact ((decodeTypeGen_mem_iff q.cis q.C₀ q.D₀.neg _ E).mp hE).1
  have henc := encodeTypeGen_decodeTypeGen q.cis q.C₀ q.D₀.neg (hLt j hj)
  have hidx : rTypes.idxOf (rTypes.getD j 0) = j := by
    rw [getD_eq_getElem' _ _ _ hj]
    exact List.Nodup.idxOf_getElem hNd j hj
  simp only [hsub, ↓reduceIte, henc, hidx, hLen, hj]

/-- Membership of the `j`-th decoded type in `decodeMosALCQ` equals bit `j`. -/
theorem mem_decodeMosALCQ_iff (q : ALCQQuery) {rTypes : List ℕ}
    (hNd : rTypes.Nodup)
    (hLt : ∀ j < rTypes.length, rTypes.getD j 0 <
      2 ^ (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)).length)
    (mMask : ℕ) {j : ℕ} (hj : j < rTypes.length) :
    decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) ∈ decodeMosALCQ q rTypes mMask ↔
      mMask.testBit j = true := by
  classical
  unfold decodeMosALCQ
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨j', ⟨hj'Lt, hbit⟩, hEq⟩
    have h1 := congrArg (encodeTypeGen q.cis q.C₀ q.D₀.neg) hEq
    rw [encodeTypeGen_decodeTypeGen _ _ _ (hLt j' hj'Lt),
        encodeTypeGen_decodeTypeGen _ _ _ (hLt j hj)] at h1
    rw [getD_eq_getElem' _ _ _ hj'Lt, getD_eq_getElem' _ _ _ hj] at h1
    have hjj : j' = j := (List.Nodup.getElem_inj_iff hNd).mp h1
    exact hjj ▸ hbit
  · intro hbit
    exact ⟨j, ⟨hj, hbit⟩, rfl⟩

/-- Every decoded bitmask is an ALCQ mosaic. -/
theorem decodeMosALCQ_isMosaic (q : ALCQQuery) {rTypes : List ℕ}
    (hReal : ∀ j < rTypes.length,
      IsRealizableTypeALCQ.{u} q.toOntology (alcqSub q.toOntology q.C₀ q.D₀.neg)
        (decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0)))
    (mMask : ℕ) :
    IsMosaicALCQ.{u} q.toOntology (alcqSub q.toOntology q.C₀ q.D₀.neg)
      (decodeMosALCQ q rTypes mMask) := by
  classical
  rw [isMosaicALCQ_iff]
  intro t ht
  unfold decodeMosALCQ at ht
  rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
  exact hReal j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)

/-- Every ALCQ mosaic is decoded from some bitmask `< 2 ^ rTypes.length`. -/
theorem exists_mask_decodeMosALCQ (q : ALCQQuery) {rTypes : List ℕ}
    (hNd : rTypes.Nodup)
    (hLt : ∀ j < rTypes.length, rTypes.getD j 0 <
      2 ^ (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)).length)
    (hReal : ∀ t, IsRealizableTypeALCQ.{u} q.toOntology (alcqSub q.toOntology q.C₀ q.D₀.neg) t →
      ∃ j < rTypes.length, decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) = t)
    {T : Finset (Finset (Concept ℕ ℕ))}
    (hMos : IsMosaicALCQ.{u} q.toOntology (alcqSub q.toOntology q.C₀ q.D₀.neg) T) :
    ∃ mMask < 2 ^ rTypes.length, decodeMosALCQ q rTypes mMask = T := by
  classical
  let P : ℕ → Bool := fun j => decide (decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) ∈ T)
  let mMask : ℕ :=
    (List.range rTypes.length).foldl (fun acc j => if P j then acc + 2 ^ j else acc) 0
  have hspec : mMask < 2 ^ rTypes.length ∧ ∀ j < rTypes.length, mMask.testBit j = P j :=
    testBit_encode_range rTypes.length P
  refine ⟨mMask, hspec.1, ?_⟩
  ext t
  constructor
  · intro ht
    unfold decodeMosALCQ at ht
    rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
    have hjf := Finset.mem_filter.mp hj
    have hbit := hjf.2
    rw [hspec.2 j (Finset.mem_range.mp hjf.1)] at hbit
    exact of_decide_eq_true hbit
  · intro ht
    obtain ⟨j, hj, rfl⟩ := hReal t (isMosaicALCQ_iff.mp hMos t ht)
    rw [mem_decodeMosALCQ_iff q hNd hLt mMask hj, hspec.2 j hj]
    exact decide_eq_true ht

/-- Bridge between executable `nablaC` and `ALCQSep.nablaRole`. -/
theorem sat_nablaC_iff_nablaRole (q : ALCQQuery) {rTypes : List ℕ}
    {sepC : List (Concept ℕ ℕ)}
    (hNd : rTypes.Nodup)
    (hLt : ∀ j < rTypes.length, rTypes.getD j 0 <
      2 ^ (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)).length)
    (hLen : sepC.length = rTypes.length)
    (hReal : ∀ j < rTypes.length,
      IsRealizableTypeALCQ.{u} q.toOntology (alcqSub q.toOntology q.C₀ q.D₀.neg)
        (decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0)))
    (hRealAll : ∀ t, IsRealizableTypeALCQ.{u} q.toOntology (alcqSub q.toOntology q.C₀ q.D₀.neg) t →
      ∃ j < rTypes.length, decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) = t)
    (r bMask : ℕ) :
    let S := alcqSub q.toOntology q.C₀ q.D₀.neg
    let Ttypes := allRealizableTypesALCQ.{u} q.toOntology S
    let sepN := sepFunOfList q rTypes sepC
    ∃ B ⊆ vPlusSet Ttypes sepN,
      ∀ (I : Interpretation.{u} ℕ ℕ) (d : I.Domain),
        d ∈ (nablaC sepC (2 ^ sepC.length) r bMask).eval I ↔
          d ∈ (nablaRole r B).eval I := by
  classical
  dsimp only
  set S := alcqSub q.toOntology q.C₀ q.D₀.neg
  set Ttypes := allRealizableTypesALCQ.{u} q.toOntology S
  set sepN := sepFunOfList q rTypes sepC
  let B : Finset (Concept ℕ ℕ) :=
    ((Finset.range (2 ^ sepC.length)).filter fun p => bMask.testBit p).image
      fun p => vPlusAtom Ttypes sepN (decodeMosALCQ q rTypes p)
  have hAtomEq : ∀ p < 2 ^ sepC.length, ∀ (I : Interpretation.{u} ℕ ℕ) (e : I.Domain),
      e ∈ (vPlusAtomC sepC p).eval I ↔
        e ∈ (vPlusAtom Ttypes sepN (decodeMosALCQ q rTypes p)).eval I := by
    intro p _ I e
    rw [mem_eval_vPlusAtomC_iff, mem_eval_vPlusAtom]
    constructor
    · intro h t ht
      obtain ⟨j, hj, rfl⟩ := hRealAll t (mem_allRealizableTypesALCQ_iff.mp ht)
      dsimp only [sepN]
      rw [mem_decodeMosALCQ_iff q hNd hLt p hj, sepFunOfList_getD q hNd hLt hLen hj]
      have hjj := h j (hLen ▸ hj)
      refine ⟨fun hp => hjj.1 hp, fun hp => hjj.2 ?_⟩
      cases hb : p.testBit j
      · rfl
      · exact False.elim (hp hb)
    · intro h j hj
      have hj' : j < rTypes.length := hLen ▸ hj
      have ht : decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) ∈ Ttypes :=
        mem_allRealizableTypesALCQ_iff.mpr (hReal j hj')
      have htj := h _ ht
      dsimp only [sepN] at htj
      rw [mem_decodeMosALCQ_iff q hNd hLt p hj', sepFunOfList_getD q hNd hLt hLen hj'] at htj
      exact ⟨htj.1, fun hp => htj.2 (by rw [hp]; decide)⟩
  refine ⟨B, ?_, fun I d => ?_⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨p, _, rfl⟩
    refine mem_vPlusSet_iff.mpr ⟨decodeMosALCQ q rTypes p, ?_, rfl⟩
    intro t ht
    exact mem_allRealizableTypesALCQ_iff.mpr
      (isMosaicALCQ_iff.mp (decodeMosALCQ_isMosaic q hReal p) t ht)
  · rw [mem_eval_nablaC_iff, mem_eval_nablaRole]
    constructor
    · rintro ⟨hpos, hneg⟩
      refine ⟨fun C hCB => ?_, fun e hre => ?_⟩
      · rcases Finset.mem_image.mp hCB with ⟨p, hp, rfl⟩
        have hpf := Finset.mem_filter.mp hp
        obtain ⟨e, hre, heP⟩ := hpos p (Finset.mem_range.mp hpf.1) hpf.2
        exact ⟨e, hre, (hAtomEq p (Finset.mem_range.mp hpf.1) I e).mp heP⟩
      · obtain ⟨p, hp, hbp, heP⟩ := hneg e hre
        exact ⟨vPlusAtom Ttypes sepN (decodeMosALCQ q rTypes p),
          Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hbp⟩, rfl⟩,
          (hAtomEq p hp I e).mp heP⟩
    · rintro ⟨hpos, hneg⟩
      refine ⟨fun p hp hbp => ?_, fun e hre => ?_⟩
      · have hCB : vPlusAtom Ttypes sepN (decodeMosALCQ q rTypes p) ∈ B :=
          Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hbp⟩, rfl⟩
        obtain ⟨e, hre, heC⟩ := hpos _ hCB
        exact ⟨e, hre, (hAtomEq p hp I e).mpr heC⟩
      · obtain ⟨C, hCB, heC⟩ := hneg e hre
        rcases Finset.mem_image.mp hCB with ⟨p, hp, rfl⟩
        have hpf := Finset.mem_filter.mp hp
        exact ⟨p, Finset.mem_range.mp hpf.1, hpf.2,
          (hAtomEq p (Finset.mem_range.mp hpf.1) I e).mpr heC⟩

/-! ### Step-Preservation Lemmas for Atomic and Existential Elimination -/

/-- Soundness and size bound for one atomic separator elimination step. -/
theorem atomic_step_spec (q : ALCQQuery) {rTypes : List ℕ}
    {sepC : List (Concept ℕ ℕ)} {Eset : Finset (Finset (Finset (Concept ℕ ℕ)))}
    (hNd : rTypes.Nodup)
    (hLt : ∀ j < rTypes.length, rTypes.getD j 0 <
      2 ^ (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)).length)
    (hLen : sepC.length = rTypes.length)
    (hReal : ∀ j < rTypes.length,
      IsRealizableTypeALCQ.{u} q.toOntology (alcqSub q.toOntology q.C₀ q.D₀.neg)
        (decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0)))
    {L : ℕ}
    (hSize : ∀ c ∈ sepC, c.IsALCSig q.toSignature ∧ c.astSize ≤ L)
    (hGen : IsGeneralALCSeparatorALCQ.{u} q.toOntology q.toSignature Eset
      (sepFunOfList q rTypes sepC))
    {mMask A : ℕ} (hA : A ∈ q.sigC)
    (hBad : isBadAtomicALCQ (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)) rTypes mMask A = true) :
    ∃ nextSepC : List (Concept ℕ ℕ),
      buildAtomicSepALCQ (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)) rTypes
          (sepC.map Concept.toPrefixTokens) mMask A = nextSepC.map Concept.toPrefixTokens ∧
      nextSepC.length = rTypes.length ∧
      (∀ c ∈ nextSepC, c.IsALCSig q.toSignature ∧ c.astSize ≤ L + 3) ∧
      IsGeneralALCSeparatorALCQ.{u} q.toOntology q.toSignature
        (insert (decodeMosALCQ q rTypes mMask) Eset) (sepFunOfList q rTypes nextSepC) := by
  classical
  set sub := subListGen (toRawInst q.cis q.C₀ q.D₀.neg)
  set S := alcqSub q.toOntology q.C₀ q.D₀.neg
  set aIdx := sub.idxOf (tokAtom A)
  let nextSepC : List (Concept ℕ ℕ) := (List.range rTypes.length).map fun j =>
    let cur := sepC.getD j .top
    if mMask.testBit j then
      let sepT : Concept ℕ ℕ :=
        if (rTypes.getD j 0).testBit aIdx then .atom A else .neg (.atom A)
      Concept.and sepT cur
    else cur
  have hMapEq : buildAtomicSepALCQ sub rTypes (sepC.map Concept.toPrefixTokens) mMask A =
      nextSepC.map Concept.toPrefixTokens := by
    rw [buildAtomicSepALCQ_eq, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hjLt := List.mem_range.mp hj
    have hget : (sepC.map Concept.toPrefixTokens).getD j tokTop =
        (sepC.getD j .top).toPrefixTokens := by
      rw [getD_eq_getElem' _ _ _ (by simp [hLen, hjLt]),
          getD_eq_getElem' _ _ _ (hLen ▸ hjLt), List.getElem_map]
    dsimp only [Function.comp_apply]
    split_ifs <;> rw [hget] <;> simp [tokAnd_eq, tokAtom_eq, tokNeg_eq]
  have hNextLen : nextSepC.length = rTypes.length := by simp [nextSepC]
  have hASig : (Concept.atom A : Concept ℕ ℕ).IsALCSig q.toSignature :=
    ⟨by simp, (Concept.inSignature_atom A).mpr ((q.toSignature_concepts A).mpr hA)⟩
  have hNextSize : ∀ c ∈ nextSepC, c.IsALCSig q.toSignature ∧ c.astSize ≤ L + 3 := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
    have hjLt : j < sepC.length := hLen ▸ List.mem_range.mp hj
    have hcur : (sepC.getD j .top).IsALCSig q.toSignature ∧ (sepC.getD j .top).astSize ≤ L :=
      hSize _ (by rw [getD_eq_getElem' _ _ _ hjLt]; exact List.getElem_mem hjLt)
    dsimp only
    split_ifs
    · refine ⟨⟨Concept.isALC_and_iff.mpr ⟨hASig.isALC, hcur.1.isALC⟩,
        Concept.inSignature_and_iff.mpr ⟨hASig.inSignature, hcur.1.inSignature⟩⟩, ?_⟩
      simp only [Concept.astSize_and, Concept.astSize_atom]; omega
    · refine ⟨⟨Concept.isALC_and_iff.mpr ⟨Concept.isALC_neg.mpr hASig.isALC, hcur.1.isALC⟩,
        Concept.inSignature_and_iff.mpr
          ⟨Concept.inSignature_neg.mpr hASig.inSignature, hcur.1.inSignature⟩⟩, ?_⟩
      simp only [Concept.astSize_and, Concept.astSize_neg, Concept.astSize_atom]; omega
    · exact ⟨hcur.1, by omega⟩
  -- Unpack `isBadAtomicALCQ`: `atom A ∈ S`, one type has `A`, another does not.
  rw [isBadAtomicALCQ_eq, Bool.and_eq_true, Bool.and_eq_true, List.contains_iff_mem,
      List.any_eq_true, List.any_eq_true] at hBad
  rcases hBad with ⟨⟨hAtomMem, ⟨j₁, hj₁R, hj₁B⟩⟩, ⟨j₂, hj₂R, hj₂B⟩⟩
  have hAtomS : Concept.atom A ∈ S := by
    dsimp only [S]; rw [toOntology_eq q]
    exact (mem_subListGen_iff q.cis q.C₀ q.D₀.neg (.atom A)).mp
      (by simpa [tokAtom_eq] using hAtomMem)
  have hNegAtomS : Concept.neg (Concept.atom A) ∈ S := by
    have hdn : (Concept.atom A).dotNeg ∈ S := by
      dsimp only [S]; rw [alcqSub_eq]
      exact Concept.dotNeg_mem_negClosure_of_closed
        (fun F hF => alcqRawSub_sub hF (Concept.mem_rawSubconcepts_neg F))
        (by rw [← alcqSub_eq]; exact hAtomS)
    simpa [Concept.dotNeg_atom] using hdn
  -- Build the partial separator `sepA` on `T = decodeMosALCQ q rTypes mMask`.
  let sepA : Finset (Concept ℕ ℕ) → Concept ℕ ℕ := fun t =>
    if Concept.atom A ∈ t then Concept.atom A else Concept.neg (Concept.atom A)
  have hPartSep : IsPartialSeparatorALCQ.{u} q.toOntology q.toSignature
      (decodeMosALCQ q rTypes mMask) sepA := by
    refine ⟨?_, ?_, ?_⟩
    · intro t _
      dsimp only [sepA]; split_ifs
      · exact hASig
      · exact ⟨Concept.isALC_neg.mpr hASig.isALC, Concept.inSignature_neg.mpr hASig.inSignature⟩
    · intro t ht
      rw [entailsALCQ_iff]
      intro I hI d hdt
      dsimp only [sepA]; split_ifs with hAt
      · exact (mem_eval_typeConj.mp hdt) (.atom A) hAt
      · rcases isRealizableTypeALCQ_iff.mp
            (isMosaicALCQ_iff.mp (decodeMosALCQ_isMosaic q hReal mMask) t ht) with ⟨J, eJ, _, hteJ⟩
        have hNegMem : Concept.neg (.atom A) ∈ t := by
          rw [hteJ, mem_typeOf_iff] at hAt ⊢
          refine ⟨hNegAtomS, ?_⟩
          rw [Concept.eval_neg, Set.mem_compl_iff]
          exact fun he => hAt ⟨hAtomS, he⟩
        exact (mem_eval_typeConj.mp hdt) (.neg (.atom A)) hNegMem
    · intro I _ d hall
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hj₁B hj₂B
      have hj₁Lt := List.mem_range.mp hj₁R
      have hj₂Lt := List.mem_range.mp hj₂R
      have ht₁Mem : decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j₁ 0) ∈
          decodeMosALCQ q rTypes mMask :=
        (mem_decodeMosALCQ_iff q hNd hLt mMask hj₁Lt).mpr hj₁B.1
      have ht₂Mem : decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j₂ 0) ∈
          decodeMosALCQ q rTypes mMask :=
        (mem_decodeMosALCQ_iff q hNd hLt mMask hj₂Lt).mpr hj₂B.1
      have hAtomS' : Concept.atom A ∈ alcqSub ⟨q.cis.toFinset⟩ q.C₀ q.D₀.neg :=
        toOntology_eq q ▸ hAtomS
      have hA1 : Concept.atom A ∈ decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j₁ 0) :=
        (decodeTypeGen_mem_iff q.cis q.C₀ q.D₀.neg _ _).mpr ⟨hAtomS', by
          simpa [aIdx, sub, tokAtom_eq] using hj₁B.2⟩
      have hA2 : Concept.atom A ∉ decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j₂ 0) := by
        rw [decodeTypeGen_mem_iff]
        rintro ⟨_, hb⟩
        have h2 := hj₂B.2
        dsimp only [aIdx, sub] at h2
        rw [Concept.toPrefixTokens_atom, ← tokAtom_eq, h2] at hb
        cases hb
      have h1 := hall _ ht₁Mem
      have h2 := hall _ ht₂Mem
      dsimp only [sepA] at h1 h2
      simp only [hA1, ite_true, hA2, ite_false, Concept.eval_neg, Set.mem_compl_iff] at h1 h2
      exact h2 h1
  have hIns := isGeneralALCSeparatorALCQ_insert hGen hPartSep
  -- Show `sepFunOfList q rTypes nextSepC` coincides with the `insert` formula on every `t`.
  have hSepEq : sepFunOfList q rTypes nextSepC =
      fun t => if t ∈ decodeMosALCQ q rTypes mMask then
        Concept.and (sepA t) (sepFunOfList q rTypes sepC t)
      else sepFunOfList q rTypes sepC t := by
    funext t
    by_cases htM : t ∈ decodeMosALCQ q rTypes mMask
    · simp only [htM, ↓reduceIte]
      have htEq : ∃ j < rTypes.length, decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) = t := by
        unfold decodeMosALCQ at htM
        rcases Finset.mem_image.mp htM with ⟨j, hj, rfl⟩
        exact ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1, rfl⟩
      rcases htEq with ⟨j, hj, rfl⟩
      have hbit := (mem_decodeMosALCQ_iff q hNd hLt mMask hj).mp htM
      rw [sepFunOfList_getD q hNd hLt hNextLen hj, sepFunOfList_getD q hNd hLt hLen hj]
      have hgetNext : nextSepC.getD j .top =
          Concept.and
            (if (rTypes.getD j 0).testBit aIdx then Concept.atom A
              else Concept.neg (Concept.atom A))
            (sepC.getD j .top) := by
        rw [getD_eq_getElem' _ _ _ (by simp [nextSepC, hj])]
        simp [nextSepC, hbit]
      rw [hgetNext]
      dsimp only [sepA]
      congr 1
      have hiff : Concept.atom A ∈ decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) ↔
          (rTypes.getD j 0).testBit aIdx = true := by
        rw [decodeTypeGen_mem_iff, ← toOntology_eq q, Concept.toPrefixTokens_atom]
        dsimp only [aIdx, sub]; rw [tokAtom_eq]
        exact ⟨fun h => h.2, fun h => ⟨hAtomS, h⟩⟩
      by_cases hcond : (rTypes.getD j 0).testBit aIdx = true
      · simp only [hcond, hiff.mpr hcond, ↓reduceIte]
      · have hcondF : (rTypes.getD j 0).testBit aIdx = false := Bool.eq_false_iff.mpr hcond
        have hnot : ¬ (Concept.atom A ∈ decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0)) :=
          mt hiff.mp hcond
        simp only [hcondF, Bool.false_eq_true, hnot, ↓reduceIte]
    · simp only [htM, ↓reduceIte]
      unfold sepFunOfList
      by_cases htSub : t ⊆ alcqSub q.toOntology q.C₀ q.D₀.neg
      · simp only [htSub, ↓reduceIte]
        set idx := rTypes.idxOf (encodeTypeGen q.cis q.C₀ q.D₀.neg t)
        rw [hNextLen, hLen]
        by_cases hidx : idx < rTypes.length
        · simp only [hidx, ↓reduceIte]
          have hbitFalse : mMask.testBit idx = false := by
            by_contra hnb
            have hbt : mMask.testBit idx = true := by cases hb : mMask.testBit idx <;> simp_all
            have hmemT : decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD idx 0) ∈
                decodeMosALCQ q rTypes mMask :=
              (mem_decodeMosALCQ_iff q hNd hLt mMask hidx).mpr hbt
            have hEnc : rTypes.getD idx 0 = encodeTypeGen q.cis q.C₀ q.D₀.neg t := by
              rw [getD_eq_getElem' _ _ _ hidx]
              exact List.getElem_idxOf hidx
            have htSub' : t ⊆ alcqSub ⟨q.cis.toFinset⟩ q.C₀ q.D₀.neg := toOntology_eq q ▸ htSub
            rw [hEnc, decodeTypeGen_encodeTypeGen q.cis q.C₀ q.D₀.neg htSub'] at hmemT
            exact htM hmemT
          rw [getD_eq_getElem' _ _ _ (by simp [nextSepC, hidx])]
          simp [nextSepC, hbitFalse]
        · simp [hidx]
      · simp [htSub]
  rw [← hSepEq] at hIns
  exact ⟨nextSepC, hMapEq, hNextLen, hNextSize, hIns⟩

private theorem sepFunOfList_update_eq (q : ALCQQuery) {rTypes : List ℕ}
    {sepC nextSepC : List (Concept ℕ ℕ)} {sepT : Finset (Concept ℕ ℕ) → Concept ℕ ℕ}
    (hNd : rTypes.Nodup)
    (hLt : ∀ j < rTypes.length, rTypes.getD j 0 <
      2 ^ (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)).length)
    (hLen : sepC.length = rTypes.length) (hNextLen : nextSepC.length = rTypes.length)
    (mMask : ℕ)
    (hAtMem : ∀ j < rTypes.length, mMask.testBit j = true →
      nextSepC.getD j .top =
        Concept.and (sepT (decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0)))
          (sepC.getD j .top))
    (hAtNot : ∀ j < rTypes.length, mMask.testBit j = false →
      nextSepC.getD j .top = sepC.getD j .top) :
    sepFunOfList q rTypes nextSepC =
      fun t => if t ∈ decodeMosALCQ q rTypes mMask then
        Concept.and (sepT t) (sepFunOfList q rTypes sepC t)
      else sepFunOfList q rTypes sepC t := by
  classical
  funext t
  by_cases htM : t ∈ decodeMosALCQ q rTypes mMask
  · simp only [htM, ↓reduceIte]
    have htEq : ∃ j < rTypes.length, decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) = t := by
      unfold decodeMosALCQ at htM
      rcases Finset.mem_image.mp htM with ⟨j, hj, rfl⟩
      exact ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1, rfl⟩
    rcases htEq with ⟨j, hj, rfl⟩
    have hbit := (mem_decodeMosALCQ_iff q hNd hLt mMask hj).mp htM
    rw [sepFunOfList_getD q hNd hLt hNextLen hj, sepFunOfList_getD q hNd hLt hLen hj,
      hAtMem j hj hbit]
  · simp only [htM, ↓reduceIte]
    unfold sepFunOfList
    by_cases htSub : t ⊆ alcqSub q.toOntology q.C₀ q.D₀.neg
    · simp only [htSub, ↓reduceIte]
      set idx := rTypes.idxOf (encodeTypeGen q.cis q.C₀ q.D₀.neg t)
      rw [hNextLen, hLen]
      by_cases hidx : idx < rTypes.length
      · simp only [hidx, ↓reduceIte]
        have hbitFalse : mMask.testBit idx = false := by
          by_contra hnb
          have hbt : mMask.testBit idx = true := by cases hb : mMask.testBit idx <;> simp_all
          have hmemT : decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD idx 0) ∈
              decodeMosALCQ q rTypes mMask :=
            (mem_decodeMosALCQ_iff q hNd hLt mMask hidx).mpr hbt
          have hEnc : rTypes.getD idx 0 = encodeTypeGen q.cis q.C₀ q.D₀.neg t := by
            rw [getD_eq_getElem' _ _ _ hidx]; exact List.getElem_idxOf hidx
          have htSub' : t ⊆ alcqSub ⟨q.cis.toFinset⟩ q.C₀ q.D₀.neg := toOntology_eq q ▸ htSub
          rw [hEnc, decodeTypeGen_encodeTypeGen q.cis q.C₀ q.D₀.neg htSub'] at hmemT
          exact htM hmemT
        exact hAtNot idx hidx hbitFalse
      · simp [hidx]
    · simp [htSub]

/-- Exact satisfiability soundness/completeness of `satNabla` under 4-EXP padding. -/
theorem satNabla_exact_of_size (q : ALCQQuery) {sepC : List (Concept ℕ ℕ)}
    {pad : ℕ}
    (hSig : ∀ c ∈ sepC, c.IsALCSig q.toSignature)
    (hSize : ∀ c ∈ sepC,
      c.astSize + 1 ≤ 2 ^ (2 ^ (2 ^ ((subListGen (toRawInst q.cis q.C₀ q.D₀.neg)).length + 3))))
    (hK : sepC.length ≤ 2 ^ (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)).length)
    (hPad : 2 ^ (2 ^ (2 ^ (2 ^ ((subListGen (toRawInst q.cis q.C₀ q.D₀.neg)).length +
      q.wordSize + 7)))) ≤ pad)
    {r : ℕ} (hr : r ∈ q.sigR) (tMask bMask : ℕ) :
    satNabla (q.toRaw.1) (subListGen (toRawInst q.cis q.C₀ q.D₀.neg))
        (sepC.map Concept.toPrefixTokens) (2 ^ sepC.length) r tMask bMask pad = true ↔
      SatisfiableALCQ.{u} q.toOntology
        (Concept.and (typeConjC (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)) tMask)
          (nablaC sepC (2 ^ sepC.length) r bMask)) := by
  set sub := subListGen (toRawInst q.cis q.C₀ q.D₀.neg)
  set m := sub.length
  set W := q.wordSize
  set Cq := Concept.and (typeConjC sub tMask) (nablaC sepC (2 ^ sepC.length) r bMask)
  have hTokEq : tokAnd (typeConjTok sub tMask)
      (nablaTok (sepC.map Concept.toPrefixTokens) (2 ^ sepC.length) r bMask) =
      Cq.toPrefixTokens := by
    dsimp only [Cq]
    rw [Concept.toPrefixTokens_and, tokAnd_eq, typeConjC_toPrefixTokens, nablaC_toPrefixTokens]
  rw [satNabla_eq, hTokEq]
  have hLbound : ∀ c ∈ sepC, c.astSize ≤ 2 ^ (2 ^ (2 ^ (m + 3))) - 1 := fun c hc => by
    have := hSize c hc; omega
  have hV : 2 ^ sepC.length ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide) hK
  have hNabAst : (nablaC sepC (2 ^ sepC.length) r bMask).astSize ≤ 2 ^ (2 ^ (2 ^ (m + 4))) := by
    have h1 := nablaC_astSize_le hLbound (2 ^ sepC.length) r bMask
    have h2 : (2 ^ (2 ^ (2 ^ (m + 3))) - 1) + 1 ≤ 2 ^ (2 ^ (2 ^ (m + 3))) := by
      have : 1 ≤ 2 ^ (2 ^ (2 ^ (m + 3))) := Nat.one_le_two_pow; omega
    exact h1.trans (nabla_astSize_le_tower m sepC.length (2 ^ sepC.length) _ hK hV h2)
  have hNabSig : (nablaC sepC (2 ^ sepC.length) r bMask).IsALCSig q.toSignature :=
    nablaC_isALCSig hSig ((q.toSignature_roles r).mpr hr) (2 ^ sepC.length) bMask
  have hNabWord : (nablaC sepC (2 ^ sepC.length) r bMask).wordSize ≤
      (1600 * (W + 1) + 2) * 2 ^ (2 ^ (2 ^ (m + 4))) :=
    (wordSize_le_mul_astSize_of_isALCSig q hNabSig).trans (Nat.mul_le_mul_left _ hNabAst)
  have hTCWord : (typeConjC sub tMask).wordSize ≤ 1 + m * (W + 3) :=
    typeConjC_wordSize_le q tMask
  have hOWord : q.toOntology.wordSize ≤ W := by dsimp only [W]; rw [ALCQQuery.wordSize_eq]; omega
  have hCqWord : q.toOntology.wordSize + Cq.wordSize + 1 ≤
      W + (1 + m * (W + 3) + (1600 * (W + 1) + 2) * 2 ^ (2 ^ (2 ^ (m + 4))) + 1) + 1 := by
    dsimp only [Cq]; rw [Concept.wordSize_and]; omega
  have hSubLen : (subListGen (toRawInst q.cis Cq .top)).length ≤
      2 ^ (2 ^ (2 ^ (m + W + 7))) := by
    have h1 := length_subListGen_eq_card q.cis Cq .top
    have h2 := card_alcqSub_le q.toOntology Cq .top
    rw [toOntology_eq q] at h2
    simp only [Concept.wordSize_top] at h2
    have h3 := sat_query_size_le_tower m W
    have h4 : (⟨q.cis.toFinset⟩ : ALCQOntology ℕ ℕ).wordSize = q.toOntology.wordSize := by
      rw [← toOntology_eq q]
    omega
  have hpad1 : 2 ^ (subListGen (toRawInst q.cis Cq .top)).length ≤ pad :=
    (Nat.pow_le_pow_right (by decide) hSubLen).trans hPad
  have hpad2 : ∏ E ∈ alcqSub ⟨q.cis.toFinset⟩ Cq .top, cardFactor E ≤ pad := by
    have h1 := prod_atLeast_alcqSub_le q.toOntology Cq .top
    rw [toOntology_eq q] at h1
    simp only [Concept.wordSize_top] at h1
    have h2 : q.toOntology.wordSize + Cq.wordSize + 1 ≤ 2 ^ (2 ^ (2 ^ (m + W + 7))) := by
      have := sat_query_size_le_tower m W; omega
    have h4 : (⟨q.cis.toFinset⟩ : ALCQOntology ℕ ℕ).wordSize = q.toOntology.wordSize := by
      rw [← toOntology_eq q]
    exact h1.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans hPad)
  have hraw1 : q.toRaw.1 = q.cis.map fun ci => (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens) := by
    rw [ALCQQuery.toRaw_eq]
  rw [hraw1, toOntology_eq q]
  exact alcqSatExec_eq_true_iff.{u} q.cis Cq hpad1 hpad2

/-- Soundness and size bound for one existential separator elimination step. -/
theorem ex_step_spec (q : ALCQQuery) {rTypes : List ℕ}
    {sepC : List (Concept ℕ ℕ)} {Eset : Finset (Finset (Finset (Concept ℕ ℕ)))} {pad : ℕ}
    (hNd : rTypes.Nodup)
    (hLt : ∀ j < rTypes.length, rTypes.getD j 0 <
      2 ^ (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)).length)
    (hLen : sepC.length = rTypes.length)
    {L : ℕ}
    (hSize : ∀ c ∈ sepC, c.IsALCSig q.toSignature ∧ c.astSize ≤ L)
    (hGen : IsGeneralALCSeparatorALCQ.{u} q.toOntology q.toSignature Eset
      (sepFunOfList q rTypes sepC))
    {mMask r : ℕ} (hr : r ∈ q.sigR)
    (hSatExact : ∀ tMask bMask,
      satNabla q.toRaw.1 (subListGen (toRawInst q.cis q.C₀ q.D₀.neg))
          (sepC.map Concept.toPrefixTokens) (2 ^ rTypes.length) r tMask bMask pad = true ↔
        SatisfiableALCQ.{u} q.toOntology
          (Concept.and (typeConjC (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)) tMask)
            (nablaC sepC (2 ^ rTypes.length) r bMask)))
    (hBad : isBadExALCQ q.toRaw.1 (subListGen (toRawInst q.cis q.C₀ q.D₀.neg))
        (sepC.map Concept.toPrefixTokens) rTypes (2 ^ rTypes.length)
        (2 ^ (2 ^ rTypes.length)) pad mMask r = true) :
    ∃ nextSepC : List (Concept ℕ ℕ),
      buildExSepALCQ q.toRaw.1 (subListGen (toRawInst q.cis q.C₀ q.D₀.neg))
          (sepC.map Concept.toPrefixTokens) rTypes (2 ^ rTypes.length)
          (2 ^ (2 ^ rTypes.length)) pad mMask r = nextSepC.map Concept.toPrefixTokens ∧
      nextSepC.length = rTypes.length ∧
      (∀ c ∈ nextSepC, c.IsALCSig q.toSignature ∧
        c.astSize + 1 ≤
          (2 * rTypes.length + 4) * (4 * rTypes.length + 23) *
            (2 ^ rTypes.length + 1) * (2 ^ (2 ^ rTypes.length) + 1) * (L + 1)) ∧
      IsGeneralALCSeparatorALCQ.{u} q.toOntology q.toSignature
        (insert (decodeMosALCQ q rTypes mMask) Eset) (sepFunOfList q rTypes nextSepC) := by
  classical
  set sub := subListGen (toRawInst q.cis q.C₀ q.D₀.neg)
  set K := rTypes.length
  set nV := 2 ^ K
  set nSV := 2 ^ nV
  set j0 := firstMemberIdx K mMask
  let deltaC : ℕ → Concept ℕ ℕ := fun tMask =>
    foldBigOr ((List.range nSV).flatMap fun bMask =>
      if satNabla q.toRaw.1 sub (sepC.map Concept.toPrefixTokens) nV r tMask bMask pad then
        [nablaC sepC nV r bMask]
      else [])
  let deltasC : List (Concept ℕ ℕ) := (List.range K).map fun j =>
    if mMask.testBit j then deltaC (rTypes.getD j 0) else .top
  let sepJ0C : Concept ℕ ℕ := Concept.neg (foldBigAnd ((List.range K).flatMap fun j =>
    if mMask.testBit j && !(j == j0) then [deltasC.getD j .top] else []))
  let nextSepC : List (Concept ℕ ℕ) := (List.range K).map fun j =>
    let cur := sepC.getD j .top
    if mMask.testBit j then
      let sepT := if j == j0 then sepJ0C else deltasC.getD j .top
      Concept.and sepT cur
    else cur
  have hDeltaTok : ∀ tMask, (deltaC tMask).toPrefixTokens =
      deltaTok q.toRaw.1 sub (sepC.map Concept.toPrefixTokens) nV nSV r tMask pad := by
    intro tMask
    dsimp only [deltaC]
    rw [toPrefixTokens_foldBigOr, deltaTok_eq]
    congr 1
    rw [List.map_flatMap]
    refine List.flatMap_congr fun bMask _ => ?_
    split_ifs <;> simp [nablaC_toPrefixTokens]
  have hDeltasTok : deltasC.map Concept.toPrefixTokens = (List.range K).map fun j =>
      if mMask.testBit j then
        deltaTok q.toRaw.1 sub (sepC.map Concept.toPrefixTokens) nV nSV r (rTypes.getD j 0) pad
      else tokTop := by
    rw [List.map_map]
    refine List.map_congr_left fun j _ => ?_
    dsimp only [Function.comp_apply]
    split_ifs <;> simp [hDeltaTok, tokTop_eq]
  have hDeltasGet : ∀ j < K, (deltasC.map Concept.toPrefixTokens).getD j tokTop =
      (deltasC.getD j .top).toPrefixTokens := fun j hj => by
    rw [getD_eq_getElem' _ _ _
          (by simp only [deltasC, List.length_map, List.length_range]; exact hj),
        getD_eq_getElem' _ _ _
          (by simp only [deltasC, List.length_map, List.length_range]; exact hj),
        List.getElem_map]
  have hSepJ0Tok : sepJ0C.toPrefixTokens =
      tokNeg (tokBigAnd ((List.range K).flatMap fun j =>
        if mMask.testBit j && !(j == j0) then
          [(deltasC.map Concept.toPrefixTokens).getD j tokTop]
        else [])) := by
    dsimp only [sepJ0C]
    rw [Concept.toPrefixTokens_neg, toPrefixTokens_foldBigAnd, tokNeg_eq]
    congr 2
    rw [List.map_flatMap]
    refine List.flatMap_congr fun j hj => ?_
    have hjLt := List.mem_range.mp hj
    split_ifs
    · simp only [List.map_singleton]; rw [hDeltasGet j hjLt]
    · simp
  have hMapEq : buildExSepALCQ q.toRaw.1 sub (sepC.map Concept.toPrefixTokens) rTypes nV nSV pad
      mMask r = nextSepC.map Concept.toPrefixTokens := by
    rw [buildExSepALCQ_eq, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hjLt := List.mem_range.mp hj
    have hgetCur : (sepC.map Concept.toPrefixTokens).getD j tokTop =
        (sepC.getD j .top).toPrefixTokens := by
      rw [getD_eq_getElem' _ _ _ (by simp only [List.length_map, hLen]; exact hjLt),
          getD_eq_getElem' _ _ _ (hLen ▸ hjLt), List.getElem_map]
    dsimp only [Function.comp_apply]
    have hKeq : rTypes.length = K := rfl
    have hj0eq : firstMemberIdx K mMask = j0 := rfl
    simp only [hKeq, ← hDeltasTok, hj0eq, ← hSepJ0Tok]
    by_cases hm : mMask.testBit j = true
    · simp only [hm, ↓reduceIte]
      by_cases hj0 : (j == j0) = true
      · simp only [hj0, ↓reduceIte, hgetCur, tokAnd_eq, Concept.toPrefixTokens_and]
      · have hj0f : (j == j0) = false := Bool.eq_false_iff.mpr hj0
        simp only [hj0f, Bool.false_eq_true, ↓reduceIte, hgetCur, hDeltasGet j hjLt,
          tokAnd_eq, Concept.toPrefixTokens_and]
    · have hmf : mMask.testBit j = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte, hgetCur]
  have hNextLen : nextSepC.length = K := by simp [nextSepC]
  -- Signature and size bounds for `deltaC`, `sepJ0C`, `nextSepC`.
  have hDeltaSig : ∀ tMask, (deltaC tMask).IsALCSig q.toSignature := fun tMask => by
    refine isALCSig_foldBigOr fun E hE => ?_
    rw [List.mem_flatMap] at hE
    rcases hE with ⟨bMask, _, hIn⟩
    split_ifs at hIn
    · simp only [List.mem_singleton] at hIn; subst hIn
      exact nablaC_isALCSig (fun c hc => (hSize c hc).1) ((q.toSignature_roles r).mpr hr) nV bMask
    · cases hIn
  set D := (nSV + 1) * (nV + 1) * (4 * K + 23) * (L + 1)
  have hDeltaSize : ∀ tMask, (deltaC tMask).astSize ≤ D := fun tMask => by
    set N := (nV + 1) * (4 * K + 17) * (L + 1)
    have h1 : (deltaC tMask).astSize ≤ 2 + nSV * (N + 4) := by
      refine (astSize_foldBigOr_le (L := N) fun E hE => ?_).trans ?_
      · rw [List.mem_flatMap] at hE
        rcases hE with ⟨bMask, _, hIn⟩
        split_ifs at hIn
        · simp only [List.mem_singleton] at hIn; subst hIn
          simpa [N, hLen] using nablaC_astSize_le (fun c hc => (hSize c hc).2) nV r bMask
        · cases hIn
      · have hlen := flatMap_ite_singleton_length_le (List.range nSV)
          (fun b => satNabla q.toRaw.1 sub (sepC.map Concept.toPrefixTokens) nV r tMask b pad)
          (fun b => nablaC sepC nV r b)
        rw [List.length_range] at hlen
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) 2
    have hN : N + 4 ≤ (nV + 1) * (4 * K + 21) * (L + 1) := by dsimp only [N]; nlinarith
    have h2 : 2 + nSV * ((nV + 1) * (4 * K + 21) * (L + 1)) ≤ D := by dsimp only [D]; nlinarith
    exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hN) 2 |>.trans h2)
  have hDeltasSpec : ∀ j < K, (deltasC.getD j .top).IsALCSig q.toSignature ∧
      (deltasC.getD j .top).astSize ≤ D := fun j hj => by
    rw [getD_eq_getElem' _ _ _
      (by simp only [deltasC, List.length_map, List.length_range]; exact hj)]
    simp only [deltasC, List.getElem_map, List.getElem_range]
    split_ifs
    · exact ⟨hDeltaSig _, hDeltaSize _⟩
    · refine ⟨⟨by simp, by simp⟩, ?_⟩
      have hD1 : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
        (Nat.succ_pos _)) (Nat.succ_pos _)
      simp only [Concept.astSize_top]; exact hD1
  have hSepJ0Sig : sepJ0C.IsALCSig q.toSignature := by
    have hand : (foldBigAnd ((List.range K).flatMap fun j =>
        if mMask.testBit j && !(j == j0) then [deltasC.getD j .top] else [])).IsALCSig
        q.toSignature := by
      refine isALCSig_foldBigAnd fun E hE => ?_
      rw [List.mem_flatMap] at hE
      rcases hE with ⟨j, hj, hIn⟩
      split_ifs at hIn
      · simp only [List.mem_singleton] at hIn; subst hIn
        exact (hDeltasSpec j (List.mem_range.mp hj)).1
      · cases hIn
    exact ⟨Concept.isALC_neg.mpr hand.isALC, Concept.inSignature_neg.mpr hand.inSignature⟩
  have hSepJ0Size : sepJ0C.astSize ≤ 2 + K * (D + 1) := by
    dsimp only [sepJ0C]; rw [Concept.astSize_neg]
    have h1 := astSize_foldBigAnd_le (L := D) (cs := (List.range K).flatMap fun j =>
        if mMask.testBit j && !(j == j0) then [deltasC.getD j .top] else []) fun E hE => by
      rw [List.mem_flatMap] at hE
      rcases hE with ⟨j, hj, hIn⟩
      split_ifs at hIn
      · simp only [List.mem_singleton] at hIn; subst hIn
        exact (hDeltasSpec j (List.mem_range.mp hj)).2
      · cases hIn
    have hlen := flatMap_ite_singleton_length_le (List.range K)
      (fun j => mMask.testBit j && !(j == j0)) (fun j => deltasC.getD j .top)
    rw [List.length_range] at hlen
    have h2 : (foldBigAnd _).astSize ≤ 1 + K * (D + 1) :=
      h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) 1)
    omega
  have hNextSize : ∀ c ∈ nextSepC, c.IsALCSig q.toSignature ∧
      c.astSize + 1 ≤
        (2 * K + 4) * (4 * K + 23) * (nV + 1) * (nSV + 1) * (L + 1) := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
    have hjLt := List.mem_range.mp hj
    have hcur : (sepC.getD j .top).IsALCSig q.toSignature ∧ (sepC.getD j .top).astSize ≤ L :=
      hSize _ (by rw [getD_eq_getElem' _ _ _ (hLen ▸ hjLt)]; exact List.getElem_mem _)
    have hDfac : 2 ≤ (nSV + 1) * (nV + 1) * (4 * K + 23) := by
      have h1 : 1 ≤ (nSV + 1) * (nV + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      nlinarith
    have hDge : L + 1 ≤ D := by dsimp only [D]; nlinarith
    have hDpos : 2 ≤ D := by dsimp only [D]; nlinarith
    have hGoalEq : (2 * K + 4) * (4 * K + 23) * (nV + 1) * (nSV + 1) * (L + 1) =
        (2 * K + 4) * D := by dsimp only [D]; ring
    rw [hGoalEq]
    split_ifs
    · refine ⟨⟨Concept.isALC_and_iff.mpr ⟨hSepJ0Sig.isALC, hcur.1.isALC⟩,
        Concept.inSignature_and_iff.mpr ⟨hSepJ0Sig.inSignature, hcur.1.inSignature⟩⟩, ?_⟩
      simp only [Concept.astSize_and]; nlinarith
    · have hd := hDeltasSpec j hjLt
      refine ⟨⟨Concept.isALC_and_iff.mpr ⟨hd.1.isALC, hcur.1.isALC⟩,
        Concept.inSignature_and_iff.mpr ⟨hd.1.inSignature, hcur.1.inSignature⟩⟩, ?_⟩
      simp only [Concept.astSize_and]; nlinarith
    · exact ⟨hcur.1, by nlinarith⟩
  -- Unpack `isBadExALCQ`: `mMask` is nonempty (`j0 < K` and `mMask.testBit j0 = true`) and
  -- no `bMask < nSV` makes `typeConj t ⊓ nablaC bMask` satisfiable for all `t ∈ T`.
  rw [isBadExALCQ_eq, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hBad
  rcases hBad with ⟨⟨jAny, hjAnyR, hjAnyBit⟩, hNoCommon⟩
  have hFiltNe : ((List.range K).filter fun j => mMask.testBit j) ≠ [] := by
    intro hemp
    have hmem : jAny ∈ (List.range K).filter fun j => mMask.testBit j :=
      List.mem_filter.mpr ⟨hjAnyR, hjAnyBit⟩
    rw [hemp] at hmem; cases hmem
  have hj0Mem : j0 ∈ (List.range K).filter fun j => mMask.testBit j := by
    dsimp only [j0]; rw [firstMemberIdx_eq]
    cases hf : (List.range K).filter (fun j => mMask.testBit j) with
    | nil => exact False.elim (hFiltNe hf)
    | cons a as => simp
  have hj0Lt : j0 < K := List.mem_range.mp (List.mem_filter.mp hj0Mem).1
  have hj0Bit : mMask.testBit j0 = true := (List.mem_filter.mp hj0Mem).2
  set t0 := decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j0 0)
  have ht0Mem : t0 ∈ decodeMosALCQ q rTypes mMask :=
    (mem_decodeMosALCQ_iff q hNd hLt mMask hj0Lt).mpr hj0Bit
  -- Every realizable type `t_j` satisfies `O ⊨ typeConj t_j ⊑ deltaC (rTypes.getD j 0)`.
  have hEntDelta : ∀ j < K,
      EntailsALCQ.{u} q.toOntology
        (typeConj (decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0)))
        (deltaC (rTypes.getD j 0)) := by
    intro j hj
    rw [entailsALCQ_iff]
    intro I hI d hdt
    -- Build the unique bitmask `bMask < nSV` of `V⁺`-atoms witnessed by `r`-successors of `d`.
    let P : ℕ → Bool := fun p =>
      decide (∃ e : I.Domain, I.interpR r d e ∧ e ∈ (vPlusAtomC sepC p).eval I)
    let bMask : ℕ := (List.range nV).foldl (fun acc p => if P p then acc + 2 ^ p else acc) 0
    have hbSpec : bMask < nSV ∧ ∀ p < nV, bMask.testBit p = P p := testBit_encode_range nV P
    have hdNab : d ∈ (nablaC sepC nV r bMask).eval I := by
      have hlenEq : 2 ^ sepC.length = nV := by rw [hLen]
      rw [← hlenEq, mem_eval_nablaC_iff]
      refine ⟨fun p hp hbp => ?_, fun e hre => ?_⟩
      · rw [hlenEq] at hp
        rw [hbSpec.2 p hp] at hbp
        exact of_decide_eq_true hbp
      · obtain ⟨p, hp, heP⟩ := vPlusAtomC_partition sepC I e
        refine ⟨p, hp, ?_, heP⟩
        rw [hbSpec.2 p (hlenEq ▸ hp)]
        exact decide_eq_true ⟨e, hre, heP⟩
    have hSat : satNabla q.toRaw.1 sub (sepC.map Concept.toPrefixTokens) nV r
        (rTypes.getD j 0) bMask pad = true := by
      rw [hSatExact]
      refine satisfiableALCQ_iff.mpr ⟨I, hI, d, ?_⟩
      rw [Concept.eval_and, Set.mem_inter_iff]
      exact ⟨(mem_eval_typeConjC_iff q.cis q.C₀ q.D₀.neg _ I d).mpr hdt, hdNab⟩
    dsimp only [deltaC]
    rw [mem_eval_foldBigOr]
    refine ⟨nablaC sepC nV r bMask, ?_, hdNab⟩
    rw [List.mem_flatMap]
    exact ⟨bMask, List.mem_range.mpr hbSpec.1, by simp only [hSat, ↓reduceIte, List.mem_singleton]⟩
  -- Define partial separator `sepT` matching `buildExSepALCQ`.
  let sepT : Finset (Concept ℕ ℕ) → Concept ℕ ℕ := fun t =>
    if t = t0 then sepJ0C
    else
      let idx := rTypes.idxOf (encodeTypeGen q.cis q.C₀ q.D₀.neg t)
      deltasC.getD idx .top
  have hPartSep : IsPartialSeparatorALCQ.{u} q.toOntology q.toSignature
      (decodeMosALCQ q rTypes mMask) sepT := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      dsimp only [sepT]; split_ifs
      · exact hSepJ0Sig
      · unfold decodeMosALCQ at ht
        rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
        have hjLt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hidx : rTypes.idxOf (encodeTypeGen q.cis q.C₀ q.D₀.neg
            (decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0))) = j := by
          rw [encodeTypeGen_decodeTypeGen _ _ _ (hLt j hjLt), getD_eq_getElem' _ _ _ hjLt]
          exact List.Nodup.idxOf_getElem hNd j hjLt
        rw [hidx]
        exact (hDeltasSpec j hjLt).1
    · intro t ht
      unfold decodeMosALCQ at ht
      rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
      have hjf := Finset.mem_filter.mp hj
      have hjLt := Finset.mem_range.mp hjf.1
      have hjBit := hjf.2
      have hidx : rTypes.idxOf (encodeTypeGen q.cis q.C₀ q.D₀.neg
          (decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0))) = j := by
        rw [encodeTypeGen_decodeTypeGen _ _ _ (hLt j hjLt), getD_eq_getElem' _ _ _ hjLt]
        exact List.Nodup.idxOf_getElem hNd j hjLt
      by_cases hjj0 : j = j0
      · subst hjj0
        dsimp only [sepT]
        simp only [t0, ↓reduceIte]
        rw [entailsALCQ_iff]
        intro I hI d hdt0
        dsimp only [sepJ0C]
        rw [Concept.eval_neg, Set.mem_compl_iff]
        intro hall
        -- Extract the unique `bMask < nSV` realized at `d`.
        let P : ℕ → Bool := fun p =>
          decide (∃ e : I.Domain, I.interpR r d e ∧ e ∈ (vPlusAtomC sepC p).eval I)
        let bMask : ℕ := (List.range nV).foldl (fun acc p => if P p then acc + 2 ^ p else acc) 0
        have hbSpec : bMask < nSV ∧ ∀ p < nV, bMask.testBit p = P p := testBit_encode_range nV P
        have hdNab : d ∈ (nablaC sepC nV r bMask).eval I := by
          have hlenEq : 2 ^ sepC.length = nV := by rw [hLen]
          rw [← hlenEq, mem_eval_nablaC_iff]
          refine ⟨fun p hp hbp => ?_, fun e hre => ?_⟩
          · rw [hlenEq] at hp; rw [hbSpec.2 p hp] at hbp; exact of_decide_eq_true hbp
          · obtain ⟨p, hp, heP⟩ := vPlusAtomC_partition sepC I e
            exact ⟨p, hp, by rw [hbSpec.2 p (hlenEq ▸ hp)]; exact decide_eq_true ⟨e, hre, heP⟩, heP⟩
        have hbUniq : ∀ b' < nSV, d ∈ (nablaC sepC nV r b').eval I → b' = bMask := by
          intro b' hb' hNab'
          have hlenEq : 2 ^ sepC.length = nV := by rw [hLen]
          rw [← hlenEq, mem_eval_nablaC_iff] at hNab'
          apply Nat.eq_of_testBit_eq
          intro p
          by_cases hp : p < nV
          · rw [hbSpec.2 p hp]
            by_cases hbp : b'.testBit p = true
            · rw [hbp]
              obtain ⟨e, hre, heP⟩ := hNab'.1 p (hlenEq.symm ▸ hp) hbp
              exact (decide_eq_true ⟨e, hre, heP⟩).symm
            · have hbf : b'.testBit p = false := by cases hb : b'.testBit p <;> simp_all
              rw [hbf]
              symm; rw [decide_eq_false_iff_not]
              rintro ⟨e, hre, heP⟩
              obtain ⟨p', hp', hbp', heP'⟩ := hNab'.2 e hre
              have hEq : p' = p := vPlusAtomC_disjoint sepC hp' (hlenEq.symm ▸ hp) heP' heP
              rw [hEq] at hbp'; exact hbp hbp'
          · rw [testBit_lt_two_pow_iff_lt b' nV hb' p (by omega),
                testBit_lt_two_pow_iff_lt bMask nV hbSpec.1 p (by omega)]
        -- Contradict `hNoCommon bMask`: every active `u` has `satNabla = true`.
        have hBadB := hNoCommon bMask (List.mem_range.mpr hbSpec.1)
        rw [Bool.not_eq_true', List.all_eq_false] at hBadB
        rcases hBadB with ⟨u, huR, huF⟩
        have huLt := List.mem_range.mp huR
        split_ifs at huF with huBit
        · by_cases huj : u = j0
          · subst huj
            have hsat : satNabla q.toRaw.1 sub (sepC.map Concept.toPrefixTokens) nV r
                (rTypes.getD j0 0) bMask pad = true := by
              rw [hSatExact]
              exact satisfiableALCQ_iff.mpr ⟨I, hI, d, by
                rw [Concept.eval_and, Set.mem_inter_iff]
                exact ⟨(mem_eval_typeConjC_iff q.cis q.C₀ q.D₀.neg _ I d).mpr hdt0, hdNab⟩⟩
            rw [hsat] at huF; exact huF rfl
          · have hInAnd : deltasC.getD u .top ∈ (List.range K).flatMap fun i =>
                if mMask.testBit i && !(i == j0) then [deltasC.getD i .top] else [] := by
              rw [List.mem_flatMap]
              refine ⟨u, huR, ?_⟩
              have hne : (u == j0) = false := beq_false_of_ne huj
              simp [huBit, hne]
            have hdu : d ∈ (deltasC.getD u .top).eval I :=
              (mem_eval_foldBigAnd I d _).mp hall _ hInAnd
            have hgetU : deltasC.getD u .top = deltaC (rTypes.getD u 0) := by
              rw [getD_eq_getElem' _ _ _
                (by simp only [deltasC, List.length_map, List.length_range]; exact huLt)]
              simp [deltasC, huBit]
            rw [hgetU] at hdu; dsimp only [deltaC] at hdu; rw [mem_eval_foldBigOr] at hdu
            rcases hdu with ⟨_, hmem, hdNab'⟩
            rw [List.mem_flatMap] at hmem
            rcases hmem with ⟨b', hb'R, hIn⟩
            split_ifs at hIn with hsat'
            · simp only [List.mem_singleton] at hIn; subst hIn
              have hEqB := hbUniq b' (List.mem_range.mp hb'R) hdNab'
              rw [hEqB] at hsat'
              rw [hsat'] at huF; exact huF rfl
            · cases hIn
        · exact huF rfl
      · have hneT : decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) ≠ t0 := by
          intro hEq
          have h1 := congrArg (encodeTypeGen q.cis q.C₀ q.D₀.neg) hEq
          rw [encodeTypeGen_decodeTypeGen _ _ _ (hLt j hjLt),
              encodeTypeGen_decodeTypeGen _ _ _ (hLt j0 hj0Lt),
              getD_eq_getElem' _ _ _ hjLt, getD_eq_getElem' _ _ _ hj0Lt] at h1
          exact hjj0 ((List.Nodup.getElem_inj_iff hNd).mp h1)
        dsimp only [sepT]
        simp only [hneT, ↓reduceIte]
        rw [hidx]
        have hgetJ : deltasC.getD j .top = deltaC (rTypes.getD j 0) := by
          rw [getD_eq_getElem' _ _ _
            (by simp only [deltasC, List.length_map, List.length_range]; exact hjLt)]
          simp [deltasC, hjBit]
        rw [hgetJ]
        exact hEntDelta j hjLt
    · intro I _ d hall
      have hdt0 := hall t0 ht0Mem
      dsimp only [sepT] at hdt0
      simp only [↓reduceIte] at hdt0
      dsimp only [sepJ0C] at hdt0
      rw [Concept.eval_neg, Set.mem_compl_iff] at hdt0
      apply hdt0
      rw [mem_eval_foldBigAnd]
      intro E hE
      rw [List.mem_flatMap] at hE
      rcases hE with ⟨j, hjR, hIn⟩
      have hjLt := List.mem_range.mp hjR
      split_ifs at hIn with hcond
      · simp only [List.mem_singleton] at hIn; subst hIn
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hcond
        have htMem : decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) ∈
            decodeMosALCQ q rTypes mMask :=
          (mem_decodeMosALCQ_iff q hNd hLt mMask hjLt).mpr hcond.1
        have hdt := hall _ htMem
        have hneT : decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) ≠ t0 := by
          intro hEq
          have h1 := congrArg (encodeTypeGen q.cis q.C₀ q.D₀.neg) hEq
          rw [encodeTypeGen_decodeTypeGen _ _ _ (hLt j hjLt),
              encodeTypeGen_decodeTypeGen _ _ _ (hLt j0 hj0Lt),
              getD_eq_getElem' _ _ _ hjLt, getD_eq_getElem' _ _ _ hj0Lt] at h1
          exact hcond.2 ((List.Nodup.getElem_inj_iff hNd).mp h1)
        have hidx : rTypes.idxOf (encodeTypeGen q.cis q.C₀ q.D₀.neg
            (decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0))) = j := by
          rw [encodeTypeGen_decodeTypeGen _ _ _ (hLt j hjLt), getD_eq_getElem' _ _ _ hjLt]
          exact List.Nodup.idxOf_getElem hNd j hjLt
        dsimp only [sepT] at hdt
        simp only [hneT, ↓reduceIte] at hdt
        rwa [hidx] at hdt
      · cases hIn
  have hIns := isGeneralALCSeparatorALCQ_insert hGen hPartSep
  have hSepEq := sepFunOfList_update_eq (sepT := sepT) q hNd hLt hLen hNextLen mMask
    (fun j hj hbit => by
      rw [getD_eq_getElem' _ _ _
        (by simp only [nextSepC, List.length_map, List.length_range]; exact hj)]
      simp only [nextSepC, List.getElem_map, List.getElem_range, hbit, ↓reduceIte]
      congr 1
      dsimp only [sepT]
      by_cases hjj0 : j = j0
      · subst hjj0; simp only [beq_self_eq_true, ↓reduceIte, t0]
      · have hneT : decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) ≠ t0 := by
          intro hEq
          have h1 := congrArg (encodeTypeGen q.cis q.C₀ q.D₀.neg) hEq
          rw [encodeTypeGen_decodeTypeGen _ _ _ (hLt j hj),
              encodeTypeGen_decodeTypeGen _ _ _ (hLt j0 hj0Lt),
              getD_eq_getElem' _ _ _ hj, getD_eq_getElem' _ _ _ hj0Lt] at h1
          exact hjj0 ((List.Nodup.getElem_inj_iff hNd).mp h1)
        have hidx : rTypes.idxOf (encodeTypeGen q.cis q.C₀ q.D₀.neg
            (decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0))) = j := by
          rw [encodeTypeGen_decodeTypeGen _ _ _ (hLt j hj), getD_eq_getElem' _ _ _ hj]
          exact List.Nodup.idxOf_getElem hNd j hj
        have hneB : (j == j0) = false := beq_false_of_ne hjj0
        simp only [hneB, Bool.false_eq_true, hneT, ↓reduceIte, hidx])
    (fun j hj hbit => by
      rw [getD_eq_getElem' _ _ _
        (by simp only [nextSepC, List.length_map, List.length_range]; exact hj)]
      simp only [nextSepC, List.getElem_map, List.getElem_range, hbit, Bool.false_eq_true,
        ↓reduceIte])
  rw [← hSepEq] at hIns
  exact ⟨nextSepC, hMapEq, hNextLen, hNextSize, hIns⟩


end Papers.arxiv_2507_15689
