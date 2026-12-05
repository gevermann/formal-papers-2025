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
import Papers.arxiv_2507_15689.ALCQMosSpec
import Mathlib.Tactic.Ring

/-!
# Correctness and 3-Exponential Concept Size Bound for Executable ALCQ Interpolation

This module proves fixed-point soundness, token parity, the unconditional 3-exponential syntactic
`wordSize` bound, and full `IsALCInterpolantALCQ` correctness for `alcqInterpolant` (Section 4 of
`arXiv:2507.15689`, `main.tex:545--645`).

## Main results

* `Papers.arxiv_2507_15689.alcqInterpolant_toPrefixTokens`: the prefix tokens of
  `alcqInterpolant q` equal `alcqInterpolantTokPad q.toRaw (2^(2^(2^(2^(νALCQ q.toRaw)))))`.
* `Papers.arxiv_2507_15689.alcqInterpolant_wordSize_le`: unconditional 3-exponential syntactic
  `wordSize` bound `≤ 2 ^ (2 ^ (2 ^ (8 * (q.wordSize + 1))))`.
* `Papers.arxiv_2507_15689.alcqInterpolant_correct`: whenever an `ALC(Σ)` interpolant exists
  for `q`, `alcqInterpolant q` is an `ALC(Σ)` interpolant for `q`.
-/

public section

namespace Papers.arxiv_2507_15689

universe u

open Turing.MultiTapeTM

/-! ### Fixed-Point Soundness and Main Inductive Invariant -/

private theorem toOntology_eq (q : ALCQQuery) : q.toOntology = ⟨q.cis.toFinset⟩ := by
  cases h : q.toOntology with
  | mk cis =>
    have hcis := q.toOntology_cis
    rw [h] at hcis
    exact congrArg ALCQOntology.mk hcis

private theorem fixed_point_no_bad_mosaic (q : ALCQQuery) {rTypes : List ℕ}
    {sepC : List (Concept ℕ ℕ)} {elim : List ℕ} {pad : ℕ}
    (hNd : rTypes.Nodup)
    (hLt : ∀ j < rTypes.length, rTypes.getD j 0 <
      2 ^ (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)).length)
    (hLen : sepC.length = rTypes.length)
    (hReal : ∀ j < rTypes.length,
      IsRealizableTypeALCQ.{u} q.toOntology (alcqSub q.toOntology q.C₀ q.D₀.neg)
        (decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0)))
    (hRealAll : ∀ t, IsRealizableTypeALCQ.{u} q.toOntology (alcqSub q.toOntology q.C₀ q.D₀.neg) t →
      ∃ j < rTypes.length, decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) = t)
    (hGen : IsGeneralALCSeparatorALCQ.{u} q.toOntology q.toSignature
      (elim.toFinset.image (decodeMosALCQ q rTypes)) (sepFunOfList q rTypes sepC))
    (hSatExact : ∀ r ∈ q.sigR, ∀ tMask bMask,
      satNabla q.toRaw.1 (subListGen (toRawInst q.cis q.C₀ q.D₀.neg))
          (sepC.map Concept.toPrefixTokens) (2 ^ rTypes.length) r tMask bMask pad = true ↔
        SatisfiableALCQ.{u} q.toOntology
          (Concept.and (typeConjC (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)) tMask)
            (nablaC sepC (2 ^ rTypes.length) r bMask)))
    (hNoAtom : ∀ mMask < 2 ^ rTypes.length, mMask ∉ elim →
      ∀ A ∈ q.sigC,
        isBadAtomicALCQ (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)) rTypes mMask A = false)
    (hNoEx : ∀ mMask < 2 ^ rTypes.length, mMask ∉ elim →
      ∀ r ∈ q.sigR,
        isBadExALCQ q.toRaw.1 (subListGen (toRawInst q.cis q.C₀ q.D₀.neg))
          (sepC.map Concept.toPrefixTokens) rTypes (2 ^ rTypes.length)
          (2 ^ (2 ^ rTypes.length)) pad mMask r = false) :
    let S := alcqSub q.toOntology q.C₀ q.D₀.neg
    let Eset := elim.toFinset.image (decodeMosALCQ q rTypes)
    let Mstar := allMosaicsALCQ.{u} q.toOntology S \ Eset
    ∀ T ∈ Mstar, ¬ IsBadMosaicALCQ.{u} q.toOntology S q.toSignature Mstar T := by
  classical
  dsimp only
  set sub := subListGen (toRawInst q.cis q.C₀ q.D₀.neg)
  set S := alcqSub q.toOntology q.C₀ q.D₀.neg
  set Eset := elim.toFinset.image (decodeMosALCQ q rTypes)
  set Mstar := allMosaicsALCQ.{u} q.toOntology S \ Eset
  intro T hTM hBad
  rcases Finset.mem_sdiff.mp hTM with ⟨hAllT, hNotE⟩
  have hMosT := mem_allMosaicsALCQ_iff.mp hAllT
  obtain ⟨mMask, hmLt, rfl⟩ := exists_mask_decodeMosALCQ q hNd hLt hRealAll hMosT
  have hmNotElim : mMask ∉ elim := fun hIn =>
    hNotE (Finset.mem_image.mpr ⟨mMask, List.mem_toFinset.mpr hIn, rfl⟩)
  rw [isBadMosaicALCQ_iff] at hBad
  rcases hBad with hNoAtomT | hNoExT
  · -- Contradict `hNoAtom`: `T` must satisfy atomic consistency.
    apply hNoAtomT
    rw [satisfiesAtomicConsistencyALCQ_iff]
    have hImp : ∀ t₁ ∈ decodeMosALCQ q rTypes mMask, ∀ t₂ ∈ decodeMosALCQ q rTypes mMask,
        ∀ A ∈ q.toSignature.concepts, Concept.atom A ∈ t₁ → Concept.atom A ∈ t₂ := by
      intro t₁ ht₁ t₂ ht₂ A hA hAt₁
      have hAsig : A ∈ q.sigC := (q.toSignature_concepts A).mp hA
      have hAtomS : Concept.atom A ∈ S :=
        isRealizableTypeALCQ_subset (isMosaicALCQ_iff.mp hMosT t₁ ht₁) hAt₁
      have hAtomS' : Concept.atom A ∈ alcqSub ⟨q.cis.toFinset⟩ q.C₀ q.D₀.neg :=
        toOntology_eq q ▸ hAtomS
      have hAtomSub : tokAtom A ∈ sub := by
        simpa [tokAtom_eq] using (mem_subListGen_iff q.cis q.C₀ q.D₀.neg (.atom A)).mpr hAtomS'
      obtain ⟨j₁, hj₁Lt, _, rfl⟩ := mem_decodeMosALCQ_exists q rTypes mMask ht₁
      obtain ⟨j₂, hj₂Lt, _, rfl⟩ := mem_decodeMosALCQ_exists q rTypes mMask ht₂
      have hb1 : mMask.testBit j₁ = true := (mem_decodeMosALCQ_iff q hNd hLt mMask hj₁Lt).mp ht₁
      have hb2 : mMask.testBit j₂ = true := (mem_decodeMosALCQ_iff q hNd hLt mMask hj₂Lt).mp ht₂
      have ha1 : (rTypes.getD j₁ 0).testBit (sub.idxOf (tokAtom A)) = true := by
        have h := ((decodeTypeGen_mem_iff q.cis q.C₀ q.D₀.neg _ _).mp hAt₁).2
        rw [Concept.toPrefixTokens_atom, ← tokAtom_eq] at h; exact h
      by_contra hNotA2
      have ha2 : (rTypes.getD j₂ 0).testBit (sub.idxOf (tokAtom A)) = false := by
        cases h : (rTypes.getD j₂ 0).testBit (sub.idxOf (tokAtom A))
        · rfl
        · refine False.elim (hNotA2 ((decodeTypeGen_mem_iff q.cis q.C₀ q.D₀.neg _ _).mpr
            ⟨hAtomS', ?_⟩))
          rw [Concept.toPrefixTokens_atom, ← tokAtom_eq]; exact h
      have hTrue : isBadAtomicALCQ sub rTypes mMask A = true := by
        rw [isBadAtomicALCQ_eq, Bool.and_eq_true, Bool.and_eq_true, List.contains_iff_mem,
            List.any_eq_true, List.any_eq_true]
        exact ⟨⟨hAtomSub, ⟨j₁, List.mem_range.mpr hj₁Lt, by
          simp only [hb1, ha1, Bool.and_self]⟩⟩,
          ⟨j₂, List.mem_range.mpr hj₂Lt, by
            simp only [hb2, ha2, Bool.not_false, Bool.and_self]⟩⟩
      rw [hNoAtom mMask hmLt hmNotElim A hAsig] at hTrue; cases hTrue
    intro t₁ ht₁ t₂ ht₂ A hA
    exact ⟨hImp t₁ ht₁ t₂ ht₂ A hA, hImp t₂ ht₂ t₁ ht₁ A hA⟩
  · -- Contradict `hNoEx`: `T` must satisfy existential saturation in `Mstar`.
    apply hNoExT
    rw [satisfiesExistentialSaturationALCQ_iff]
    intro r hrSig
    have hr : r ∈ q.sigR := (q.toSignature_roles r).mp hrSig
    by_cases hTne : (decodeMosALCQ q rTypes mMask).Nonempty
    · have hAnyTrue : ((List.range rTypes.length).any fun j => mMask.testBit j) = true := by
        obtain ⟨t, ht⟩ := hTne
        obtain ⟨j, hjLt, hjBit, _⟩ := mem_decodeMosALCQ_exists q rTypes mMask ht
        exact List.any_eq_true.mpr ⟨j, List.mem_range.mpr hjLt, hjBit⟩
      have hExFalse := hNoEx mMask hmLt hmNotElim r hr
      rw [isBadExALCQ_eq, hAnyTrue, Bool.true_and, List.all_eq_false] at hExFalse
      rcases hExFalse with ⟨bMask, hbR, hbSat⟩
      have hbAll : ((List.range rTypes.length).all fun j =>
          if mMask.testBit j then
            satNabla q.toRaw.1 sub (sepC.map Concept.toPrefixTokens) (2 ^ rTypes.length) r
              (rTypes.getD j 0) bMask pad
          else true) = true := by
        cases h : ((List.range rTypes.length).all fun j =>
          if mMask.testBit j then
            satNabla q.toRaw.1 sub (sepC.map Concept.toPrefixTokens) (2 ^ rTypes.length) r
              (rTypes.getD j 0) bMask pad
          else true)
        · rw [h] at hbSat; exact False.elim (hbSat rfl)
        · rfl
      rw [List.all_eq_true] at hbAll
      obtain ⟨B, hBsub, hNabEq⟩ :=
        sat_nablaC_iff_nablaRole.{u} q hNd hLt hLen hReal hRealAll r bMask
      refine exists_mosaicPartition_of_nabla_sat hGen hMosT hTne hBsub fun t ht => ?_
      obtain ⟨j, hjLt, hjBit, rfl⟩ := mem_decodeMosALCQ_exists q rTypes mMask ht
      have hsatB := hbAll j (List.mem_range.mpr hjLt)
      simp only [hjBit, ↓reduceIte] at hsatB
      have hsatC := (hSatExact r hr (rTypes.getD j 0) bMask).mp hsatB
      rcases satisfiableALCQ_iff.mp hsatC with ⟨I, hI, d, hd⟩
      rw [Concept.eval_and, Set.mem_inter_iff] at hd
      refine satisfiableALCQ_iff.mpr ⟨I, hI, d, ?_⟩
      rw [Concept.eval_and, Set.mem_inter_iff]
      exact ⟨(mem_eval_typeConjC_iff q.cis q.C₀ q.D₀.neg _ I d).mp hd.1,
        (hNabEq I d).mp (hLen.symm ▸ hd.2)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      rw [hTne]
      exact ⟨fun _ _ => 0, fun _ h => False.elim (Finset.notMem_empty _ h),
        ∅, Finset.empty_subset _, isMosaicPartitionALCQ_iff.mpr ⟨fun _ _ => ∅,
          fun _ h => False.elim (Finset.notMem_empty _ h),
          fun _ h => False.elim (Finset.notMem_empty _ h),
          fun _ h => False.elim (Finset.notMem_empty _ h),
          fun _ h => False.elim (Finset.notMem_empty _ h),
          fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩

private theorem alcqMosElim_main_spec (q : ALCQQuery) :
    let inst0 := toRawInst q.cis q.C₀ q.D₀.neg
    let sub := subListGen inst0
    let pad4 := 2 ^ (2 ^ (2 ^ (2 ^ νALCQ q.toRaw)))
    let rTypes := alcqTypeElimExec inst0 pad4
    let nMos := cappedTwoPow rTypes.length pad4
    let nVPlus := nMos
    let nSubsetsV := cappedTwoPow nVPlus pad4
    let initSep := (List.range rTypes.length).map fun _ => tokTop
    let finalSt :=
      (alcqMosElimOneStep q.toRaw sub rTypes nMos nVPlus nSubsetsV pad4)^[nMos] ([], initSep)
    ∃ sepC : List (Concept ℕ ℕ),
      finalSt.2 = sepC.map Concept.toPrefixTokens ∧
      sepC.length = rTypes.length ∧
      (∀ c ∈ sepC, c.IsALCSig q.toSignature ∧
        c.astSize + 1 ≤ 2 ^ (2 ^ (2 ^ (sub.length + 3)))) ∧
      IsGeneralALCSeparatorALCQ.{u} q.toOntology q.toSignature
        (finalSt.1.toFinset.image (decodeMosALCQ q rTypes)) (sepFunOfList q rTypes sepC) ∧
      (∀ T ∈ allMosaicsALCQ.{u} q.toOntology (alcqSub q.toOntology q.C₀ q.D₀.neg) \
          finalSt.1.toFinset.image (decodeMosALCQ q rTypes),
        ¬ IsBadMosaicALCQ.{u} q.toOntology (alcqSub q.toOntology q.C₀ q.D₀.neg) q.toSignature
          (allMosaicsALCQ.{u} q.toOntology (alcqSub q.toOntology q.C₀ q.D₀.neg) \
            finalSt.1.toFinset.image (decodeMosALCQ q rTypes)) T) := by
  classical
  dsimp only
  set inst0 := toRawInst q.cis q.C₀ q.D₀.neg
  set sub := subListGen inst0
  set m := sub.length
  set W := q.wordSize
  set ν := νALCQ q.toRaw
  set pad4 := 2 ^ (2 ^ (2 ^ (2 ^ ν)))
  set rTypes := alcqTypeElimExec inst0 pad4
  set K := rTypes.length
  set nMos := cappedTwoPow K pad4
  set nVPlus := nMos
  set nSubsetsV := cappedTwoPow nVPlus pad4
  set B := 2 ^ (2 ^ (m + 2))
  set mosStep := alcqMosElimOneStep q.toRaw sub rTypes nMos nVPlus nSubsetsV pad4
  set initSep := (List.range K).map fun _ => tokTop
  -- Basic padding inequalities from `ν = m + (encRawALCQ q.toRaw).length + 12 ≥ m + W + 12`.
  have hInst0Eq : (q.toRaw.1, (q.toRaw.2.1.1, tokNeg q.toRaw.2.1.2)) = inst0 := by
    simp [inst0, toRawInst_eq, ALCQQuery.toRaw_eq, tokNeg_eq, Concept.toPrefixTokens_neg]
  have hWle : W ≤ (encRawALCQ q.toRaw).length := query_wordSize_le_encRawALCQ q
  have hνGe : m + W + 12 ≤ ν := by
    dsimp only [ν]; rw [νALCQ_eq, hInst0Eq]; dsimp only [m, sub]; omega
  have hPadMono : ∀ a ≤ ν, 2 ^ (2 ^ (2 ^ (2 ^ a))) ≤ pad4 := fun a ha =>
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) ha)))
  have hPad4Ge7 : 2 ^ (2 ^ (2 ^ (2 ^ (m + W + 7)))) ≤ pad4 := hPadMono (m + W + 7) (by omega)
  have hPadInit1 : 2 ^ m ≤ pad4 := by
    have h1 : 2 ^ m ≤ 2 ^ (2 ^ (2 ^ (2 ^ m))) :=
      (Nat.le_of_lt Nat.lt_two_pow_self).trans
        ((Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_of_lt Nat.lt_two_pow_self))
    exact h1.trans (hPadMono m (by omega))
  have hPadInit2 : ∏ E ∈ alcqSub ⟨q.cis.toFinset⟩ q.C₀ q.D₀.neg, cardFactor E ≤ pad4 := by
    have h1 := prod_atLeast_alcqSub_le q.toOntology q.C₀ q.D₀.neg
    rw [toOntology_eq q] at h1
    have hW1 : q.toOntology.wordSize + q.C₀.wordSize + q.D₀.neg.wordSize ≤ W + 1 := by
      dsimp only [W]; rw [ALCQQuery.wordSize_eq, Concept.wordSize_neg]; omega
    have h2 : 2 ^ (W + 1) ≤ 2 ^ (2 ^ (2 ^ (2 ^ (W + 1)))) :=
      (Nat.le_of_lt Nat.lt_two_pow_self).trans
        ((Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_of_lt Nat.lt_two_pow_self))
    have h3 : (⟨q.cis.toFinset⟩ : ALCQOntology ℕ ℕ).wordSize = q.toOntology.wordSize := by
      rw [← toOntology_eq q]
    exact h1.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans
      (h2.trans (hPadMono (W + 1) (by omega))))
  -- Properties of `rTypes`.
  have hSublistR := alcqTypeElimExec_sublist_range inst0 pad4
  have hRTypesNd : rTypes.Nodup := hSublistR.nodup List.nodup_range
  have hKLt : K ≤ 2 ^ m := by
    have h1 := length_alcqTypeElimExec_le inst0 pad4
    have h2 : cappedTwoPow m pad4 = 2 ^ m := cappedTwoPow_eq_of_le hPadInit1
    rw [h2] at h1; exact h1
  have hRTypesLt : ∀ j < K, rTypes.getD j 0 < 2 ^ m := fun j hj => by
    have hmem : rTypes.getD j 0 ∈ rTypes := by
      rw [getD_eq_getElem' _ _ _ hj]; exact List.getElem_mem hj
    have h := (mem_alcqTypeElimExec_iff_realizable.{u} q.cis q.C₀ q.D₀.neg hPadInit1 hPadInit2
      (rTypes.getD j 0)).mp hmem
    exact h.1
  have hRTypesReal : ∀ j < K,
      IsRealizableTypeALCQ.{u} q.toOntology (alcqSub q.toOntology q.C₀ q.D₀.neg)
        (decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0)) := fun j hj => by
    have hmem : rTypes.getD j 0 ∈ rTypes := by
      rw [getD_eq_getElem' _ _ _ hj]; exact List.getElem_mem hj
    rw [toOntology_eq q]
    exact ((mem_alcqTypeElimExec_iff_realizable.{u} q.cis q.C₀ q.D₀.neg hPadInit1 hPadInit2
      (rTypes.getD j 0)).mp hmem).2
  have hRTypesRealAll : ∀ t,
      IsRealizableTypeALCQ.{u} q.toOntology (alcqSub q.toOntology q.C₀ q.D₀.neg) t →
      ∃ j < K, decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) = t := by
    intro t ht
    have ht' : IsRealizableTypeALCQ.{u} ⟨q.cis.toFinset⟩
        (alcqSub ⟨q.cis.toFinset⟩ q.C₀ q.D₀.neg) t := toOntology_eq q ▸ ht
    have htSub : t ⊆ alcqSub ⟨q.cis.toFinset⟩ q.C₀ q.D₀.neg :=
      fun E hE => isRealizableTypeALCQ_subset ht' hE
    have hEncLt := encodeTypeGen_lt q.cis q.C₀ q.D₀.neg t
    have hDecEq := decodeTypeGen_encodeTypeGen q.cis q.C₀ q.D₀.neg htSub
    have hMemR : encodeTypeGen q.cis q.C₀ q.D₀.neg t ∈ rTypes :=
      (mem_alcqTypeElimExec_iff_realizable.{u} q.cis q.C₀ q.D₀.neg hPadInit1 hPadInit2 _).mpr
        ⟨hEncLt, by rwa [hDecEq]⟩
    obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hMemR
    exact ⟨j, hj, by rw [getD_eq_getElem' _ _ _ hj, hjEq, hDecEq]⟩
  -- `nMos = 2 ^ K` and `nSubsetsV = 2 ^ (2 ^ K)`.
  have hTwoKLe : 2 ^ K ≤ pad4 := by
    have h1 : 2 ^ K ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide) hKLt
    have h2 : 2 ^ (2 ^ m) ≤ 2 ^ (2 ^ (2 ^ (2 ^ m))) :=
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_of_lt Nat.lt_two_pow_self)
    exact h1.trans (h2.trans (hPadMono m (by omega)))
  have hNMosEq : nMos = 2 ^ K := cappedTwoPow_eq_of_le hTwoKLe
  have hNMosLe : nMos ≤ 2 ^ (2 ^ m) := hNMosEq ▸ Nat.pow_le_pow_right (by decide) hKLt
  have hTwoVLe : 2 ^ nVPlus ≤ pad4 := by
    have h1 : 2 ^ nVPlus ≤ 2 ^ (2 ^ (2 ^ m)) := Nat.pow_le_pow_right (by decide) hNMosLe
    have h2 : 2 ^ (2 ^ (2 ^ m)) ≤ 2 ^ (2 ^ (2 ^ (2 ^ m))) := Nat.le_of_lt Nat.lt_two_pow_self
    exact h1.trans (h2.trans (hPadMono m (by omega)))
  have hNSVEq : nSubsetsV = 2 ^ (2 ^ K) := by
    dsimp only [nSubsetsV]; rw [cappedTwoPow_eq_of_le hTwoVLe]; dsimp only [nVPlus]; rw [hNMosEq]
  -- Inductive invariant for `k ≤ nMos`.
  have hInv : ∀ k ≤ nMos,
      let st := mosStep^[k] ([], initSep)
      st.1.Nodup ∧ (∀ mM ∈ st.1, mM < nMos) ∧
      (st.1.length = k ∨
        (∀ mM < nMos, mM ∉ st.1 →
          (∀ A ∈ q.sigC, isBadAtomicALCQ sub rTypes mM A = false) ∧
          (∀ r ∈ q.sigR,
            isBadExALCQ q.toRaw.1 sub st.2 rTypes nVPlus nSubsetsV pad4 mM r = false))) ∧
      ∃ sepC : List (Concept ℕ ℕ),
        st.2 = sepC.map Concept.toPrefixTokens ∧
        sepC.length = K ∧
        (∀ c ∈ sepC, c.IsALCSig q.toSignature ∧ c.astSize + 1 ≤ 2 ^ ((k + 1) * B)) ∧
        IsGeneralALCSeparatorALCQ.{u} q.toOntology q.toSignature
          (st.1.toFinset.image (decodeMosALCQ q rTypes)) (sepFunOfList q rTypes sepC) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨List.nodup_nil, (fun _ h => by cases h), Or.inl rfl,
        (List.range K).map fun _ => (Concept.top : Concept ℕ ℕ), ?_,
        by simp only [List.length_map, List.length_range], ?_, ?_⟩
      · simp [initSep, tokTop_eq]
      · intro c hc
        rcases List.mem_map.mp hc with ⟨_, _, rfl⟩
        refine ⟨⟨by simp, by simp⟩, ?_⟩
        simp only [Concept.astSize_top, Nat.zero_add, one_mul]
        have hBpos : 1 ≤ B := Nat.one_le_two_pow
        exact (by decide : 1 + 1 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) hBpos)
      · simp only [Function.iterate_zero, id_eq, List.toFinset_nil, Finset.image_empty]
        refine ⟨fun t => ?_, fun t => ?_, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
        · rw [sepFunOfList_const_top]; exact ⟨by simp, by simp⟩
        · rw [entailsALCQ_iff]; intro I _ d _; rw [sepFunOfList_const_top]; simp
    | succ k ih =>
      intro hkSucc
      rcases ih (Nat.le_of_succ_le hkSucc) with
        ⟨hElimNd, hElimLt, hProgress, sepC, hSepTok, hSepLen, hSepBound, hGen⟩
      rw [Function.iterate_succ_apply']
      set st := mosStep^[k] ([], initSep)
      have hLPrev : ∀ c ∈ sepC, c.astSize + 1 ≤ 2 ^ (2 ^ (2 ^ (m + 3))) := fun c hc =>
        (hSepBound c hc).2.trans (Nat.pow_le_pow_right (by decide)
          (k_mul_B_le_tower m k nMos (Nat.le_of_succ_le hkSucc) hNMosLe))
      have hSatEx : ∀ r ∈ q.sigR, ∀ tMask bMask,
          satNabla q.toRaw.1 sub (sepC.map Concept.toPrefixTokens) (2 ^ K) r tMask bMask pad4 =
            true ↔
          SatisfiableALCQ.{u} q.toOntology
            (Concept.and (typeConjC sub tMask) (nablaC sepC (2 ^ K) r bMask)) := by
        intro r hr tMask bMask
        simpa [hSepLen] using satNabla_exact_of_size.{u} q (fun c hc => (hSepBound c hc).1)
          hLPrev (hSepLen.symm ▸ hKLt) hPad4Ge7 hr tMask bMask
      -- Check if `candAtom` or `candEx` is nonempty in `mosStep st`.
      dsimp only [mosStep]
      rw [alcqMosElimOneStep_eq]
      set candAtom := (List.range nMos).filter fun mMask =>
        !st.1.contains mMask && q.toRaw.2.2.1.any (fun A => isBadAtomicALCQ sub rTypes mMask A)
      have hSigC : q.toRaw.2.2.1 = q.sigC := by rw [ALCQQuery.toRaw_eq]
      have hSigR : q.toRaw.2.2.2 = q.sigR := by rw [ALCQQuery.toRaw_eq]
      by_cases hAtomNe : candAtom.isEmpty = false
      · -- Atomic elimination step!
        have hAtomCond : (!candAtom.isEmpty) = true := by simp [hAtomNe]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hAtomCond)]
        have hmMem : candAtom.headD 0 ∈ candAtom := by
          cases hc : candAtom with
          | nil => rw [hc] at hAtomNe; cases hAtomNe
          | cons a as => simp
        set mMask := candAtom.headD 0
        have hmf := List.mem_filter.mp hmMem
        have hmLt : mMask < nMos := List.mem_range.mp hmf.1
        have hcond := hmf.2
        rw [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hcond
        rcases hcond with ⟨hmNotC, A0, hA0Mem, hA0Bad⟩
        have hmNotIn : mMask ∉ st.1 := fun h => by
          have hc := List.contains_iff_mem.mpr h; rw [hc] at hmNotC; cases hmNotC
        set filtA := q.toRaw.2.2.1.filter fun A => isBadAtomicALCQ sub rTypes mMask A
        have hAMem : filtA.headD 0 ∈ filtA := by
          cases hf : filtA with
          | nil =>
            have h1 : A0 ∈ filtA := List.mem_filter.mpr ⟨hA0Mem, hA0Bad⟩
            rw [hf] at h1; cases h1
          | cons a as => simp
        set A := filtA.headD 0
        have hAf := List.mem_filter.mp hAMem
        have hASig : A ∈ q.sigC := hSigC ▸ hAf.1
        have hABad : isBadAtomicALCQ sub rTypes mMask A = true := hAf.2
        have hLcur : ∀ c ∈ sepC, c.astSize ≤ 2 ^ ((k + 1) * B) - 1 := fun c hc => by
          have := (hSepBound c hc).2; omega
        obtain ⟨nextSepC, hNextTok, hNextLen, hNextSize, hNextGen⟩ :=
          atomic_step_spec q hRTypesNd hRTypesLt hSepLen hRTypesReal
            (fun c hc => ⟨(hSepBound c hc).1, hLcur c hc⟩) hGen hASig hABad
        have hNextBound : ∀ c ∈ nextSepC,
            c.IsALCSig q.toSignature ∧ c.astSize + 1 ≤ 2 ^ ((k + 1 + 1) * B) := by
          intro c hc
          rcases hNextSize c hc with ⟨hcSig, hcAst⟩
          refine ⟨hcSig, ?_⟩
          have h1 : c.astSize + 1 ≤ 2 ^ B * 2 ^ ((k + 1) * B) := by
            have hpos : 1 ≤ 2 ^ ((k + 1) * B) := Nat.one_le_two_pow
            have hcAst' : c.astSize + 1 ≤ 2 ^ ((k + 1) * B) + 3 := by omega
            have hB4 : 4 ≤ 2 ^ B := by
              have hBge : 2 ≤ B := by
                have : 2 ≤ 2 ^ (m + 2) := by
                  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                  rw [Nat.pow_add]; omega
                exact (by decide : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) this)
              exact (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hBge)
            nlinarith
          calc c.astSize + 1 ≤ 2 ^ B * 2 ^ ((k + 1) * B) := h1
            _ = 2 ^ ((k + 1 + 1) * B) := by
                rw [← Nat.pow_add]; congr 1; ring
        have hGuard : (buildAtomicSepALCQ sub rTypes st.2 mMask A).all
            (fun c => decide (c.length ≤ pad4)) = true := by
          rw [hSepTok, hNextTok, List.all_eq_true]
          intro w hw
          rcases List.mem_map.mp hw with ⟨c, hc, rfl⟩
          rw [decide_eq_true_eq, Concept.length_toPrefixTokens]
          have h1 := (hNextBound c hc).2
          have h2 : 2 ^ ((k + 1 + 1) * B) ≤ 2 ^ (2 ^ (2 ^ (m + 3))) :=
            Nat.pow_le_pow_right (by decide) (k_mul_B_le_tower m (k + 1) nMos hkSucc hNMosLe)
          have h3 : 2 ^ (2 ^ (2 ^ (m + 3))) ≤ pad4 :=
            (Nat.le_of_lt Nat.lt_two_pow_self).trans (hPadMono (m + 3) (by omega))
          omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hGuard)]
        have hStepProg : (mMask :: st.1).length = k + 1 := by
          rcases hProgress with hEq | hFixed
          · simp [hEq]
          · exact False.elim (by
              have hF := (hFixed mMask hmLt hmNotIn).1 A hASig
              rw [hF] at hABad; cases hABad)
        refine ⟨List.nodup_cons.mpr ⟨hmNotIn, hElimNd⟩, fun x hx => ?_, Or.inl hStepProg,
          nextSepC, by rw [hSepTok, hNextTok], hNextLen, hNextBound, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hmLt
          · exact hElimLt x hx'
        · simpa [List.toFinset_cons, Finset.image_insert] using hNextGen
      · -- `candAtom` is empty; check `candEx`.
        have hAtomCond : (!candAtom.isEmpty) = false := by
          cases h : candAtom.isEmpty <;> simp_all
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hAtomCond]; decide))]
        set candEx := (List.range nMos).filter fun mMask =>
          !st.1.contains mMask && q.toRaw.2.2.2.any
            (fun r => isBadExALCQ q.toRaw.1 sub st.2 rTypes nVPlus nSubsetsV pad4 mMask r)
        by_cases hExNe : candEx.isEmpty = false
        · -- Existential elimination step!
          have hExCond : (!candEx.isEmpty) = true := by simp [hExNe]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hExCond)]
          have hmMem : candEx.headD 0 ∈ candEx := by
            cases hc : candEx with
            | nil => rw [hc] at hExNe; cases hExNe
            | cons a as => simp
          set mMask := candEx.headD 0
          have hmf := List.mem_filter.mp hmMem
          have hmLt : mMask < nMos := List.mem_range.mp hmf.1
          have hcond := hmf.2
          rw [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hcond
          rcases hcond with ⟨hmNotC, r0, hr0Mem, hr0Bad⟩
          have hmNotIn : mMask ∉ st.1 := fun h => by
            have hc := List.contains_iff_mem.mpr h; rw [hc] at hmNotC; cases hmNotC
          set filtR := q.toRaw.2.2.2.filter fun r =>
            isBadExALCQ q.toRaw.1 sub st.2 rTypes nVPlus nSubsetsV pad4 mMask r
          have hrMem : filtR.headD 0 ∈ filtR := by
            cases hf : filtR with
            | nil =>
              have h1 : r0 ∈ filtR := List.mem_filter.mpr ⟨hr0Mem, hr0Bad⟩
              rw [hf] at h1; cases h1
            | cons a as => simp
          set r := filtR.headD 0
          have hrf := List.mem_filter.mp hrMem
          have hrSig : r ∈ q.sigR := hSigR ▸ hrf.1
          have hrBad : isBadExALCQ q.toRaw.1 sub (sepC.map Concept.toPrefixTokens) rTypes
              (2 ^ K) (2 ^ (2 ^ K)) pad4 mMask r = true := by
            simpa [hSepTok, nVPlus, hNMosEq, hNSVEq] using hrf.2
          have hLcur : ∀ c ∈ sepC, c.astSize ≤ 2 ^ ((k + 1) * B) - 1 := fun c hc => by
            have := (hSepBound c hc).2; omega
          obtain ⟨nextSepC, hNextTok, hNextLen, hNextSize, hNextGen⟩ :=
            ex_step_spec q hRTypesNd hRTypesLt hSepLen
              (fun c hc => ⟨(hSepBound c hc).1, hLcur c hc⟩) hGen hrSig (hSatEx r hrSig) hrBad
          have hNextBound : ∀ c ∈ nextSepC,
              c.IsALCSig q.toSignature ∧ c.astSize + 1 ≤ 2 ^ ((k + 1 + 1) * B) := by
            intro c hc
            rcases hNextSize c hc with ⟨hcSig, hcAst⟩
            refine ⟨hcSig, ?_⟩
            have hfac := step_factor_le_two_pow m K (2 ^ K) (2 ^ (2 ^ K)) hKLt
              (hNMosEq ▸ hNMosLe) (Nat.pow_le_pow_right (by decide) (hNMosEq ▸ hNMosLe))
            have hL1 : (2 ^ ((k + 1) * B) - 1) + 1 = 2 ^ ((k + 1) * B) := by
              have : 1 ≤ 2 ^ ((k + 1) * B) := Nat.one_le_two_pow; omega
            rw [hL1] at hcAst
            calc c.astSize + 1
                ≤ (2 * K + 4) * (4 * K + 23) * (2 ^ K + 1) * (2 ^ (2 ^ K) + 1) *
                    2 ^ ((k + 1) * B) := hcAst
              _ ≤ 2 ^ B * 2 ^ ((k + 1) * B) := Nat.mul_le_mul_right _ hfac
              _ = 2 ^ ((k + 1 + 1) * B) := by rw [← Nat.pow_add]; congr 1; ring
          have hTokRewrite : buildExSepALCQ q.toRaw.1 sub st.2 rTypes nVPlus nSubsetsV pad4
              mMask r = nextSepC.map Concept.toPrefixTokens := by
            simpa [hSepTok, nVPlus, hNMosEq, hNSVEq] using hNextTok
          have hGuard : (buildExSepALCQ q.toRaw.1 sub st.2 rTypes nVPlus nSubsetsV pad4
              mMask r).all (fun c => decide (c.length ≤ pad4)) = true := by
            rw [hTokRewrite, List.all_eq_true]
            intro w hw
            rcases List.mem_map.mp hw with ⟨c, hc, rfl⟩
            rw [decide_eq_true_eq, Concept.length_toPrefixTokens]
            have h1 := (hNextBound c hc).2
            have h2 : 2 ^ ((k + 1 + 1) * B) ≤ 2 ^ (2 ^ (2 ^ (m + 3))) :=
              Nat.pow_le_pow_right (by decide) (k_mul_B_le_tower m (k + 1) nMos hkSucc hNMosLe)
            have h3 : 2 ^ (2 ^ (2 ^ (m + 3))) ≤ pad4 :=
              (Nat.le_of_lt Nat.lt_two_pow_self).trans (hPadMono (m + 3) (by omega))
            omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hGuard)]
          have hStepProg : (mMask :: st.1).length = k + 1 := by
            rcases hProgress with hEq | hFixed
            · simp [hEq]
            · exact False.elim (by
                have hF := (hFixed mMask hmLt hmNotIn).2 r hrSig
                have hBad' := hrf.2
                rw [hF] at hBad'; cases hBad')
          refine ⟨List.nodup_cons.mpr ⟨hmNotIn, hElimNd⟩, fun x hx => ?_, Or.inl hStepProg,
            nextSepC, hTokRewrite, hNextLen, hNextBound, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact hmLt
            · exact hElimLt x hx'
          · simpa [List.toFinset_cons, Finset.image_insert] using hNextGen
        · -- Both `candAtom` and `candEx` are empty: reached fixed point!
          have hExCond : (!candEx.isEmpty) = false := by
            cases h : candEx.isEmpty <;> simp_all
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hExCond]; decide))]
          have hFixed : ∀ mM < nMos, mM ∉ st.1 →
              (∀ A ∈ q.sigC, isBadAtomicALCQ sub rTypes mM A = false) ∧
              (∀ r ∈ q.sigR,
                isBadExALCQ q.toRaw.1 sub st.2 rTypes nVPlus nSubsetsV pad4 mM r = false) := by
            intro mM hmM hmNot
            have hNotC : (!st.1.contains mM) = true := by
              cases hc : st.1.contains mM
              · rfl
              · exact False.elim (hmNot (List.contains_iff_mem.mp hc))
            refine ⟨fun A hA => ?_, fun r hr => ?_⟩
            · by_contra hne
              have hT : isBadAtomicALCQ sub rTypes mM A = true := by
                cases h : isBadAtomicALCQ sub rTypes mM A <;> simp_all
              have hMem : mM ∈ candAtom := List.mem_filter.mpr ⟨List.mem_range.mpr hmM, by
                rw [Bool.and_eq_true]
                exact ⟨hNotC, List.any_eq_true.mpr ⟨A, hSigC.symm ▸ hA, hT⟩⟩⟩
              cases hc : candAtom with
              | nil => rw [hc] at hMem; cases hMem
              | cons _ _ => rw [hc] at hAtomNe; simp at hAtomNe
            · by_contra hne
              have hT : isBadExALCQ q.toRaw.1 sub st.2 rTypes nVPlus nSubsetsV pad4 mM r =
                  true := by
                cases h : isBadExALCQ q.toRaw.1 sub st.2 rTypes nVPlus nSubsetsV pad4 mM r <;>
                  simp_all
              have hMem : mM ∈ candEx := List.mem_filter.mpr ⟨List.mem_range.mpr hmM, by
                rw [Bool.and_eq_true]
                exact ⟨hNotC, List.any_eq_true.mpr ⟨r, hSigR.symm ▸ hr, hT⟩⟩⟩
              cases hc : candEx with
              | nil => rw [hc] at hMem; cases hMem
              | cons _ _ => rw [hc] at hExNe; simp at hExNe
          refine ⟨hElimNd, hElimLt, Or.inr hFixed, sepC, hSepTok, hSepLen, fun c hc => ?_, hGen⟩
          exact ⟨(hSepBound c hc).1, (hSepBound c hc).2.trans
            (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right B (Nat.le_succ _)))⟩
  -- Specialize the invariant to `k = nMos`.
  rcases hInv nMos le_rfl with
    ⟨hElimNd, hElimLt, hProgress, sepC, hSepTok, hSepLen, hSepBound, hGen⟩
  have hFinalBound : ∀ c ∈ sepC, c.IsALCSig q.toSignature ∧
      c.astSize + 1 ≤ 2 ^ (2 ^ (2 ^ (m + 3))) := fun c hc =>
    ⟨(hSepBound c hc).1,
      (hSepBound c hc).2.trans (Nat.pow_le_pow_right (by decide)
        (k_mul_B_le_tower m nMos nMos le_rfl hNMosLe))⟩
  have hSatFinal : ∀ r ∈ q.sigR, ∀ tMask bMask,
      satNabla q.toRaw.1 sub (sepC.map Concept.toPrefixTokens) (2 ^ K) r tMask bMask pad4 = true ↔
        SatisfiableALCQ.{u} q.toOntology
          (Concept.and (typeConjC sub tMask) (nablaC sepC (2 ^ K) r bMask)) := by
    intro r hr tMask bMask
    simpa [hSepLen] using satNabla_exact_of_size.{u} q (fun c hc => (hFinalBound c hc).1)
      (fun c hc => (hFinalBound c hc).2) (hSepLen.symm ▸ hKLt) hPad4Ge7 hr tMask bMask
  have hNoBadPair : ∀ mM < 2 ^ K, mM ∉ (mosStep^[nMos] ([], initSep)).1 →
      (∀ A ∈ q.sigC, isBadAtomicALCQ sub rTypes mM A = false) ∧
      (∀ r ∈ q.sigR, isBadExALCQ q.toRaw.1 sub (sepC.map Concept.toPrefixTokens) rTypes
        (2 ^ K) (2 ^ (2 ^ K)) pad4 mM r = false) := by
    intro mM hmM hmNot
    rcases hProgress with hLenEq | hFixed
    · -- If `elim.length = nMos` with `Nodup` and elements `< nMos`, every `mM < nMos` is in `elim`.
      have hSub : (mosStep^[nMos] ([], initSep)).1.toFinset ⊆ Finset.range nMos := fun x hx =>
        Finset.mem_range.mpr (hElimLt x (List.mem_toFinset.mp hx))
      have hCardEq : (mosStep^[nMos] ([], initSep)).1.toFinset.card = (Finset.range nMos).card := by
        rw [List.toFinset_card_of_nodup hElimNd, hLenEq, Finset.card_range]
      have hEqFin : (mosStep^[nMos] ([], initSep)).1.toFinset = Finset.range nMos :=
        Finset.eq_of_subset_of_card_le hSub hCardEq.ge
      have hIn : mM ∈ (mosStep^[nMos] ([], initSep)).1 := by
        have : mM ∈ (mosStep^[nMos] ([], initSep)).1.toFinset := by
          rw [hEqFin]; exact Finset.mem_range.mpr (hNMosEq.symm ▸ hmM)
        exact List.mem_toFinset.mp this
      exact False.elim (hmNot hIn)
    · have hF := hFixed mM (hNMosEq.symm ▸ hmM) hmNot
      rw [hSepTok] at hF
      simpa [nVPlus, hNMosEq, hNSVEq] using hF
  have hNoBadMos := fixed_point_no_bad_mosaic.{u} q hRTypesNd hRTypesLt hSepLen hRTypesReal
    hRTypesRealAll hGen hSatFinal (fun mM hmM hnot => (hNoBadPair mM hmM hnot).1)
    (fun mM hmM hnot => (hNoBadPair mM hmM hnot).2)
  exact ⟨sepC, hSepTok, hSepLen, hFinalBound, hGen, hNoBadMos⟩

/-! ### Main Correctness, Token-Parity, and 3-Exponential `wordSize` Theorems -/

private theorem alcqInterpolant_foldBigOr_eq (q : ALCQQuery) (sepC : List (Concept ℕ ℕ))
    (hSepTok :
      let inst0 := toRawInst q.cis q.C₀ q.D₀.neg
      let sub := subListGen inst0
      let pad4 := 2 ^ (2 ^ (2 ^ (2 ^ νALCQ q.toRaw)))
      let rTypes := alcqTypeElimExec inst0 pad4
      let nMos := cappedTwoPow rTypes.length pad4
      let nSubsetsV := cappedTwoPow nMos pad4
      let initSep := (List.range rTypes.length).map fun _ => tokTop
      ((alcqMosElimOneStep q.toRaw sub rTypes nMos nMos nSubsetsV pad4)^[nMos] ([], initSep)).2 =
        sepC.map Concept.toPrefixTokens)
    (hSepLen : sepC.length =
      (alcqTypeElimExec (toRawInst q.cis q.C₀ q.D₀.neg)
        (2 ^ (2 ^ (2 ^ (2 ^ νALCQ q.toRaw))))).length) :
    let inst0 := toRawInst q.cis q.C₀ q.D₀.neg
    let sub := subListGen inst0
    let pad4 := 2 ^ (2 ^ (2 ^ (2 ^ νALCQ q.toRaw)))
    let rTypes := alcqTypeElimExec inst0 pad4
    let E : Concept ℕ ℕ := foldBigOr ((List.range rTypes.length).flatMap fun j =>
      if (rTypes.getD j 0).testBit (sub.idxOf q.C₀.toPrefixTokens)
      then [sepC.getD j .top] else [])
    E.toPrefixTokens = alcqInterpolantTokPad q.toRaw pad4 ∧ alcqInterpolant q = E := by
  dsimp only at hSepTok ⊢
  set inst0 := toRawInst q.cis q.C₀ q.D₀.neg
  set sub := subListGen inst0
  set pad4 := 2 ^ (2 ^ (2 ^ (2 ^ νALCQ q.toRaw)))
  set rTypes := alcqTypeElimExec inst0 pad4
  set nMos := cappedTwoPow rTypes.length pad4
  set nSubsetsV := cappedTwoPow nMos pad4
  set initSep := (List.range rTypes.length).map fun _ => tokTop
  set finalSt :=
    (alcqMosElimOneStep q.toRaw sub rTypes nMos nMos nSubsetsV pad4)^[nMos] ([], initSep)
  have hInst0Eq : (q.toRaw.1, (q.toRaw.2.1.1, tokNeg q.toRaw.2.1.2)) = inst0 := by
    simp [inst0, toRawInst_eq, ALCQQuery.toRaw_eq, tokNeg_eq, Concept.toPrefixTokens_neg]
  have hC0Eq : q.toRaw.2.1.1 = q.C₀.toPrefixTokens := by rw [ALCQQuery.toRaw_eq]
  have hETok : (foldBigOr ((List.range rTypes.length).flatMap fun j =>
      if (rTypes.getD j 0).testBit (sub.idxOf q.C₀.toPrefixTokens)
      then [sepC.getD j .top] else [])).toPrefixTokens = alcqInterpolantTokPad q.toRaw pad4 := by
    rw [alcqInterpolantTokPad_eq, hInst0Eq, hC0Eq, toPrefixTokens_foldBigOr]
    congr 1
    rw [List.map_flatMap]
    refine List.flatMap_congr fun j hj => ?_
    have hjLt := List.mem_range.mp hj
    have hget : finalSt.2.getD j tokTop = (sepC.getD j .top).toPrefixTokens := by
      rw [hSepTok, getD_eq_getElem' _ _ _ (by simp only [List.length_map, hSepLen]; exact hjLt),
          getD_eq_getElem' _ _ _ (hSepLen ▸ hjLt), List.getElem_map]
    split_ifs
    · simp only [List.map_singleton]; rw [hget]
    · simp
  exact ⟨hETok, by rw [alcqInterpolant_eq, ← hETok, parseConcept_toPrefixTokens]⟩

/-- The prefix tokens of `alcqInterpolant q` equal the output of `alcqInterpolantTokPad` at
4-exponential padding `2 ^ (2 ^ (2 ^ (2 ^ νALCQ q.toRaw)))`. -/
theorem alcqInterpolant_toPrefixTokens (q : ALCQQuery) :
    (alcqInterpolant q).toPrefixTokens =
      alcqInterpolantTokPad q.toRaw (2 ^ (2 ^ (2 ^ (2 ^ νALCQ q.toRaw)))) := by
  obtain ⟨sepC, hSepTok, hSepLen, _, _, _⟩ := alcqMosElim_main_spec.{0} q
  obtain ⟨hETok, hEq⟩ := alcqInterpolant_foldBigOr_eq q sepC hSepTok hSepLen
  rw [hEq, hETok]

/-- Unconditional 3-exponential syntactic `wordSize` bound for `alcqInterpolant q`. -/
theorem alcqInterpolant_wordSize_le (q : ALCQQuery) :
    (alcqInterpolant q).wordSize ≤ 2 ^ (2 ^ (2 ^ (8 * (q.wordSize + 1)))) := by
  set inst0 := toRawInst q.cis q.C₀ q.D₀.neg
  set sub := subListGen inst0
  set m := sub.length
  set pad4 := 2 ^ (2 ^ (2 ^ (2 ^ νALCQ q.toRaw)))
  set rTypes := alcqTypeElimExec inst0 pad4
  obtain ⟨sepC, hSepTok, hSepLen, hFinalBound, _, _⟩ := alcqMosElim_main_spec.{0} q
  have hInst0Eq : (q.toRaw.1, (q.toRaw.2.1.1, tokNeg q.toRaw.2.1.2)) = inst0 := by
    simp [inst0, toRawInst_eq, ALCQQuery.toRaw_eq, tokNeg_eq, Concept.toPrefixTokens_neg]
  let E : Concept ℕ ℕ := foldBigOr ((List.range rTypes.length).flatMap fun j =>
    if (rTypes.getD j 0).testBit (sub.idxOf q.C₀.toPrefixTokens) then [sepC.getD j .top] else [])
  have hEq : alcqInterpolant q = E := (alcqInterpolant_foldBigOr_eq q sepC hSepTok hSepLen).2
  rw [hEq]
  have hESig : E.IsALCSig q.toSignature := by
    refine isALCSig_foldBigOr fun c hc => ?_
    rw [List.mem_flatMap] at hc
    rcases hc with ⟨j, hj, hIn⟩
    have hjLt : j < sepC.length := hSepLen ▸ List.mem_range.mp hj
    split_ifs at hIn
    · simp only [List.mem_singleton] at hIn; subst hIn
      exact (hFinalBound _ (by rw [getD_eq_getElem' _ _ _ hjLt]; exact List.getElem_mem hjLt)).1
    · cases hIn
  have hL : ∀ c ∈ sepC, c.astSize ≤ 2 ^ (2 ^ (2 ^ (m + 3))) - 1 := fun c hc => by
    have h := (hFinalBound c hc).2; dsimp only [m, sub, inst0]; omega
  have hEAst : E.astSize ≤ 2 + rTypes.length * (2 ^ (2 ^ (2 ^ (m + 3))) - 1 + 4) := by
    refine (astSize_foldBigOr_le (L := 2 ^ (2 ^ (2 ^ (m + 3))) - 1) fun c hc => ?_).trans ?_
    · rw [List.mem_flatMap] at hc
      rcases hc with ⟨j, hj, hIn⟩
      have hjLt : j < sepC.length := hSepLen ▸ List.mem_range.mp hj
      split_ifs at hIn
      · simp only [List.mem_singleton] at hIn; subst hIn
        exact hL _ (by rw [getD_eq_getElem' _ _ _ hjLt]; exact List.getElem_mem hjLt)
      · cases hIn
    · have hlen := flatMap_ite_singleton_length_le (List.range rTypes.length)
        (fun j => (rTypes.getD j 0).testBit (sub.idxOf q.C₀.toPrefixTokens))
        (fun j => sepC.getD j .top)
      rw [List.length_range] at hlen
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) 2
  have hmLe : m ≤ 2 * (q.wordSize + 1) := by
    have h1 := length_subListGen_eq_card q.cis q.C₀ q.D₀.neg
    have h2 := card_alcqSub_le q.toOntology q.C₀ q.D₀.neg
    rw [toOntology_eq q] at h2
    have h3 : q.toOntology.wordSize + q.C₀.wordSize + q.D₀.neg.wordSize = q.wordSize + 1 := by
      rw [ALCQQuery.wordSize_eq, Concept.wordSize_neg]; omega
    have h4 : (⟨q.cis.toFinset⟩ : ALCQOntology ℕ ℕ).wordSize = q.toOntology.wordSize := by
      rw [← toOntology_eq q]
    dsimp only [m, sub, inst0]; omega
  have hKLe : rTypes.length ≤ 2 ^ m := by
    have h1 := length_alcqTypeElimExec_le inst0 pad4
    have hWle := query_wordSize_le_encRawALCQ q
    have hνGe : m + q.wordSize + 12 ≤ νALCQ q.toRaw := by
      rw [νALCQ_eq, hInst0Eq]; dsimp only [m, sub]; omega
    have hPad1 : 2 ^ m ≤ pad4 := by
      have ha : 2 ^ m ≤ 2 ^ (2 ^ (2 ^ (2 ^ m))) :=
        (Nat.le_of_lt Nat.lt_two_pow_self).trans
          ((Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_of_lt Nat.lt_two_pow_self))
      exact ha.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))))
    rw [cappedTwoPow_eq_of_le hPad1] at h1
    exact h1
  have hL1 : 2 ^ (2 ^ (2 ^ (m + 3))) - 1 + 1 ≤ 2 ^ (2 ^ (2 ^ (m + 3))) := by
    have : 1 ≤ 2 ^ (2 ^ (2 ^ (m + 3))) := Nat.one_le_two_pow; omega
  exact (wordSize_le_mul_astSize_of_isALCSig q hESig).trans
    ((Nat.mul_le_mul_left _ hEAst).trans (final_wordSize_le_tower m q.wordSize rTypes.length _
      hmLe hKLe hL1))

/-- Correctness of `alcqInterpolant`: whenever an `ALC(Σ)` interpolant exists for `q` in universe
`u`, `alcqInterpolant q` is an `ALC(Σ)` interpolant for `q`. -/
theorem alcqInterpolant_correct (q : ALCQQuery)
    (hEx : ∃ E : Concept ℕ ℕ, IsALCInterpolantALCQ.{u} q.toOntology q.C₀ q.D₀ q.toSignature E) :
    IsALCInterpolantALCQ.{u} q.toOntology q.C₀ q.D₀ q.toSignature (alcqInterpolant q) := by
  classical
  set inst0 := toRawInst q.cis q.C₀ q.D₀.neg
  set sub := subListGen inst0
  set m := sub.length
  set S := alcqSub q.toOntology q.C₀ q.D₀.neg
  set pad4 := 2 ^ (2 ^ (2 ^ (2 ^ νALCQ q.toRaw)))
  set rTypes := alcqTypeElimExec inst0 pad4
  set nMos := cappedTwoPow rTypes.length pad4
  set nVPlus := nMos
  set nSubsetsV := cappedTwoPow nVPlus pad4
  set initSep := (List.range rTypes.length).map fun _ => tokTop
  set finalSt :=
    (alcqMosElimOneStep q.toRaw sub rTypes nMos nVPlus nSubsetsV pad4)^[nMos] ([], initSep)
  obtain ⟨sepC, hSepTok, hSepLen, hFinalBound, hGen, hNoBad⟩ := alcqMosElim_main_spec.{u} q
  have hInst0Eq : (q.toRaw.1, (q.toRaw.2.1.1, tokNeg q.toRaw.2.1.2)) = inst0 := by
    simp [inst0, toRawInst_eq, ALCQQuery.toRaw_eq, tokNeg_eq, Concept.toPrefixTokens_neg]
  let E : Concept ℕ ℕ := foldBigOr ((List.range rTypes.length).flatMap fun j =>
    if (rTypes.getD j 0).testBit (sub.idxOf q.C₀.toPrefixTokens) then [sepC.getD j .top] else [])
  have hEq : alcqInterpolant q = E := (alcqInterpolant_foldBigOr_eq q sepC hSepTok hSepLen).2
  rw [hEq]
  have hWle := query_wordSize_le_encRawALCQ q
  have hνGe : m + q.wordSize + 12 ≤ νALCQ q.toRaw := by
    rw [νALCQ_eq, hInst0Eq]; dsimp only [m, sub]; omega
  have hPadMono : ∀ a ≤ νALCQ q.toRaw, 2 ^ (2 ^ (2 ^ (2 ^ a))) ≤ pad4 := fun a ha =>
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) ha)))
  have hPadInit1 : 2 ^ m ≤ pad4 :=
    ((Nat.le_of_lt Nat.lt_two_pow_self).trans
      ((Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_of_lt Nat.lt_two_pow_self))).trans
      (hPadMono m (by omega))
  have hPadInit2 : ∏ F ∈ alcqSub ⟨q.cis.toFinset⟩ q.C₀ q.D₀.neg, cardFactor F ≤ pad4 := by
    have h1 := prod_atLeast_alcqSub_le q.toOntology q.C₀ q.D₀.neg
    rw [toOntology_eq q] at h1
    have hW1 : q.toOntology.wordSize + q.C₀.wordSize + q.D₀.neg.wordSize ≤ q.wordSize + 1 := by
      rw [ALCQQuery.wordSize_eq, Concept.wordSize_neg]; omega
    have h2 : 2 ^ (q.wordSize + 1) ≤ 2 ^ (2 ^ (2 ^ (2 ^ (q.wordSize + 1)))) :=
      (Nat.le_of_lt Nat.lt_two_pow_self).trans
        ((Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_of_lt Nat.lt_two_pow_self))
    have h3 : (⟨q.cis.toFinset⟩ : ALCQOntology ℕ ℕ).wordSize = q.toOntology.wordSize := by
      rw [← toOntology_eq q]
    exact h1.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans
      (h2.trans (hPadMono (q.wordSize + 1) (by omega))))
  have hRTypesNd : rTypes.Nodup :=
    (alcqTypeElimExec_sublist_range inst0 pad4).nodup List.nodup_range
  have hRTypesLt : ∀ j < rTypes.length, rTypes.getD j 0 < 2 ^ m := fun j hj => by
    have hmem : rTypes.getD j 0 ∈ rTypes := by
      rw [getD_eq_getElem' _ _ _ hj]; exact List.getElem_mem hj
    exact ((mem_alcqTypeElimExec_iff_realizable.{u} q.cis q.C₀ q.D₀.neg hPadInit1 hPadInit2
      _).mp hmem).1
  have hRTypesReal : ∀ j < rTypes.length,
      IsRealizableTypeALCQ.{u} q.toOntology S
        (decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0)) := fun j hj => by
    have hmem : rTypes.getD j 0 ∈ rTypes := by
      rw [getD_eq_getElem' _ _ _ hj]; exact List.getElem_mem hj
    dsimp only [S]; rw [toOntology_eq q]
    exact ((mem_alcqTypeElimExec_iff_realizable.{u} q.cis q.C₀ q.D₀.neg hPadInit1 hPadInit2
      _).mp hmem).2
  have hNotCons : ¬ JointlyBisimConsistentALCQ.{u} q.toOntology q.C₀ q.D₀.neg q.toSignature :=
    (lemma_criterion_alcq.{u}).mp hEx
  have hC0S : q.C₀ ∈ S := mem_alcqSub_left q.toOntology q.C₀ q.D₀.neg
  have hnD0S : q.D₀.neg ∈ S := mem_alcqSub_right q.toOntology q.C₀ q.D₀.neg
  refine ⟨?_, ?_, ?_⟩
  · -- `E.IsALCSig q.toSignature`
    refine isALCSig_foldBigOr fun c hc => ?_
    rw [List.mem_flatMap] at hc
    rcases hc with ⟨j, hj, hIn⟩
    have hjLt : j < sepC.length := hSepLen ▸ List.mem_range.mp hj
    split_ifs at hIn
    · simp only [List.mem_singleton] at hIn; subst hIn
      exact (hFinalBound _ (by rw [getD_eq_getElem' _ _ _ hjLt]; exact List.getElem_mem hjLt)).1
    · cases hIn
  · -- `O ⊨ C₀ ⊑ E`
    rw [entailsALCQ_iff]
    intro I hI d hdC0
    let t := typeOf S I d
    have htReal : IsRealizableTypeALCQ.{u} q.toOntology S t :=
      isRealizableTypeALCQ_iff.mpr ⟨I, d, hI, rfl⟩
    have htReal' : IsRealizableTypeALCQ.{u} ⟨q.cis.toFinset⟩
        (alcqSub ⟨q.cis.toFinset⟩ q.C₀ q.D₀.neg) t := toOntology_eq q ▸ htReal
    have htSub : t ⊆ alcqSub ⟨q.cis.toFinset⟩ q.C₀ q.D₀.neg :=
      fun F hF => isRealizableTypeALCQ_subset htReal' hF
    have hEncLt := encodeTypeGen_lt q.cis q.C₀ q.D₀.neg t
    have hDecEq := decodeTypeGen_encodeTypeGen q.cis q.C₀ q.D₀.neg htSub
    have hMemR : encodeTypeGen q.cis q.C₀ q.D₀.neg t ∈ rTypes :=
      (mem_alcqTypeElimExec_iff_realizable.{u} q.cis q.C₀ q.D₀.neg hPadInit1 hPadInit2 _).mpr
        ⟨hEncLt, by rwa [hDecEq]⟩
    obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hMemR
    have htEq : decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j 0) = t := by
      rw [getD_eq_getElem' _ _ _ hj, hjEq, hDecEq]
    have hC0Bit : (rTypes.getD j 0).testBit (sub.idxOf q.C₀.toPrefixTokens) = true := by
      have hC0t : q.C₀ ∈ t := mem_typeOf_iff.mpr ⟨hC0S, hdC0⟩
      rw [← htEq, decodeTypeGen_mem_iff] at hC0t
      exact hC0t.2
    have hdSep : d ∈ (sepC.getD j .top).eval I := by
      have h1 := entailsALCQ_iff.mp (hGen.entails_all t) I hI d (mem_eval_typeConj_typeOf S I d)
      rw [← htEq, sepFunOfList_getD q hRTypesNd hRTypesLt hSepLen hj] at h1
      exact h1
    rw [mem_eval_foldBigOr]
    refine ⟨sepC.getD j .top, ?_, hdSep⟩
    rw [List.mem_flatMap]
    exact ⟨j, List.mem_range.mpr hj, by simp only [hC0Bit, ↓reduceIte, List.mem_singleton]⟩
  · -- `O ⊨ E ⊑ D₀`
    rw [entailsALCQ_iff]
    intro I hI d hdE
    by_contra hNotD0
    have hdnD0 : d ∈ q.D₀.neg.eval I := by
      rw [Concept.eval_neg, Set.mem_compl_iff]; exact hNotD0
    rw [mem_eval_foldBigOr] at hdE
    rcases hdE with ⟨c, hcMem, hdc⟩
    rw [List.mem_flatMap] at hcMem
    rcases hcMem with ⟨j₁, hj₁R, hIn⟩
    have hj₁Lt := List.mem_range.mp hj₁R
    split_ifs at hIn with hC0Bit
    · simp only [List.mem_singleton] at hIn; subst hIn
      set t₁ := decodeTypeGen q.cis q.C₀ q.D₀.neg (rTypes.getD j₁ 0)
      set t₂ := typeOf S I d
      have ht₁Real : IsRealizableTypeALCQ.{u} q.toOntology S t₁ := hRTypesReal j₁ hj₁Lt
      have ht₂Real : IsRealizableTypeALCQ.{u} q.toOntology S t₂ :=
        isRealizableTypeALCQ_iff.mpr ⟨I, d, hI, rfl⟩
      have hC0t₁ : q.C₀ ∈ t₁ :=
        (decodeTypeGen_mem_iff q.cis q.C₀ q.D₀.neg _ _).mpr ⟨toOntology_eq q ▸ hC0S, hC0Bit⟩
      have hnD0t₂ : q.D₀.neg ∈ t₂ := mem_typeOf_iff.mpr ⟨hnD0S, hdnD0⟩
      set T : Finset (Finset (Concept ℕ ℕ)) := {t₁, t₂}
      have hTMos : IsMosaicALCQ.{u} q.toOntology S T := by
        rw [isMosaicALCQ_iff]
        intro t ht
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact ht₁Real
        · exact ht₂Real
      set Eset := finalSt.1.toFinset.image (decodeMosALCQ q rTypes)
      set Mstar := allMosaicsALCQ.{u} q.toOntology S \ Eset
      have hTInE : T ∈ Eset := by
        by_contra hNotInE
        have hTM : T ∈ Mstar := Finset.mem_sdiff.mpr ⟨mem_allMosaicsALCQ_iff.mpr hTMos, hNotInE⟩
        have hMstarMos : ∀ U ∈ Mstar, IsMosaicALCQ.{u} q.toOntology S U := fun U hU =>
          mem_allMosaicsALCQ_iff.mp (Finset.mem_sdiff.mp hU).1
        exact hNotCons (lemma_alcq_joint_consistency.mpr
          ⟨Mstar, hMstarMos, hNoBad, T, hTM, t₁, by simp [T], t₂, by simp [T], hC0t₁, hnD0t₂⟩)
      refine (hGen.separates T hTInE).inconsistent I hI d fun t ht => ?_
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · rwa [sepFunOfList_getD q hRTypesNd hRTypesLt hSepLen hj₁Lt]
      · exact entailsALCQ_iff.mp (hGen.entails_all t₂) I hI d (mem_eval_typeConj_typeOf S I d)
    · cases hIn

end Papers.arxiv_2507_15689

