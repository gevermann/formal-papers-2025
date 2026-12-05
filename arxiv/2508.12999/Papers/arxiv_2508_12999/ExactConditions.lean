module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eléa Prat, Richard Martin Lusby, and Pierre
Pinson, "Sufficient A Priori Conditions for the Linear Relaxation of the Energy Storage Scheduling
Problem", arXiv:2508.12999 (v1), https://arxiv.org/abs/2508.12999v1. Original paper copyright
(c) 2025 Eléa Prat, Richard Martin Lusby, and Pierre Pinson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2508_12999.SingleNegExact

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sufficient Conditions for Exact Linear Relaxation Across Price Regimes

This module formalizes Subsections 2.4 and 4.5 together with Appendix G of Eléa Prat, Richard
Martin Lusby, and Pierre Pinson (`arXiv:2508.12999v1`), establishing sufficient a priori conditions
for exactness of the linear relaxation across arbitrary alternating nonnegative-price and strictly
negative-price regimes (re-exporting Subsection 4.4 and Appendix F from `SingleNegExact`).

## Main declarations

- **Alternating price-regime decompositions and upper-envelope recurrence**:
  `Papers.arxiv_2508_12999.EnergyStorage.IsPriceRegimeDecomposition`,
  `Papers.arxiv_2508_12999.EnergyStorage.regimeBlocks`,
  `Papers.arxiv_2508_12999.EnergyStorage.regimeBlocks_isPriceRegimeDecomposition`,
  `Papers.arxiv_2508_12999.EnergyStorage.regimeBlocks_ne_nil`,
  `Papers.arxiv_2508_12999.EnergyStorage.regimeEnvelopeStep`,
  `Papers.arxiv_2508_12999.EnergyStorage.regimeEnvelopeList`, and
  `Papers.arxiv_2508_12999.EnergyStorage.hatS` (`hatS_zero`, `hatS_succ`).
- **General multi-regime exactness, storage benchmarks, and non-vacuity**:
  `Papers.arxiv_2508_12999.EnergyStorage.theorem3_of_decomposition`,
  `Papers.arxiv_2508_12999.EnergyStorage.theorem3`,
  `Papers.arxiv_2508_12999.EnergyStorage.table6Blocks`,
  `Papers.arxiv_2508_12999.EnergyStorage.table5FastStorage` (`table6_fast_exceeds_sMax`),
  `Papers.arxiv_2508_12999.EnergyStorage.table5SlowStorage` (`table6_slow_envelope_eq`,
  `table6_slow_isExactRelaxation`), and
  `Papers.arxiv_2508_12999.EnergyStorage.theorem3_nonvacuous`.

## Source correspondence

Anchored to `sections/sections.tex` (`arXiv:2508.12999v1`),
Subsection 2.4 (lines 228–238), Subsection 4.4 (`SingleNegExact`, Theorem 2 `\label{theorem2}`),
and Subsection 4.5 (Theorem 3 `\label{theorem3}`, Table 5 `\label{tab:data_ex_5}`, Table 6
`\label{tab:res_ex_5}`, lines 736–852), together with `sections/appendix.tex`, Appendices F–G
(`\label{app:thm2}`, lines 134–347).

## Formalization Notes

See `Papers.arxiv_2508_12999.SingleNegExact` and `README.md#formalization-notes` for Theorem
2's omitted LP-feasibility hypothesis when `S̲ > 0` and `ρ < 1` and its `ρ^(τ₂ - τ₁)` vs
`ρ^(τ₂ - τ₁ + 1)` exponent comparison against Theorem 3 (`sections.tex:749`).
-/

public section

namespace Papers.arxiv_2508_12999.EnergyStorage

/-! ### Alternating price-regime decompositions and upper-envelope state recurrence -/

/-- An ordered partition of `[0, T)` into consecutive slices `(p_j, n_j)` of `p_j` nonnegative
market prices followed by `n_j` strictly negative market prices. -/
def IsPriceRegimeDecomposition {T : ℕ} (C : Fin T → ℝ) (blocks : List (ℕ × ℕ)) : Prop :=
  (blocks.map fun b ↦ b.1 + b.2).sum = T ∧
  ∀ (j : ℕ) (_hj : j < blocks.length),
    let offset := ((blocks.take j).map fun b ↦ b.1 + b.2).sum
    let pn := blocks[j]
    (∀ t : Fin T, offset ≤ t.1 ∧ t.1 < offset + pn.1 → 0 ≤ C t) ∧
    (∀ t : Fin T, offset + pn.1 ≤ t.1 ∧ t.1 < offset + pn.1 + pn.2 → C t < 0)

lemma isPriceRegimeDecomposition_def {T : ℕ} (C : Fin T → ℝ) (blocks : List (ℕ × ℕ)) :
    IsPriceRegimeDecomposition C blocks ↔
      (blocks.map fun b ↦ b.1 + b.2).sum = T ∧
      ∀ (j : ℕ) (_hj : j < blocks.length),
        let offset := ((blocks.take j).map fun b ↦ b.1 + b.2).sum
        let pn := blocks[j]
        (∀ t : Fin T, offset ≤ t.1 ∧ t.1 < offset + pn.1 → 0 ≤ C t) ∧
        (∀ t : Fin T, offset + pn.1 ≤ t.1 ∧ t.1 < offset + pn.1 + pn.2 → C t < 0) := by rfl

private noncomputable def isNonnegBool (x : ℝ) : Bool := by classical exact decide (0 ≤ x)
private noncomputable def isNegBool (x : ℝ) : Bool := by classical exact decide (x < 0)

@[simp] private lemma isNonnegBool_eq_true_iff {x : ℝ} : isNonnegBool x = true ↔ 0 ≤ x := by
  classical simp [isNonnegBool]
@[simp] private lemma isNonnegBool_eq_false_iff {x : ℝ} : isNonnegBool x = false ↔ x < 0 := by
  classical simp [isNonnegBool]
@[simp] private lemma isNegBool_eq_true_iff {x : ℝ} : isNegBool x = true ↔ x < 0 := by
  classical simp [isNegBool]
@[simp] private lemma isNegBool_eq_false_iff {x : ℝ} : isNegBool x = false ↔ 0 ≤ x := by
  classical simp [isNegBool]

private noncomputable def regimeBlocksAux : ℕ → List ℝ → List (ℕ × ℕ)
  | 0, _ | _ + 1, [] => []
  | fuel + 1, l@(_ :: _) =>
    let pos := l.takeWhile isNonnegBool
    let rem1 := l.dropWhile isNonnegBool
    (pos.length, (rem1.takeWhile isNegBool).length) ::
      regimeBlocksAux fuel (rem1.dropWhile isNegBool)

/-- Canonical maximal alternating decomposition of the market price profile `C` into consecutive
`(p_j, n_j)` nonnegative-price and strictly negative-price slices. -/
noncomputable def regimeBlocks {T : ℕ} (C : Fin T → ℝ) : List (ℕ × ℕ) :=
  regimeBlocksAux T (List.ofFn C)

private def IsListRegimeDecomp (l : List ℝ) (blocks : List (ℕ × ℕ)) : Prop :=
  (blocks.map fun b ↦ b.1 + b.2).sum = l.length ∧
  ∀ (j : ℕ) (_hj : j < blocks.length),
    let offset := ((blocks.take j).map fun b ↦ b.1 + b.2).sum
    let pn := blocks[j]
    (∀ (k : ℕ) (hk : k < l.length), offset ≤ k ∧ k < offset + pn.1 → 0 ≤ l[k]) ∧
    (∀ (k : ℕ) (hk : k < l.length), offset + pn.1 ≤ k ∧ k < offset + pn.1 + pn.2 → l[k] < 0)

private lemma regimeBlocksAux_spec :
    ∀ (fuel : ℕ) (l : List ℝ), l.length ≤ fuel → IsListRegimeDecomp l (regimeBlocksAux fuel l)
  | 0, l, hl => by
    have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst hnil; exact ⟨rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | _ + 1, [], _ => ⟨rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | fuel + 1, a :: as, hl => by
    let l := a :: as
    let pos := l.takeWhile isNonnegBool
    let rem1 := l.dropWhile isNonnegBool
    let neg := rem1.takeWhile isNegBool
    let rem2 := rem1.dropWhile isNegBool
    have hl_eq : (pos ++ neg) ++ rem2 = l := by
      rw [List.append_assoc, List.takeWhile_append_dropWhile, List.takeWhile_append_dropWhile]
    have hlen_sum : pos.length + neg.length + rem2.length = l.length := by
      simpa [List.length_append, Nat.add_assoc] using congrArg List.length hl_eq
    have hpos_or_neg : 1 ≤ pos.length + neg.length := by
      by_cases ha : 0 ≤ a
      · rw [show pos = a :: as.takeWhile isNonnegBool by
          simp [pos, l, isNonnegBool_eq_true_iff.mpr ha]]; simp; omega
      · have hlt : a < 0 := lt_of_not_ge ha
        have hrem1_eq : rem1 = a :: as := by simp [rem1, l, isNonnegBool_eq_false_iff.mpr hlt]
        rw [show neg = a :: as.takeWhile isNegBool by
          simp [neg, hrem1_eq, isNegBool_eq_true_iff.mpr hlt]]; simp; omega
    obtain ⟨hsum_rest, hslice_rest⟩ := regimeBlocksAux_spec fuel rem2 (by
      have : l.length ≤ fuel + 1 := hl; omega)
    have hk_eq : ∀ (k : ℕ) (hk : k < (a :: as).length),
        (a :: as)[k] = ((pos ++ neg) ++ rem2)[k]'(by rw [hl_eq]; exact hk) := fun _ _ ↦ by
      congr 1; exact hl_eq.symm
    change IsListRegimeDecomp (a :: as) ((pos.length, neg.length) :: regimeBlocksAux fuel rem2)
    refine ⟨by simp only [List.map_cons, List.sum_cons, hsum_rest]; omega, fun j hj ↦ ?_⟩
    cases j with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, List.getElem_cons_zero, zero_add]
      refine ⟨fun k hk hkp ↦ ?_, fun k hk hkn ↦ ?_⟩
      · rw [hk_eq k hk, List.getElem_append_left (by simp; omega), List.getElem_append_left hkp.2]
        exact isNonnegBool_eq_true_iff.mp (List.mem_takeWhile_imp (List.getElem_mem _))
      · rw [hk_eq k hk, List.getElem_append_left (by simp; omega), List.getElem_append_right hkn.1]
        exact isNegBool_eq_true_iff.mp (List.mem_takeWhile_imp (List.getElem_mem _))
    | succ j' =>
      obtain ⟨hP, hN⟩ := hslice_rest j' (Nat.lt_of_succ_lt_succ (by simpa using hj))
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      refine ⟨fun k hk hkp ↦ ?_, fun k hk hkn ↦ ?_⟩
      · rw [hk_eq k hk, List.getElem_append_right (by simp; omega)]
        simpa [List.length_append] using hP (k - (pos.length + neg.length))
          (by have : k < l.length := hk; omega) ⟨by omega, by omega⟩
      · rw [hk_eq k hk, List.getElem_append_right (by simp; omega)]
        simpa [List.length_append] using hN (k - (pos.length + neg.length))
          (by have : k < l.length := hk; omega) ⟨by omega, by omega⟩

/-- The canonical alternating block list `regimeBlocks C` forms a valid price-regime decomposition
of `C`. -/
theorem regimeBlocks_isPriceRegimeDecomposition {T : ℕ} (C : Fin T → ℝ) :
    IsPriceRegimeDecomposition C (regimeBlocks C) := by
  have hspec := regimeBlocksAux_spec T (List.ofFn C) (by simp)
  rw [isPriceRegimeDecomposition_def]
  refine ⟨by simpa [regimeBlocks] using hspec.1, fun j hj ↦ ?_⟩
  obtain ⟨hP, hN⟩ := hspec.2 j hj
  exact ⟨fun t ht ↦ by simpa using hP t.1 (by simp) ht,
    fun t ht ↦ by simpa using hN t.1 (by simp) ht⟩

/-- Over any positive horizon `0 < T`, `regimeBlocks C` is nonempty. -/
theorem regimeBlocks_ne_nil {T : ℕ} (C : Fin T → ℝ) (hT : 0 < T) :
    regimeBlocks C ≠ [] := by
  intro hnil
  have hsum := (regimeBlocks_isPriceRegimeDecomposition C).1
  rw [hnil] at hsum; simp only [List.map_nil, List.sum_nil] at hsum; omega

/-- Single-regime upper-envelope update across `pn.1` nonnegative-price periods of maximum
discharging followed by `pn.2` strictly negative-price periods of maximum charging. -/
noncomputable def regimeEnvelopeStep {T : ℕ} (S : EnergyStorage T)
    (sPrev : ℝ) (pn : ℕ × ℕ) : ℝ :=
  S.rho ^ pn.2 *
    max (S.rho ^ pn.1 * sPrev - S.maxNetDischargeStep * geomSum S.rho pn.1) S.sMin +
    S.maxNetChargeStep * geomSum S.rho pn.2

lemma regimeEnvelopeStep_def {T : ℕ} (S : EnergyStorage T) (sPrev : ℝ) (pn : ℕ × ℕ) :
    regimeEnvelopeStep S sPrev pn =
      S.rho ^ pn.2 *
        max (S.rho ^ pn.1 * sPrev - S.maxNetDischargeStep * geomSum S.rho pn.1) S.sMin +
        S.maxNetChargeStep * geomSum S.rho pn.2 := by rfl

/-- Sequence of upper-envelope states across a list of alternating price-regime blocks starting
from `sPrev`. -/
noncomputable def regimeEnvelopeList {T : ℕ} (S : EnergyStorage T) :
    ℝ → List (ℕ × ℕ) → List ℝ
  | _, [] => []
  | sPrev, pn :: rest =>
    let sNext := regimeEnvelopeStep S sPrev pn
    sNext :: regimeEnvelopeList S sNext rest

@[simp, grind =] lemma regimeEnvelopeList_nil {T : ℕ} (S : EnergyStorage T) (sPrev : ℝ) :
    regimeEnvelopeList S sPrev [] = [] := by rfl

@[simp, grind =] lemma regimeEnvelopeList_cons {T : ℕ} (S : EnergyStorage T) (sPrev : ℝ)
    (pn : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    regimeEnvelopeList S sPrev (pn :: rest) =
      regimeEnvelopeStep S sPrev pn ::
        regimeEnvelopeList S (regimeEnvelopeStep S sPrev pn) rest := by rfl

/-- The length of `regimeEnvelopeList S sPrev blocks` equals `blocks.length`. -/
@[simp, grind =] theorem regimeEnvelopeList_length {T : ℕ} (S : EnergyStorage T) (sPrev : ℝ)
    (blocks : List (ℕ × ℕ)) :
    (regimeEnvelopeList S sPrev blocks).length = blocks.length := by
  induction blocks generalizing sPrev <;> [rfl; simp [*]]

private lemma regimeEnvelopeList_getElem_zero {T : ℕ} (S : EnergyStorage T) (sPrev : ℝ)
    (blocks : List (ℕ × ℕ)) (h : 0 < blocks.length) :
    (regimeEnvelopeList S sPrev blocks)[0]'(by rw [regimeEnvelopeList_length]; exact h) =
      regimeEnvelopeStep S sPrev blocks[0] := by
  cases blocks <;> [simp at h; rfl]

private lemma regimeEnvelopeList_getElem_succ {T : ℕ} (S : EnergyStorage T) (sPrev : ℝ)
    (blocks : List (ℕ × ℕ)) {j : ℕ} (h : j + 1 < blocks.length) :
    (regimeEnvelopeList S sPrev blocks)[j + 1]'(by rw [regimeEnvelopeList_length]; exact h) =
      regimeEnvelopeStep S
        ((regimeEnvelopeList S sPrev blocks)[j]'(by
          rw [regimeEnvelopeList_length]; exact Nat.lt_of_succ_lt h))
        blocks[j + 1] := by
  induction blocks generalizing sPrev j with
  | nil => simp at h
  | cons pn rest ih =>
    cases j <;>
      [exact regimeEnvelopeList_getElem_zero S _ rest (Nat.lt_of_succ_lt_succ (by simpa using h));
       exact ih _ (Nat.lt_of_succ_lt_succ (by simpa using h))]

/-- Canonical upper-envelope state trajectory indexed over the alternating price-regime blocks of
`C`, starting from `S.sInit`. -/
noncomputable def hatS {T : ℕ} (S : EnergyStorage T) (C : Fin T → ℝ)
    (j : Fin (regimeBlocks C).length) : ℝ :=
  (regimeEnvelopeList S S.sInit (regimeBlocks C))[j.1]'(by
    rw [regimeEnvelopeList_length]; exact j.2)

lemma hatS_def {T : ℕ} (S : EnergyStorage T) (C : Fin T → ℝ)
    (j : Fin (regimeBlocks C).length) :
    hatS S C j =
      (regimeEnvelopeList S S.sInit (regimeBlocks C))[j.1]'(by
        rw [regimeEnvelopeList_length]; exact j.2) := by rfl

/-- Initial value of the canonical regime upper-envelope sequence on the first alternating
block. -/
theorem hatS_zero {T : ℕ} (S : EnergyStorage T) (C : Fin T → ℝ)
    (h : 0 < (regimeBlocks C).length) :
    hatS S C ⟨0, h⟩ =
      S.rho ^ (regimeBlocks C)[0].2 *
        max (S.rho ^ (regimeBlocks C)[0].1 * S.sInit -
          S.maxNetDischargeStep * geomSum S.rho (regimeBlocks C)[0].1) S.sMin +
        S.maxNetChargeStep * geomSum S.rho (regimeBlocks C)[0].2 := by
  rw [hatS_def, regimeEnvelopeList_getElem_zero S S.sInit (regimeBlocks C) h,
    regimeEnvelopeStep_def]

/-- One-step recurrence of `hatS` across consecutive alternating price-regime blocks. -/
theorem hatS_succ {T : ℕ} (S : EnergyStorage T) (C : Fin T → ℝ) {j : ℕ}
    (h : j + 1 < (regimeBlocks C).length) :
    hatS S C ⟨j + 1, h⟩ =
      S.rho ^ (regimeBlocks C)[j + 1].2 *
        max (S.rho ^ (regimeBlocks C)[j + 1].1 * hatS S C ⟨j, Nat.lt_of_succ_lt h⟩ -
          S.maxNetDischargeStep * geomSum S.rho (regimeBlocks C)[j + 1].1) S.sMin +
        S.maxNetChargeStep * geomSum S.rho (regimeBlocks C)[j + 1].2 := by
  rw [hatS_def, hatS_def, regimeEnvelopeList_getElem_succ S S.sInit (regimeBlocks C) h,
    regimeEnvelopeStep_def]

/-! ### Multi-regime upper-envelope exactness -/

private def blockOffset (blocks : List (ℕ × ℕ)) (r : ℕ) : ℕ :=
  ((blocks.take r).map fun b ↦ b.1 + b.2).sum

private lemma blockOffset_zero (blocks : List (ℕ × ℕ)) : blockOffset blocks 0 = 0 := rfl

private lemma blockOffset_cons_succ (b : ℕ × ℕ) (bs : List (ℕ × ℕ)) (r : ℕ) :
    blockOffset (b :: bs) (r + 1) = (b.1 + b.2) + blockOffset bs r := by simp [blockOffset]

private lemma blockOffset_succ (blocks : List (ℕ × ℕ)) {r : ℕ} (hr : r < blocks.length) :
    blockOffset blocks (r + 1) = blockOffset blocks r + blocks[r].1 + blocks[r].2 := by
  induction blocks generalizing r with
  | nil => simp at hr
  | cons b bs ih =>
    cases r with
    | zero => simp [blockOffset]
    | succ r' =>
      rw [blockOffset_cons_succ, blockOffset_cons_succ,
        ih (Nat.lt_of_succ_lt_succ (by simpa using hr))]; simp; omega

private lemma blockOffset_mono (blocks : List (ℕ × ℕ)) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) :
    blockOffset blocks r₁ ≤ blockOffset blocks r₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    have hih := ih (Nat.le_add_right r₁ d)
    by_cases hr : r₁ + d < blocks.length
    · rw [← Nat.add_assoc, blockOffset_succ blocks hr]; omega
    · have heq : blockOffset blocks (r₁ + (d + 1)) = blockOffset blocks (r₁ + d) := by
        simp [blockOffset, List.take_of_length_le (show blocks.length ≤ r₁ + (d + 1) by omega),
          List.take_of_length_le (show blocks.length ≤ r₁ + d by omega)]
      omega

private lemma isPriceRegimeDecomposition_slice {T : ℕ} {C : Fin T → ℝ}
    {blocks : List (ℕ × ℕ)} (h : IsPriceRegimeDecomposition C blocks) {r : ℕ}
    (hr : r < blocks.length) :
    (∀ t : Fin T, blockOffset blocks r ≤ t.1 ∧ t.1 < blockOffset blocks r + blocks[r].1 →
      0 ≤ C t) ∧
    (∀ t : Fin T, blockOffset blocks r + blocks[r].1 ≤ t.1 ∧
      t.1 < blockOffset blocks r + blocks[r].1 + blocks[r].2 → C t < 0) :=
  ((isPriceRegimeDecomposition_def C blocks).mp h).2 r hr

private lemma exists_block_of_lt_sum :
    ∀ (blocks : List (ℕ × ℕ)) {k : ℕ}, k < (blocks.map fun b ↦ b.1 + b.2).sum →
      ∃ (r : ℕ) (hr : r < blocks.length),
        blockOffset blocks r ≤ k ∧ k < blockOffset blocks r + blocks[r].1 + blocks[r].2
  | [], _, hk => by simp at hk
  | b :: bs, k, hk => by
    simp only [List.map_cons, List.sum_cons] at hk
    by_cases hkb : k < b.1 + b.2
    · exact ⟨0, by simp, by simp [blockOffset], by simpa [blockOffset, Nat.add_assoc] using hkb⟩
    · obtain ⟨r, hr, hle, hlt⟩ := exists_block_of_lt_sum bs (k := k - (b.1 + b.2)) (by omega)
      exact ⟨r + 1, Nat.succ_lt_succ hr, by rw [blockOffset_cons_succ]; omega,
        by rw [blockOffset_cons_succ]; simp only [List.getElem_cons_succ]; omega⟩

private noncomputable def hatSAt {T : ℕ} (S : EnergyStorage T) (blocks : List (ℕ × ℕ))
    (r : ℕ) : ℝ :=
  if _hr0 : r = 0 then S.sInit
  else if hr : r - 1 < blocks.length then
    (regimeEnvelopeList S S.sInit blocks)[r - 1]'(by rw [regimeEnvelopeList_length]; exact hr)
  else S.sInit

private lemma hatSAt_zero {T : ℕ} (S : EnergyStorage T) (blocks : List (ℕ × ℕ)) :
    hatSAt S blocks 0 = S.sInit := rfl

private lemma hatSAt_succ {T : ℕ} (S : EnergyStorage T) (blocks : List (ℕ × ℕ)) {r : ℕ}
    (hr : r < blocks.length) :
    hatSAt S blocks (r + 1) = regimeEnvelopeStep S (hatSAt S blocks r) blocks[r] := by
  cases r <;>
    simp [hatSAt, hr, Nat.lt_of_succ_lt, regimeEnvelopeList_getElem_zero,
      regimeEnvelopeList_getElem_succ]

private lemma hatSAt_le_sMax {T : ℕ} {S : EnergyStorage T} {blocks : List (ℕ × ℕ)}
    (hbound : ∀ s ∈ regimeEnvelopeList S S.sInit blocks, s ≤ S.sMax) (r : ℕ) :
    hatSAt S blocks r ≤ S.sMax := by
  dsimp [hatSAt]; split_ifs <;>
    [exact S.sInit_le_sMax; exact hbound _ (List.getElem_mem _); exact S.sInit_le_sMax]

private lemma regimeEnvelopeStep_eq_iterate {T : ℕ} (S : EnergyStorage T) (sPrev : ℝ)
    (pn : ℕ × ℕ) :
    regimeEnvelopeStep S sPrev pn =
      S.chargeAffineStep^[pn.2]
        (max (S.rho ^ pn.1 * sPrev - S.maxNetDischargeStep * geomSum S.rho pn.1) S.sMin) := by
  rw [regimeEnvelopeStep_def, S.iterate_chargeAffineStep_eq]

private lemma stateAt_after_pos_slice {T : ℕ} {S : EnergyStorage T} {C : Fin T → ℝ}
    {x : StorageSchedule T} (hx : IsLPFeasible S x)
    (hnonneg_comp : ∀ t : Fin T, 0 ≤ C t → x.charge t * x.discharge t = 0)
    {blocks : List (ℕ × ℕ)} (hdecomp : IsPriceRegimeDecomposition C blocks)
    {τ : Fin T} (hCτ : C τ < 0) {r : ℕ} (hr : r < blocks.length)
    (hbp_T : blockOffset blocks r + blocks[r].1 ≤ T)
    (hmaxD : ∀ k : Fin T, blockOffset blocks r ≤ k.1 →
      k.1 < blockOffset blocks r + blocks[r].1 → 0 ≤ C k → x.discharge k = S.pDMax)
    (hstart :
      (stateAt S x ⟨blockOffset blocks r, by omega⟩ < hatSAt S blocks r) ∨
      (blockOffset blocks r ≤ τ.1 ∧
        stateAt S x ⟨blockOffset blocks r, by omega⟩ ≤ hatSAt S blocks r)) :
    let Mr := max (S.rho ^ blocks[r].1 * hatSAt S blocks r -
      S.maxNetDischargeStep * geomSum S.rho blocks[r].1) S.sMin
    (stateAt S x ⟨blockOffset blocks r + blocks[r].1, Nat.lt_succ_of_le hbp_T⟩ < Mr) ∨
    (blockOffset blocks r + blocks[r].1 ≤ τ.1 ∧
      stateAt S x ⟨blockOffset blocks r + blocks[r].1, Nat.lt_succ_of_le hbp_T⟩ ≤ Mr) := by
  have hslice := isPriceRegimeDecomposition_slice hdecomp hr
  have hstate_bp : stateAt S x ⟨blockOffset blocks r + blocks[r].1, Nat.lt_succ_of_le hbp_T⟩ =
      S.rho ^ blocks[r].1 * stateAt S x ⟨blockOffset blocks r, by omega⟩ -
        S.maxNetDischargeStep * geomSum S.rho blocks[r].1 :=
    hx.stateAt_add_eq_of_maxDischarge hbp_T fun k hk1 hk2 ↦ by
      have hCk := hslice.1 k ⟨hk1, hk2⟩
      have hdk := hmaxD k hk1 hk2 hCk
      exact ⟨(mul_eq_zero.mp (hnonneg_comp k hCk)).resolve_right (hdk ▸ ne_of_gt S.pDMax_pos), hdk⟩
  rcases hstart with hlt_r | ⟨hτ_ge, hle_r⟩
  · exact Or.inl (lt_of_lt_of_le (by
      rw [hstate_bp]; linarith [mul_lt_mul_of_pos_left hlt_r (pow_pos S.rho_pos blocks[r].1)])
      (le_max_left _ _))
  · refine Or.inr ⟨by by_contra hlt_τ; linarith [hslice.1 τ ⟨hτ_ge, by omega⟩],
      le_max_iff.mpr (Or.inl ?_)⟩
    linarith [hstate_bp, mul_le_mul_of_nonneg_left hle_r (pow_nonneg S.rho_nonneg blocks[r].1)]

private lemma state_lt_sMax_of_block_bound {T : ℕ} {S : EnergyStorage T} {C : Fin T → ℝ}
    {x : StorageSchedule T} (hass3 : S.IsLeakageRecoverable) (hx : IsLPFeasible S x)
    (hnonneg_comp : ∀ t : Fin T, 0 ≤ C t → x.charge t * x.discharge t = 0)
    {blocks : List (ℕ × ℕ)} (hdecomp : IsPriceRegimeDecomposition C blocks)
    (hbound : ∀ s ∈ regimeEnvelopeList S S.sInit blocks, s ≤ S.sMax)
    {τ tmax : Fin T} (hτm : τ ≤ tmax) (hdτ : 0 < x.discharge τ) (hCτ : C τ < 0)
    {ν : ℕ} (hν : ν < blocks.length)
    (hν_lo : blockOffset blocks ν + blocks[ν].1 ≤ tmax.1)
    (hν_hi : tmax.1 < blockOffset blocks ν + blocks[ν].1 + blocks[ν].2) :
    ∀ {r : ℕ} (hrν : r ≤ ν)
      (_hmaxD : ∀ k : Fin T, blockOffset blocks r ≤ k.1 → k.1 < tmax.1 → 0 ≤ C k →
        x.discharge k = S.pDMax)
      (_hstart :
        (stateAt S x ⟨blockOffset blocks r, by
            have := blockOffset_mono blocks hrν; have := tmax.2; omega⟩ < hatSAt S blocks r) ∨
        (blockOffset blocks r ≤ τ.1 ∧
          stateAt S x ⟨blockOffset blocks r, by
            have := blockOffset_mono blocks hrν; have := tmax.2; omega⟩ ≤ hatSAt S blocks r)),
      x.state tmax < S.sMax := by
  intro r hrν
  obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le hrν
  induction d generalizing r with
  | zero =>
    intro hmaxD hstart
    have hr_eq : r = ν := by omega
    subst hr_eq
    have hbp_T : blockOffset blocks r + blocks[r].1 ≤ T := by have := tmax.2; omega
    let Mr : ℝ := max (S.rho ^ blocks[r].1 * hatSAt S blocks r -
      S.maxNetDischargeStep * geomSum S.rho blocks[r].1) S.sMin
    let m : ℕ := tmax.1 + 1 - (blockOffset blocks r + blocks[r].1)
    have hm_le : m ≤ blocks[r].2 := by dsimp [m]; omega
    have hbm_T : (blockOffset blocks r + blocks[r].1) + m ≤ T := by
      dsimp [m]; have := tmax.2; omega
    have hMr_n : S.chargeAffineStep^[blocks[r].2] Mr ≤ S.sMax := by
      have h1 := hatSAt_le_sMax (S := S) hbound (r + 1)
      rwa [hatSAt_succ S blocks hν, regimeEnvelopeStep_eq_iterate] at h1
    have hMr_m : S.chargeAffineStep^[m] Mr ≤ S.sMax :=
      (iterate_chargeAffineStep_le_of_le hass3 hm_le hMr_n).trans hMr_n
    have hst_eq : x.state tmax =
        stateAt S x ⟨(blockOffset blocks r + blocks[r].1) + m, Nat.lt_succ_of_le hbm_T⟩ := by
      rw [← stateAt_succ]; congr 1
      exact Fin.ext (by
        change tmax.1 + 1 = (blockOffset blocks r + blocks[r].1) + m; dsimp [m]; omega)
    rw [hst_eq]
    rcases stateAt_after_pos_slice hx hnonneg_comp hdecomp hCτ hν hbp_T
        (fun k hk1 hk2 ↦ hmaxD k hk1 (by omega)) hstart with hbp_lt | ⟨hbp_le_τ, hbp_le_Mr⟩
    · exact (hx.stateAt_add_le_iterate hbm_T).trans_lt
        ((S.strictMono_iterate_chargeAffineStep m hbp_lt).trans_le hMr_m)
    · exact (hx.stateAt_add_lt_iterate_of_discharge_pos hbm_T
        ⟨τ, hbp_le_τ, by dsimp [m]; have : τ.1 ≤ tmax.1 := hτm; omega, hdτ⟩).trans_le
        ((S.monotone_iterate_chargeAffineStep m hbp_le_Mr).trans hMr_m)
  | succ d ih =>
    intro hmaxD hstart
    have hr_lt : r < blocks.length := (show r < ν by omega).trans hν
    have hnext_eq := blockOffset_succ blocks hr_lt
    have hb1_le_bν := blockOffset_mono blocks (show r + 1 ≤ ν by omega)
    have hbp_T : blockOffset blocks r + blocks[r].1 ≤ T := by have := tmax.2; omega
    have hbpn_T : (blockOffset blocks r + blocks[r].1) + blocks[r].2 ≤ T := by
      have := tmax.2; omega
    apply ih (r := r + 1) (by omega) (by omega) (fun k hk1 ↦ hmaxD k (by omega))
    have hfin_eq : (⟨blockOffset blocks (r + 1), by have := tmax.2; omega⟩ : Fin (T + 1)) =
        ⟨(blockOffset blocks r + blocks[r].1) + blocks[r].2, Nat.lt_succ_of_le hbpn_T⟩ :=
      Fin.ext (by simp [hnext_eq, Nat.add_assoc])
    rw [hfin_eq, hatSAt_succ S blocks hr_lt, regimeEnvelopeStep_eq_iterate]
    rcases stateAt_after_pos_slice hx hnonneg_comp hdecomp hCτ hr_lt hbp_T
        (fun k hk1 hk2 ↦ hmaxD k hk1 (by omega)) hstart with hbp_lt | ⟨hbp_le_τ, hbp_le_Mr⟩
    · exact Or.inl ((hx.stateAt_add_le_iterate hbpn_T).trans_lt
        (S.strictMono_iterate_chargeAffineStep blocks[r].2 hbp_lt))
    · by_cases hτ_in : τ.1 < (blockOffset blocks r + blocks[r].1) + blocks[r].2
      · exact Or.inl ((hx.stateAt_add_lt_iterate_of_discharge_pos hbpn_T
          ⟨τ, hbp_le_τ, hτ_in, hdτ⟩).trans_le
          (S.monotone_iterate_chargeAffineStep blocks[r].2 hbp_le_Mr))
      · exact Or.inr ⟨by omega, (hx.stateAt_add_le_iterate hbpn_T).trans
          (S.monotone_iterate_chargeAffineStep blocks[r].2 hbp_le_Mr)⟩

/-- If `S` satisfies `IsLeakageRecoverable`, `IsLossyAndNegPrice C` holds, and every upper-envelope
state in `regimeEnvelopeList S S.sInit blocks` along an alternating price-regime decomposition of
`C` is bounded by `S.sMax`, then the linear relaxation is exact. -/
theorem theorem3_of_decomposition {T : ℕ} {S : EnergyStorage T} {C : Fin T → ℝ}
    (hass3 : S.IsLeakageRecoverable) (hass : S.IsLossyAndNegPrice C)
    {blocks : List (ℕ × ℕ)} (hdecomp : IsPriceRegimeDecomposition C blocks)
    (hbound : ∀ s ∈ regimeEnvelopeList S S.sInit blocks, s ≤ S.sMax) :
    IsExactRelaxation S C := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_isLPOptimal_of_isLeakageRecoverable S C hass3
  obtain ⟨x, hxOpt, _, hnonneg_comp, _⟩ :=
    exists_isLPOptimal_no_simultaneous_on_nonneg S ((isLossyAndNegPrice_def S C).mp hass).1 hx₀
  have hxFeas : IsLPFeasible S x := (isLPOptimal_def S C x).mp hxOpt |>.1
  by_cases hxCC : IsCCFeasible S x
  · exact (isExactRelaxation_def S C).mpr ⟨x, hxOpt, hxCC⟩
  exfalso
  have hhasSim : HasSimultaneousCD x := by
    by_contra hnsim
    exact hxCC ((isCCFeasible_iff_not_hasSimultaneousCD S x).mpr ⟨hxFeas, hnsim⟩)
  obtain ⟨τ, hsim⟩ := (hasSimultaneousCD_def x).mp hhasSim
  have hCτ : C τ < 0 := by
    by_contra hnn; nlinarith [hsim.1, hsim.2, hnonneg_comp τ (not_lt.mp hnn)]
  by_cases hall_lt : ∀ t : Fin T, τ ≤ t → x.state t < S.sMax
  · exact not_isLPOptimal_of_state_lt_sMax hxOpt hsim.2 hCτ hall_lt
  obtain ⟨t₁, ht₁_ge, ht₁_ge_max⟩ : ∃ t : Fin T, τ ≤ t ∧ S.sMax ≤ x.state t := by
    by_contra hno; exact hall_lt fun t ht ↦ lt_of_not_ge fun hge ↦ hno ⟨t, ht, hge⟩
  let sMaxSet : Finset (Fin T) := Finset.univ.filter fun t ↦ τ ≤ t ∧ x.state t = S.sMax
  have hsMaxNe : sMaxSet.Nonempty :=
    ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, ht₁_ge,
      le_antisymm (hxFeas.state_le_sMax t₁) ht₁_ge_max⟩⟩
  let tmax : Fin T := sMaxSet.min' hsMaxNe
  have htmax_mem := Finset.mem_filter.mp (Finset.min'_mem sMaxSet hsMaxNe)
  have hτ_le_tmax : τ ≤ tmax := htmax_mem.2.1
  have htmax_eq : x.state tmax = S.sMax := htmax_mem.2.2
  have hlt_before_tmax : ∀ t : Fin T, τ ≤ t → t < tmax → x.state t < S.sMax := fun t ht1 ht2 ↦
    lt_of_le_of_ne (hxFeas.state_le_sMax t) fun heq ↦ not_lt_of_ge
      (Finset.min'_le sMaxSet t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht1, heq⟩)) ht2
  by_cases hCtmax : 0 ≤ C tmax
  · have hτ_lt_tmax : τ < tmax := lt_of_le_of_ne hτ_le_tmax fun h ↦ by linarith [h ▸ hCτ]
    exact not_isLPOptimal_of_sMax_on_nonneg hxOpt hτ_lt_tmax hsim.2 hCτ hCtmax htmax_eq
      hlt_before_tmax
  have hCtmax_neg : C tmax < 0 := lt_of_not_ge hCtmax
  have hsum_T := ((isPriceRegimeDecomposition_def C blocks).mp hdecomp).1
  obtain ⟨ν, hν, hν_lo0, hν_hi⟩ := exists_block_of_lt_sum blocks (k := tmax.1)
    (by rw [hsum_T]; exact tmax.2)
  have hν_lo : blockOffset blocks ν + blocks[ν].1 ≤ tmax.1 := by
    by_contra hlt_p
    linarith [(isPriceRegimeDecomposition_slice hdecomp hν).1 tmax ⟨hν_lo0, by omega⟩]
  have hex_sub : ∃ k : Fin T, k < tmax ∧ 0 ≤ C k ∧ x.discharge k < S.pDMax := by
    by_contra hno
    have hmaxD : ∀ k : Fin T, blockOffset blocks 0 ≤ k.1 → k.1 < tmax.1 → 0 ≤ C k →
        x.discharge k = S.pDMax := fun k _ hk2 hCk ↦
      le_antisymm (hxFeas.discharge_le k)
        (not_lt.mp fun hlt_d ↦ hno ⟨k, Fin.mk_lt_mk.mpr hk2, hCk, hlt_d⟩)
    have hlt_max := state_lt_sMax_of_block_bound hass3 hxFeas hnonneg_comp hdecomp hbound
      hτ_le_tmax hsim.2 hCτ hν hν_lo hν_hi (Nat.zero_le ν) hmaxD
      (Or.inr ⟨Nat.zero_le _, by simp [blockOffset_zero, hatSAt_zero]⟩)
    linarith
  let subSet : Finset (Fin T) :=
    Finset.univ.filter fun k ↦ k < tmax ∧ 0 ≤ C k ∧ x.discharge k < S.pDMax
  have hsubNe : subSet.Nonempty := by
    obtain ⟨k, hk1, hk2, hk3⟩ := hex_sub
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1, hk2, hk3⟩⟩
  let τ' : Fin T := subSet.max' hsubNe
  have hτ'_mem := Finset.mem_filter.mp (Finset.max'_mem subSet hsubNe)
  have hτ'_lt_tmax : τ' < tmax := hτ'_mem.2.1
  have hCτ' : 0 ≤ C τ' := hτ'_mem.2.2.1
  have hdτ' : x.discharge τ' < S.pDMax := hτ'_mem.2.2.2
  have hmax_after_τ' : ∀ k : Fin T, τ' < k → k < tmax → 0 ≤ C k → x.discharge k = S.pDMax :=
    fun k hk1 hk2 hCk ↦ le_antisymm (hxFeas.discharge_le k) (not_lt.mp fun hlt_p ↦ not_lt_of_ge
      (Finset.le_max' subSet k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk2, hCk, hlt_p⟩)) hk1)
  rcases lt_trichotomy τ τ' with hτ_lt_τ' | h_eq | hτ'_lt_τ
  · exact not_isLPOptimal_of_shift_later hxOpt hτ_lt_τ' hsim.2 hdτ' hCτ hCτ' fun t ht1 ht2 ↦
      hlt_before_tmax t ht1 (ht2.trans hτ'_lt_tmax)
  · linarith [h_eq ▸ hCτ]
  · refine not_isLPOptimal_of_shift_earlier hxOpt hτ'_lt_τ hdτ' hsim.2 hCτ' hCτ ?_
    intro tmin ht1 ht2
    refine lt_of_le_of_ne (hxFeas.sMin_le_state tmin) fun heq_min ↦ ?_
    let tnext : Fin T := ⟨tmin.1 + 1, by have : tmin.1 < τ.1 := ht2; have := τ.2; omega⟩
    have htnext_val : tnext.1 = tmin.1 + 1 := rfl
    have htnext_gt_τ' : τ' < tnext := by
      rw [Fin.lt_def, htnext_val]; have : τ'.1 ≤ tmin.1 := ht1; omega
    have hCnext : C tnext < 0 := by
      rcases eq_or_lt_of_le (show tnext.1 ≤ τ.1 by have : tmin.1 < τ.1 := ht2; omega)
        with hnext_eq | hnext_lt
      · rwa [show tnext = τ from Fin.ext hnext_eq]
      · by_contra hnn_next
        have hd_max := hmax_after_τ' tnext htnext_gt_τ'
          ((Fin.mk_lt_mk.mpr hnext_lt).trans_le hτ_le_tmax) (not_lt.mp hnn_next)
        have hc0 : x.charge tnext = 0 :=
          (mul_eq_zero.mp (hnonneg_comp tnext (not_lt.mp hnn_next))).resolve_right
            (hd_max ▸ ne_of_gt S.pDMax_pos)
        have hprev_min : prevState S x tnext = S.sMin := by
          rw [prevState_def]; simp [tnext, heq_min.symm]
        have hdyn := hxFeas.state_eq tnext
        have hstep_eq : S.dt * (S.etaC * 0 - (1 / S.etaD) * S.pDMax) = -S.maxNetDischargeStep := by
          rw [S.maxNetDischargeStep_def]; ring
        rw [hprev_min, hc0, hd_max, hstep_eq] at hdyn
        nlinarith [S.sMin_nonneg, S.rho_le_one, hxFeas.sMin_le_state tnext,
          S.maxNetDischargeStep_pos]
    obtain ⟨σ, hσ, hσ_lo0, hσ_hi⟩ := exists_block_of_lt_sum blocks (k := tnext.1)
      (by rw [hsum_T]; exact tnext.2)
    have hσ_lo : blockOffset blocks σ + blocks[σ].1 ≤ tnext.1 := by
      by_contra hlt_p
      linarith [(isPriceRegimeDecomposition_slice hdecomp hσ).1 tnext ⟨hσ_lo0, by omega⟩]
    have hnext_le_tmax : tnext.1 ≤ tmax.1 := by
      have : tmin.1 < τ.1 := ht2; have : τ.1 ≤ tmax.1 := hτ_le_tmax; omega
    have hσ_le_ν : σ ≤ ν := by
      by_contra hgt
      have hb_le := blockOffset_mono blocks (show ν + 1 ≤ σ by omega)
      rw [blockOffset_succ blocks hν] at hb_le; omega
    have hst_next : stateAt S x ⟨tnext.1, by omega⟩ = S.sMin := by
      dsimp [tnext]; rw [stateAt_mk_succ S x tmin.1 tmin.2]; exact heq_min.symm
    let Mσ : ℝ := max (S.rho ^ blocks[σ].1 * hatSAt S blocks σ -
      S.maxNetDischargeStep * geomSum S.rho blocks[σ].1) S.sMin
    have hMσ_ge : S.sMin ≤ Mσ := le_max_right _ _
    have hhat_σ : hatSAt S blocks (σ + 1) = S.chargeAffineStep^[blocks[σ].2] Mσ := by
      rw [hatSAt_succ S blocks hσ, regimeEnvelopeStep_eq_iterate]
    have hMσ_n : S.chargeAffineStep^[blocks[σ].2] Mσ ≤ S.sMax :=
      hhat_σ ▸ hatSAt_le_sMax hbound (σ + 1)
    rcases eq_or_lt_of_le hσ_le_ν with rfl | hσ_lt_ν
    · let d : ℕ := tmax.1 + 1 - tnext.1
      have hd_le : d ≤ blocks[σ].2 := by dsimp [d]; omega
      have hnd_T : tnext.1 + d ≤ T := by dsimp [d]; have := tmax.2; omega
      have h1 := hxFeas.stateAt_add_lt_iterate_of_discharge_pos hnd_T
        ⟨τ, by have : tmin.1 < τ.1 := ht2; omega,
          by dsimp [d]; have : τ.1 ≤ tmax.1 := hτ_le_tmax; omega, hsim.2⟩
      have h2 : S.chargeAffineStep^[d] (stateAt S x ⟨tnext.1, by omega⟩) ≤ S.sMax := by
        rw [hst_next]
        exact (S.monotone_iterate_chargeAffineStep d hMσ_ge).trans
          ((iterate_chargeAffineStep_le_of_le hass3 hd_le hMσ_n).trans hMσ_n)
      have hst_eq : stateAt S x ⟨tnext.1 + d, Nat.lt_succ_of_le hnd_T⟩ = x.state tmax := by
        rw [← stateAt_succ]; congr 1
        exact Fin.ext (by change tnext.1 + d = tmax.1 + 1; dsimp [d]; omega)
      linarith
    · let n' : ℕ := (blockOffset blocks σ + blocks[σ].1 + blocks[σ].2) - tnext.1
      have hn'_le : n' ≤ blocks[σ].2 := by dsimp [n']; omega
      have hb1_eq : blockOffset blocks (σ + 1) = tnext.1 + n' := by
        rw [blockOffset_succ blocks hσ]; dsimp [n']; omega
      have hb1_T : tnext.1 + n' ≤ T := by
        have := blockOffset_mono blocks (show σ + 1 ≤ ν by omega); have := tmax.2; omega
      have hstep_le : S.chargeAffineStep^[n'] S.sMin ≤ hatSAt S blocks (σ + 1) := by
        rw [hhat_σ]
        exact (S.monotone_iterate_chargeAffineStep n' hMσ_ge).trans
          (iterate_chargeAffineStep_le_of_le hass3 hn'_le hMσ_n)
      have hmaxD' : ∀ k : Fin T, blockOffset blocks (σ + 1) ≤ k.1 → k.1 < tmax.1 → 0 ≤ C k →
          x.discharge k = S.pDMax := fun k hk1 hk2 hCk ↦
        hmax_after_τ' k (by rw [Fin.lt_def]; have : τ'.1 < tnext.1 := htnext_gt_τ'; omega)
          (Fin.mk_lt_mk.mpr hk2) hCk
      have hfin_eq : (⟨blockOffset blocks (σ + 1), by
          have := blockOffset_mono blocks (show σ + 1 ≤ ν by omega); have := tmax.2; omega⟩ :
          Fin (T + 1)) = ⟨tnext.1 + n', Nat.lt_succ_of_le hb1_T⟩ := Fin.ext (by simp [hb1_eq])
      have hlt_max := state_lt_sMax_of_block_bound hass3 hxFeas hnonneg_comp hdecomp hbound
        hτ_le_tmax hsim.2 hCτ hν hν_lo hν_hi (Nat.succ_le_of_lt hσ_lt_ν) hmaxD' (by
          rw [hfin_eq]
          by_cases hτ_in : τ.1 < tnext.1 + n'
          · have h1 := hxFeas.stateAt_add_lt_iterate_of_discharge_pos hb1_T
              ⟨τ, by have : tmin.1 < τ.1 := ht2; omega, hτ_in, hsim.2⟩
            rw [hst_next] at h1; exact Or.inl (h1.trans_le hstep_le)
          · refine Or.inr ⟨by change blockOffset blocks (σ + 1) ≤ τ.1; omega, ?_⟩
            have h1 := hxFeas.stateAt_add_le_iterate hb1_T
            rw [hst_next] at h1; exact h1.trans hstep_le)
      linarith

/-- If `S` satisfies `IsLeakageRecoverable`, `IsLossyAndNegPrice C` holds, and every upper-envelope
state `hatS S C j` across the canonical alternating price-regime blocks of `C` is at most `S.sMax`,
then the linear relaxation is exact. -/
theorem theorem3 {T : ℕ} {S : EnergyStorage T} {C : Fin T → ℝ}
    (hass3 : S.IsLeakageRecoverable) (hass : S.IsLossyAndNegPrice C)
    (hbound : ∀ j : Fin (regimeBlocks C).length, hatS S C j ≤ S.sMax) :
    IsExactRelaxation S C := by
  refine theorem3_of_decomposition hass3 hass (regimeBlocks_isPriceRegimeDecomposition C) ?_
  intro s hs
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  exact hbound ⟨k, by rwa [regimeEnvelopeList_length] at hk⟩

/-! ### Fast versus slow storage benchmark and multi-regime non-vacuity -/

/-- Four-regime 72-hour alternating block lengths `[(13, 2), (19, 8), (16, 8), (6, 0)]` with three
strictly negative-price runs. -/
def table6Blocks : List (ℕ × ℕ) := [(13, 2), (19, 8), (16, 8), (6, 0)]

lemma table6Blocks_def : table6Blocks = [(13, 2), (19, 8), (16, 8), (6, 0)] := by rfl

private noncomputable def table5BenchmarkDevice (pMax : ℝ) : StorageDevice :=
  { dt := 1, sMin := 0, sMax := 1, sInit := 0,
    etaC := 9 / 10, etaD := 9 / 10, rho := 1, pCMax := pMax, pDMax := pMax }

/-- Fast-charging 72-hour storage benchmark (`Δt = 1`, `ρ = 1`, `S̲ = 0`, `S̄ = 1`, `S^{init} = 0`,
`η^C = η^D = 9/10`, `P̄^C = P̄^D = 1/5`). -/
noncomputable def table5FastStorage : EnergyStorage 72 :=
  EnergyStorage.mk (table5BenchmarkDevice (1 / 5))
    (by rw [StorageDevice.isAdmissible_iff]; dsimp [table5BenchmarkDevice]; norm_num)

/-- Slow-charging 72-hour storage benchmark (`Δt = 1`, `ρ = 1`, `S̲ = 0`, `S̄ = 1`, `S^{init} = 0`,
`η^C = η^D = 9/10`, `P̄^C = P̄^D = 1/10`). -/
noncomputable def table5SlowStorage : EnergyStorage 72 :=
  EnergyStorage.mk (table5BenchmarkDevice (1 / 10))
    (by rw [StorageDevice.isAdmissible_iff]; dsimp [table5BenchmarkDevice]; norm_num)

private lemma regimeEnvelopeStep_of_rho_eq_one {T : ℕ} {S : EnergyStorage T} (hrho : S.rho = 1)
    (sPrev : ℝ) (pn : ℕ × ℕ) :
    regimeEnvelopeStep S sPrev pn =
      max (sPrev - S.dt * (1 / S.etaD) * S.pDMax * (pn.1 : ℝ)) S.sMin +
        S.dt * S.etaC * S.pCMax * (pn.2 : ℝ) := by
  rw [regimeEnvelopeStep_def, hrho, one_pow, one_pow, one_mul, one_mul, geomSum_one_base,
    geomSum_one_base, S.maxNetDischargeStep_def, S.maxNetChargeStep_def]

/-- For the fast storage benchmark over `table6Blocks`, charge and discharge durations equal
`50/9` and `9/2`, the first upper-envelope value is `9/25` (`0.36`), and the second reaches
`36/25 > 1 = S̄` (`1.44 > S̄`), violating the upper-envelope condition. -/
theorem table6_fast_exceeds_sMax :
    table5FastStorage.chargeDuration = 50 / 9 ∧
    table5FastStorage.dischargeDuration = 9 / 2 ∧
    (regimeEnvelopeList table5FastStorage table5FastStorage.sInit table6Blocks)[0]'(by
      simp [table6Blocks_def]) = 9 / 25 ∧
    (regimeEnvelopeList table5FastStorage table5FastStorage.sInit table6Blocks)[1]'(by
      simp [table6Blocks_def]) = 36 / 25 ∧
    table5FastStorage.sMax <
      (regimeEnvelopeList table5FastStorage table5FastStorage.sInit table6Blocks)[1]'(by
        simp [table6Blocks_def]) := by
  have hrho : table5FastStorage.rho = 1 := by simp [table5FastStorage, table5BenchmarkDevice]
  rw [table5FastStorage.chargeDuration_def, table5FastStorage.chargeSpeed_def,
    table5FastStorage.dischargeDuration_def, table5FastStorage.dischargeSpeed_def]
  simp only [table6Blocks_def, regimeEnvelopeList_cons, regimeEnvelopeStep_of_rho_eq_one hrho]
  simp [table5FastStorage, table5BenchmarkDevice]; norm_num

/-- For the slow storage benchmark over `table6Blocks`, charge and discharge durations equal
`100/9` and `9`, and the upper-envelope trajectory equals `[9/50, 18/25, 18/25, 4/75]`
(`0.18, 0.72, 0.72, 0.0533...`). -/
theorem table6_slow_envelope_eq :
    table5SlowStorage.chargeDuration = 100 / 9 ∧
    table5SlowStorage.dischargeDuration = 9 ∧
    regimeEnvelopeList table5SlowStorage table5SlowStorage.sInit table6Blocks =
      [9 / 50, 18 / 25, 18 / 25, 4 / 75] := by
  have hrho : table5SlowStorage.rho = 1 := by simp [table5SlowStorage, table5BenchmarkDevice]
  rw [table5SlowStorage.chargeDuration_def, table5SlowStorage.chargeSpeed_def,
    table5SlowStorage.dischargeDuration_def, table5SlowStorage.dischargeSpeed_def]
  simp only [table6Blocks_def, regimeEnvelopeList_cons, regimeEnvelopeList_nil,
    regimeEnvelopeStep_of_rho_eq_one hrho]
  simp [table5SlowStorage, table5BenchmarkDevice]; norm_num

/-- Every 72-hour market price profile realizing the alternating regime pattern `table6Blocks`
admits an exact linear relaxation on `table5SlowStorage`. -/
theorem table6_slow_isExactRelaxation {C : Fin 72 → ℝ}
    (hdecomp : IsPriceRegimeDecomposition C table6Blocks) :
    IsExactRelaxation table5SlowStorage C := by
  have hrho : table5SlowStorage.rho = 1 := by simp [table5SlowStorage, table5BenchmarkDevice]
  have hneg : C ⟨13, by omega⟩ < 0 :=
    (isPriceRegimeDecomposition_slice hdecomp (r := 0) (by simp [table6Blocks_def])).2
      ⟨13, by omega⟩ ⟨by simp [blockOffset, table6Blocks_def],
        by simp [blockOffset, table6Blocks_def]⟩
  have hass : table5SlowStorage.IsLossyAndNegPrice C :=
    (table5SlowStorage.isLossyAndNegPrice_iff C).mpr
      ⟨by simp [table5SlowStorage, table5BenchmarkDevice]; norm_num, ⟨⟨13, by omega⟩, hneg⟩⟩
  refine theorem3_of_decomposition (table5SlowStorage.isLeakageRecoverable_of_rho_eq_one hrho)
    hass hdecomp ?_
  rw [table6_slow_envelope_eq.2.2]
  rintro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;>
    (simp [table5SlowStorage, table5BenchmarkDevice]; norm_num)

/-- Joint non-vacuity witness on the intended leaky lossy positive-minimum multi-regime domain
(`0 < S̲`, `ρ < 1`, `η < 1`, `2 ≤ (regimeBlocks C).length`) satisfying all multi-regime exactness
hypotheses and admitting an exact linear relaxation. -/
theorem theorem3_nonvacuous :
    ∃ (S : EnergyStorage 4) (C : Fin 4 → ℝ),
      0 < S.sMin ∧ S.rho < 1 ∧ S.roundTripEff < 1 ∧ 2 ≤ (regimeBlocks C).length ∧
      S.IsLeakageRecoverable ∧ S.IsLossyAndNegPrice C ∧
      (∀ j : Fin (regimeBlocks C).length, hatS S C j ≤ S.sMax) ∧
      IsExactRelaxation S C := by
  let dev : StorageDevice :=
    { dt := 1, sMin := 1 / 10, sMax := 1, sInit := 1 / 5,
      etaC := 4 / 5, etaD := 4 / 5, rho := 9 / 10, pCMax := 1 / 4, pDMax := 1 / 4 }
  let S : EnergyStorage 4 := EnergyStorage.mk dev
    (by rw [StorageDevice.isAdmissible_iff]; dsimp [dev]; norm_num)
  let C : Fin 4 → ℝ := fun t ↦ if t.1 % 2 = 0 then 1 else -1
  have hrec : S.IsLeakageRecoverable := by
    rw [isLeakageRecoverable_iff]; simp [S, dev]; norm_num
  have hlossy : S.IsLossyAndNegPrice C := by
    rw [isLossyAndNegPrice_iff]; exact ⟨by simp [S, dev]; norm_num, ⟨1, by simp [C]⟩⟩
  have hofFn : List.ofFn C = [1, -1, 1, -1] := by simp [List.ofFn_succ, C]
  have hblocks : regimeBlocks C = [(1, 1), (1, 1)] := by
    rw [regimeBlocks, hofFn]
    simp [regimeBlocksAux, show isNonnegBool 1 = true by simp,
      show isNonnegBool (-1) = false by simp, show isNegBool 1 = false by simp,
      show isNegBool (-1) = true by simp]
  have henv : regimeEnvelopeList S S.sInit (regimeBlocks C) = [29 / 100, 29 / 100] := by
    rw [hblocks, regimeEnvelopeList_cons, regimeEnvelopeList_cons, regimeEnvelopeList_nil]
    simp only [regimeEnvelopeStep_def, pow_one, geomSum_one, mul_one, S.maxNetDischargeStep_def,
      S.maxNetChargeStep_def]
    simp [S, dev]; norm_num
  have hbound : ∀ j : Fin (regimeBlocks C).length, hatS S C j ≤ S.sMax := fun j ↦ by
    have hmem : hatS S C j ∈ regimeEnvelopeList S S.sInit (regimeBlocks C) := by
      rw [hatS_def]; exact List.getElem_mem _
    rw [henv] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hmem
    rw [hmem]; simp [S, dev]; norm_num
  exact ⟨S, C, by simp [S, dev], by simp [S, dev]; norm_num, by simp [S, dev]; norm_num,
    by simp [hblocks], hrec, hlossy, hbound, theorem3 hrec hlossy hbound⟩

end Papers.arxiv_2508_12999.EnergyStorage
