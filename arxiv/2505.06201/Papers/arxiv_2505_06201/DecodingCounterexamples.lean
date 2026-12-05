module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vidya Sagar, Shikha Patel, and Shayan Srinivasa
Garani, "Decoding Algorithms for Two-dimensional Constacyclic Codes over $\mathbb{F}_q$",
arXiv:2505.06201 (v1), https://arxiv.org/abs/2505.06201. Original paper copyright (c) 2025 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2505_06201/README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2505_06201.SpectralNulls
public import Papers.arxiv_2505_06201.ErrorLocation
public import Papers.arxiv_2505_06201.LinearSystemRank
public import Papers.arxiv_2505_06201.Decoding

import PaperLib.InformationTheory.Coding.SpherePacking

/-!
# Section 5 Counterexamples and Joint Non-Vacuity Witnesses

This module formalizes concrete `2 × 4` cyclic code counterexamples, explicit literal disproofs,
and joint non-vacuity witnesses over $\mathbb{F}_5$ and $\mathbb{F}_7$ for Section 5 of
`arXiv:2505.06201v1`:

1. `theorem12_counterexample` and `not_theorem12_literal`: concrete counterexample and universal
   disproof of Theorem 12 on a nontrivial `2 × 4` cyclic code over
   $\mathbb{F}_5$ with $d_{\min} = 4$, exhibiting both false positives and false negatives for
   weight-$1$ errors within $\lfloor (d_{\min} - 1) / 2 \rfloor$.
2. `methodII_nonMDS_counterexample`, `not_theorem15_nonMDS_literal`,
   `methodIII_nonMDS_counterexample`, and `not_theorem16_nonMDS_literal`: non-MDS counterexamples
   and universal disproofs of Theorem 15 and Theorem 16
   on a `2 × 4` cyclic code over $\mathbb{F}_5$ with $|V_c| = 4$ and $d_{\min} = 2$.
3. `decoding_joint_nonvacuity_witness`: joint satisfiability witness on a `2 × 4` cyclic code
   over $\mathbb{F}_5$ with $d_{\min} = 4$ showing that error detection, repaired Theorem 12,
   Algorithm 1, Theorem 13, Method I, Theorem 15, and Theorem 16 hold simultaneously.
4. `mds2D_decoding_joint_nonvacuity_witness`: unconditional joint non-vacuity witness on a
   `2 × 3` cyclic `[6, 4, 3]` MDS code over $\mathbb{F}_7$ showing that `IsMDS2D`,
   `TauCeti.IsMDS`, and the MDS decoding theorems for Methods I, II, and III hold simultaneously.

## Main declarations

* `Papers.arxiv_2505_06201.theorem12_counterexample`,
  `Papers.arxiv_2505_06201.not_theorem12_literal`.
* `Papers.arxiv_2505_06201.methodII_nonMDS_counterexample`,
  `Papers.arxiv_2505_06201.not_theorem15_nonMDS_literal`.
* `Papers.arxiv_2505_06201.methodIII_nonMDS_counterexample`,
  `Papers.arxiv_2505_06201.not_theorem16_nonMDS_literal`.
* `Papers.arxiv_2505_06201.decoding_joint_nonvacuity_witness`,
  `Papers.arxiv_2505_06201.mds2D_decoding_joint_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2505_06201

open Matrix

/-! ### 7. Concrete `ZMod 5` Counterexamples and Joint Non-Vacuity Witness -/

section CounterexamplesAndWitness

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma arrayHammingWeight_single_eq_one {F : Type*} [Semiring F] [DecidableEq F]
    {M N : ℕ} (i : Fin M) (j : Fin N) {v : F} (hv : v ≠ 0) :
    arrayHammingWeight (Matrix.single i j v) = 1 := by
  rw [arrayHammingWeight_eq_hammingNorm_flatten, hammingNorm]
  have hfilt : (Finset.univ.filter fun p : Fin M × Fin N ↦
      matrixFlattenLinearEquiv F M N (Matrix.single i j v) p ≠ 0) = {(i, j)} := by
    ext ⟨i', j'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq, matrixFlattenLinearEquiv_apply, Matrix.single_apply]
    by_cases h : i' = i ∧ j' = j
    · rcases h with ⟨rfl, rfl⟩
      simp [hv]
    · have h' : ¬ (i = i' ∧ j = j') := fun ⟨hi, hj⟩ ↦ h ⟨hi.symm, hj.symm⟩
      simp [h, h']
  rw [hfilt, Finset.card_singleton]

private lemma colConstacyclicShift_one_apply (c : Matrix (Fin 2) (Fin 4) (ZMod 5))
    (i : Fin 2) (j : Fin 4) :
    colConstacyclicShift (ZMod 5) 2 4 (1 : (ZMod 5)ˣ) c i j =
      if i = 0 then c 1 j else c 0 j := by
  rw [colConstacyclicShift_apply]
  fin_cases i
  · change TauCeti.constacyclicShift (ZMod 5) 2 (1 : (ZMod 5)ˣ) (fun k ↦ c k j) 0 = c 1 j
    rw [TauCeti.constacyclicShift_apply_zero]
    simp [Fin.last]
  · change TauCeti.constacyclicShift (ZMod 5) 2 (1 : (ZMod 5)ˣ) (fun k ↦ c k j)
      (0 : Fin 1).succ = c 0 j
    rw [TauCeti.constacyclicShift_apply_succ]
    rfl

private lemma rowConstacyclicShift_one_apply (c : Matrix (Fin 2) (Fin 4) (ZMod 5))
    (i : Fin 2) (j : Fin 4) :
    rowConstacyclicShift (ZMod 5) 2 4 (1 : (ZMod 5)ˣ) c i j =
      match j with
      | ⟨0, _⟩ => c i 3
      | ⟨1, _⟩ => c i 0
      | ⟨2, _⟩ => c i 1
      | ⟨3, _⟩ => c i 2 := by
  rw [rowConstacyclicShift_apply]
  fin_cases j
  · change TauCeti.constacyclicShift (ZMod 5) 4 (1 : (ZMod 5)ˣ) (c i) 0 = c i 3
    rw [TauCeti.constacyclicShift_apply_zero]
    simp [Fin.last]
  · change TauCeti.constacyclicShift (ZMod 5) 4 (1 : (ZMod 5)ˣ) (c i) (0 : Fin 3).succ = c i 0
    rw [TauCeti.constacyclicShift_apply_succ]
    rfl
  · change TauCeti.constacyclicShift (ZMod 5) 4 (1 : (ZMod 5)ˣ) (c i) (1 : Fin 3).succ = c i 1
    rw [TauCeti.constacyclicShift_apply_succ]
    rfl
  · change TauCeti.constacyclicShift (ZMod 5) 4 (1 : (ZMod 5)ˣ) (c i) (2 : Fin 3).succ = c i 2
    rw [TauCeti.constacyclicShift_apply_succ]
    rfl

private lemma aeval_codewordToPoly_eq {R E : Type*} [CommSemiring R] [CommSemiring E]
    [Algebra R E] {n : ℕ} (v : Fin n → R) (z : E) :
    Polynomial.aeval z (TauCeti.codewordToPoly v) =
      ∑ i : Fin n, algebraMap R E (v i) * z ^ (i : ℕ) := by
  change Polynomial.aeval z (∑ i : Fin n, Polynomial.monomial (i : ℕ) (v i)) = _
  simp only [map_sum, Polynomial.aeval_monomial]

private lemma aeval_rowPoly_eq {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} (r : Matrix (Fin M) (Fin N) F) (i : Fin M) (b : E) :
    Polynomial.aeval b (rowPoly r i) =
      ∑ j : Fin N, algebraMap F E (r i j) * b ^ (j : ℕ) := by
  rw [rowPoly_apply]
  exact aeval_codewordToPoly_eq (r i) b

private lemma aeval_colPoly_eq {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} (r : Matrix (Fin M) (Fin N) F) (j : Fin N) (a : E) :
    Polynomial.aeval a (colPoly r j) =
      ∑ i : Fin M, algebraMap F E (r i j) * a ^ (i : ℕ) := by
  rw [colPoly_apply]
  exact aeval_codewordToPoly_eq (fun i ↦ r i j) a

private lemma zmod5_isPrimitiveRoot_four : IsPrimitiveRoot (4 : ZMod 5) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : l % 2 = 0 ∨ l % 2 = 1 := by omega
  have hpow : (4 : ZMod 5) ^ l = (4 : ZMod 5) ^ (l % 2) := by
    conv_lhs => rw [← Nat.div_add_mod l 2]
    rw [pow_add, pow_mul, show (4 : ZMod 5) ^ 2 = 1 by decide, one_pow, one_mul]
  rw [hpow] at hl
  rcases hmod with h0 | h1
  · exact Nat.dvd_of_mod_eq_zero h0
  · exfalso
    rw [h1] at hl
    exact (by decide : (4 : ZMod 5) ^ 1 ≠ 1) hl

private lemma zmod5_isPrimitiveRoot_two : IsPrimitiveRoot (2 : ZMod 5) 4 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
  have hpow : (2 : ZMod 5) ^ l = (2 : ZMod 5) ^ (l % 4) := by
    conv_lhs => rw [← Nat.div_add_mod l 4]
    rw [pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow, one_mul]
  rw [hpow] at hl
  rcases hmod with h0 | h1 | h2 | h3
  · exact Nat.dvd_of_mod_eq_zero h0
  · exfalso; rw [h1] at hl; exact (by decide : (2 : ZMod 5) ^ 1 ≠ 1) hl
  · exfalso; rw [h2] at hl; exact (by decide : (2 : ZMod 5) ^ 2 ≠ 1) hl
  · exfalso; rw [h3] at hl; exact (by decide : (2 : ZMod 5) ^ 3 ≠ 1) hl

private def V4Finset : Finset (ZMod 5 × ZMod 5) :=
  {(4, 1), (4, 2), (4, 4), (4, 3), (1, 1)}

private def code4 : TwoDimLinearCode (ZMod 5) 2 4 where
  carrier := {c | ∀ p ∈ V4Finset, evalArray c p.1 p.2 = 0}
  zero_mem' _ _ := evalArray_zero _ _
  add_mem' ha hb p hp := by rw [evalArray_add, ha p hp, hb p hp, add_zero]
  smul_mem' r a ha p hp := by rw [evalArray_smul, ha p hp, mul_zero]

private lemma evalArray_two_four {F : Type*} [CommRing F] (c : Matrix (Fin 2) (Fin 4) F)
    (a b : F) :
    evalArray c a b =
      (c 0 0 + c 0 1 * b + c 0 2 * b ^ 2 + c 0 3 * b ^ 3) +
        a * (c 1 0 + c 1 1 * b + c 1 2 * b ^ 2 + c 1 3 * b ^ 3) := by
  rw [evalArray_def, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, mul_one]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  ring

private lemma mem_code4_iff (c : Matrix (Fin 2) (Fin 4) (ZMod 5)) :
    c ∈ code4 ↔ (∀ j : Fin 4, c 0 j = c 1 j) ∧ (∑ j : Fin 4, c 0 j = 0) := by
  change (∀ p ∈ V4Finset, evalArray c p.1 p.2 = 0) ↔ _
  constructor
  · intro h
    have h41 : evalArray c (4 : ZMod 5) (1 : ZMod 5) = 0 :=
      h ((4 : ZMod 5), (1 : ZMod 5)) (by decide)
    have h42 : evalArray c (4 : ZMod 5) (2 : ZMod 5) = 0 :=
      h ((4 : ZMod 5), (2 : ZMod 5)) (by decide)
    have h44 : evalArray c (4 : ZMod 5) (4 : ZMod 5) = 0 :=
      h ((4 : ZMod 5), (4 : ZMod 5)) (by decide)
    have h43 : evalArray c (4 : ZMod 5) (3 : ZMod 5) = 0 :=
      h ((4 : ZMod 5), (3 : ZMod 5)) (by decide)
    have h11 : evalArray c (1 : ZMod 5) (1 : ZMod 5) = 0 :=
      h ((1 : ZMod 5), (1 : ZMod 5)) (by decide)
    rw [evalArray_two_four] at h41 h42 h44 h43 h11
    let d0 := c 0 0 - c 1 0
    let d1 := c 0 1 - c 1 1
    let d2 := c 0 2 - c 1 2
    let d3 := c 0 3 - c 1 3
    have hc : (5 : ZMod 5) = 0 := by decide
    have e1 : d0 + d1 + d2 + d3 = 0 := by
      linear_combination h41 - (c 1 0 + c 1 1 + c 1 2 + c 1 3) * hc
    have e2 : d0 + 2 * d1 + 4 * d2 + 3 * d3 = 0 := by
      have hp2 : (2 : ZMod 5) ^ 2 = 4 := by decide
      have hp3 : (2 : ZMod 5) ^ 3 = 3 := by decide
      rw [hp2, hp3] at h42
      linear_combination h42 - (c 1 0 + 2 * c 1 1 + 4 * c 1 2 + 3 * c 1 3) * hc
    have e4 : d0 + 4 * d1 + 1 * d2 + 4 * d3 = 0 := by
      have hp2 : (4 : ZMod 5) ^ 2 = 1 := by decide
      have hp3 : (4 : ZMod 5) ^ 3 = 4 := by decide
      rw [hp2, hp3] at h44
      linear_combination h44 - (c 1 0 + 4 * c 1 1 + c 1 2 + 4 * c 1 3) * hc
    have e3 : d0 + 3 * d1 + 4 * d2 + 2 * d3 = 0 := by
      have hp2 : (3 : ZMod 5) ^ 2 = 4 := by decide
      have hp3 : (3 : ZMod 5) ^ 3 = 2 := by decide
      rw [hp2, hp3] at h43
      linear_combination h43 - (c 1 0 + 3 * c 1 1 + 4 * c 1 2 + 2 * c 1 3) * hc
    have hd0 : 4 * d0 = 0 := by
      linear_combination e1 + e2 + e4 + e3 - 2 * d1 * hc - 2 * d2 * hc - 2 * d3 * hc
    have hd1 : 4 * d1 = 0 := by
      linear_combination
        e1 + 3 * e2 + 4 * e4 + 2 * e3 - 2 * d0 * hc - 5 * d1 * hc - 5 * d2 * hc - 6 * d3 * hc
    have hd2 : 4 * d2 = 0 := by
      linear_combination
        e1 + 4 * e2 + e4 + 4 * e3 - 2 * d0 * hc - 5 * d1 * hc - 6 * d2 * hc - 5 * d3 * hc
    have hd3 : 4 * d3 = 0 := by
      linear_combination
        e1 + 2 * e2 + 4 * e4 + 3 * e3 - 2 * d0 * hc - 6 * d1 * hc - 5 * d2 * hc - 5 * d3 * hc
    have h4nz : (4 : ZMod 5) ≠ 0 := by decide
    have h0 : c 0 0 = c 1 0 := sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left h4nz)
    have h1 : c 0 1 = c 1 1 := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_left h4nz)
    have h2 : c 0 2 = c 1 2 := sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_left h4nz)
    have h3 : c 0 3 = c 1 3 := sub_eq_zero.mp ((mul_eq_zero.mp hd3).resolve_left h4nz)
    have hrow : ∀ j : Fin 4, c 0 j = c 1 j := fun j ↦ by fin_cases j <;> assumption
    refine ⟨hrow, ?_⟩
    rw [Fin.sum_univ_four]
    have h2sum : 2 * (c 0 0 + c 0 1 + c 0 2 + c 0 3) = 0 := by
      linear_combination h11 + h0 + h1 + h2 + h3
    exact (mul_eq_zero.mp h2sum).resolve_left (by decide)
  · rintro ⟨hrow, hsum⟩ p hp
    rw [evalArray_two_four]
    rw [Fin.sum_univ_four] at hsum
    simp only [V4Finset, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [← hrow 0, ← hrow 1, ← hrow 2, ← hrow 3]
      have h4 : (4 : ZMod 5) = -1 := by decide
      rw [h4]; ring
    · rw [← hrow 0, ← hrow 1, ← hrow 2, ← hrow 3]
      have h4 : (4 : ZMod 5) = -1 := by decide
      rw [h4]; ring
    · rw [← hrow 0, ← hrow 1, ← hrow 2, ← hrow 3]
      have h4 : (4 : ZMod 5) = -1 := by decide
      rw [h4]; ring
    · rw [← hrow 0, ← hrow 1, ← hrow 2, ← hrow 3]
      have h4 : (4 : ZMod 5) = -1 := by decide
      rw [h4]; ring
    · rw [← hrow 0, ← hrow 1, ← hrow 2, ← hrow 3]
      linear_combination 2 * hsum

private def witness4 : Matrix (Fin 2) (Fin 4) (ZMod 5) :=
  Matrix.of fun _ j ↦ ![4, 1, 0, 0] j

private lemma witness4_mem_code4 : witness4 ∈ code4 := by
  rw [mem_code4_iff]
  refine ⟨fun j ↦ rfl, by decide⟩

private lemma witness4_ne_zero : witness4 ≠ 0 := by
  intro h
  have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 4) (ZMod 5) ↦ m 0 0) h
  exact (by decide : (4 : ZMod 5) ≠ 0) h00

private lemma isConstacyclicCode2D_code4 :
    IsConstacyclicCode2D (1 : (ZMod 5)ˣ) (1 : (ZMod 5)ˣ) code4 := by
  rw [isConstacyclicCode2D_iff, isColConstacyclicCode_iff, isRowConstacyclicCode_iff]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [mem_code4_iff] at hc ⊢
    refine ⟨fun j ↦ ?_, ?_⟩
    · simp only [colConstacyclicShift_one_apply, ↓reduceIte, one_ne_zero]
      exact (hc.1 j).symm
    · simp only [colConstacyclicShift_one_apply, ↓reduceIte]
      simpa [← hc.1] using hc.2
  · rw [mem_code4_iff] at hc ⊢
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp only [rowConstacyclicShift_one_apply]
      · exact hc.1 3
      · exact hc.1 0
      · exact hc.1 1
      · exact hc.1 2
    · rw [Fin.sum_univ_four]
      simp only [rowConstacyclicShift_one_apply]
      have hs := hc.2
      rw [Fin.sum_univ_four] at hs
      linear_combination hs

private lemma commonZeroSet_code4 :
    commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) code4 =
      (V4Finset : Set (ZMod 5 × ZMod 5)) := by
  ext ⟨a, b⟩
  rw [mem_commonZeroSet_iff, Finset.mem_coe]
  fin_cases a <;> fin_cases b <;>
    simp only [V4Finset, Finset.mem_insert, Finset.mem_singleton]
  all_goals
    try (
      constructor
      · rintro ⟨⟨ha, hb⟩, _⟩
        exfalso
        exact (by decide : ¬ (_ ^ 2 = (1 : ZMod 5) ∧ _ ^ 4 = (1 : ZMod 5))) ⟨ha, hb⟩
      · intro h
        exfalso
        revert h; decide)
  all_goals
    try (
      constructor
      · intro _
        decide
      · intro _
        refine ⟨by decide, fun c hc ↦ hc (_, _) (by decide)⟩)
  all_goals
    constructor
    · rintro ⟨_, h⟩
      exfalso
      have hw := h witness4 witness4_mem_code4
      erw [evalArray_def] at hw
      revert hw; decide
    · intro h
      exfalso
      revert h; decide

private lemma minDist2D_code4 : minDist2D code4 = 4 := by
  apply le_antisymm
  · rw [minDist2D_def]
    have hflat_mem : matrixFlattenLinearEquiv (ZMod 5) 2 4 witness4 ∈
        twoDimCodeToLinearCode (ZMod 5) 2 4 code4 :=
      (mem_twoDimCodeToLinearCode_iff code4 witness4).mpr witness4_mem_code4
    have hflat_ne : matrixFlattenLinearEquiv (ZMod 5) 2 4 witness4 ≠ 0 := by
      intro h0
      apply witness4_ne_zero
      exact (matrixFlattenLinearEquiv (ZMod 5) 2 4).injective (h0.trans (map_zero _).symm)
    have hle := Set.hammingMinDist_le_hammingNorm
      (twoDimCodeToLinearCode (ZMod 5) 2 4 code4).zero_mem hflat_mem hflat_ne
    have hwt : hammingNorm (matrixFlattenLinearEquiv (ZMod 5) 2 4 witness4) = 4 := by
      rw [hammingNorm]
      have hcard : (Finset.univ.filter fun p : Fin 2 × Fin 4 ↦ witness4 p.1 p.2 ≠ 0).card = 4 := by
        decide
      simpa using hcard
    omega
  · rw [minDist2D_def]
    have hCodeNe : twoDimCodeToLinearCode (ZMod 5) 2 4 code4 ≠ ⊥ := by
      intro hbot
      have h0 : matrixFlattenLinearEquiv (ZMod 5) 2 4 witness4 ∈
          twoDimCodeToLinearCode (ZMod 5) 2 4 code4 :=
        (mem_twoDimCodeToLinearCode_iff code4 witness4).mpr witness4_mem_code4
      rw [hbot, Submodule.mem_bot] at h0
      apply witness4_ne_zero
      exact (matrixFlattenLinearEquiv (ZMod 5) 2 4).injective (h0.trans (map_zero _).symm)
    rw [← Submodule.coe_toAddSubgroup,
      Set.le_hammingMinDist_iff_hammingNorm (fun h ↦ hCodeNe (Submodule.toAddSubgroup_injective h))]
    intro v hv hv0
    let c := (matrixFlattenLinearEquiv (ZMod 5) 2 4).symm v
    have hc : c ∈ code4 := by
      rw [← mem_twoDimCodeToLinearCode_iff]
      simpa [c] using hv
    have hc_ne : c ≠ 0 := by
      intro h0
      apply hv0
      simpa [c] using congrArg (matrixFlattenLinearEquiv (ZMod 5) 2 4) h0
    rw [mem_code4_iff] at hc
    let S0 : Finset (Fin 4) := Finset.univ.filter fun j : Fin 4 ↦ c 0 j ≠ 0
    have hS0_ge2 : 2 ≤ S0.card := by
      by_contra hlt
      have hcases : S0.card = 0 ∨ S0.card = 1 := by omega
      rcases hcases with h0 | h1
      · rw [Finset.card_eq_zero] at h0
        apply hc_ne
        ext i j
        have hc0 : c 0 j = 0 := by
          by_contra hne
          have hj : j ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [h0] at hj
          exact Finset.notMem_empty _ hj
        fin_cases i
        · exact hc0
        · change c 1 j = 0
          rw [← hc.1 j]; exact hc0
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
        have hother : ∀ j : Fin 4, j ≠ j₀ → c 0 j = 0 := by
          intro j hj
          by_contra hne
          have hmem : j ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hj₀, Finset.mem_singleton] at hmem
          exact hj hmem
        have hj₀_ne : c 0 j₀ ≠ 0 := by
          have hmem : j₀ ∈ S0 := by rw [hj₀]; exact Finset.mem_singleton_self _
          exact (Finset.mem_filter.mp hmem).2
        have hsum_eq : ∑ j : Fin 4, c 0 j = c 0 j₀ :=
          Finset.sum_eq_single j₀ (fun j _ hj ↦ hother j hj)
            (fun h ↦ absurd (Finset.mem_univ j₀) h)
        rw [hc.2] at hsum_eq
        exact hj₀_ne hsum_eq.symm
    let P0 : Finset (Fin 2 × Fin 4) := S0.map ⟨fun j ↦ (0, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    let P1 : Finset (Fin 2 × Fin 4) := S0.map ⟨fun j ↦ (1, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    have hdisj : Disjoint P0 P1 := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h0 h1
      simp only [P0, P1, Finset.mem_map] at h0 h1
      rcases h0 with ⟨_, _, h0⟩
      rcases h1 with ⟨_, _, h1⟩
      have hi0 : (0 : Fin 2) = i := congrArg Prod.fst h0
      have hi1 : (1 : Fin 2) = i := congrArg Prod.fst h1
      exact absurd (hi0.trans hi1.symm) (by decide)
    have hsub : P0 ∪ P1 ⊆ Finset.univ.filter fun p : Fin 2 × Fin 4 ↦ v p ≠ 0 := by
      intro p hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hp with hp0 | hp1
      · simp only [P0, Finset.mem_map] at hp0
        rcases hp0 with ⟨j, hj, rfl⟩
        have hne : c 0 j ≠ 0 := (Finset.mem_filter.mp hj).2
        change v (0, j) ≠ 0
        rwa [← matrixFlattenLinearEquiv_symm_apply (R := ZMod 5) v 0 j]
      · simp only [P1, Finset.mem_map] at hp1
        rcases hp1 with ⟨j, hj, rfl⟩
        have hne : c 0 j ≠ 0 := (Finset.mem_filter.mp hj).2
        change v (1, j) ≠ 0
        rw [← matrixFlattenLinearEquiv_symm_apply (R := ZMod 5) v 1 j]
        change c 1 j ≠ 0
        rwa [← hc.1 j]
    rw [hammingNorm]
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at hcard_le
    omega

/-- Disproof of Theorem 12: on the concrete nontrivial `2 × 4`
cyclic code `code4` over `ZMod 5` with `minDist2D = 4`, there exist a nonzero codeword `c`, roots
`p₁, p₂ ∈ commonZeroSet`, and single weight-`1` errors (`t = 1 ≤ (4 - 1) / 2`) witnessing both
false negatives and false positives in Theorem 12(1) and Theorem 12(2). -/
theorem theorem12_counterexample :
    ∃ (C : TwoDimLinearCode (ZMod 5) 2 4),
      IsConstacyclicCode2D (1 : (ZMod 5)ˣ) (1 : (ZMod 5)ˣ) C ∧ C ≠ ⊥ ∧ minDist2D C = 4 ∧
      ∃ (c : Matrix (Fin 2) (Fin 4) (ZMod 5)), c ∈ C ∧ c ≠ 0 ∧
      ∃ (p₁ p₂ : ZMod 5 × ZMod 5) (e₁ e₂ : Matrix (Fin 2) (Fin 4) (ZMod 5)),
        p₁ ∈ commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) C ∧
        p₂ ∈ commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) C ∧
        arrayHammingWeight e₁ = 1 ∧ arrayHammingWeight e₂ = 1 ∧
        1 ≤ (minDist2D C - 1) / 2 ∧
        evalArray (c + e₁) p₁.1 p₁.2 ≠ 0 ∧
        ((∃ j : Fin 4, e₁ 0 j ≠ 0) ∧ Polynomial.aeval p₁.2 (rowPoly (c + e₁) 0) = 0) ∧
        ((∀ j : Fin 4, e₁ 1 j = 0) ∧ Polynomial.aeval p₁.2 (rowPoly (c + e₁) 1) ≠ 0) ∧
        evalArray (c + e₂) p₂.1 p₂.2 ≠ 0 ∧
        ((∃ i : Fin 2, e₂ i 1 ≠ 0) ∧ Polynomial.aeval p₂.1 (colPoly (c + e₂) 1) = 0) ∧
        ((∀ i : Fin 2, e₂ i 0 = 0) ∧ Polynomial.aeval p₂.1 (colPoly (c + e₂) 0) ≠ 0) := by
  have hC_ne : code4 ≠ ⊥ := by
    intro hbot
    apply witness4_ne_zero
    have hw := witness4_mem_code4
    rwa [hbot, Submodule.mem_bot] at hw
  refine ⟨code4, isConstacyclicCode2D_code4, hC_ne, minDist2D_code4, witness4, witness4_mem_code4,
    witness4_ne_zero, (4, 2), (1, 1), Matrix.single 0 1 2, Matrix.single 0 1 3, ?_⟩
  have hp1 : (4, 2) ∈ commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) code4 := by
    rw [commonZeroSet_code4]; decide
  have hp2 : (1, 1) ∈ commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) code4 := by
    rw [commonZeroSet_code4]; decide
  refine ⟨hp1, hp2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact arrayHammingWeight_single_eq_one 0 1 (by decide)
  · exact arrayHammingWeight_single_eq_one 0 1 (by decide)
  · rw [minDist2D_code4]
  · rw [evalArray_two_four]; decide
  · refine ⟨⟨1, by decide⟩, ?_⟩
    rw [aeval_rowPoly_eq, Fin.sum_univ_four]
    decide
  · refine ⟨fun j ↦ by fin_cases j <;> decide, ?_⟩
    rw [aeval_rowPoly_eq, Fin.sum_univ_four]
    decide
  · rw [evalArray_two_four]; decide
  · refine ⟨⟨0, by decide⟩, ?_⟩
    rw [aeval_colPoly_eq, Fin.sum_univ_two]
    decide
  · refine ⟨fun i ↦ by fin_cases i <;> decide, ?_⟩
    rw [aeval_colPoly_eq, Fin.sum_univ_two]
    decide

/-- Literal disproof of Theorem 12: both the row-error
equivalence (Theorem 12(1)) and the column-error equivalence (Theorem 12(2)) are false under all
standing and local paper hypotheses, even restricted to proper nontrivial codes (`C ≠ ⊥`, `C ≠ ⊤`),
nonzero codewords `c`, weight-`1` errors within `⌊(d_min - 1) / 2⌋`, and common zeros `p ∈ V_c`
with `evalArray (c + e) p.1 p.2 ≠ 0`. -/
theorem not_theorem12_literal :
    (¬ ∀ (F E : Type) [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E]
        [DecidableEq E] [Algebra F E] (M N : ℕ) [NeZero M] [NeZero N]
        (μ₁ μ₂ : Fˣ) (γ β ζ₁ ζ₂ : E),
        γ ^ M = algebraMap F E (μ₁ : F) → β ^ N = algebraMap F E (μ₂ : F) →
        orderOf γ = M * orderOf (μ₁ : F) → orderOf β = N * orderOf (μ₂ : F) →
        IsPrimitiveRoot ζ₁ M → IsPrimitiveRoot ζ₂ N →
        (M : F) ≠ 0 → (N : F) ≠ 0 →
        ∀ (C : TwoDimLinearCode F M N),
          IsConstacyclicCode2D μ₁ μ₂ C → C ≠ ⊥ → C ≠ ⊤ →
          ∀ (c e : Matrix (Fin M) (Fin N) F),
            c ∈ C → c ≠ 0 → arrayHammingWeight e ≤ (minDist2D C - 1) / 2 →
            ∀ (p : E × E),
              p ∈ commonZeroSet E (μ₁ : F) (μ₂ : F) C →
              evalArray (c + e) p.1 p.2 ≠ 0 →
              ∀ i : Fin M,
                (Polynomial.aeval p.2 (rowPoly (c + e) i) ≠ 0 ↔ ∃ j : Fin N, e i j ≠ 0)) ∧
    (¬ ∀ (F E : Type) [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E]
        [DecidableEq E] [Algebra F E] (M N : ℕ) [NeZero M] [NeZero N]
        (μ₁ μ₂ : Fˣ) (γ β ζ₁ ζ₂ : E),
        γ ^ M = algebraMap F E (μ₁ : F) → β ^ N = algebraMap F E (μ₂ : F) →
        orderOf γ = M * orderOf (μ₁ : F) → orderOf β = N * orderOf (μ₂ : F) →
        IsPrimitiveRoot ζ₁ M → IsPrimitiveRoot ζ₂ N →
        (M : F) ≠ 0 → (N : F) ≠ 0 →
        ∀ (C : TwoDimLinearCode F M N),
          IsConstacyclicCode2D μ₁ μ₂ C → C ≠ ⊥ → C ≠ ⊤ →
          ∀ (c e : Matrix (Fin M) (Fin N) F),
            c ∈ C → c ≠ 0 → arrayHammingWeight e ≤ (minDist2D C - 1) / 2 →
            ∀ (p : E × E),
              p ∈ commonZeroSet E (μ₁ : F) (μ₂ : F) C →
              evalArray (c + e) p.1 p.2 ≠ 0 →
              ∀ j : Fin N,
                (Polynomial.aeval p.1 (colPoly (c + e) j) ≠ 0 ↔ ∃ i : Fin M, e i j ≠ 0)) := by
  have hord4 : orderOf (4 : ZMod 5) = 2 * orderOf ((1 : (ZMod 5)ˣ) : ZMod 5) := by
    rw [zmod5_isPrimitiveRoot_four.eq_orderOf.symm, Units.val_one, orderOf_one, mul_one]
  have hord2 : orderOf (2 : ZMod 5) = 4 * orderOf ((1 : (ZMod 5)ˣ) : ZMod 5) := by
    rw [zmod5_isPrimitiveRoot_two.eq_orderOf.symm, Units.val_one, orderOf_one, mul_one]
  obtain ⟨C, hC, hCbot, hd, c, hc, hc0, p₁, p₂, e₁, e₂, hp₁, hp₂, he₁, he₂, hle,
    hr₁, ⟨⟨j₀, hj₀⟩, hrow0⟩, _, hr₂, ⟨⟨i₀, hi₀⟩, hcol1⟩, _⟩ := theorem12_counterexample
  have hCtop : C ≠ ⊤ := by
    intro htop
    have hmem : e₁ ∈ C := by rw [htop]; trivial
    have h0 := (mem_commonZeroSet_iff.mp hp₁).2 (c + e₁) (C.add_mem hc hmem)
    exact hr₁ h0
  constructor
  · intro hforall
    have hiff := hforall (ZMod 5) (ZMod 5) 2 4 1 1 4 2 4 2 (by decide) (by decide) hord4 hord2
      zmod5_isPrimitiveRoot_four zmod5_isPrimitiveRoot_two (by decide) (by decide)
      C hC hCbot hCtop c e₁ hc hc0 (by omega) p₁ hp₁ hr₁ 0
    exact (hiff.mpr ⟨j₀, hj₀⟩) hrow0
  · intro hforall
    have hiff := hforall (ZMod 5) (ZMod 5) 2 4 1 1 4 2 4 2 (by decide) (by decide) hord4 hord2
      zmod5_isPrimitiveRoot_four zmod5_isPrimitiveRoot_two (by decide) (by decide)
      C hC hCbot hCtop c e₂ hc hc0 (by omega) p₂ hp₂ hr₂ 1
    exact (hiff.mpr ⟨i₀, hi₀⟩) hcol1

private def V2Finset : Finset (ZMod 5 × ZMod 5) :=
  {(4, 1), (4, 4), (1, 1), (1, 4)}

private def code2 : TwoDimLinearCode (ZMod 5) 2 4 where
  carrier := {c | ∀ p ∈ V2Finset, evalArray c p.1 p.2 = 0}
  zero_mem' _ _ := evalArray_zero _ _
  add_mem' ha hb p hp := by rw [evalArray_add, ha p hp, hb p hp, add_zero]
  smul_mem' r a ha p hp := by rw [evalArray_smul, ha p hp, mul_zero]

private lemma mem_code2_iff (c : Matrix (Fin 2) (Fin 4) (ZMod 5)) :
    c ∈ code2 ↔ ∀ i : Fin 2, c i 0 + c i 2 = 0 ∧ c i 1 + c i 3 = 0 := by
  change (∀ p ∈ V2Finset, evalArray c p.1 p.2 = 0) ↔ _
  constructor
  · intro h
    have h41 : evalArray c (4 : ZMod 5) (1 : ZMod 5) = 0 :=
      h ((4 : ZMod 5), (1 : ZMod 5)) (by decide)
    have h44 : evalArray c (4 : ZMod 5) (4 : ZMod 5) = 0 :=
      h ((4 : ZMod 5), (4 : ZMod 5)) (by decide)
    have h11 : evalArray c (1 : ZMod 5) (1 : ZMod 5) = 0 :=
      h ((1 : ZMod 5), (1 : ZMod 5)) (by decide)
    have h14 : evalArray c (1 : ZMod 5) (4 : ZMod 5) = 0 :=
      h ((1 : ZMod 5), (4 : ZMod 5)) (by decide)
    rw [evalArray_two_four] at h41 h44 h11 h14
    have hneg : (4 : ZMod 5) = -1 := by decide
    have h2nz : (2 : ZMod 5) ≠ 0 := by decide
    rw [hneg] at h41 h44 h14
    have p0_1 : c 0 0 + c 0 1 + c 0 2 + c 0 3 = 0 := by
      have hs : 2 * (c 0 0 + c 0 1 + c 0 2 + c 0 3) = 0 := by linear_combination h11 + h41
      exact (mul_eq_zero.mp hs).resolve_left h2nz
    have p1_1 : c 1 0 + c 1 1 + c 1 2 + c 1 3 = 0 := by
      have hs : 2 * (c 1 0 + c 1 1 + c 1 2 + c 1 3) = 0 := by linear_combination h11 - h41
      exact (mul_eq_zero.mp hs).resolve_left h2nz
    have p0_4 : c 0 0 - c 0 1 + c 0 2 - c 0 3 = 0 := by
      have hs : 2 * (c 0 0 - c 0 1 + c 0 2 - c 0 3) = 0 := by linear_combination h14 + h44
      exact (mul_eq_zero.mp hs).resolve_left h2nz
    have p1_4 : c 1 0 - c 1 1 + c 1 2 - c 1 3 = 0 := by
      have hs : 2 * (c 1 0 - c 1 1 + c 1 2 - c 1 3) = 0 := by linear_combination h14 - h44
      exact (mul_eq_zero.mp hs).resolve_left h2nz
    intro i
    fin_cases i
    · constructor
      · have hs : 2 * (c 0 0 + c 0 2) = 0 := by linear_combination p0_1 + p0_4
        exact (mul_eq_zero.mp hs).resolve_left h2nz
      · have hs : 2 * (c 0 1 + c 0 3) = 0 := by linear_combination p0_1 - p0_4
        exact (mul_eq_zero.mp hs).resolve_left h2nz
    · constructor
      · have hs : 2 * (c 1 0 + c 1 2) = 0 := by linear_combination p1_1 + p1_4
        exact (mul_eq_zero.mp hs).resolve_left h2nz
      · have hs : 2 * (c 1 1 + c 1 3) = 0 := by linear_combination p1_1 - p1_4
        exact (mul_eq_zero.mp hs).resolve_left h2nz
  · intro h p hp
    have hr0 := h 0
    have hr1 := h 1
    rw [evalArray_two_four]
    simp only [V2Finset, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have h4 : (4 : ZMod 5) = -1 := by decide
      rw [h4]; linear_combination hr0.1 + hr0.2 - hr1.1 - hr1.2
    · have h4 : (4 : ZMod 5) = -1 := by decide
      rw [h4]; linear_combination hr0.1 - hr0.2 - hr1.1 + hr1.2
    · linear_combination hr0.1 + hr0.2 + hr1.1 + hr1.2
    · have h4 : (4 : ZMod 5) = -1 := by decide
      rw [h4]; linear_combination hr0.1 - hr0.2 + hr1.1 - hr1.2

private def witness2 : Matrix (Fin 2) (Fin 4) (ZMod 5) :=
  Matrix.single 0 0 1 + Matrix.single 0 2 4

private lemma witness2_mem_code2 : witness2 ∈ code2 := by
  rw [mem_code2_iff]
  intro i; fin_cases i <;> decide

private lemma witness2_ne_zero : witness2 ≠ 0 := by
  intro h
  have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 4) (ZMod 5) ↦ m 0 0) h
  exact (by decide : (1 : ZMod 5) ≠ 0) h00

private lemma isConstacyclicCode2D_code2 :
    IsConstacyclicCode2D (1 : (ZMod 5)ˣ) (1 : (ZMod 5)ˣ) code2 := by
  rw [isConstacyclicCode2D_iff, isColConstacyclicCode_iff, isRowConstacyclicCode_iff]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [mem_code2_iff] at hc ⊢
    intro i
    fin_cases i
    · simp only [colConstacyclicShift_one_apply]
      exact hc 1
    · simp only [colConstacyclicShift_one_apply]
      exact hc 0
  · rw [mem_code2_iff] at hc ⊢
    intro i
    simp only [rowConstacyclicShift_one_apply]
    constructor
    · rw [add_comm]; exact (hc i).2
    · exact (hc i).1

private lemma commonZeroSet_code2 :
    commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) code2 =
      (V2Finset : Set (ZMod 5 × ZMod 5)) := by
  ext ⟨a, b⟩
  rw [mem_commonZeroSet_iff, Finset.mem_coe]
  fin_cases a <;> fin_cases b <;>
    simp only [V2Finset, Finset.mem_insert, Finset.mem_singleton]
  all_goals
    try (
      constructor
      · rintro ⟨⟨ha, hb⟩, _⟩
        exfalso
        exact (by decide : ¬ (_ ^ 2 = (1 : ZMod 5) ∧ _ ^ 4 = (1 : ZMod 5))) ⟨ha, hb⟩
      · intro h
        exfalso
        revert h; decide)
  all_goals
    try (
      constructor
      · intro _
        decide
      · intro _
        refine ⟨by decide, fun c hc ↦ hc (_, _) (by decide)⟩)
  all_goals
    constructor
    · rintro ⟨_, h⟩
      exfalso
      have hw := h witness2 witness2_mem_code2
      erw [evalArray_def] at hw
      revert hw; decide
    · intro h
      exfalso
      revert h; decide

private lemma minDist2D_code2 : minDist2D code2 = 2 := by
  apply le_antisymm
  · rw [minDist2D_def]
    have hflat_mem : matrixFlattenLinearEquiv (ZMod 5) 2 4 witness2 ∈
        twoDimCodeToLinearCode (ZMod 5) 2 4 code2 :=
      (mem_twoDimCodeToLinearCode_iff code2 witness2).mpr witness2_mem_code2
    have hflat_ne : matrixFlattenLinearEquiv (ZMod 5) 2 4 witness2 ≠ 0 := by
      intro h0
      apply witness2_ne_zero
      exact (matrixFlattenLinearEquiv (ZMod 5) 2 4).injective (h0.trans (map_zero _).symm)
    have hle := Set.hammingMinDist_le_hammingNorm
      (twoDimCodeToLinearCode (ZMod 5) 2 4 code2).zero_mem hflat_mem hflat_ne
    have hwt : hammingNorm (matrixFlattenLinearEquiv (ZMod 5) 2 4 witness2) = 2 := by
      rw [hammingNorm]
      have hcard : (Finset.univ.filter fun p : Fin 2 × Fin 4 ↦ witness2 p.1 p.2 ≠ 0).card = 2 := by
        decide
      simpa using hcard
    omega
  · rw [minDist2D_def]
    have hCodeNe : twoDimCodeToLinearCode (ZMod 5) 2 4 code2 ≠ ⊥ := by
      intro hbot
      have h0 : matrixFlattenLinearEquiv (ZMod 5) 2 4 witness2 ∈
          twoDimCodeToLinearCode (ZMod 5) 2 4 code2 :=
        (mem_twoDimCodeToLinearCode_iff code2 witness2).mpr witness2_mem_code2
      rw [hbot, Submodule.mem_bot] at h0
      apply witness2_ne_zero
      exact (matrixFlattenLinearEquiv (ZMod 5) 2 4).injective (h0.trans (map_zero _).symm)
    rw [← Submodule.coe_toAddSubgroup,
      Set.le_hammingMinDist_iff_hammingNorm (fun h ↦ hCodeNe (Submodule.toAddSubgroup_injective h))]
    intro v hv hv0
    let c := (matrixFlattenLinearEquiv (ZMod 5) 2 4).symm v
    have hc : c ∈ code2 := by
      rw [← mem_twoDimCodeToLinearCode_iff]
      simpa [c] using hv
    have hc_ne : c ≠ 0 := by
      intro h0
      apply hv0
      simpa [c] using congrArg (matrixFlattenLinearEquiv (ZMod 5) 2 4) h0
    have hex : ∃ p : Fin 2 × Fin 4, c p.1 p.2 ≠ 0 := by
      by_contra! hall
      apply hc_ne
      ext i j; exact hall (i, j)
    obtain ⟨⟨i, j⟩, hij⟩ := hex
    rw [mem_code2_iff] at hc
    have hci := hc i
    have hex2 : ∃ j' : Fin 4, j' ≠ j ∧ c i j' ≠ 0 := by
      fin_cases j
      · refine ⟨2, by decide, fun h0 ↦ hij ?_⟩; change c i 0 = 0; linear_combination hci.1 - h0
      · refine ⟨3, by decide, fun h0 ↦ hij ?_⟩; change c i 1 = 0; linear_combination hci.2 - h0
      · refine ⟨0, by decide, fun h0 ↦ hij ?_⟩; change c i 2 = 0; linear_combination hci.1 - h0
      · refine ⟨1, by decide, fun h0 ↦ hij ?_⟩; change c i 3 = 0; linear_combination hci.2 - h0
    obtain ⟨j', hjj', hij'⟩ := hex2
    have hsub : ({(i, j), (i, j')} : Finset (Fin 2 × Fin 4)) ⊆
        Finset.univ.filter fun p : Fin 2 × Fin 4 ↦ v p ≠ 0 := by
      intro p hp
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hp with rfl | rfl
      · simpa [c, matrixFlattenLinearEquiv_symm_apply] using hij
      · simpa [c, matrixFlattenLinearEquiv_symm_apply] using hij'
    have hne_pair : ((i, j) : Fin 2 × Fin 4) ≠ (i, j') := fun h ↦ hjj' (congrArg Prod.snd h).symm
    rw [hammingNorm]
    calc 2 = ({(i, j), (i, j')} : Finset (Fin 2 × Fin 4)).card := (Finset.card_pair hne_pair).symm
      _ ≤ (Finset.univ.filter fun p : Fin 2 × Fin 4 ↦ v p ≠ 0).card := Finset.card_le_card hsub

private lemma add_error_not_mem_code2 (c e : Matrix (Fin 2) (Fin 4) (ZMod 5))
    (hne : (c + e) 0 0 + (c + e) 0 2 ≠ 0) : c + e ∉ code2 := by
  rw [mem_code2_iff]
  intro h
  exact hne (h 0).1

/-- Non-MDS counterexample to Theorem 15 (Method II): on `code2` (`|V_c| = 4`, `minDist2D = 2`)
with `Eset = {(0, 0), (0, 2)}` (`Eset.card = 2 ≤ ⌊|V_c| / 2⌋`), `timeDomainSyndromeVec` is nonzero
and consistent, yet `A.rank < Eset.card` and `A *ᵥ X = B` has multiple distinct solutions. -/
theorem methodII_nonMDS_counterexample :
    ∃ (C : TwoDimLinearCode (ZMod 5) 2 4)
      (V : Finset (ZMod 5 × ZMod 5)) (Eset : Finset (Fin 2 × Fin 4))
      (c e : Matrix (Fin 2) (Fin 4) (ZMod 5)),
      IsConstacyclicCode2D (1 : (ZMod 5)ˣ) (1 : (ZMod 5)ˣ) C ∧
      (V : Set (ZMod 5 × ZMod 5)) = commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) C ∧
      Nat.card (commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) C) = 4 ∧
      minDist2D C = 2 ∧
      Eset.card = 2 ∧
      Eset.card ≤ Nat.card (commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) C) / 2 ∧
      c ∈ C ∧ (∀ q : Fin 2 × Fin 4, q ∉ Eset → e q.1 q.2 = 0) ∧
      (c + e) ∉ C ∧
      timeDomainSyndromeVec V (c + e) ≠ 0 ∧
      (timeDomainSyndromeMatrix V Eset).rank =
        (augmentedMatrix (timeDomainSyndromeMatrix V Eset) (timeDomainSyndromeVec V (c + e))).rank ∧
      (timeDomainSyndromeMatrix V Eset).rank < Eset.card ∧
      ∃ X₁ X₂ : Eset → ZMod 5, X₁ ≠ X₂ ∧
        timeDomainSyndromeMatrix V Eset *ᵥ X₁ = timeDomainSyndromeVec V (c + e) ∧
        timeDomainSyndromeMatrix V Eset *ᵥ X₂ = timeDomainSyndromeVec V (c + e) := by
  let Eset : Finset (Fin 2 × Fin 4) := {(0, 0), (0, 2)}
  let c : Matrix (Fin 2) (Fin 4) (ZMod 5) := Matrix.single 1 0 1 + Matrix.single 1 2 4
  let e : Matrix (Fin 2) (Fin 4) (ZMod 5) := Matrix.single 0 0 1 + Matrix.single 0 2 1
  have hc_mem : c ∈ code2 := by
    rw [mem_code2_iff]; intro i; fin_cases i <;> decide
  have he_supp : ∀ q : Fin 2 × Fin 4, q ∉ Eset → e q.1 q.2 = 0 := by
    rintro ⟨i, j⟩ hq
    fin_cases i <;> fin_cases j <;> first | exact (hq (by decide)).elim | decide
  have hce_nmem : c + e ∉ code2 := add_error_not_mem_code2 c e (by decide)
  have hcardV : Nat.card (commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) code2) = 4 := by
    rw [commonZeroSet_code2, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hBnz : timeDomainSyndromeVec V2Finset (c + e) ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨(1, 1), by decide⟩
    rw [timeDomainSyndromeVec_apply, evalArray_two_four] at hval
    revert hval; decide
  let A := timeDomainSyndromeMatrix V2Finset Eset
  let B := timeDomainSyndromeVec V2Finset (c + e)
  let X₁ : Eset → ZMod 5 := fun q ↦ e q.1.1 q.1.2
  let X₂ : Eset → ZMod 5 := fun q ↦ if q.1 = (0, 0) then 2 else 0
  have hX₁ : A *ᵥ X₁ = B := by
    ext ⟨p, hp⟩
    rcases p with ⟨a, b⟩
    simp only [V2Finset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [Matrix.mulVec, dotProduct, Finset.univ_eq_attach]
        simp only [A, B, X₁, timeDomainSyndromeMatrix_apply, timeDomainSyndromeVec_apply,
          evalArray_two_four, Finset.sum_attach_eq_sum_dite, Eset]
        decide
  have hX₂ : A *ᵥ X₂ = B := by
    ext ⟨p, hp⟩
    rcases p with ⟨a, b⟩
    simp only [V2Finset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [Matrix.mulVec, dotProduct, Finset.univ_eq_attach]
        simp only [A, B, X₂, timeDomainSyndromeMatrix_apply, timeDomainSyndromeVec_apply,
          evalArray_two_four, Finset.sum_attach_eq_sum_dite, Eset]
        decide
  have hXne : X₁ ≠ X₂ := by
    intro h
    have hval := congrFun h ⟨(0, 0), by decide⟩
    simp only [X₁, X₂, e, Matrix.add_apply, Matrix.single_apply] at hval
    exact absurd hval (by decide)
  have hAB : A.rank = (augmentedMatrix A B).rank :=
    (rank_eq_rank_augmentedMatrix_iff_exists_mulVec_eq A B).mpr ⟨X₁, hX₁⟩
  have hAlt : A.rank < Eset.card := by
    have hle : A.rank ≤ Eset.card := by
      simpa [Fintype.card_coe] using Matrix.rank_le_card_width A
    have hne : A.rank ≠ Eset.card := by
      rw [ne_eq, show Eset.card = Fintype.card Eset by rw [Fintype.card_coe],
        rank_eq_card_iff_mulVecLin_injective]
      intro hinj
      exact hXne (hinj (by simpa [Matrix.mulVecLin_apply] using hX₁.trans hX₂.symm))
    omega
  refine ⟨code2, V2Finset, Eset, c, e, isConstacyclicCode2D_code2, commonZeroSet_code2.symm,
    hcardV, minDist2D_code2, by decide, by rw [hcardV]; decide, hc_mem, he_supp, hce_nmem, hBnz,
    hAB, hAlt, X₁, X₂, hXne, hX₁, hX₂⟩

/-- Literal disproof of Theorem 15: without an MDS or
`Eset.card < minDist2D C` hypothesis, the non-homogeneous time-domain linear system `A *ᵥ X = B`
need not have a unique solution under all standing and local hypotheses of Section 5.3, even when
`C ≠ ⊥`, `C ≠ ⊤`, `c ≠ 0`, `Eset` is the exact error support, and `Eset.card ≤ ⌊|V_c| / 2⌋`. -/
theorem not_theorem15_nonMDS_literal :
    ¬ ∀ (F E : Type) [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E]
        [DecidableEq E] [Algebra F E] (M N : ℕ) [NeZero M] [NeZero N]
        (μ₁ μ₂ : Fˣ) (γ β ζ₁ ζ₂ : E),
        γ ^ M = algebraMap F E (μ₁ : F) → β ^ N = algebraMap F E (μ₂ : F) →
        orderOf γ = M * orderOf (μ₁ : F) → orderOf β = N * orderOf (μ₂ : F) →
        IsPrimitiveRoot ζ₁ M → IsPrimitiveRoot ζ₂ N →
        (M : F) ≠ 0 → (N : F) ≠ 0 →
        ∀ (C : TwoDimLinearCode F M N),
          IsConstacyclicCode2D μ₁ μ₂ C → C ≠ ⊥ → C ≠ ⊤ →
          ∀ (V : Finset (E × E)) (Eset : Finset (Fin M × Fin N))
            (c e : Matrix (Fin M) (Fin N) F),
            (V : Set (E × E)) = commonZeroSet E (μ₁ : F) (μ₂ : F) C →
            Eset.card ≤ Nat.card (commonZeroSet E (μ₁ : F) (μ₂ : F) C) / 2 →
            c ∈ C → c ≠ 0 →
            (∀ q : Fin M × Fin N, q ∈ Eset ↔ e q.1 q.2 ≠ 0) →
            (c + e) ∉ C →
            timeDomainSyndromeVec V (c + e) ≠ 0 →
            ∃! X : Eset → E,
              timeDomainSyndromeMatrix V Eset *ᵥ X = timeDomainSyndromeVec V (c + e) := by
  intro hforall
  let Eset : Finset (Fin 2 × Fin 4) := {(0, 0), (0, 2)}
  let c : Matrix (Fin 2) (Fin 4) (ZMod 5) := Matrix.single 1 0 1 + Matrix.single 1 2 4
  let e : Matrix (Fin 2) (Fin 4) (ZMod 5) := Matrix.single 0 0 1 + Matrix.single 0 2 1
  have hord4 : orderOf (4 : ZMod 5) = 2 * orderOf ((1 : (ZMod 5)ˣ) : ZMod 5) := by
    rw [zmod5_isPrimitiveRoot_four.eq_orderOf.symm, Units.val_one, orderOf_one, mul_one]
  have hord2 : orderOf (2 : ZMod 5) = 4 * orderOf ((1 : (ZMod 5)ˣ) : ZMod 5) := by
    rw [zmod5_isPrimitiveRoot_two.eq_orderOf.symm, Units.val_one, orderOf_one, mul_one]
  have hCbot : code2 ≠ ⊥ := by
    intro hbot
    have hw := witness2_mem_code2
    rw [hbot, Submodule.mem_bot] at hw
    exact witness2_ne_zero hw
  have hCtop : code2 ≠ ⊤ := by
    intro htop
    have hmem : Matrix.single (0 : Fin 2) (0 : Fin 4) (1 : ZMod 5) ∈ code2 := by
      rw [htop]; trivial
    have h0 := ((mem_code2_iff _).mp hmem 0).1
    revert h0; decide
  have hc_mem : c ∈ code2 := by
    rw [mem_code2_iff]; intro i; fin_cases i <;> decide
  have hc_ne : c ≠ 0 := by
    intro h0
    have h10 := congrArg (fun m : Matrix (Fin 2) (Fin 4) (ZMod 5) ↦ m 1 0) h0
    exact (by decide : (1 : ZMod 5) ≠ 0) h10
  have he_exact : ∀ q : Fin 2 × Fin 4, q ∈ Eset ↔ e q.1 q.2 ≠ 0 := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  have hce_nmem : c + e ∉ code2 := add_error_not_mem_code2 c e (by decide)
  have hcardV : Nat.card (commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) code2) = 4 := by
    rw [commonZeroSet_code2, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hBnz : timeDomainSyndromeVec V2Finset (c + e) ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨(1, 1), by decide⟩
    rw [timeDomainSyndromeVec_apply, evalArray_two_four] at hval
    revert hval; decide
  have huniq := hforall (ZMod 5) (ZMod 5) 2 4 1 1 4 2 4 2 (by decide) (by decide) hord4 hord2
    zmod5_isPrimitiveRoot_four zmod5_isPrimitiveRoot_two (by decide) (by decide)
    code2 isConstacyclicCode2D_code2 hCbot hCtop V2Finset Eset c e commonZeroSet_code2.symm
    (by simp only [Units.val_one, hcardV]; decide) hc_mem hc_ne he_exact hce_nmem hBnz
  let X₁ : Eset → ZMod 5 := fun q ↦ e q.1.1 q.1.2
  let X₂ : Eset → ZMod 5 := fun q ↦ if q.1 = (0, 0) then 2 else 0
  have hX₁ : timeDomainSyndromeMatrix V2Finset Eset *ᵥ X₁ =
      timeDomainSyndromeVec V2Finset (c + e) := by
    ext ⟨p, hp⟩
    rcases p with ⟨a, b⟩
    simp only [V2Finset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [Matrix.mulVec, dotProduct, Finset.univ_eq_attach]
        simp only [X₁, timeDomainSyndromeMatrix_apply, timeDomainSyndromeVec_apply,
          evalArray_two_four, Finset.sum_attach_eq_sum_dite, Eset]
        decide
  have hX₂ : timeDomainSyndromeMatrix V2Finset Eset *ᵥ X₂ =
      timeDomainSyndromeVec V2Finset (c + e) := by
    ext ⟨p, hp⟩
    rcases p with ⟨a, b⟩
    simp only [V2Finset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [Matrix.mulVec, dotProduct, Finset.univ_eq_attach]
        simp only [X₂, timeDomainSyndromeMatrix_apply, timeDomainSyndromeVec_apply,
          evalArray_two_four, Finset.sum_attach_eq_sum_dite, Eset]
        decide
  have hXeq : X₁ = X₂ := huniq.unique hX₁ hX₂
  have hval := congrFun hXeq ⟨(0, 0), by decide⟩
  simp only [X₁, X₂, e, Matrix.add_apply, Matrix.single_apply] at hval
  exact absurd hval (by decide)

/-- Non-MDS counterexample to Theorem 16 (Method III): on `code2` (`|V_c| = 4`, `minDist2D = 2`)
with `Eset = {(0, 0), (0, 2)}` (`Eset.card = 2 ≤ ⌊|V_c| / 2⌋`), `freqDomainSyndromeVec` is nonzero
and consistent, yet `A.rank < (specCompl Snull).card` and `A *ᵥ X = B` has multiple solutions. -/
theorem methodIII_nonMDS_counterexample :
    ∃ (C : TwoDimLinearCode (ZMod 5) 2 4)
      (Snull Eset : Finset (Fin 2 × Fin 4))
      (c e : Matrix (Fin 2) (Fin 4) (ZMod 5)),
      IsConstacyclicCode2D (1 : (ZMod 5)ˣ) (1 : (ZMod 5)ˣ) C ∧
      (Snull : Set (Fin 2 × Fin 4)) = codeSpectralNullSet (1 : ZMod 5) 1 4 2 C ∧
      Nat.card (commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) C) = 4 ∧
      minDist2D C = 2 ∧
      Eset.card = 2 ∧
      Eset.card ≤ Nat.card (commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) C) / 2 ∧
      (specCompl Snull).card ≤ (timeCompl Eset).card ∧
      c ∈ C ∧ (∀ q : Fin 2 × Fin 4, q ∉ Eset → e q.1 q.2 = 0) ∧
      (c + e) ∉ C ∧
      freqDomainSyndromeVec (1 : ZMod 5) 1 4 2 Eset (c + e) ≠ 0 ∧
      (freqDomainSyndromeMatrix (4 : ZMod 5) 2 Eset Snull).rank =
        (augmentedMatrix (freqDomainSyndromeMatrix (4 : ZMod 5) 2 Eset Snull)
          (freqDomainSyndromeVec (1 : ZMod 5) 1 4 2 Eset (c + e))).rank ∧
      (freqDomainSyndromeMatrix (4 : ZMod 5) 2 Eset Snull).rank < (specCompl Snull).card ∧
      ∃ X₁ X₂ : specCompl Snull → ZMod 5, X₁ ≠ X₂ ∧
        freqDomainSyndromeMatrix (4 : ZMod 5) 2 Eset Snull *ᵥ X₁ =
          freqDomainSyndromeVec (1 : ZMod 5) 1 4 2 Eset (c + e) ∧
        freqDomainSyndromeMatrix (4 : ZMod 5) 2 Eset Snull *ᵥ X₂ =
          freqDomainSyndromeVec (1 : ZMod 5) 1 4 2 Eset (c + e) := by
  let Snull : Finset (Fin 2 × Fin 4) := {(0, 0), (0, 2), (1, 0), (1, 2)}
  let Eset : Finset (Fin 2 × Fin 4) := {(0, 0), (0, 2)}
  let c : Matrix (Fin 2) (Fin 4) (ZMod 5) := Matrix.single 1 0 1 + Matrix.single 1 2 4
  let e : Matrix (Fin 2) (Fin 4) (ZMod 5) := Matrix.single 0 0 1 + Matrix.single 0 2 1
  have hS : (Snull : Set (Fin 2 × Fin 4)) = codeSpectralNullSet (1 : ZMod 5) 1 4 2 code2 := by
    ext ⟨θ, φ⟩
    rw [Finset.mem_coe, mem_codeSpectralNullSet_iff_mem_commonZeroSet (μ₁ := (1 : ZMod 5))
      (μ₂ := (1 : ZMod 5)) (by decide) (by decide) (by decide) (by decide), commonZeroSet_code2]
    fin_cases θ <;> fin_cases φ <;> decide
  have hc_mem : c ∈ code2 := by
    rw [mem_code2_iff]; intro i; fin_cases i <;> decide
  have hcw_mem : c + witness2 ∈ code2 := code2.add_mem hc_mem witness2_mem_code2
  have he_supp : ∀ q : Fin 2 × Fin 4, q ∉ Eset → e q.1 q.2 = 0 := by
    rintro ⟨i, j⟩ hq
    fin_cases i <;> fin_cases j <;> first | exact (hq (by decide)).elim | decide
  have hce_nmem : c + e ∉ code2 := add_error_not_mem_code2 c e (by decide)
  have hcardV : Nat.card (commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) code2) = 4 := by
    rw [commonZeroSet_code2, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hBnz : freqDomainSyndromeVec (1 : ZMod 5) 1 4 2 Eset (c + e) ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨(1, 0), mem_timeCompl_iff.mpr (by decide)⟩
    rw [freqDomainSyndromeVec_apply, evalArray_ffft2D_inv_eq (γ := (1 : ZMod 5))
      (β := (1 : ZMod 5)) (by decide) (by decide) (by decide) (by decide)] at hval
    have h10 : (c + e) 1 0 = 1 := by decide
    have h10' : iffft2D (1 : ZMod 5) 1 4 2 (ffft2D (1 : ZMod 5) 1 4 2 (c + e)) 1 0 = 1 := by
      rw [iffft2D_ffft2D_apply (by decide) (by decide) zmod5_isPrimitiveRoot_four
        zmod5_isPrimitiveRoot_two (by decide) (by decide)]
      simpa using h10
    rw [h10'] at hval
    revert hval; decide
  let A := freqDomainSyndromeMatrix (4 : ZMod 5) 2 Eset Snull
  let B := freqDomainSyndromeVec (1 : ZMod 5) 1 4 2 Eset (c + e)
  let X₁ : specCompl Snull → ZMod 5 := fun q ↦ ffft2D (1 : ZMod 5) 1 4 2 c q.1.1 q.1.2
  let X₂ : specCompl Snull → ZMod 5 :=
    fun q ↦ ffft2D (1 : ZMod 5) 1 4 2 (c + witness2) q.1.1 q.1.2
  have hSsub := le_of_eq hS
  have hX₁ : A *ᵥ X₁ = B :=
    methodIII_mulVec_spectrum_eq (by decide) (by decide) zmod5_isPrimitiveRoot_four
      zmod5_isPrimitiveRoot_two (by decide) (by decide) hSsub rfl hc_mem he_supp
  have hX₂ : A *ᵥ X₂ = B := by
    have hre : c + e = (c + witness2) + (e - witness2) := by abel
    have he2_supp : ∀ q : Fin 2 × Fin 4, q ∉ Eset → (e - witness2) q.1 q.2 = 0 := by
      rintro ⟨i, j⟩ hq
      fin_cases i <;> fin_cases j <;> first | exact (hq (by decide)).elim | decide
    exact methodIII_mulVec_spectrum_eq (by decide) (by decide) zmod5_isPrimitiveRoot_four
      zmod5_isPrimitiveRoot_two (by decide) (by decide) hSsub hre hcw_mem he2_supp
  have hXne : X₁ ≠ X₂ := by
    intro h
    have hval := congrFun h ⟨(0, 1), mem_specCompl_iff.mpr (by decide)⟩
    have hdiff : ffft2D (1 : ZMod 5) 1 4 2 witness2 0 1 = 2 := by
      rw [ffft2D_apply, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
      decide
    have hadd : ffft2D (1 : ZMod 5) 1 4 2 (c + witness2) 0 1 =
        ffft2D (1 : ZMod 5) 1 4 2 c 0 1 + ffft2D (1 : ZMod 5) 1 4 2 witness2 0 1 := by
      rw [ffft2D_add, Matrix.add_apply]
    simp only [X₁, X₂, hadd, hdiff] at hval
    have h2 : (2 : ZMod 5) = 0 := add_left_cancel (hval.symm.trans (add_zero _).symm)
    exact (by decide : (2 : ZMod 5) ≠ 0) h2
  have hAB : A.rank = (augmentedMatrix A B).rank :=
    (rank_eq_rank_augmentedMatrix_iff_exists_mulVec_eq A B).mpr ⟨X₁, hX₁⟩
  have hAlt : A.rank < (specCompl Snull).card := by
    have hle : A.rank ≤ (specCompl Snull).card := by
      simpa only [Fintype.card_coe] using Matrix.rank_le_card_width A
    have hne : A.rank ≠ (specCompl Snull).card := by
      rw [ne_eq,
        show (specCompl Snull).card = Fintype.card (specCompl Snull) by rw [Fintype.card_coe],
        rank_eq_card_iff_mulVecLin_injective]
      intro hinj
      exact hXne (hinj (by simpa [Matrix.mulVecLin_apply] using hX₁.trans hX₂.symm))
    omega
  refine ⟨code2, Snull, Eset, c, e, isConstacyclicCode2D_code2, hS, hcardV, minDist2D_code2,
    by decide, by rw [hcardV]; decide, card_specCompl_le_card_timeCompl (by decide), hc_mem,
    he_supp, hce_nmem, hBnz, hAB, hAlt, X₁, X₂, hXne, hX₁, hX₂⟩

/-- Literal disproof of Theorem 16: without an MDS or
`Eset.card < minDist2D C` hypothesis, the non-homogeneous frequency-domain linear system
`A *ᵥ X = B` need not have a unique solution under all standing and local hypotheses of
Section 5.4, even when `C ≠ ⊥`, `C ≠ ⊤`, `c ≠ 0`, `Eset` is the exact error support,
`Eset.card ≤ ⌊|V_c| / 2⌋`, and `(specCompl Snull).card ≤ (timeCompl Eset).card`. -/
theorem not_theorem16_nonMDS_literal :
    ¬ ∀ (F E : Type) [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E]
        [DecidableEq E] [Algebra F E] (M N : ℕ) [NeZero M] [NeZero N]
        (μ₁ μ₂ : Fˣ) (γ β ζ₁ ζ₂ : E),
        γ ^ M = algebraMap F E (μ₁ : F) → β ^ N = algebraMap F E (μ₂ : F) →
        orderOf γ = M * orderOf (μ₁ : F) → orderOf β = N * orderOf (μ₂ : F) →
        IsPrimitiveRoot ζ₁ M → IsPrimitiveRoot ζ₂ N →
        (M : F) ≠ 0 → (N : F) ≠ 0 →
        ∀ (C : TwoDimLinearCode F M N),
          IsConstacyclicCode2D μ₁ μ₂ C → C ≠ ⊥ → C ≠ ⊤ →
          ∀ (Snull Eset : Finset (Fin M × Fin N))
            (c e : Matrix (Fin M) (Fin N) F),
            (Snull : Set (Fin M × Fin N)) = codeSpectralNullSet γ β ζ₁ ζ₂ C →
            Eset.card ≤ Nat.card (commonZeroSet E (μ₁ : F) (μ₂ : F) C) / 2 →
            (specCompl Snull).card ≤ (timeCompl Eset).card →
            c ∈ C → c ≠ 0 →
            (∀ q : Fin M × Fin N, q ∈ Eset ↔ e q.1 q.2 ≠ 0) →
            (c + e) ∉ C →
            freqDomainSyndromeVec γ β ζ₁ ζ₂ Eset (c + e) ≠ 0 →
            ∃! X : specCompl Snull → E,
              freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull *ᵥ X =
                freqDomainSyndromeVec γ β ζ₁ ζ₂ Eset (c + e) := by
  intro hforall
  let Snull : Finset (Fin 2 × Fin 4) := {(0, 1), (0, 3), (1, 1), (1, 3)}
  let Eset : Finset (Fin 2 × Fin 4) := {(0, 0), (0, 2)}
  let c : Matrix (Fin 2) (Fin 4) (ZMod 5) := Matrix.single 1 0 1 + Matrix.single 1 2 4
  let e : Matrix (Fin 2) (Fin 4) (ZMod 5) := Matrix.single 0 0 1 + Matrix.single 0 2 1
  have hord4 : orderOf (4 : ZMod 5) = 2 * orderOf ((1 : (ZMod 5)ˣ) : ZMod 5) := by
    rw [zmod5_isPrimitiveRoot_four.eq_orderOf.symm, Units.val_one, orderOf_one, mul_one]
  have hord2 : orderOf (2 : ZMod 5) = 4 * orderOf ((1 : (ZMod 5)ˣ) : ZMod 5) := by
    rw [zmod5_isPrimitiveRoot_two.eq_orderOf.symm, Units.val_one, orderOf_one, mul_one]
  have hCbot : code2 ≠ ⊥ := by
    intro hbot
    have hw := witness2_mem_code2
    rw [hbot, Submodule.mem_bot] at hw
    exact witness2_ne_zero hw
  have hCtop : code2 ≠ ⊤ := by
    intro htop
    have hmem : Matrix.single (0 : Fin 2) (0 : Fin 4) (1 : ZMod 5) ∈ code2 := by
      rw [htop]; trivial
    have h0 := ((mem_code2_iff _).mp hmem 0).1
    revert h0; decide
  have hS : (Snull : Set (Fin 2 × Fin 4)) = codeSpectralNullSet (4 : ZMod 5) 2 4 2 code2 := by
    ext ⟨θ, φ⟩
    rw [Finset.mem_coe, mem_codeSpectralNullSet_iff_mem_commonZeroSet (μ₁ := (1 : ZMod 5))
      (μ₂ := (1 : ZMod 5)) (by decide) (by decide) (by decide) (by decide), commonZeroSet_code2]
    fin_cases θ <;> fin_cases φ <;> decide
  have hc_mem : c ∈ code2 := by
    rw [mem_code2_iff]; intro i; fin_cases i <;> decide
  have hc_ne : c ≠ 0 := by
    intro h0
    have h10 := congrArg (fun m : Matrix (Fin 2) (Fin 4) (ZMod 5) ↦ m 1 0) h0
    exact (by decide : (1 : ZMod 5) ≠ 0) h10
  have hcw_mem : c + witness2 ∈ code2 := code2.add_mem hc_mem witness2_mem_code2
  have he_exact : ∀ q : Fin 2 × Fin 4, q ∈ Eset ↔ e q.1 q.2 ≠ 0 := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  have he_supp : ∀ q : Fin 2 × Fin 4, q ∉ Eset → e q.1 q.2 = 0 := by
    intro q hq
    by_contra hne
    exact hq ((he_exact q).mpr hne)
  have hce_nmem : c + e ∉ code2 := add_error_not_mem_code2 c e (by decide)
  have hcardV : Nat.card (commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) code2) = 4 := by
    rw [commonZeroSet_code2, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hBnz : freqDomainSyndromeVec (4 : ZMod 5) 2 4 2 Eset (c + e) ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨(1, 0), mem_timeCompl_iff.mpr (by decide)⟩
    rw [freqDomainSyndromeVec_apply, evalArray_ffft2D_inv_eq (γ := (4 : ZMod 5))
      (β := (2 : ZMod 5)) (by decide) (by decide) (by decide) (by decide)] at hval
    have h10 : (c + e) 1 0 = 1 := by decide
    have h10' : iffft2D (4 : ZMod 5) 2 4 2 (ffft2D (4 : ZMod 5) 2 4 2 (c + e)) 1 0 = 1 := by
      rw [iffft2D_ffft2D_apply (by decide) (by decide) zmod5_isPrimitiveRoot_four
        zmod5_isPrimitiveRoot_two (by decide) (by decide)]
      simpa using h10
    rw [h10'] at hval
    revert hval; decide
  have huniq := hforall (ZMod 5) (ZMod 5) 2 4 1 1 4 2 4 2 (by decide) (by decide) hord4 hord2
    zmod5_isPrimitiveRoot_four zmod5_isPrimitiveRoot_two (by decide) (by decide)
    code2 isConstacyclicCode2D_code2 hCbot hCtop Snull Eset c e hS
    (by simp only [Units.val_one, hcardV]; decide) (card_specCompl_le_card_timeCompl (by decide))
    hc_mem hc_ne he_exact hce_nmem hBnz
  let X₁ : specCompl Snull → ZMod 5 := fun q ↦ ffft2D (4 : ZMod 5) 2 4 2 c q.1.1 q.1.2
  let X₂ : specCompl Snull → ZMod 5 :=
    fun q ↦ ffft2D (4 : ZMod 5) 2 4 2 (c + witness2) q.1.1 q.1.2
  have hSsub := le_of_eq hS
  have hX₁ : freqDomainSyndromeMatrix (4 : ZMod 5) 2 Eset Snull *ᵥ X₁ =
      freqDomainSyndromeVec (4 : ZMod 5) 2 4 2 Eset (c + e) :=
    methodIII_mulVec_spectrum_eq (by decide) (by decide) zmod5_isPrimitiveRoot_four
      zmod5_isPrimitiveRoot_two (by decide) (by decide) hSsub rfl hc_mem he_supp
  have hX₂ : freqDomainSyndromeMatrix (4 : ZMod 5) 2 Eset Snull *ᵥ X₂ =
      freqDomainSyndromeVec (4 : ZMod 5) 2 4 2 Eset (c + e) := by
    have hre : c + e = (c + witness2) + (e - witness2) := by abel
    have he2_supp : ∀ q : Fin 2 × Fin 4, q ∉ Eset → (e - witness2) q.1 q.2 = 0 := by
      rintro ⟨i, j⟩ hq
      fin_cases i <;> fin_cases j <;> first | exact (hq (by decide)).elim | decide
    exact methodIII_mulVec_spectrum_eq (by decide) (by decide) zmod5_isPrimitiveRoot_four
      zmod5_isPrimitiveRoot_two (by decide) (by decide) hSsub hre hcw_mem he2_supp
  have hXeq : X₁ = X₂ := huniq.unique hX₁ hX₂
  have hval := congrFun hXeq ⟨(0, 0), mem_specCompl_iff.mpr (by decide)⟩
  have hdiff : ffft2D (4 : ZMod 5) 2 4 2 witness2 0 0 = 2 := by
    rw [ffft2D_apply, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
    decide
  have hadd : ffft2D (4 : ZMod 5) 2 4 2 (c + witness2) 0 0 =
      ffft2D (4 : ZMod 5) 2 4 2 c 0 0 + ffft2D (4 : ZMod 5) 2 4 2 witness2 0 0 := by
    rw [ffft2D_add, Matrix.add_apply]
  simp only [X₁, X₂, hadd, hdiff] at hval
  have h2 : (2 : ZMod 5) = 0 := add_left_cancel (hval.symm.trans (add_zero _).symm)
  exact (by decide : (2 : ZMod 5) ≠ 0) h2

/-- Joint non-vacuity witness on `code4` over `ZMod 5` (`|V_c| = 5`, `minDist2D = 4`): for
`c(x, y) = (1 + x)(y - 1) ∈ code4` (`c ≠ 0`), `e = Matrix.single 0 1 1`, and `r = c + e`,
detection, repaired Theorem 12 at `(4, 1)`, Algorithm 1 (`= {(0, 1)}`), Theorem 13, Method I,
Theorem 15, and Theorem 16 all hold simultaneously. -/
theorem decoding_joint_nonvacuity_witness :
    ∃ (C : TwoDimLinearCode (ZMod 5) 2 4)
      (V : Finset (ZMod 5 × ZMod 5)) (Snull Eset : Finset (Fin 2 × Fin 4))
      (c e : Matrix (Fin 2) (Fin 4) (ZMod 5)),
      IsConstacyclicCode2D (1 : (ZMod 5)ˣ) (1 : (ZMod 5)ˣ) C ∧
      C ≠ ⊥ ∧
      minDist2D C = 4 ∧
      (V : Set (ZMod 5 × ZMod 5)) = commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) C ∧
      (Snull : Set (Fin 2 × Fin 4)) = codeSpectralNullSet (1 : ZMod 5) 1 4 2 C ∧
      c ∈ C ∧ c ≠ 0 ∧ e = Matrix.single 0 1 1 ∧ Eset = {(0, 1)} ∧
      arrayHammingWeight e ≤ (minDist2D C - 1) / 2 ∧
      ((c + e) ∉ C ∧ ∃ p ∈ commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) C,
        evalArray (c + e) p.1 p.2 ≠ 0) ∧
      ((∀ c' ∈ C, ∀ i : Fin 2, Polynomial.aeval (1 : ZMod 5) (rowPoly c' i) = 0) ∧
        (∀ c' ∈ C, ∀ j : Fin 4, Polynomial.aeval (4 : ZMod 5) (colPoly c' j) = 0) ∧
        (∀ i : Fin 2, Polynomial.aeval (1 : ZMod 5) (rowPoly (c + e) i) ≠ 0 ↔
          ∃ j : Fin 4, e i j ≠ 0) ∧
        (∀ j : Fin 4, Polynomial.aeval (4 : ZMod 5) (colPoly (c + e) j) ≠ 0 ↔
          ∃ i : Fin 2, e i j ≠ 0)) ∧
      algo1ErrorSetAt (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) C (c + e) (4, 1) = {(0, 1)} ∧
      (∃! c' : Matrix (Fin 2) (Fin 4) (ZMod 5),
        c' ∈ C ∧ arrayHammingWeight ((c + e) - c') ≤ (minDist2D C - 1) / 2) ∧
      ((∃! eNew : Matrix (Fin 2) (Fin 4) (ZMod 5),
        IsExhaustiveSearchCandidate C Eset (c + e) eNew) ∧
        IsExhaustiveSearchCandidate C Eset (c + e) e) ∧
      ((timeDomainSyndromeMatrix V Eset).rank =
          (augmentedMatrix (timeDomainSyndromeMatrix V Eset)
            (timeDomainSyndromeVec V (c + e))).rank ∧
        (timeDomainSyndromeMatrix V Eset).rank = Eset.card ∧
        (∃! X : Eset → ZMod 5,
          timeDomainSyndromeMatrix V Eset *ᵥ X = timeDomainSyndromeVec V (c + e)) ∧
        (∀ X : Eset → ZMod 5,
          timeDomainSyndromeMatrix V Eset *ᵥ X = timeDomainSyndromeVec V (c + e) →
          (Matrix.of fun i j ↦ if h : (i, j) ∈ Eset then X ⟨(i, j), h⟩ else 0) = e)) ∧
      ((specCompl Snull).card ≤ (timeCompl Eset).card ∧
        (freqDomainSyndromeMatrix (4 : ZMod 5) 2 Eset Snull).rank =
          (augmentedMatrix (freqDomainSyndromeMatrix (4 : ZMod 5) 2 Eset Snull)
            (freqDomainSyndromeVec (1 : ZMod 5) 1 4 2 Eset (c + e))).rank ∧
        (freqDomainSyndromeMatrix (4 : ZMod 5) 2 Eset Snull).rank = (specCompl Snull).card ∧
        (∃! X : specCompl Snull → ZMod 5,
          freqDomainSyndromeMatrix (4 : ZMod 5) 2 Eset Snull *ᵥ X =
            freqDomainSyndromeVec (1 : ZMod 5) 1 4 2 Eset (c + e)) ∧
        (∀ X : specCompl Snull → ZMod 5,
          freqDomainSyndromeMatrix (4 : ZMod 5) 2 Eset Snull *ᵥ X =
            freqDomainSyndromeVec (1 : ZMod 5) 1 4 2 Eset (c + e) →
          iffft2D (1 : ZMod 5) 1 4 2 (Matrix.of fun θ φ ↦
            if h : (θ, φ) ∈ specCompl Snull then X ⟨(θ, φ), h⟩ else 0) = c)) := by
  let Eset : Finset (Fin 2 × Fin 4) := {(0, 1)}
  let e : Matrix (Fin 2) (Fin 4) (ZMod 5) := Matrix.single 0 1 1
  let Snull : Finset (Fin 2 × Fin 4) := {(0, 0), (1, 0), (1, 1), (1, 2), (1, 3)}
  have hC_ne : code4 ≠ ⊥ := by
    intro hbot
    apply witness4_ne_zero
    have hw := witness4_mem_code4
    rwa [hbot, Submodule.mem_bot] at hw
  have hS : (Snull : Set (Fin 2 × Fin 4)) = codeSpectralNullSet (1 : ZMod 5) 1 4 2 code4 := by
    ext ⟨θ, φ⟩
    rw [Finset.mem_coe, mem_codeSpectralNullSet_iff_mem_commonZeroSet (μ₁ := (1 : ZMod 5))
      (μ₂ := (1 : ZMod 5)) (by decide) (by decide) (by decide) (by decide), commonZeroSet_code4]
    fin_cases θ <;> fin_cases φ <;> decide
  have he_supp : ∀ q : Fin 2 × Fin 4, q ∉ Eset → e q.1 q.2 = 0 := by
    rintro ⟨i, j⟩ hq
    fin_cases i <;> fin_cases j <;> first | exact (hq (by decide)).elim | decide
  have he_wt : arrayHammingWeight e ≤ (minDist2D code4 - 1) / 2 := by
    rw [minDist2D_code4, arrayHammingWeight_single_eq_one 0 1 (by decide)]
  have hdet : ∃ p ∈ commonZeroSet (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) code4,
      evalArray (witness4 + e) p.1 p.2 ≠ 0 := by
    refine ⟨(4, 1), ?_, ?_⟩
    · rw [commonZeroSet_code4]; decide
    · rw [evalArray_two_four]; decide
  have hr_nmem : witness4 + e ∉ code4 :=
    ((error_detected_iff_not_mem_commonZeroSet (γ := (1 : ZMod 5)) (β := (1 : ZMod 5))
      (ζ₁ := (4 : ZMod 5)) (ζ₂ := (2 : ZMod 5)) (by decide) (by decide) zmod5_isPrimitiveRoot_four
      zmod5_isPrimitiveRoot_two (by decide) (by decide) isConstacyclicCode2D_code4 rfl
      witness4_mem_code4).1).mp hdet
  have hrow_van : ∀ c' ∈ code4, ∀ i : Fin 2,
      Polynomial.aeval (1 : ZMod 5) (rowPoly c' i) = 0 := by
    intro c' hc' i
    refine rowPoly_aeval_eq_zero_of_forall_commonZeroSet (μ₁ := (1 : ZMod 5)) (μ₂ := (1 : ZMod 5))
      (γ := (1 : ZMod 5)) (ζ₁ := (4 : ZMod 5)) (by decide) zmod5_isPrimitiveRoot_four (by decide)
      (fun θ ↦ ?_) hc' i
    rw [commonZeroSet_code4]
    fin_cases θ <;> decide
  have hcol_van : ∀ c' ∈ code4, ∀ j : Fin 4,
      Polynomial.aeval (4 : ZMod 5) (colPoly c' j) = 0 := by
    intro c' hc' j
    refine colPoly_aeval_eq_zero_of_forall_commonZeroSet (μ₁ := (1 : ZMod 5)) (μ₂ := (1 : ZMod 5))
      (β := (1 : ZMod 5)) (ζ₂ := (2 : ZMod 5)) (by decide) zmod5_isPrimitiveRoot_two (by decide)
      (fun φ ↦ ?_) hc' j
    rw [commonZeroSet_code4]
    fin_cases φ <;> decide
  have hrow_iff : ∀ i : Fin 2,
      Polynomial.aeval (1 : ZMod 5) (rowPoly (witness4 + e) i) ≠ 0 ↔ ∃ j : Fin 4, e i j ≠ 0 := by
    intro i
    refine rowPoly_aeval_ne_zero_iff_of_hammingNorm_le_one rfl witness4_mem_code4 (by decide)
      (fun c' hc' ↦ hrow_van c' hc' i) ?_
    fin_cases i <;> decide
  have hcol_iff : ∀ j : Fin 4,
      Polynomial.aeval (4 : ZMod 5) (colPoly (witness4 + e) j) ≠ 0 ↔ ∃ i : Fin 2, e i j ≠ 0 := by
    intro j
    refine colPoly_aeval_ne_zero_iff_of_hammingNorm_le_one rfl witness4_mem_code4 (by decide)
      (fun c' hc' ↦ hcol_van c' hc' j) ?_
    fin_cases j <;> decide
  have halgo : algo1ErrorSetAt (ZMod 5) (1 : ZMod 5) (1 : ZMod 5) code4 (witness4 + e) (4, 1) =
      {(0, 1)} :=
    algo1ErrorSetAt_eq_singleton (by decide : (1 : ZMod 5) ≠ 0) rfl rfl ⟨by decide, by decide⟩
      (hrow_van witness4 witness4_mem_code4) (hcol_van witness4 witness4_mem_code4) hdet
  have h13 := existsUnique_decoded_of_le_half_minDistSubOne rfl witness4_mem_code4 he_wt
  have hM1 := methodI_existsUnique_of_card_lt_minDist rfl witness4_mem_code4 he_supp
    (by rw [minDist2D_code4]; decide)
  have hM2 := methodII_rank_eq_and_existsUnique_of_card_lt_minDist (γ := (1 : ZMod 5))
    (β := (1 : ZMod 5)) (ζ₁ := (4 : ZMod 5)) (ζ₂ := (2 : ZMod 5)) (by decide) (by decide)
    zmod5_isPrimitiveRoot_four zmod5_isPrimitiveRoot_two (by decide) (by decide)
    isConstacyclicCode2D_code4 commonZeroSet_code4.symm rfl witness4_mem_code4 he_supp
    (by rw [minDist2D_code4]; decide)
  have hM3 := methodIII_rank_eq_and_existsUnique_of_card_lt_minDist (γ := (1 : ZMod 5))
    (β := (1 : ZMod 5)) (ζ₁ := (4 : ZMod 5)) (ζ₂ := (2 : ZMod 5)) (by decide) (by decide)
    zmod5_isPrimitiveRoot_four zmod5_isPrimitiveRoot_two (by decide) (by decide)
    isConstacyclicCode2D_code4 hS rfl witness4_mem_code4 he_supp
    (by rw [minDist2D_code4]; decide)
  refine ⟨code4, V4Finset, Snull, Eset, witness4, e, isConstacyclicCode2D_code4, hC_ne,
    minDist2D_code4, commonZeroSet_code4.symm, hS, witness4_mem_code4, witness4_ne_zero, rfl, rfl,
    he_wt, ⟨hr_nmem, hdet⟩, ⟨hrow_van, hcol_van, hrow_iff, hcol_iff⟩, halgo, h13, hM1, ?_,
    ⟨card_specCompl_le_card_timeCompl (by decide), ?_⟩⟩
  · simpa [Matrix.map_id'] using hM2
  · simpa [Matrix.map_id'] using hM3

end CounterexamplesAndWitness

/-! ### 8. Concrete `ZMod 7` `[6, 4, 3]` 2-D MDS Joint Non-Vacuity Witness -/

section MDSWitness

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma zmod7_isPrimitiveRoot_six : IsPrimitiveRoot (6 : ZMod 7) 2 := by
  simpa [show (6 : ZMod 7) = -1 by decide] using IsPrimitiveRoot.neg_one 7 (by decide)

private lemma zmod7_isPrimitiveRoot_two : IsPrimitiveRoot (2 : ZMod 7) 3 := by
  rw [IsPrimitiveRoot.iff (by decide)]
  exact ⟨by decide, fun l _ hl ↦ by interval_cases l <;> decide⟩

private def VMDSFinset : Finset (ZMod 7 × ZMod 7) := {(1, 1), (6, 2)}

private def codeMDS : TwoDimLinearCode (ZMod 7) 2 3 where
  carrier := {c | ∀ p ∈ VMDSFinset, evalArray c p.1 p.2 = 0}
  zero_mem' _ _ := evalArray_zero _ _
  add_mem' ha hb p hp := by rw [evalArray_add, ha p hp, hb p hp, add_zero]
  smul_mem' r a ha p hp := by rw [evalArray_smul, ha p hp, mul_zero]

private lemma mem_codeMDS_iff (c : Matrix (Fin 2) (Fin 3) (ZMod 7)) :
    c ∈ codeMDS ↔ evalArray c (1 : ZMod 7) 1 = 0 ∧ evalArray c (6 : ZMod 7) 2 = 0 := by
  change (∀ p ∈ VMDSFinset, evalArray c p.1 p.2 = 0) ↔ _; simp [VMDSFinset]

private def witnessMDS : Matrix (Fin 2) (Fin 3) (ZMod 7) :=
  Matrix.single 1 0 4 + Matrix.single 0 1 1 + Matrix.single 0 0 2

private lemma evalArray_witnessMDS (a b : ZMod 7) :
    evalArray witnessMDS a b = 2 + b + 4 * a := by
  rw [evalArray_def, Fin.sum_univ_two]; simp [Fin.sum_univ_three, witnessMDS]

private lemma witnessMDS_mem_codeMDS : witnessMDS ∈ codeMDS := by
  rw [mem_codeMDS_iff, evalArray_witnessMDS, evalArray_witnessMDS]; decide

private lemma witnessMDS_ne_zero : witnessMDS ≠ 0 := fun h ↦
  (by decide : (2 : ZMod 7) ≠ 0) (congrArg (fun m : Matrix (Fin 2) (Fin 3) (ZMod 7) ↦ m 0 0) h)

private lemma zmod7_six_sq :
    (6 : ZMod 7) ^ 2 = algebraMap (ZMod 7) (ZMod 7) ((1 : (ZMod 7)ˣ) : ZMod 7) := by decide

private lemma zmod7_two_cube :
    (2 : ZMod 7) ^ 3 = algebraMap (ZMod 7) (ZMod 7) ((1 : (ZMod 7)ˣ) : ZMod 7) := by decide

private lemma isConstacyclicCode2D_codeMDS :
    IsConstacyclicCode2D (1 : (ZMod 7)ˣ) 1 codeMDS := by
  have h11 (m : Matrix (Fin 2) (Fin 3) (ZMod 7)) :
      evalArray m (1 : ZMod 7) 1 = ffft2D (6 : ZMod 7) 2 6 2 m 1 2 := by
    rw [← evalArray_eq_ffft2D]; rfl
  have h62 (m : Matrix (Fin 2) (Fin 3) (ZMod 7)) :
      evalArray m (6 : ZMod 7) 2 = ffft2D (6 : ZMod 7) 2 6 2 m 0 0 := by
    rw [← evalArray_eq_ffft2D]; simp
  rw [isConstacyclicCode2D_iff, isColConstacyclicCode_iff, isRowConstacyclicCode_iff]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [mem_codeMDS_iff] at hc ⊢
    rw [h11, h62, ffft2D_colConstacyclicShift zmod7_six_sq (by decide),
      ffft2D_colConstacyclicShift zmod7_six_sq (by decide), ← h11, ← h62, hc.1, hc.2,
      mul_zero, mul_zero]; exact ⟨rfl, rfl⟩
  · rw [mem_codeMDS_iff] at hc ⊢
    rw [h11, h62, ffft2D_rowConstacyclicShift zmod7_two_cube (by decide),
      ffft2D_rowConstacyclicShift zmod7_two_cube (by decide), ← h11, ← h62, hc.1, hc.2,
      mul_zero, mul_zero]; exact ⟨rfl, rfl⟩

private lemma commonZeroSet_codeMDS :
    commonZeroSet (ZMod 7) 1 1 codeMDS = (VMDSFinset : Set (ZMod 7 × ZMod 7)) := by
  ext ⟨a, b⟩; rw [mem_commonZeroSet_iff, Finset.mem_coe]
  constructor
  · rintro ⟨⟨ha, hb⟩, hvan⟩
    have hw := hvan witnessMDS witnessMDS_mem_codeMDS; rw [evalArray_witnessMDS] at hw
    exact (by decide : ∀ x y : ZMod 7, x ^ 2 = algebraMap (ZMod 7) (ZMod 7) 1 →
      y ^ 3 = algebraMap (ZMod 7) (ZMod 7) 1 → 2 + y + 4 * x = 0 → (x, y) ∈ VMDSFinset)
      a b ha hb hw
  · intro hp
    rcases Finset.mem_insert.mp hp with hp1 | hp2
    · rw [hp1]; exact ⟨by decide, fun c hc ↦ ((mem_codeMDS_iff c).mp hc).1⟩
    · rw [Finset.mem_singleton.mp hp2]; exact ⟨by decide, fun c hc ↦ ((mem_codeMDS_iff c).mp hc).2⟩

private lemma minDist2D_codeMDS : minDist2D codeMDS = 3 := by
  have hflat_mem :=
    (mem_twoDimCodeToLinearCode_iff codeMDS witnessMDS).mpr witnessMDS_mem_codeMDS
  have hflat_ne : matrixFlattenLinearEquiv (ZMod 7) 2 3 witnessMDS ≠ 0 := fun h0 ↦
    witnessMDS_ne_zero
      ((matrixFlattenLinearEquiv (ZMod 7) 2 3).injective (h0.trans (map_zero _).symm))
  apply le_antisymm
  · rw [minDist2D_def]
    have hle := Set.hammingMinDist_le_hammingNorm
      (twoDimCodeToLinearCode (ZMod 7) 2 3 codeMDS).zero_mem hflat_mem hflat_ne
    rw [hammingNorm] at hle
    simpa [show (Finset.univ.filter fun p : Fin 2 × Fin 3 ↦
      witnessMDS p.1 p.2 ≠ 0).card = 3 by decide] using hle
  · rw [minDist2D_def]
    have hCodeNe : twoDimCodeToLinearCode (ZMod 7) 2 3 codeMDS ≠ ⊥ := fun hbot ↦
      hflat_ne (by rwa [hbot, Submodule.mem_bot] at hflat_mem)
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm
      (fun h ↦ hCodeNe (Submodule.toAddSubgroup_injective h))]
    intro v hv hv0
    let c := (matrixFlattenLinearEquiv (ZMod 7) 2 3).symm v
    have hc : c ∈ codeMDS := by rw [← mem_twoDimCodeToLinearCode_iff]; simpa [c] using hv
    let S : Finset (Fin 2 × Fin 3) := Finset.univ.filter fun p : Fin 2 × Fin 3 ↦ v p ≠ 0
    change 3 ≤ S.card; by_contra hlt
    have heval_sum (a b : ZMod 7) :
        evalArray c a b = ∑ p ∈ S, c p.1 p.2 * a ^ (p.1 : ℕ) * b ^ (p.2 : ℕ) := by
      rw [evalArray_def]; simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [← Fintype.sum_prod_type (fun p : Fin 2 × Fin 3 ↦
        c p.1 p.2 * a ^ (p.1 : ℕ) * b ^ (p.2 : ℕ))]
      exact (Finset.sum_subset (Finset.subset_univ S) fun p _ hpS ↦ by
        have hv0' : v p = 0 := not_not.mp fun h ↦
          hpS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hc0 : c p.1 p.2 = 0 := by simpa [c, matrixFlattenLinearEquiv_symm_apply] using hv0'
        simp [hc0]).symm
    rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h0 | h1 | h2
    · apply hv0; ext p; by_contra hp
      have hm : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      exact Finset.notMem_empty p (Finset.card_eq_zero.mp h0 ▸ hm)
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      have hev1 := ((mem_codeMDS_iff c).mp hc).1
      simp only [heval_sum 1 1, hp, Finset.sum_singleton, one_pow, mul_one] at hev1
      exact (Finset.mem_filter.mp (show p ∈ S by rw [hp]; exact Finset.mem_singleton_self p)).2
        (by simpa [c, matrixFlattenLinearEquiv_symm_apply] using hev1)
    · obtain ⟨p, q, hpq, hS⟩ := Finset.card_eq_two.mp h2
      have ⟨hev1, hev62⟩ := (mem_codeMDS_iff c).mp hc
      simp only [heval_sum 1 1, hS, Finset.sum_pair hpq, one_pow, mul_one] at hev1
      rw [heval_sum 6 2, hS, Finset.sum_pair hpq] at hev62
      have hmul : c p.1 p.2 * ((6 : ZMod 7) ^ (p.1 : ℕ) * 2 ^ (p.2 : ℕ) -
          (6 : ZMod 7) ^ (q.1 : ℕ) * 2 ^ (q.2 : ℕ)) = 0 := by
        linear_combination hev62 - (6 : ZMod 7) ^ (q.1 : ℕ) * 2 ^ (q.2 : ℕ) * hev1
      have hp_ne : c p.1 p.2 ≠ 0 := by simpa [c, matrixFlattenLinearEquiv_symm_apply] using
        (Finset.mem_filter.mp (show p ∈ S by rw [hS]; exact Finset.mem_insert_self p {q})).2
      have hinj : ∀ a b : Fin 2 × Fin 3, (6 : ZMod 7) ^ (a.1 : ℕ) * 2 ^ (a.2 : ℕ) =
          (6 : ZMod 7) ^ (b.1 : ℕ) * 2 ^ (b.2 : ℕ) → a = b := by decide
      exact hpq (hinj p q (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hp_ne)))

/-- Unconditional joint non-vacuity witness on the `2 × 3` cyclic `[6, 4, 3]` MDS code `codeMDS`
over `ZMod 7` showing `IsMDS2D`, `TauCeti.IsMDS`, and Methods I–III hold simultaneously. -/
theorem mds2D_decoding_joint_nonvacuity_witness :
    ∃ (C : TwoDimLinearCode (ZMod 7) 2 3)
      (V : Finset (ZMod 7 × ZMod 7)) (Snull Eset : Finset (Fin 2 × Fin 3))
      (c e : Matrix (Fin 2) (Fin 3) (ZMod 7)),
      IsConstacyclicCode2D (1 : (ZMod 7)ˣ) 1 C ∧ C ≠ ⊥ ∧ C ≠ ⊤ ∧
      IsMDS2D (ZMod 7) 1 1 C ∧ TauCeti.IsMDS (twoDimCodeToLinearCode (ZMod 7) 2 3 C) ∧
      minDist2D C = 3 ∧ Nat.card (commonZeroSet (ZMod 7) 1 1 C) = 2 ∧
      (V : Set (ZMod 7 × ZMod 7)) = commonZeroSet (ZMod 7) 1 1 C ∧
      (Snull : Set (Fin 2 × Fin 3)) = codeSpectralNullSet (6 : ZMod 7) 2 6 2 C ∧
      c ∈ C ∧ c ≠ 0 ∧ e ≠ 0 ∧ Eset = {(0, 1)} ∧
      Eset.card ≤ Nat.card (commonZeroSet (ZMod 7) 1 1 C) / 2 ∧
      ((∃! eNew : Matrix (Fin 2) (Fin 3) (ZMod 7),
          IsExhaustiveSearchCandidate C Eset (c + e) eNew) ∧
        IsExhaustiveSearchCandidate C Eset (c + e) e) ∧
      ((timeDomainSyndromeMatrix V Eset).rank = (augmentedMatrix (timeDomainSyndromeMatrix V Eset)
          (timeDomainSyndromeVec V (c + e))).rank ∧
        (timeDomainSyndromeMatrix V Eset).rank = Eset.card ∧ (∃! X : Eset → ZMod 7,
          timeDomainSyndromeMatrix V Eset *ᵥ X = timeDomainSyndromeVec V (c + e)) ∧
        (∀ X : Eset → ZMod 7, timeDomainSyndromeMatrix V Eset *ᵥ X =
          timeDomainSyndromeVec V (c + e) →
          (Matrix.of fun i j ↦ if h : (i, j) ∈ Eset then X ⟨(i, j), h⟩ else 0) = e)) ∧
      ((specCompl Snull).card ≤ (timeCompl Eset).card ∧
        (freqDomainSyndromeMatrix (6 : ZMod 7) 2 Eset Snull).rank =
          (augmentedMatrix (freqDomainSyndromeMatrix (6 : ZMod 7) 2 Eset Snull)
            (freqDomainSyndromeVec (6 : ZMod 7) 2 6 2 Eset (c + e))).rank ∧
        (freqDomainSyndromeMatrix (6 : ZMod 7) 2 Eset Snull).rank = (specCompl Snull).card ∧
        (∃! X : specCompl Snull → ZMod 7, freqDomainSyndromeMatrix (6 : ZMod 7) 2 Eset Snull *ᵥ X =
          freqDomainSyndromeVec (6 : ZMod 7) 2 6 2 Eset (c + e)) ∧
        (∀ X : specCompl Snull → ZMod 7, freqDomainSyndromeMatrix (6 : ZMod 7) 2 Eset Snull *ᵥ X =
            freqDomainSyndromeVec (6 : ZMod 7) 2 6 2 Eset (c + e) →
          iffft2D (6 : ZMod 7) 2 6 2 (Matrix.of fun θ φ ↦
            if h : (θ, φ) ∈ specCompl Snull then X ⟨(θ, φ), h⟩ else 0) = c)) := by
  let Eset : Finset (Fin 2 × Fin 3) := {(0, 1)}
  let e : Matrix (Fin 2) (Fin 3) (ZMod 7) := Matrix.single 0 1 1
  let Snull : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 2)}
  have hCbot : codeMDS ≠ ⊥ := fun hbot ↦ witnessMDS_ne_zero (by
    have hw := witnessMDS_mem_codeMDS; rwa [hbot, Submodule.mem_bot] at hw)
  have hCtop : codeMDS ≠ ⊤ := fun htop ↦ by
    have h0 := ((mem_codeMDS_iff (Matrix.single 0 0 (1 : ZMod 7))).mp (by rw [htop]; trivial)).1
    simp [evalArray_def, Fin.sum_univ_three] at h0
  have hcardV : Nat.card (commonZeroSet (ZMod 7) 1 1 codeMDS) = 2 := by
    rw [commonZeroSet_codeMDS, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
  have hMDS2D : IsMDS2D (ZMod 7) 1 1 codeMDS :=
    isMDS2D_iff.mpr ⟨hCbot, by rw [minDist2D_codeMDS, hcardV]⟩
  have hMDS1D := (isMDS2D_iff_isMDS zmod7_six_sq zmod7_two_cube zmod7_isPrimitiveRoot_six
    zmod7_isPrimitiveRoot_two (by decide) (by decide) isConstacyclicCode2D_codeMDS).mp hMDS2D
  have hS : (Snull : Set (Fin 2 × Fin 3)) = codeSpectralNullSet (6 : ZMod 7) 2 6 2 codeMDS := by
    ext ⟨θ, φ⟩; rw [Finset.mem_coe, mem_codeSpectralNullSet_iff_mem_commonZeroSet
      (μ₁ := (1 : ZMod 7)) (μ₂ := (1 : ZMod 7)) (by decide) (by decide) (by decide) (by decide),
      commonZeroSet_codeMDS]; fin_cases θ <;> fin_cases φ <;> decide
  have he_ne : e ≠ 0 := fun h0 ↦ (by decide : (1 : ZMod 7) ≠ 0) (congrArg (· 0 1) h0)
  have he_supp : ∀ q : Fin 2 × Fin 3, q ∉ Eset → e q.1 q.2 = 0 := by
    rintro ⟨i, j⟩ hq; fin_cases i <;> fin_cases j <;> first | exact (hq (by decide)).elim | decide
  have hE : Eset.card ≤ Nat.card (commonZeroSet (ZMod 7) 1 1 codeMDS) / 2 := by rw [hcardV]; decide
  refine ⟨codeMDS, VMDSFinset, Snull, Eset, witnessMDS, e, isConstacyclicCode2D_codeMDS,
    hCbot, hCtop, hMDS2D, hMDS1D, minDist2D_codeMDS, hcardV, commonZeroSet_codeMDS.symm, hS,
    witnessMDS_mem_codeMDS, witnessMDS_ne_zero, he_ne, rfl, hE,
    methodI_existsUnique_of_isMDS2D hMDS2D rfl witnessMDS_mem_codeMDS he_supp hE, ?_, ?_⟩
  · simpa [Matrix.map_id'] using methodII_rank_eq_and_existsUnique_of_isMDS2D zmod7_six_sq
      zmod7_two_cube zmod7_isPrimitiveRoot_six zmod7_isPrimitiveRoot_two (by decide) (by decide)
      isConstacyclicCode2D_codeMDS hMDS2D commonZeroSet_codeMDS.symm rfl witnessMDS_mem_codeMDS
      he_supp hE
  · simpa [Matrix.map_id'] using methodIII_rank_eq_and_existsUnique_of_isMDS2D zmod7_six_sq
      zmod7_two_cube zmod7_isPrimitiveRoot_six zmod7_isPrimitiveRoot_two (by decide) (by decide)
      isConstacyclicCode2D_codeMDS hMDS2D hS rfl witnessMDS_mem_codeMDS he_supp hE

end MDSWitness

end Papers.arxiv_2505_06201
end
