module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skorski, Francisco-Javier Soto, Onur
   Günlü, "Exact Bias of Linear TRNG Correctors -- Spectral Approach", arXiv:2509.26393 (v2),
   https://arxiv.org/abs/2509.26393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2509_26393.SpectralNormBounds
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Numerical Evaluation, Log-Sum-Exp Algorithm, and Code Instantiations

This module formalizes the numerically stable log-sum-exp weight polynomial evaluation algorithm
via `Finset.logSumExp`, comparisons against prior sum-of-biases $\ell_1$ bounds, and concrete
instantiations on the $[7, 4, 3]$ binary Hamming code and binary Reed–Muller codes $\mathrm{RM}(r,
m)$
from `arXiv:2509.26393v2` (`ISITmain.tex`):

1. **Log-sum-exp weight polynomial evaluation**: `activeWeights`, `Finset.logSumExp`,
   `logSumExp_eq_add_logSumExp_sub`, `logSumExp_eq_sup'_add_logSumExp_sub`,
   `evalWeightPolyLogSumExp`, `evalWeightPolyLogSumExp_eq`, `evalWeightPolyLogSumExp_grid_eq`, and
   `eval_weightPolynomial_eq_one_add_logSumExp_pos`.
2. **Comparison to prior $\ell_1$ bounds and minimum-distance security bands**:
   `l1Norm_sub_uniform_le_sum_abs_exp`, `l1Norm_sub_uniform_le_eval_sub_one`,
   `sqrt_eval_sq_sub_one_le_eval_sub_one`,
   `sqrt_eval_sq_sub_one_lt_eval_sub_one_of_two_le_rank`,
   `eval_weightPolynomial_sub_one_le_card_pred_mul_pow_minDist`, and
   `security_criterion_of_card_and_minDist`.
3. **Explicit $[7, 4, 3]$ binary Hamming code**: `hamming74Generator`, `hamming74ParityCheck`,
   `hamming74Generator_rank`, `isPermutationEquivalent_hamming74_binaryHammingCode_three`,
   `hammingMinDist_hamming74`, `weightDistribution_hamming74`, `eval_weightPolynomial_hamming74`,
   `eval_weightPolynomial_hamming74_test_deltas`, `evalWeightPolyLogSumExp_hamming74_test_deltas`,
   and the joint non-vacuity witness `hamming74_joint_nonvacuity_witness`.
4. **Binary Reed–Muller codes $\mathrm{RM}(r, m)$**: `bitVecEquivFin`, `reedMullerCodeFin`,
   `finrank_reedMullerCode_zmod_two`, `reedMullerExtractorGenerator`,
   `reedMullerExtractorGenerator_rank`, `reedMullerExtractorGenerator_hammingMinDist`,
   `reedMullerExtractorGenerator_l1_bounds`, parameter theorems for $\mathrm{RM}(3, 8)$,
   $\mathrm{RM}(3, 7)$, $\mathrm{RM}(3, 9)$, $\mathrm{RM}(2, 8)$, and $\mathrm{RM}(2, 9)$, and the
   joint non-vacuity witness `reedMuller_three_eight_joint_nonvacuity_witness`.

## Main declarations

* `Papers.«arxiv-2509.26393».activeWeights`, `Finset.logSumExp`,
  `Papers.«arxiv-2509.26393».logSumExp_eq_add_logSumExp_sub`,
  `Papers.«arxiv-2509.26393».logSumExp_eq_sup'_add_logSumExp_sub`,
  `Papers.«arxiv-2509.26393».evalWeightPolyLogSumExp`,
  `Papers.«arxiv-2509.26393».evalWeightPolyLogSumExp_eq`,
  `Papers.«arxiv-2509.26393».evalWeightPolyLogSumExp_grid_eq`,
  `Papers.«arxiv-2509.26393».eval_weightPolynomial_eq_one_add_logSumExp_pos`.
* `Papers.«arxiv-2509.26393».l1Norm_sub_uniform_le_sum_abs_exp`,
  `Papers.«arxiv-2509.26393».l1Norm_sub_uniform_le_eval_sub_one`,
  `Papers.«arxiv-2509.26393».sqrt_eval_sq_sub_one_le_eval_sub_one`,
  `Papers.«arxiv-2509.26393».sqrt_eval_sq_sub_one_lt_eval_sub_one_of_two_le_rank`,
  `Papers.«arxiv-2509.26393».eval_weightPolynomial_sub_one_le_card_pred_mul_pow_minDist`,
  `Papers.«arxiv-2509.26393».security_criterion_of_card_and_minDist`.
* `Papers.«arxiv-2509.26393».hamming74Generator`,
  `Papers.«arxiv-2509.26393».hamming74ParityCheck`,
  `Papers.«arxiv-2509.26393».hamming74Generator_rank`,
  `Papers.«arxiv-2509.26393».isPermutationEquivalent_hamming74_binaryHammingCode_three`,
  `Papers.«arxiv-2509.26393».hammingMinDist_hamming74`,
  `Papers.«arxiv-2509.26393».weightDistribution_hamming74`,
  `Papers.«arxiv-2509.26393».eval_weightPolynomial_hamming74`,
  `Papers.«arxiv-2509.26393».eval_weightPolynomial_hamming74_test_deltas`,
  `Papers.«arxiv-2509.26393».evalWeightPolyLogSumExp_hamming74_test_deltas`,
  `Papers.«arxiv-2509.26393».hamming74_joint_nonvacuity_witness`.
* `Papers.«arxiv-2509.26393».bitVecEquivFin`, `Papers.«arxiv-2509.26393».reedMullerCodeFin`,
  `Papers.«arxiv-2509.26393».finrank_reedMullerCode_zmod_two`,
  `Papers.«arxiv-2509.26393».reedMullerExtractorGenerator`,
  `Papers.«arxiv-2509.26393».reedMullerExtractorGenerator_rank`,
  `Papers.«arxiv-2509.26393».reedMullerExtractorGenerator_hammingMinDist`,
  `Papers.«arxiv-2509.26393».reedMullerExtractorGenerator_l1_bounds`,
  `Papers.«arxiv-2509.26393».reedMuller_three_eight_parameters`,
  `Papers.«arxiv-2509.26393».reedMuller_three_seven_parameters`,
  `Papers.«arxiv-2509.26393».reedMuller_three_nine_parameters`,
  `Papers.«arxiv-2509.26393».reedMuller_two_eight_parameters`,
  `Papers.«arxiv-2509.26393».reedMuller_two_nine_parameters`,
  `Papers.«arxiv-2509.26393».reedMuller_three_eight_joint_nonvacuity_witness`.

## Source correspondence

Source: `arXiv:2509.26393v2` (`ISITmain.tex`, *Exact Bias of Linear TRNG Correctors: Spectral
Approach*):
- Section 2 (`Related Work`): `l1Norm_sub_uniform_le_sum_abs_exp`,
  `l1Norm_sub_uniform_le_eval_sub_one`, `sqrt_eval_sq_sub_one_le_eval_sub_one`,
  `sqrt_eval_sq_sub_one_lt_eval_sub_one_of_two_le_rank`.
- Section 5 (`Numerical Evaluations`, Figures 1 and 3, log-sum-exp evaluation): `activeWeights`,
  `Finset.logSumExp`, `evalWeightPolyLogSumExp`, `evalWeightPolyLogSumExp_eq`,
  `evalWeightPolyLogSumExp_grid_eq`, `eval_weightPolynomial_eq_one_add_logSumExp_pos`,
  `finrank_reedMullerCode_zmod_two`, `reedMullerExtractorGenerator`,
  `reedMullerExtractorGenerator_l1_bounds`, `reedMuller_three_eight_parameters`,
  `reedMuller_three_seven_parameters`, `reedMuller_three_nine_parameters`,
  `reedMuller_two_eight_parameters`, `reedMuller_two_nine_parameters`, and
  `reedMuller_three_eight_joint_nonvacuity_witness`.
- Supporting benchmark instantiation (from v1 Appendix B, omitted in `ISITmain.tex` v2):
  `hamming74Generator`, `hamming74ParityCheck`, `weightDistribution_hamming74`,
  `eval_weightPolynomial_hamming74`, `eval_weightPolynomial_hamming74_test_deltas`,
  `evalWeightPolyLogSumExp_hamming74_test_deltas`, and `hamming74_joint_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2509_26393

open Matrix Finset
open scoped BigOperators ENNReal

private lemma zmod_two_eq_zero_or_one'' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma hammingNorm_eq_sum_val' {n : ℕ} (c : Fin n → ZMod 2) :
    hammingNorm c = ∑ i : Fin n, (c i).val := by
  rw [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (1 : ZMod 2).val = 1 := by decide
  have h0 : (0 : ZMod 2).val = 0 := by decide
  rcases zmod_two_eq_zero_or_one'' (c i) with hc | hc <;> simp [hc, h0, h1]

private lemma prod_pow_val_eq_pow_hammingNorm' {n : ℕ} (a : ℝ) (c : Fin n → ZMod 2) :
    ∏ i : Fin n, a ^ (c i).val = a ^ hammingNorm c := by
  rw [hammingNorm_eq_sum_val', Finset.prod_pow_eq_pow_sum]

private lemma prod_pow_val_le_prod_pow_val' {n : ℕ} {f g : Fin n → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) (c : Fin n → ZMod 2) :
    ∏ i : Fin n, f i ^ (c i).val ≤ ∏ i : Fin n, g i ^ (c i).val :=
  Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hf i) (c i).val)
    (fun i _ ↦ pow_le_pow_left₀ (hf i) (hfg i) (c i).val)

/-! ### Log-Sum-Exp Weight Polynomial Evaluation -/

section LogSumExpEvaluation

/-- The finite set of active Hamming weights $w \in \{0, \dots, n\}$ for which the code $C$ has
strictly positive codeword count $A_w(C) > 0$. -/
noncomputable def activeWeights {n : ℕ} (C : Set (Fin n → ZMod 2)) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun w ↦ 0 < C.weightDistribution w

/-- Definitional unfolding of `activeWeights`. -/
lemma activeWeights_def {n : ℕ} (C : Set (Fin n → ZMod 2)) :
    activeWeights C = (Finset.range (n + 1)).filter fun w ↦ 0 < C.weightDistribution w := by
  rfl

/-- Membership characterization for `activeWeights C`. -/
@[simp, grind =]
lemma mem_activeWeights_iff {n : ℕ} {C : Set (Fin n → ZMod 2)} {w : ℕ} :
    w ∈ activeWeights C ↔ w ≤ n ∧ 0 < C.weightDistribution w := by
  simp [activeWeights_def]

/-- If $0 \in C$, then weight `0` belongs to `activeWeights C`. -/
lemma zero_mem_activeWeights {n : ℕ} {C : Set (Fin n → ZMod 2)} (h0 : 0 ∈ C) :
    0 ∈ activeWeights C :=
  mem_activeWeights_iff.mpr
    ⟨Nat.zero_le n, by rw [Set.weightDistribution_zero h0]; exact zero_lt_one⟩

/-- Any nonempty binary code has at least one active Hamming weight. -/
lemma activeWeights_nonempty {n : ℕ} {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty) :
    (activeWeights C).Nonempty := by
  obtain ⟨c, hc⟩ := hC
  refine ⟨hammingNorm c, mem_activeWeights_iff.mpr ⟨?_, ?_⟩⟩
  · simpa using hammingNorm_le_card_fintype (x := c)
  · exact Nat.pos_of_ne_zero
      ((Set.weightDistribution_ne_zero_iff (Set.toFinite C)).mpr ⟨c, hc, rfl⟩)

/-- **Numerical-stability shift identity**: on any nonempty finite index set `s`, shifting all
log-terms by `m : ℝ` satisfies $\mathrm{LSE}(s, f) = m + \mathrm{LSE}(s, f - m)$. -/
theorem logSumExp_eq_add_logSumExp_sub {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (m : ℝ) :
    s.logSumExp f = m + s.logSumExp (fun i ↦ f i - m) := by
  have h := Finset.logSumExp_add_const hs (fun i ↦ f i - m) m
  simp only [sub_add_cancel] at h
  linarith

/-- **Maximum-shifted log-sum-exp identity**: shifting by $M = \max_{i \in s} f(i)$ expresses
$\mathrm{LSE}(s, f) = M + \mathrm{LSE}(s, f - M)$ with all shifted exponents nonpositive
($f(i) - M \le 0$). -/
theorem logSumExp_eq_sup'_add_logSumExp_sub {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) :
    s.logSumExp f = s.sup' hs f + s.logSumExp (fun i ↦ f i - s.sup' hs f) ∧
      ∀ i ∈ s, f i - s.sup' hs f ≤ 0 :=
  ⟨logSumExp_eq_add_logSumExp_sub hs f (s.sup' hs f),
    fun _ hi ↦ sub_nonpos.mpr (Finset.le_sup' f hi)⟩

/-- Log-domain evaluation of the weight enumerator polynomial $W_C(\delta)$ via `Finset.logSumExp`
over the active weights $w$ with $A_w(C) > 0$:
$\exp(\mathrm{LSE}(\{w : A_w(C) > 0\}, w \mapsto \log A_w(C) + w \log \delta))$. -/
noncomputable def evalWeightPolyLogSumExp {n : ℕ} (C : Set (Fin n → ZMod 2)) (δ : ℝ) : ℝ :=
  Real.exp ((activeWeights C).logSumExp fun w ↦
    Real.log (C.weightDistribution w : ℝ) + (w : ℝ) * Real.log δ)

/-- Definitional unfolding of `evalWeightPolyLogSumExp`. -/
lemma evalWeightPolyLogSumExp_def {n : ℕ} (C : Set (Fin n → ZMod 2)) (δ : ℝ) :
    evalWeightPolyLogSumExp C δ =
      Real.exp ((activeWeights C).logSumExp fun w ↦
        Real.log (C.weightDistribution w : ℝ) + (w : ℝ) * Real.log δ) := by
  rfl

private lemma exp_log_weight_add_mul_log {n : ℕ} (C : Set (Fin n → ZMod 2)) {w : ℕ}
    (hw : w ∈ activeWeights C) {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (Real.log (C.weightDistribution w : ℝ) + (w : ℝ) * Real.log δ) =
      (C.weightDistribution w : ℝ) * δ ^ w := by
  have hAw : (0 : ℝ) < (C.weightDistribution w : ℝ) :=
    Nat.cast_pos.mpr (mem_activeWeights_iff.mp hw).2
  rw [Real.exp_add, Real.exp_log hAw, mul_comm (w : ℝ) (Real.log δ), ← Real.rpow_def_of_pos hδ,
    Real.rpow_natCast]

/-- **Correctness of log-sum-exp weight polynomial evaluation**: for any nonempty binary code
$C \subseteq \mathbb{F}_2^n$ and $\delta > 0$, `evalWeightPolyLogSumExp C δ` equals
$W_C(\delta)$. -/
theorem evalWeightPolyLogSumExp_eq {n : ℕ} {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    evalWeightPolyLogSumExp C δ =
      Polynomial.eval δ (C.weightPolynomial.map (Int.castRingHom ℝ)) := by
  rw [evalWeightPolyLogSumExp_def, Finset.exp_logSumExp (activeWeights_nonempty hC),
    eval_weightPolynomial_eq_sum_range]
  have hcongr : ∑ w ∈ activeWeights C,
        Real.exp (Real.log (C.weightDistribution w : ℝ) + (w : ℝ) * Real.log δ) =
      ∑ w ∈ activeWeights C, (C.weightDistribution w : ℝ) * δ ^ w :=
    Finset.sum_congr rfl fun w hw ↦ exp_log_weight_add_mul_log C hw hδ
  rw [hcongr, activeWeights_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with hw
  · rfl
  · have hw0 : C.weightDistribution w = 0 := Nat.eq_zero_of_not_pos hw
    simp [hw0]

/-- Corollary of `evalWeightPolyLogSumExp_eq` for codes containing the zero codeword. -/
theorem evalWeightPolyLogSumExp_eq_of_zero_mem {n : ℕ} {C : Set (Fin n → ZMod 2)} (h0 : 0 ∈ C)
    {δ : ℝ} (hδ : 0 < δ) :
    evalWeightPolyLogSumExp C δ =
      Polynomial.eval δ (C.weightPolynomial.map (Int.castRingHom ℝ)) :=
  evalWeightPolyLogSumExp_eq ⟨0, h0⟩ hδ

/-- **Vectorized grid evaluation**: for any positive grid $\boldsymbol{\delta} \in \mathbb{R}_+^N$
and nonempty code $C$, `evalWeightPolyLogSumExp C` evaluates $W_C(\delta_j)$ at every grid point
$j \in \mathrm{Fin}\,N$. -/
theorem evalWeightPolyLogSumExp_grid_eq {n N : ℕ} {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty)
    (δ : Fin N → ℝ) (hδ : ∀ j, 0 < δ j) (j : Fin N) :
    evalWeightPolyLogSumExp C (δ j) =
      Polynomial.eval (δ j) (C.weightPolynomial.map (Int.castRingHom ℝ)) :=
  evalWeightPolyLogSumExp_eq hC (hδ j)

/-- **Constant-term separation for small $\delta$**: when $0 \in C$ and $C$ has at least one
positive-weight codeword, $W_C(\delta) = 1 + \exp(\mathrm{LSE}(\{w > 0 : A_w(C) > 0\},
w \mapsto \log A_w(C) + w \log \delta))$ for every $\delta > 0$. -/
theorem eval_weightPolynomial_eq_one_add_logSumExp_pos {n : ℕ} {C : Set (Fin n → ZMod 2)}
    (h0 : 0 ∈ C) (hpos : ((activeWeights C).erase 0).Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    Polynomial.eval δ (C.weightPolynomial.map (Int.castRingHom ℝ)) =
      1 + Real.exp (((activeWeights C).erase 0).logSumExp fun w ↦
        Real.log (C.weightDistribution w : ℝ) + (w : ℝ) * Real.log δ) := by
  rw [← evalWeightPolyLogSumExp_eq_of_zero_mem h0 hδ, evalWeightPolyLogSumExp_def,
    Finset.exp_logSumExp (activeWeights_nonempty ⟨0, h0⟩), Finset.exp_logSumExp hpos,
    ← Finset.add_sum_erase _ _ (zero_mem_activeWeights h0)]
  congr 1
  simp [Set.weightDistribution_zero h0]

end LogSumExpEvaluation

/-! ### Comparison to Prior $\ell_1$ Bounds and Minimum-Distance Security Bands -/

section PriorBoundComparison

private lemma toFinset_card_eq_natCard {α : Type*} {s : Set α} (hs : s.Finite) :
    hs.toFinset.card = Nat.card s := by
  rw [← Set.ncard_eq_toFinset_card s hs, ← Nat.card_coe_set_eq]

private lemma natCard_generatedBy_eq_two_pow {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    Nat.card (G.generatedBy : Set (Fin n → ZMod 2)) = 2 ^ G.rank := by
  change Nat.card G.generatedBy = 2 ^ G.rank
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Matrix.finrank_generatedBy G,
    Nat.card_eq_fintype_card, ZMod.card]

private lemma surjective_mulVec_of_rank_eq {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hr : G.rank = k) :
    Function.Surjective (G *ᵥ · : (Fin n → ZMod 2) → (Fin k → ZMod 2)) := by
  have hrange : LinearMap.range G.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank, hr, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  intro y
  exact LinearMap.mem_range.mp (hrange ▸ Submodule.mem_top)

private lemma abs_parityChar {k : ℕ} (S : Finset (Fin k)) (y : Fin k → ZMod 2) :
    |parityChar S y| = 1 := by
  rw [parityChar_def, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ ↦ abs_bitSign _

/-- **Sum-of-expectations $\ell_1$ upper bound (Zhou et al., ISIT 2011)**: for any matrix
$G \in \mathbb{F}_2^{k \times n}$ and any input distribution $P$ on $\mathbb{F}_2^n$,
$\|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_1 \le \sum_{S \neq \emptyset}
|\mathbf{E}[(-1)^{c_S \cdot X}]|$. -/
theorem l1Norm_sub_uniform_le_sum_abs_exp {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (P : PMF (Fin n → ZMod 2)) :
    l1Norm ((outputDist G P).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) ≤
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
        |ProbabilityTheory.pmfExpect P (fun x ↦ bitSign (rowCombo G S ⬝ᵥ x))| := by
  have hpoint : ∀ y : Fin k → ZMod 2,
      |((outputDist G P).toProbDist - (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) y| ≤
        ((2 : ℝ) ^ k)⁻¹ *
          ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
            |ProbabilityTheory.pmfExpect P (fun x ↦ bitSign (rowCombo G S ⬝ᵥ x))| := by
    intro y
    have hinv := bitsFourier_inversion (outputDist G P).toProbDist y
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k))),
      bitsFourierCoeff_probDist_empty, parityChar_empty, mul_one] at hinv
    have hsub :
        ((outputDist G P).toProbDist - (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) y =
          ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
            bitsFourierCoeff (outputDist G P).toProbDist S * parityChar S y := by
      rw [Pi.sub_apply, hinv, PMF.toProbDist_apply, toReal_uniformFintype_bits_apply,
        add_sub_cancel_left]
    rw [hsub]
    calc
      |∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
          bitsFourierCoeff (outputDist G P).toProbDist S * parityChar S y|
          ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
              |bitsFourierCoeff (outputDist G P).toProbDist S * parityChar S y| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
            ((2 : ℝ) ^ k)⁻¹ *
              |ProbabilityTheory.pmfExpect P (fun x ↦ bitSign (rowCombo G S ⬝ᵥ x))| := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [abs_mul, abs_parityChar, mul_one, bitsFourierCoeff_outputDist, abs_mul,
            abs_of_nonneg (by positivity)]
      _ = ((2 : ℝ) ^ k)⁻¹ *
            ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
              |ProbabilityTheory.pmfExpect P (fun x ↦ bitSign (rowCombo G S ⬝ᵥ x))| := by
          rw [← Finset.mul_sum]
  rw [l1Norm_def]
  calc
    ∑ y : Fin k → ZMod 2,
        |((outputDist G P).toProbDist - (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) y|
        ≤ ∑ _y : Fin k → ZMod 2,
            ((2 : ℝ) ^ k)⁻¹ *
              ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
                |ProbabilityTheory.pmfExpect P (fun x ↦ bitSign (rowCombo G S ⬝ᵥ x))| :=
          Finset.sum_le_sum fun y _ ↦ hpoint y
    _ = (2 : ℝ) ^ k *
          (((2 : ℝ) ^ k)⁻¹ *
            ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
              |ProbabilityTheory.pmfExpect P (fun x ↦ bitSign (rowCombo G S ⬝ᵥ x))|) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            ZMod.card, nsmul_eq_mul]
          push_cast
          rfl
    _ = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
          |ProbabilityTheory.pmfExpect P (fun x ↦ bitSign (rowCombo G S ⬝ᵥ x))| := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ k ≠ 0), one_mul]

/-- **Prior sum-of-biases $\ell_1$ upper bound**: for full-rank $G$ (`G.rank = k`) and
independent coins $X_i \sim \mathrm{Bern}(p_i)$ with $|\mathrm{bias}(X_i)| \le \delta$,
$\|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_1 \le W_G(\delta) - 1$. -/
theorem l1Norm_sub_uniform_le_eval_sub_one {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hr : G.rank = k) (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {δ : ℝ} (hδ : ∀ i, |1 - 2 * p i| ≤ δ) :
    l1Norm ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) ≤
      Polynomial.eval δ
          ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
        1 := by
  classical
  cases n with
  | zero =>
    have hrank_le : G.rank ≤ 0 := by simpa using Matrix.rank_le_card_width G
    have hk0 : k = 0 := by omega
    subst hk0
    have hl1_zero : l1Norm ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
        (PMF.uniformFintype (Fin 0 → ZMod 2)).toProbDist) = 0 := by
      rw [l1Norm_def]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have h1 : (outputDist G (indepBernoulliPMF p hp0 hp1) y).toReal = 1 := by
        have h := PMF.sum_toReal_eq_one (outputDist G (indepBernoulliPMF p hp0 hp1))
        rwa [Fintype.sum_eq_single y (fun z hz ↦ absurd (Subsingleton.elim z y) hz)] at h
      have h2 : (PMF.uniformFintype (Fin 0 → ZMod 2) y).toReal = 1 := by
        have h := PMF.sum_toReal_eq_one (PMF.uniformFintype (Fin 0 → ZMod 2))
        rwa [Fintype.sum_eq_single y (fun z hz ↦ absurd (Subsingleton.elim z y) hz)] at h
      change |(outputDist G (indepBernoulliPMF p hp0 hp1) y).toReal -
        (PMF.uniformFintype (Fin 0 → ZMod 2) y).toReal| = 0
      rw [h1, h2, sub_self, abs_zero]
    have hW_zero : Polynomial.eval δ
        ((G.generatedBy : Set (Fin 0 → ZMod 2)).weightPolynomial.map
          (Int.castRingHom ℝ)) - 1 = 0 := by
      rw [eval_weightPolynomial_sub_one_eq_sum_erase G.generatedBy.zero_mem]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      exact absurd (Subsingleton.elim c 0) (Finset.mem_erase.mp hc).1
    rw [hl1_zero, hW_zero]
  | succ m =>
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0)
    have hsurj := surjective_mulVec_of_rank_eq G hr
    have hpoint : ∀ y : Fin k → ZMod 2,
        |(outputDist G (indepBernoulliPMF p hp0 hp1) y).toReal -
            (PMF.uniformFintype (Fin k → ZMod 2) y).toReal| ≤
          ((2 : ℝ) ^ k)⁻¹ *
            (Polynomial.eval δ
              ((G.generatedBy : Set (Fin (m + 1) → ZMod 2)).weightPolynomial.map
                (Int.castRingHom ℝ)) -
              1) := by
      intro y
      obtain ⟨x, rfl⟩ := hsurj y
      rw [toReal_uniformFintype_bits_apply, dist_iid]
      have hsplit :
          ((2 : ℝ) ^ k)⁻¹ *
              (∑ S : Finset (Fin k),
                ∏ i : Fin (m + 1), (bitSign (x i) * (1 - 2 * p i)) ^ (rowCombo G S i).val) -
            ((2 : ℝ) ^ k)⁻¹ =
          ((2 : ℝ) ^ k)⁻¹ *
            ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
              ∏ i : Fin (m + 1), (bitSign (x i) * (1 - 2 * p i)) ^ (rowCombo G S i).val := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
        have h0 : ∏ i : Fin (m + 1),
            (bitSign (x i) * (1 - 2 * p i)) ^ (rowCombo G ∅ i).val = 1 := by simp
        rw [h0]
        ring
      rw [hsplit, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        |∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
            ∏ i : Fin (m + 1), (bitSign (x i) * (1 - 2 * p i)) ^ (rowCombo G S i).val|
            ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
                |∏ i : Fin (m + 1),
                  (bitSign (x i) * (1 - 2 * p i)) ^ (rowCombo G S i).val| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
              ∏ i : Fin (m + 1), |1 - 2 * p i| ^ (rowCombo G S i).val := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [Finset.abs_prod]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [abs_pow, abs_mul, abs_bitSign, one_mul]
        _ ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
              ∏ i : Fin (m + 1), δ ^ (rowCombo G S i).val :=
            Finset.sum_le_sum fun S _ ↦
              prod_pow_val_le_prod_pow_val' (fun _ ↦ abs_nonneg _) hδ _
        _ = (∑ S : Finset (Fin k), ∏ i : Fin (m + 1), δ ^ (rowCombo G S i).val) - 1 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
            have h0 : ∏ i : Fin (m + 1), δ ^ (rowCombo G ∅ i).val = 1 := by simp
            rw [h0]
            ring
        _ = Polynomial.eval δ
              ((G.generatedBy : Set (Fin (m + 1) → ZMod 2)).weightPolynomial.map
                (Int.castRingHom ℝ)) - 1 := by
            rw [sum_powerset_eq_two_pow_sub_rank_mul_sum_generatedBy G
              (fun c ↦ ∏ i : Fin (m + 1), δ ^ (c i).val), hr, Nat.sub_self, pow_zero, one_mul,
              eval_weightPolynomial_eq_sum_codewords]
            simp_rw [prod_pow_val_eq_pow_hammingNorm']
    rw [l1Norm_def]
    calc
      ∑ y : Fin k → ZMod 2,
          |((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
            (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) y|
          ≤ ∑ _y : Fin k → ZMod 2, ((2 : ℝ) ^ k)⁻¹ *
              (Polynomial.eval δ
                ((G.generatedBy : Set (Fin (m + 1) → ZMod 2)).weightPolynomial.map
                  (Int.castRingHom ℝ)) - 1) :=
            Finset.sum_le_sum fun y _ ↦ hpoint y
      _ = (2 : ℝ) ^ k * (((2 : ℝ) ^ k)⁻¹ *
            (Polynomial.eval δ
              ((G.generatedBy : Set (Fin (m + 1) → ZMod 2)).weightPolynomial.map
                (Int.castRingHom ℝ)) - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              ZMod.card, nsmul_eq_mul]
            push_cast
            rfl
      _ = Polynomial.eval δ
            ((G.generatedBy : Set (Fin (m + 1) → ZMod 2)).weightPolynomial.map
              (Int.castRingHom ℝ)) - 1 := by
            rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ k ≠ 0), one_mul]

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg ht0
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hih := ih ht0
    nlinarith [mul_nonneg ha0 hsum_nn]

/-- **Spectral $\ell_1$ upper bound improves on the prior sum-of-biases bound**: for any binary
code $C \subseteq \mathbb{F}_2^n$ with $0 \in C$ and any $\delta \ge 0$,
$\sqrt{W_C(\delta^2) - 1} \le W_C(\delta) - 1$. -/
theorem sqrt_eval_sq_sub_one_le_eval_sub_one {n : ℕ} {C : Set (Fin n → ZMod 2)} (h0 : 0 ∈ C)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.sqrt (Polynomial.eval (δ ^ 2) (C.weightPolynomial.map (Int.castRingHom ℝ)) - 1) ≤
      Polynomial.eval δ (C.weightPolynomial.map (Int.castRingHom ℝ)) - 1 := by
  classical
  rw [eval_weightPolynomial_sub_one_eq_sum_erase h0 (δ ^ 2),
    eval_weightPolynomial_sub_one_eq_sum_erase h0 δ]
  set S := (Set.toFinite C).toFinset.erase 0
  have hsq_eq : ∑ c ∈ S, (δ ^ 2) ^ hammingNorm c = ∑ c ∈ S, (δ ^ hammingNorm c) ^ 2 :=
    Finset.sum_congr rfl fun c _ ↦ by rw [← pow_mul, mul_comm, pow_mul]
  rw [hsq_eq]
  have hsum_nn : 0 ≤ ∑ c ∈ S, δ ^ hammingNorm c :=
    Finset.sum_nonneg fun c _ ↦ pow_nonneg hδ _
  refine (Real.sqrt_le_sqrt (sum_sq_le_sq_sum_nonneg S fun c _ ↦ pow_nonneg hδ _)).trans ?_
  rw [Real.sqrt_sq hsum_nn]

/-- **Strict improvement for dimension $\ge 2$**: when `2 ≤ G.rank` and $\delta > 0$, the
spectral $\ell_1$ upper bound $\sqrt{W_G(\delta^2) - 1}$ is strictly smaller than the prior
sum-of-biases bound $W_G(\delta) - 1$. -/
theorem sqrt_eval_sq_sub_one_lt_eval_sub_one_of_two_le_rank {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : 2 ≤ G.rank) {δ : ℝ} (hδ : 0 < δ) :
    Real.sqrt
        (Polynomial.eval (δ ^ 2)
          ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
          1) <
      Polynomial.eval δ
          ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
        1 := by
  classical
  have h0 : (0 : Fin n → ZMod 2) ∈ (G.generatedBy : Set (Fin n → ZMod 2)) :=
    G.generatedBy.zero_mem
  let hfin := Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))
  let S : Finset (Fin n → ZMod 2) := hfin.toFinset.erase 0
  have hW_δ2 : Polynomial.eval (δ ^ 2)
      ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1 =
      ∑ c ∈ S, (δ ^ hammingNorm c) ^ 2 := by
    rw [eval_weightPolynomial_sub_one_eq_sum_erase h0 (δ ^ 2)]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [← pow_mul, mul_comm, pow_mul]
  have hW_δ : Polynomial.eval δ
      ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1 =
      ∑ c ∈ S, δ ^ hammingNorm c :=
    eval_weightPolynomial_sub_one_eq_sum_erase h0 δ
  rw [hW_δ2, hW_δ]
  have hcard_code : hfin.toFinset.card = 2 ^ G.rank :=
    (toFinset_card_eq_natCard hfin).trans (natCard_generatedBy_eq_two_pow G)
  have h0_mem : (0 : Fin n → ZMod 2) ∈ hfin.toFinset := hfin.mem_toFinset.mpr h0
  have hcard_S : 2 ≤ S.card := by
    change 2 ≤ (hfin.toFinset.erase 0).card
    rw [Finset.card_erase_of_mem h0_mem, hcard_code]
    have hpow : 2 ^ 2 ≤ 2 ^ G.rank := Nat.pow_le_pow_right (by decide) hr
    omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hS_split : ∑ c ∈ S, δ ^ hammingNorm c =
      δ ^ hammingNorm c₁ + δ ^ hammingNorm c₂ + ∑ c ∈ (S.erase c₁).erase c₂, δ ^ hammingNorm c := by
    have hc₂' : c₂ ∈ S.erase c₁ := Finset.mem_erase.mpr ⟨hne.symm, hc₂⟩
    rw [← Finset.add_sum_erase S _ hc₁, ← Finset.add_sum_erase (S.erase c₁) _ hc₂', add_assoc]
  have hS_sq_split : ∑ c ∈ S, (δ ^ hammingNorm c) ^ 2 =
      (δ ^ hammingNorm c₁) ^ 2 + (δ ^ hammingNorm c₂) ^ 2 +
        ∑ c ∈ (S.erase c₁).erase c₂, (δ ^ hammingNorm c) ^ 2 := by
    have hc₂' : c₂ ∈ S.erase c₁ := Finset.mem_erase.mpr ⟨hne.symm, hc₂⟩
    rw [← Finset.add_sum_erase S _ hc₁, ← Finset.add_sum_erase (S.erase c₁) _ hc₂', add_assoc]
  have hrest_le := sum_sq_le_sq_sum_nonneg ((S.erase c₁).erase c₂)
    (f := fun c ↦ δ ^ hammingNorm c) fun c _ ↦ pow_nonneg hδ.le _
  have hrest_nn : 0 ≤ ∑ c ∈ (S.erase c₁).erase c₂, δ ^ hammingNorm c :=
    Finset.sum_nonneg fun c _ ↦ pow_nonneg hδ.le _
  have hc₁_pos : 0 < δ ^ hammingNorm c₁ := pow_pos hδ _
  have hc₂_pos : 0 < δ ^ hammingNorm c₂ := pow_pos hδ _
  have hstrict : ∑ c ∈ S, (δ ^ hammingNorm c) ^ 2 < (∑ c ∈ S, δ ^ hammingNorm c) ^ 2 := by
    rw [hS_sq_split, hS_split]
    nlinarith [mul_pos hc₁_pos hc₂_pos]
  have hsum_nn : 0 ≤ ∑ c ∈ S, δ ^ hammingNorm c :=
    Finset.sum_nonneg fun c _ ↦ pow_nonneg hδ.le _
  exact (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hstrict).trans_eq
    (Real.sqrt_sq hsum_nn)

/-- **Cardinality-and-minimum-distance upper bound on $W_C(x) - 1$**: for any binary code
$C \subseteq \mathbb{F}_2^n$ with $0 \in C$ and any $0 \le x \le 1$,
$W_C(x) - 1 \le (|C| - 1) x^{d(C)}$. -/
lemma eval_weightPolynomial_sub_one_le_card_pred_mul_pow_minDist {n : ℕ}
    {C : Set (Fin n → ZMod 2)} (h0 : 0 ∈ C) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Polynomial.eval x (C.weightPolynomial.map (Int.castRingHom ℝ)) - 1 ≤
      ((Nat.card C : ℝ) - 1) * x ^ Set.hammingMinDist C := by
  classical
  have hfin := Set.toFinite C
  have h0_mem : (0 : Fin n → ZMod 2) ∈ hfin.toFinset := hfin.mem_toFinset.mpr h0
  rw [eval_weightPolynomial_sub_one_eq_sum_erase h0]
  have hterm : ∀ c ∈ hfin.toFinset.erase 0, x ^ hammingNorm c ≤ x ^ Set.hammingMinDist C := by
    intro c hc
    obtain ⟨hc0, hc_mem⟩ := Finset.mem_erase.mp hc
    exact pow_le_pow_of_le_one hx0 hx1
      (Set.hammingMinDist_le_hammingNorm h0 (hfin.mem_toFinset.mp hc_mem) hc0)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem h0_mem]
  have hcard : hfin.toFinset.card = Nat.card C := toFinset_card_eq_natCard hfin
  have hpos : 1 ≤ hfin.toFinset.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  rw [Nat.cast_sub hpos, hcard, Nat.cast_one]

/-- **Practical security criterion from dimension and minimum distance**: for full-rank $G$
(`G.rank = k`), independent coins with $|\mathrm{bias}(X_i)| \le \delta \in [0, 1]$, and
minimum distance $d = d(\mathrm{rowspan}(G))$, if $(2^k - 1)(\delta^2)^d \le (2^{-s})^2$, then
$\|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_1 \le 2^{-s}$ and
$d_{TV}(\mathbf{P}_Y, \mathbf{P}_{U_k}) \le \frac{1}{2} \cdot 2^{-s}$. -/
theorem security_criterion_of_card_and_minDist {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hr : G.rank = k) (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ : ∀ i, |1 - 2 * p i| ≤ δ) (s : ℕ)
    (hs : ((2 : ℝ) ^ k - 1) *
        (δ ^ 2) ^ Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2)) ≤
      (((2 : ℝ) ^ s)⁻¹) ^ 2) :
    l1Norm ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) ≤ ((2 : ℝ) ^ s)⁻¹ ∧
      Computability.statisticalDistance (outputDist G (indepBernoulliPMF p hp0 hp1))
        (PMF.uniformFintype (Fin k → ZMod 2)) ≤ ((2 : ℝ) ^ s)⁻¹ / 2 := by
  have hcard : (Nat.card (G.generatedBy : Set (Fin n → ZMod 2)) : ℝ) = (2 : ℝ) ^ k := by
    exact_mod_cast (natCard_generatedBy_eq_two_pow G).trans (congrArg (2 ^ ·) hr)
  have hsq0 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hsq1 : δ ^ 2 ≤ 1 := by nlinarith
  have hW_le := eval_weightPolynomial_sub_one_le_card_pred_mul_pow_minDist
    G.generatedBy.zero_mem hsq0 hsq1
  rw [hcard] at hW_le
  have hsqrt : Real.sqrt
      (Polynomial.eval (δ ^ 2)
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
        1) ≤ ((2 : ℝ) ^ s)⁻¹ := by
    refine (Real.sqrt_le_sqrt (hW_le.trans hs)).trans ?_
    rw [Real.sqrt_sq (by positivity)]
  exact security_criterion_of_sqrt_le G hr p hp0 hp1 hδ s hsqrt

end PriorBoundComparison

/-! ### Explicit `[7, 4, 3]` Binary Hamming Code and Log-Sum-Exp Verification -/

section Hamming74Example

/-- Systematic generator matrix $G \in \mathbb{F}_2^{4 \times 7}$ for the $[7, 4, 3]$ binary
Hamming code, in standard form $[I_4 \mid P]$. -/
def hamming74Generator : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  !![1, 0, 0, 0, 1, 1, 0;
     0, 1, 0, 0, 1, 0, 1;
     0, 0, 1, 0, 0, 1, 1;
     0, 0, 0, 1, 1, 1, 1]

/-- Systematic parity-check matrix $H \in \mathbb{F}_2^{3 \times 7}$ for the $[7, 4, 3]$ binary
Hamming code, in standard form $[P^\top \mid I_3]$. -/
def hamming74ParityCheck : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  !![1, 1, 0, 1, 1, 0, 0;
     1, 0, 1, 1, 0, 1, 0;
     0, 1, 1, 1, 0, 0, 1]

/-- The 4 rows of `hamming74Generator` are linearly independent over $\mathbb{F}_2$. -/
lemma hamming74Generator_row_linearIndependent :
    LinearIndependent (ZMod 2) hamming74Generator.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi := congrFun hg (i.castAdd 3)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply] at hi
  rw [Finset.sum_eq_single i] at hi
  · fin_cases i <;> simpa [hamming74Generator] using hi
  · intro r _ hri
    fin_cases i <;> fin_cases r <;> simp_all [hamming74Generator]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- `hamming74Generator` has full row rank `4`. -/
theorem hamming74Generator_rank : hamming74Generator.rank = 4 :=
  hamming74Generator_row_linearIndependent.rank_matrix.trans (Fintype.card_fin 4)

/-- The 3 rows of `hamming74ParityCheck` are linearly independent over $\mathbb{F}_2$. -/
lemma hamming74ParityCheck_row_linearIndependent :
    LinearIndependent (ZMod 2) hamming74ParityCheck.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi := congrFun hg (Fin.natAdd 4 i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply] at hi
  rw [Finset.sum_eq_single i] at hi
  · fin_cases i <;> simpa [hamming74ParityCheck] using hi
  · intro r _ hri
    fin_cases i <;> fin_cases r <;> simp_all [hamming74ParityCheck]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- `hamming74ParityCheck` has full row rank `3`. -/
theorem hamming74ParityCheck_rank : hamming74ParityCheck.rank = 3 :=
  hamming74ParityCheck_row_linearIndependent.rank_matrix.trans (Fintype.card_fin 3)

private lemma hamming74ParityCheck_mul_transpose :
    hamming74ParityCheck * hamming74Generator.transpose = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The code generated by `hamming74Generator` coincides with the kernel of
`hamming74ParityCheck`. -/
theorem hamming74Generator_generatedBy_eq_checkedBy :
    hamming74Generator.generatedBy = hamming74ParityCheck.checkedBy := by
  refine Submodule.eq_of_le_of_finrank_eq
    (Matrix.generatedBy_le_checkedBy_iff.mpr hamming74ParityCheck_mul_transpose) ?_
  rw [Matrix.finrank_generatedBy, hamming74Generator_rank, Matrix.finrank_checkedBy,
    hamming74ParityCheck_rank, Fintype.card_fin]

/-- The row code of `hamming74Generator` is permutation equivalent to
`TauCeti.binaryHammingCode 3`. -/
theorem isPermutationEquivalent_hamming74_binaryHammingCode_three :
    TauCeti.IsPermutationEquivalent hamming74Generator.generatedBy
      (TauCeti.binaryHammingCode 3) := by
  let colVec : Fin 7 → TauCeti.NonzeroBitVec 3 := fun j ↦
    ⟨fun i ↦ hamming74ParityCheck i j, by fin_cases j <;> decide⟩
  have hcol_inj : Function.Injective colVec := by
    intro j₁ j₂ h
    have hval : (colVec j₁).1 = (colVec j₂).1 := congrArg Subtype.val h
    fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd hval (by decide)
  have hcard : Fintype.card (Fin 7) = Fintype.card (TauCeti.NonzeroBitVec 3) := by
    simp [TauCeti.card_nonzeroBitVec]
  let e : Fin 7 ≃ TauCeti.NonzeroBitVec 3 :=
    Equiv.ofBijective colVec
      ((Fintype.bijective_iff_injective_and_card colVec).mpr ⟨hcol_inj, hcard⟩)
  rw [hamming74Generator_generatedBy_eq_checkedBy, TauCeti.isPermutationEquivalent_iff]
  refine ⟨e, ?_⟩
  ext y
  rw [Submodule.mem_map_equiv, LinearEquiv.funCongrLeft_symm, Equiv.symm_symm,
    Matrix.mem_checkedBy_iff, TauCeti.mem_binaryHammingCode_iff]
  have hy_comp : (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e) y = y ∘ e :=
    funext fun _ ↦ LinearMap.funLeft_apply _ _ _ _ _
  rw [hy_comp, ← Equiv.sum_comp e]
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Pi.zero_apply] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hi
    rw [mul_comm]
    rfl
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Pi.zero_apply]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hi
    rw [mul_comm]
    rfl

/-- The $[7, 4, 3]$ Hamming code generated by `hamming74Generator` has minimum distance `3`. -/
theorem hammingMinDist_hamming74 :
    Set.hammingMinDist (hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2)) = 3 :=
  isPermutationEquivalent_hamming74_binaryHammingCode_three.hammingMinDist_eq.trans
    (TauCeti.hammingMinDist_binaryHammingCode (by omega))

private lemma vecMul_hamming74Generator_injective :
    Function.Injective (fun a : Fin 4 → ZMod 2 ↦ a ᵥ* hamming74Generator) := by
  intro a b hab
  dsimp only at hab
  have hsub : (a - b) ᵥ* hamming74Generator = 0 := by
    rw [Matrix.sub_vecMul, hab, sub_self]
  rw [Matrix.vecMul_eq_sum] at hsub
  have hli :=
    Fintype.linearIndependent_iff.mp hamming74Generator_row_linearIndependent (a - b) hsub
  ext i
  exact sub_eq_zero.mp (hli i)

private lemma toFinset_hamming74Generator_eq_image :
    (Set.toFinite (hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2))).toFinset =
      (Finset.univ : Finset (Fin 4 → ZMod 2)).image (fun a ↦ a ᵥ* hamming74Generator) := by
  ext c
  rw [Set.Finite.mem_toFinset, SetLike.mem_coe, Matrix.mem_generatedBy_iff, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]

private lemma card_filter_hamming74_eq (w : ℕ) :
    ((Finset.univ : Finset (Fin 4 → ZMod 2)).filter
      fun a ↦ hammingNorm (a ᵥ* hamming74Generator) = w).card =
      if w = 0 then 1 else if w = 3 then 7 else if w = 4 then 7 else if w = 7 then 1 else 0 := by
  by_cases hw : w ≤ 7
  · interval_cases w <;> decide
  · have hgt : 7 < w := by omega
    have hemp : (Finset.univ : Finset (Fin 4 → ZMod 2)).filter
        (fun a ↦ hammingNorm (a ᵥ* hamming74Generator) = w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _
      have hle : hammingNorm (a ᵥ* hamming74Generator) ≤ 7 := by
        simpa using hammingNorm_le_card_fintype (x := a ᵥ* hamming74Generator)
      omega
    rw [hemp, Finset.card_empty]
    split_ifs <;> omega

/-- Exact weight distribution $(A_0, A_1, \dots, A_7) = (1, 0, 0, 7, 7, 0, 0, 1)$ of the
$[7, 4, 3]$ binary Hamming code generated by `hamming74Generator`. -/
theorem weightDistribution_hamming74 (w : ℕ) :
    (hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2)).weightDistribution w =
      if w = 0 then 1 else if w = 3 then 7 else if w = 4 then 7 else if w = 7 then 1 else 0 := by
  rw [Set.weightDistribution_eq_card_filter (Set.toFinite _), toFinset_hamming74Generator_eq_image,
    Finset.filter_image, Finset.card_image_of_injective _ vecMul_hamming74Generator_injective,
    card_filter_hamming74_eq]

/-- The active weights of `hamming74Generator.generatedBy` are `{0, 3, 4, 7}`. -/
theorem activeWeights_hamming74 :
    activeWeights (hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2)) = {0, 3, 4, 7} := by
  ext w
  simp only [mem_activeWeights_iff, weightDistribution_hamming74, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs <;> omega

/-- Exact weight enumerator polynomial $W_G(x) = 1 + 7x^3 + 7x^4 + x^7$ of the $[7, 4, 3]$ binary
Hamming code. -/
theorem eval_weightPolynomial_hamming74 (x : ℝ) :
    Polynomial.eval x
        ((hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2)).weightPolynomial.map
          (Int.castRingHom ℝ)) =
      1 + 7 * x ^ 3 + 7 * x ^ 4 + x ^ 7 := by
  rw [eval_weightPolynomial_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    weightDistribution_hamming74]
  norm_num

/-- Exact evaluations of the $[7, 4, 3]$ Hamming weight enumerator polynomial at the benchmark grid
$\delta \in \{0.1, 0.3, 0.5\}$. -/
theorem eval_weightPolynomial_hamming74_test_deltas :
    Polynomial.eval (1 / 10 : ℝ)
        ((hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2)).weightPolynomial.map
          (Int.castRingHom ℝ)) = 10077001 / 10000000 ∧
      Polynomial.eval (3 / 10 : ℝ)
        ((hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2)).weightPolynomial.map
          (Int.castRingHom ℝ)) = 12459187 / 10000000 ∧
      Polynomial.eval (1 / 2 : ℝ)
        ((hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2)).weightPolynomial.map
          (Int.castRingHom ℝ)) = 297 / 128 := by
  simp only [eval_weightPolynomial_hamming74]
  norm_num

/-- Exact agreement of log-sum-exp evaluation `evalWeightPolyLogSumExp` with the $[7, 4, 3]$
Hamming weight enumerator polynomial at $\delta \in \{0.1, 0.3, 0.5\}$. -/
theorem evalWeightPolyLogSumExp_hamming74_test_deltas :
    evalWeightPolyLogSumExp (hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2)) (1 / 10) =
        10077001 / 10000000 ∧
      evalWeightPolyLogSumExp (hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2)) (3 / 10) =
        12459187 / 10000000 ∧
      evalWeightPolyLogSumExp (hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2)) (1 / 2) =
        297 / 128 := by
  have h0 : (0 : Fin 7 → ZMod 2) ∈ (hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2)) :=
    hamming74Generator.generatedBy.zero_mem
  rw [evalWeightPolyLogSumExp_eq_of_zero_mem h0 (by norm_num),
    evalWeightPolyLogSumExp_eq_of_zero_mem h0 (by norm_num),
    evalWeightPolyLogSumExp_eq_of_zero_mem h0 (by norm_num)]
  exact eval_weightPolynomial_hamming74_test_deltas

/-- **Joint non-vacuity witness on $[7, 4, 3]$ Hamming code**: at $\delta = 1/10$ ($q = 9/20$),
`hamming74Generator` simultaneously satisfies the full-rank $\ell_\infty$, $\ell_2$, two-sided
$\ell_1$, and $8$-bit security criteria, strictly improving upon the prior sum-of-biases bound. -/
theorem hamming74_joint_nonvacuity_witness :
    let q : ℝ := 9 / 20
    let hq0 : 0 ≤ q := by norm_num
    let hq1 : q ≤ 1 := by norm_num
    let P := outputDist hamming74Generator (iidBernoulliPMF 7 q hq0 hq1)
    let U := PMF.uniformFintype (Fin 4 → ZMod 2)
    hamming74Generator.rank = 4 ∧
      CommunicationComplexity.linfNorm P.toProbDist = 10077001 / 160000000 ∧
      l2Norm (P.toProbDist - U.toProbDist) = Real.sqrt (707000001 / 1600000000000000) ∧
      707000001 / 770010000000 ≤ l1Norm (P.toProbDist - U.toProbDist) ∧
      l1Norm (P.toProbDist - U.toProbDist) ≤ Real.sqrt (707000001 / 100000000000000) ∧
      l1Norm (P.toProbDist - U.toProbDist) ≤ ((2 : ℝ) ^ 8)⁻¹ ∧
      Computability.statisticalDistance P U ≤ ((2 : ℝ) ^ 8)⁻¹ / 2 ∧
      Real.sqrt (707000001 / 100000000000000) < 77001 / 10000000 := by
  dsimp only
  have hrank : hamming74Generator.rank = 4 := hamming74Generator_rank
  have hq0 : (0 : ℝ) ≤ 9 / 20 := by norm_num
  have hq1 : (9 / 20 : ℝ) ≤ 1 := by norm_num
  have hδ0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hδ1 : (1 / 10 : ℝ) ≤ 1 := by norm_num
  have hbias : |1 - 2 * (9 / 20 : ℝ)| = 1 / 10 := by norm_num
  have hq_eq : (1 - (1 / 10 : ℝ)) / 2 = 9 / 20 := by norm_num
  have hW_δ : Polynomial.eval (1 / 10 : ℝ)
      ((hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2)).weightPolynomial.map
        (Int.castRingHom ℝ)) = 10077001 / 10000000 :=
    eval_weightPolynomial_hamming74_test_deltas.1
  have hW_δ2 : Polynomial.eval ((1 / 10 : ℝ) ^ 2)
      ((hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2)).weightPolynomial.map
        (Int.castRingHom ℝ)) = 100000707000001 / 100000000000000 := by
    rw [eval_weightPolynomial_hamming74]
    norm_num
  have hlinf : CommunicationComplexity.linfNorm
      (outputDist hamming74Generator (iidBernoulliPMF 7 (9 / 20) hq0 hq1)).toProbDist =
      10077001 / 160000000 := by
    have h := (linfty_iid hamming74Generator hδ0.le hδ1).2
    simp only [hq_eq, hrank, hW_δ] at h
    convert h using 1
    norm_num
  have hl2 : l2Norm
      ((outputDist hamming74Generator (iidBernoulliPMF 7 (9 / 20) hq0 hq1)).toProbDist -
        (PMF.uniformFintype (Fin 4 → ZMod 2)).toProbDist) =
      Real.sqrt (707000001 / 1600000000000000) := by
    have h := (l2_iid_of_rank_eq hamming74Generator hrank hδ0.le hδ1).2
    simp only [hq_eq, hW_δ2] at h
    convert h using 2
    norm_num
  have hl1 := l1_bounds hamming74Generator hrank (by omega) (9 / 20) hq0 hq1 hδ0 hbias
  rw [hW_δ2, hW_δ] at hl1
  have hdiv_eq : ((100000707000001 / 100000000000000 : ℝ) - 1) /
      ((10077001 / 10000000 : ℝ) - 1) = 707000001 / 770010000000 := by norm_num
  have hsub_eq : (100000707000001 / 100000000000000 : ℝ) - 1 =
      707000001 / 100000000000000 := by norm_num
  rw [hdiv_eq, hsub_eq] at hl1
  have hsec_hyp : Real.sqrt
      (Polynomial.eval ((1 / 10 : ℝ) ^ 2)
        ((hamming74Generator.generatedBy : Set (Fin 7 → ZMod 2)).weightPolynomial.map
          (Int.castRingHom ℝ)) -
        1) ≤ ((2 : ℝ) ^ 8)⁻¹ := by
    rw [hW_δ2, hsub_eq]
    have hsq_le : (707000001 / 100000000000000 : ℝ) ≤ (((2 : ℝ) ^ 8)⁻¹) ^ 2 := by norm_num
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  have hsec := security_criterion_of_sqrt_le hamming74Generator hrank
    (fun _ ↦ 9 / 20) (fun _ ↦ hq0) (fun _ ↦ hq1)
    (fun _ ↦ by simp [hbias]) 8 hsec_hyp
  rw [← iidBernoulliPMF_def] at hsec
  have hstrict : Real.sqrt (707000001 / 100000000000000) < 77001 / 10000000 := by
    have hsq_lt : (707000001 / 100000000000000 : ℝ) < (77001 / 10000000 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_lt_sqrt (by positivity) hsq_lt).trans_eq (Real.sqrt_sq (by positivity))
  exact ⟨hrank, hlinf, hl2, hl1.1, hl1.2, hsec.1, hsec.2, hstrict⟩

end Hamming74Example

/-! ### Binary Reed–Muller Codes and Security-Band Instantiations -/

section ReedMullerExamples

/-- Canonical coordinate equivalence between `Fin (2 ^ m)` and `Fin m → ZMod 2`. -/
noncomputable def bitVecEquivFin (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → ZMod 2) :=
  (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm

/-- Definitional unfolding of `bitVecEquivFin`. -/
lemma bitVecEquivFin_def (m : ℕ) :
    bitVecEquivFin m = (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm := by
  rfl

/-- The binary Reed–Muller code $\mathrm{RM}(r, m)$ reindexed onto standard bit coordinates
$\mathrm{Fin}\,(2^m) \to \mathbb{F}_2$. -/
noncomputable def reedMullerCodeFin (r m : ℕ) : TauCeti.LinearCode (ZMod 2) (Fin (2 ^ m)) :=
  TauCeti.reindex (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) (bitVecEquivFin m)

/-- Definitional unfolding of `reedMullerCodeFin`. -/
lemma reedMullerCodeFin_def (r m : ℕ) :
    reedMullerCodeFin r m =
      TauCeti.reindex (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) (bitVecEquivFin m) := by
  rfl

/-- Membership characterization for `reedMullerCodeFin r m`. -/
@[simp, grind =]
lemma mem_reedMullerCodeFin_iff {r m : ℕ} {y : Fin (2 ^ m) → ZMod 2} :
    y ∈ reedMullerCodeFin r m ↔
      ∃ x ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m, ∀ j, x (bitVecEquivFin m j) = y j :=
  TauCeti.mem_reindex

/-- **Dimension formula for binary Reed–Muller codes**: for all $r, m \in \mathbb{N}$,
$\dim_{\mathbb{F}_2} \mathrm{RM}(r, m) = \sum_{i = 0}^{r} \binom{m}{i}$. -/
theorem finrank_reedMullerCode_zmod_two (r m : ℕ) :
    Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) =
      ∑ i ∈ Finset.range (r + 1), m.choose i := by
  classical
  rw [TauCeti.finrank_reedMullerCode, ZMod.card]
  have hcard_bij :
      ((TauCeti.reducedExponents 2 m).filter fun i ↦ (∑ j, i j : ℤ) ≤ r).card =
        ((Finset.univ : Finset (Fin m)).powerset.filter fun s ↦ s.card ≤ r).card := by
    refine Finset.card_bij
      (fun i _ ↦ Finset.univ.filter fun j : Fin m ↦ i j = 1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, TauCeti.mem_reducedExponents_iff] at hi
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      have hsum_eq : (Finset.univ.filter fun j : Fin m ↦ i j = 1).card = ∑ j : Fin m, i j := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := hi.1 j
        rcases (by omega : i j = 0 ∨ i j = 1) with h | h <;> simp [h]
      rw [hsum_eq]
      have hi2 : ((∑ j : Fin m, i j : ℕ) : ℤ) ≤ r := by
        simpa [Nat.cast_sum] using hi.2
      exact Int.ofNat_le.mp hi2
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, TauCeti.mem_reducedExponents_iff] at hi₁ hi₂
      ext j
      have hmem : j ∈ Finset.univ.filter (fun k : Fin m ↦ i₁ k = 1) ↔
          j ∈ Finset.univ.filter (fun k : Fin m ↦ i₂ k = 1) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have h1 := hi₁.1 j
      have h2 := hi₂.1 j
      omega
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hs
      refine ⟨fun j ↦ if j ∈ s then 1 else 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, TauCeti.mem_reducedExponents_iff]
        refine ⟨fun j ↦ by split_ifs <;> omega, ?_⟩
        have hsum : (∑ j : Fin m, if j ∈ s then 1 else 0) = s.card := by
          rw [← Finset.card_filter]
          congr 1
          ext j
          simp
        rw [← Nat.cast_sum, hsum]
        exact Int.ofNat_le.mpr hs
      · ext j
        simp
  rw [hcard_bij]
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (r + 1))
    (fun s hs ↦ Finset.mem_range_succ_iff.mpr (Finset.mem_filter.mp hs).2)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir : i ≤ r := Finset.mem_range_succ_iff.mp hi
  have hfilt :
      ((Finset.univ : Finset (Fin m)).powerset.filter fun s ↦ s.card ≤ r).filter
        (fun s ↦ s.card = i) =
      (Finset.univ : Finset (Fin m)).powersetCard i := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨_, hcard⟩ ↦ hcard, fun hcard ↦ ⟨hcard ▸ hir, hcard⟩⟩
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `reedMullerCodeFin r m` is permutation equivalent to
`TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem isPermutationEquivalent_reedMullerCodeFin (r m : ℕ) :
    TauCeti.IsPermutationEquivalent (reedMullerCodeFin r m)
      (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) :=
  TauCeti.isPermutationEquivalent_reindex _ (bitVecEquivFin m)

/-- The reindexed binary Reed–Muller code `reedMullerCodeFin r m` has dimension
$\sum_{i = 0}^{r} \binom{m}{i}$. -/
@[simp]
theorem finrank_reedMullerCodeFin (r m : ℕ) :
    Module.finrank (ZMod 2) (reedMullerCodeFin r m) =
      ∑ i ∈ Finset.range (r + 1), m.choose i := by
  rw [reedMullerCodeFin_def, TauCeti.finrank_reindex, finrank_reedMullerCode_zmod_two]

/-- For $r \le m$, `reedMullerCodeFin r m` has minimum Hamming distance $2^{m - r}$. -/
@[simp]
theorem hammingMinDist_reedMullerCodeFin {r m : ℕ} (hrm : r ≤ m) :
    (reedMullerCodeFin r m : Set (Fin (2 ^ m) → ZMod 2)).hammingMinDist = 2 ^ (m - r) := by
  rw [reedMullerCodeFin_def, TauCeti.hammingMinDist_reindex,
    TauCeti.hammingMinDist_reedMullerCode_zmod_two hrm]

/-- Existence of a full-row-rank binary generator matrix for $\mathrm{RM}(r, m)$ of size
$(\sum_{i = 0}^r \binom{m}{i}) \times 2^m$. -/
theorem exists_reedMuller_generatorMatrix (r m : ℕ) :
    ∃ G : Matrix (Fin (∑ i ∈ Finset.range (r + 1), m.choose i)) (Fin (2 ^ m)) (ZMod 2),
      G.rank = (∑ i ∈ Finset.range (r + 1), m.choose i) ∧
      TauCeti.IsPermutationEquivalent G.generatedBy
        (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) := by
  obtain ⟨G₀, hgen₀, hli₀⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix (reedMullerCodeFin r m)
  let e : Fin (∑ i ∈ Finset.range (r + 1), m.choose i) ≃
      Fin (Module.finrank (ZMod 2) (reedMullerCodeFin r m)) :=
    finCongr (finrank_reedMullerCodeFin r m).symm
  let G : Matrix (Fin (∑ i ∈ Finset.range (r + 1), m.choose i)) (Fin (2 ^ m)) (ZMod 2) :=
    G₀.submatrix e id
  have hrow : G.row = G₀.row ∘ e := rfl
  have hli : LinearIndependent (ZMod 2) G.row := by
    rw [hrow]
    exact hli₀.comp e e.injective
  have hgen : G.generatedBy = reedMullerCodeFin r m := by
    rw [Matrix.generatedBy_eq_span_rows, hrow, e.surjective.range_comp G₀.row,
      ← Matrix.generatedBy_eq_span_rows, (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hgen₀]
  refine ⟨G, ?_, hgen ▸ isPermutationEquivalent_reedMullerCodeFin r m⟩
  exact hli.rank_matrix.trans (Fintype.card_fin _)

/-- Full-row-rank binary generator matrix $G \in \mathbb{F}_2^{k \times 2^m}$ for the Reed–Muller
code $\mathrm{RM}(r, m)$, with $k = \sum_{i = 0}^r \binom{m}{i}$. -/
noncomputable def reedMullerExtractorGenerator (r m : ℕ) :
    Matrix (Fin (∑ i ∈ Finset.range (r + 1), m.choose i)) (Fin (2 ^ m)) (ZMod 2) :=
  Classical.choose (exists_reedMuller_generatorMatrix r m)

/-- Definitional unfolding of `reedMullerExtractorGenerator`. -/
lemma reedMullerExtractorGenerator_def (r m : ℕ) :
    reedMullerExtractorGenerator r m =
      Classical.choose (exists_reedMuller_generatorMatrix r m) := by
  rfl

/-- `reedMullerExtractorGenerator r m` has full row rank $\sum_{i = 0}^r \binom{m}{i}$. -/
@[simp]
theorem reedMullerExtractorGenerator_rank (r m : ℕ) :
    (reedMullerExtractorGenerator r m).rank = ∑ i ∈ Finset.range (r + 1), m.choose i :=
  (Classical.choose_spec (exists_reedMuller_generatorMatrix r m)).1

/-- The code generated by `reedMullerExtractorGenerator r m` is permutation equivalent to
`TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem reedMullerExtractorGenerator_isPermutationEquivalent (r m : ℕ) :
    TauCeti.IsPermutationEquivalent (reedMullerExtractorGenerator r m).generatedBy
      (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) :=
  (Classical.choose_spec (exists_reedMuller_generatorMatrix r m)).2

/-- For $r \le m$, the code generated by `reedMullerExtractorGenerator r m` has minimum Hamming
distance $2^{m - r}$. -/
@[simp]
theorem reedMullerExtractorGenerator_hammingMinDist {r m : ℕ} (hrm : r ≤ m) :
    Set.hammingMinDist
        ((reedMullerExtractorGenerator r m).generatedBy : Set (Fin (2 ^ m) → ZMod 2)) =
      2 ^ (m - r) :=
  (reedMullerExtractorGenerator_isPermutationEquivalent r m).hammingMinDist_eq.trans
    (TauCeti.hammingMinDist_reedMullerCode_zmod_two hrm)

/-- For $r \le m$, $\mathrm{RM}(r, m)$ contains at least $2^r$ codewords of minimum weight
$2^{m - r}$ (the parallel translates of a coordinate $(m - r)$-flat). -/
theorem two_pow_le_weightDistribution_reedMullerCode {r m : ℕ} (hrm : r ≤ m) :
    2 ^ r ≤ (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m :
      Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution (2 ^ (m - r)) := by
  classical
  let S : Finset (Fin m) := Finset.univ.image (Fin.castLE hrm)
  have hS : #S = r := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrm), Finset.card_univ,
      Fintype.card_fin]
  let bOf : (Fin r → ZMod 2) → (Fin m → ZMod 2) := fun u j ↦
    if hj : (j : ℕ) < r then u ⟨j, hj⟩ else 0
  let φ : (Fin r → ZMod 2) → ((Fin m → ZMod 2) → ZMod 2) := fun u ↦
    TauCeti.flatIndicator (ZMod 2) (TauCeti.coordAffineSubspace S (bOf u) : Set (Fin m → ZMod 2))
  have hφ_mem : ∀ u, φ u ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m ∧
      hammingNorm (φ u) = 2 ^ (m - r) := fun u ↦
    (TauCeti.mem_reedMullerCode_and_hammingNorm_eq_iff hrm (φ u)).mpr
      ⟨TauCeti.coordAffineSubspace S (bOf u), TauCeti.coordAffineSubspace_nonempty S (bOf u),
        by rw [TauCeti.finrank_direction_coordAffineSubspace, hS], rfl⟩
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ hu
    have hset : (TauCeti.coordAffineSubspace S (bOf u₁) : Set (Fin m → ZMod 2)) =
        (TauCeti.coordAffineSubspace S (bOf u₂) : Set (Fin m → ZMod 2)) :=
      TauCeti.flatIndicator_injective (ZMod 2) (Fin m → ZMod 2) hu
    have hb₁ : bOf u₁ ∈ (TauCeti.coordAffineSubspace S (bOf u₂) : Set (Fin m → ZMod 2)) := by
      rw [← hset]
      exact fun _ _ ↦ rfl
    ext k
    have hk_mem : Fin.castLE hrm k ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have hval := hb₁ (Fin.castLE hrm k) hk_mem
    simpa [bOf, k.2] using hval
  have hfin := Set.toFinite
    (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2))
  rw [Set.weightDistribution_eq_card_filter hfin (2 ^ (m - r))]
  have hsub : (Finset.univ : Finset (Fin r → ZMod 2)).image φ ⊆
      hfin.toFinset.filter (fun c ↦ hammingNorm c = 2 ^ (m - r)) := by
    intro c hc
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (hφ_mem u).1, (hφ_mem u).2⟩
  calc
    2 ^ r = (Finset.univ : Finset (Fin r → ZMod 2)).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    _ = ((Finset.univ : Finset (Fin r → ZMod 2)).image φ).card :=
        (Finset.card_image_of_injective _ hφ_inj).symm
    _ ≤ (hfin.toFinset.filter (fun c ↦ hammingNorm c = 2 ^ (m - r))).card :=
        Finset.card_le_card hsub

/-- For $r \le m$, `reedMullerExtractorGenerator r m` has at least $2^r$ codewords of minimum
weight $2^{m - r}$. -/
theorem two_pow_le_weightDistribution_reedMullerExtractorGenerator {r m : ℕ} (hrm : r ≤ m) :
    2 ^ r ≤ ((reedMullerExtractorGenerator r m).generatedBy :
      Set (Fin (2 ^ m) → ZMod 2)).weightDistribution (2 ^ (m - r)) := by
  rw [(reedMullerExtractorGenerator_isPermutationEquivalent r m).weightDistribution_eq]
  exact two_pow_le_weightDistribution_reedMullerCode hrm

/-- **General Reed–Muller $\ell_1$ security-band theorem**: for $r \le m$ and i.i.d. coins with
bias $|\mathrm{bias}(X_i)| = \delta \in (0, 1]$, `reedMullerExtractorGenerator r m` satisfies the
two-sided $\ell_1$ bounds and explicit minimum-distance / cardinality bounds on
$W_G(\delta^2) - 1$. -/
theorem reedMullerExtractorGenerator_l1_bounds {r m : ℕ} (hrm : r ≤ m)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : |1 - 2 * q| = δ) :
    let G := reedMullerExtractorGenerator r m
    let k := ∑ i ∈ Finset.range (r + 1), m.choose i
    let d := 2 ^ (m - r)
    let P := outputDist G (iidBernoulliPMF (2 ^ m) q hq0 hq1)
    let U := PMF.uniformFintype (Fin k → ZMod 2)
    (Polynomial.eval (δ ^ 2)
        ((G.generatedBy : Set (Fin (2 ^ m) → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
        1) /
      (Polynomial.eval δ
        ((G.generatedBy : Set (Fin (2 ^ m) → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
        1) ≤
      l1Norm (P.toProbDist - U.toProbDist) ∧
      l1Norm (P.toProbDist - U.toProbDist) ≤
        Real.sqrt
          (Polynomial.eval (δ ^ 2)
            ((G.generatedBy : Set (Fin (2 ^ m) → ZMod 2)).weightPolynomial.map
              (Int.castRingHom ℝ)) -
            1) ∧
      (2 : ℝ) ^ r * (δ ^ 2) ^ d ≤
        Polynomial.eval (δ ^ 2)
          ((G.generatedBy : Set (Fin (2 ^ m) → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
          1 ∧
      Polynomial.eval (δ ^ 2)
          ((G.generatedBy : Set (Fin (2 ^ m) → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
          1 ≤
        ((2 : ℝ) ^ k - 1) * (δ ^ 2) ^ d := by
  dsimp only
  let G := reedMullerExtractorGenerator r m
  let k := ∑ i ∈ Finset.range (r + 1), m.choose i
  let d := 2 ^ (m - r)
  have hrank : G.rank = k := reedMullerExtractorGenerator_rank r m
  have hk_pos : 0 < k := by
    have h0_mem : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ r)
    calc
      0 < m.choose 0 := by simp
      _ ≤ ∑ i ∈ Finset.range (r + 1), m.choose i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0_mem
  have hl1 := l1_bounds G hrank hk_pos q hq0 hq1 hδ0 hδ
  have hd_eq : Set.hammingMinDist (G.generatedBy : Set (Fin (2 ^ m) → ZMod 2)) = d :=
    reedMullerExtractorGenerator_hammingMinDist hrm
  have hmin := minDist_term_le_eval_weightPolynomial_sub_one G (hrank.symm ▸ hk_pos) (sq_nonneg δ)
  rw [hd_eq] at hmin
  have hAd : (2 : ℝ) ^ r ≤
      ((G.generatedBy : Set (Fin (2 ^ m) → ZMod 2)).weightDistribution d : ℝ) := by
    exact_mod_cast two_pow_le_weightDistribution_reedMullerExtractorGenerator hrm
  have hlower_term : (2 : ℝ) ^ r * (δ ^ 2) ^ d ≤
      Polynomial.eval (δ ^ 2)
        ((G.generatedBy : Set (Fin (2 ^ m) → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
        1 :=
    (mul_le_mul_of_nonneg_right hAd (pow_nonneg (sq_nonneg δ) d)).trans hmin
  have hsq0 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hsq1 : δ ^ 2 ≤ 1 := by nlinarith
  have hupper_term := eval_weightPolynomial_sub_one_le_card_pred_mul_pow_minDist
    G.generatedBy.zero_mem hsq0 hsq1
  have hcard : (Nat.card (G.generatedBy : Set (Fin (2 ^ m) → ZMod 2)) : ℝ) = (2 : ℝ) ^ k := by
    exact_mod_cast (natCard_generatedBy_eq_two_pow G).trans (congrArg (2 ^ ·) hrank)
  rw [hcard, hd_eq] at hupper_term
  exact ⟨hl1.1, hl1.2, hlower_term, hupper_term⟩

/-- Parameter verification for $\mathrm{RM}(3, 8)$: $[256, 93, 32]$. -/
theorem reedMuller_three_eight_parameters :
    2 ^ 8 = 256 ∧
      (reedMullerExtractorGenerator 3 8).rank = 93 ∧
      Set.hammingMinDist
        ((reedMullerExtractorGenerator 3 8).generatedBy : Set (Fin (2 ^ 8) → ZMod 2)) = 32 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [reedMullerExtractorGenerator_rank]
    decide
  · rw [reedMullerExtractorGenerator_hammingMinDist (by omega)]
    norm_num

/-- Parameter verification for $\mathrm{RM}(3, 7)$: $[128, 64, 16]$. -/
theorem reedMuller_three_seven_parameters :
    2 ^ 7 = 128 ∧
      (reedMullerExtractorGenerator 3 7).rank = 64 ∧
      Set.hammingMinDist
        ((reedMullerExtractorGenerator 3 7).generatedBy : Set (Fin (2 ^ 7) → ZMod 2)) = 16 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [reedMullerExtractorGenerator_rank]
    decide
  · rw [reedMullerExtractorGenerator_hammingMinDist (by omega)]
    norm_num

/-- Parameter verification for $\mathrm{RM}(3, 9)$: $[512, 130, 64]$. -/
theorem reedMuller_three_nine_parameters :
    2 ^ 9 = 512 ∧
      (reedMullerExtractorGenerator 3 9).rank = 130 ∧
      Set.hammingMinDist
        ((reedMullerExtractorGenerator 3 9).generatedBy : Set (Fin (2 ^ 9) → ZMod 2)) = 64 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [reedMullerExtractorGenerator_rank]
    decide
  · rw [reedMullerExtractorGenerator_hammingMinDist (by omega)]
    norm_num

/-- Parameter verification for $\mathrm{RM}(2, 8)$: $[256, 37, 64]$. -/
theorem reedMuller_two_eight_parameters :
    2 ^ 8 = 256 ∧
      (reedMullerExtractorGenerator 2 8).rank = 37 ∧
      Set.hammingMinDist
        ((reedMullerExtractorGenerator 2 8).generatedBy : Set (Fin (2 ^ 8) → ZMod 2)) = 64 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [reedMullerExtractorGenerator_rank]
    decide
  · rw [reedMullerExtractorGenerator_hammingMinDist (by omega)]
    norm_num

/-- Parameter verification for $\mathrm{RM}(2, 9)$: $[512, 46, 128]$. -/
theorem reedMuller_two_nine_parameters :
    2 ^ 9 = 512 ∧
      (reedMullerExtractorGenerator 2 9).rank = 46 ∧
      Set.hammingMinDist
        ((reedMullerExtractorGenerator 2 9).generatedBy : Set (Fin (2 ^ 9) → ZMod 2)) = 128 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [reedMullerExtractorGenerator_rank]
    decide
  · rw [reedMullerExtractorGenerator_hammingMinDist (by omega)]
    norm_num

private lemma reedMuller_security_of_pow_bound {r m s : ℕ} (hrm : r ≤ m)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδ : |1 - 2 * q| = δ)
    (hpow : ((2 : ℝ) ^ (∑ i ∈ Finset.range (r + 1), m.choose i) - 1) *
        (δ ^ 2) ^ (2 ^ (m - r)) ≤ (((2 : ℝ) ^ s)⁻¹) ^ 2) :
    let G := reedMullerExtractorGenerator r m
    let k := ∑ i ∈ Finset.range (r + 1), m.choose i
    let P := outputDist G (iidBernoulliPMF (2 ^ m) q hq0 hq1)
    let U := PMF.uniformFintype (Fin k → ZMod 2)
    l1Norm (P.toProbDist - U.toProbDist) ≤ ((2 : ℝ) ^ s)⁻¹ ∧
      Computability.statisticalDistance P U ≤ ((2 : ℝ) ^ s)⁻¹ / 2 := by
  dsimp only
  have hrank := reedMullerExtractorGenerator_rank r m
  have hd := reedMullerExtractorGenerator_hammingMinDist hrm
  rw [iidBernoulliPMF_def]
  refine security_criterion_of_card_and_minDist (reedMullerExtractorGenerator r m) hrank
    (fun _ ↦ q) (fun _ ↦ hq0) (fun _ ↦ hq1) hδ0 hδ1 (fun _ ↦ hδ.le) s ?_
  rwa [hd]

/-- **Security-band verification on $\mathrm{RM}(2, 8)$ and $\mathrm{RM}(2, 9)$ at $\delta = 0.1$**:
both codes exceed the $64$-bit security threshold
($\|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_1 \le 2^{-64}$ and $d_{TV} \le 2^{-65}$), achieving at
least $173$ and $361$ bits of security respectively. -/
theorem reedMuller_order_two_sixty_four_bit_security :
    let q : ℝ := 9 / 20
    let hq0 : 0 ≤ q := by norm_num
    let hq1 : q ≤ 1 := by norm_num
    l1Norm ((outputDist (reedMullerExtractorGenerator 2 8)
        (iidBernoulliPMF (2 ^ 8) q hq0 hq1)).toProbDist -
        (PMF.uniformFintype (Fin _ → ZMod 2)).toProbDist) ≤ ((2 : ℝ) ^ 64)⁻¹ ∧
      Computability.statisticalDistance
        (outputDist (reedMullerExtractorGenerator 2 8) (iidBernoulliPMF (2 ^ 8) q hq0 hq1))
        (PMF.uniformFintype (Fin _ → ZMod 2)) ≤ ((2 : ℝ) ^ 64)⁻¹ / 2 ∧
      l1Norm ((outputDist (reedMullerExtractorGenerator 2 9)
        (iidBernoulliPMF (2 ^ 9) q hq0 hq1)).toProbDist -
        (PMF.uniformFintype (Fin _ → ZMod 2)).toProbDist) ≤ ((2 : ℝ) ^ 64)⁻¹ ∧
      Computability.statisticalDistance
        (outputDist (reedMullerExtractorGenerator 2 9) (iidBernoulliPMF (2 ^ 9) q hq0 hq1))
        (PMF.uniformFintype (Fin _ → ZMod 2)) ≤ ((2 : ℝ) ^ 64)⁻¹ / 2 := by
  dsimp only
  have hk28 : (∑ i ∈ Finset.range (2 + 1), Nat.choose 8 i) = 37 := by decide
  have hk29 : (∑ i ∈ Finset.range (2 + 1), Nat.choose 9 i) = 46 := by decide
  have h28 := reedMuller_security_of_pow_bound (r := 2) (m := 8) (s := 64) (by omega)
    (9 / 20) (by norm_num) (by norm_num) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hk28]; norm_num)
  have h29 := reedMuller_security_of_pow_bound (r := 2) (m := 9) (s := 64) (by omega)
    (9 / 20) (by norm_num) (by norm_num) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hk29]; norm_num)
  exact ⟨h28.1, h28.2, h29.1, h29.2⟩

/-- **Security-band verification on $\mathrm{RM}(3, 7)$ and $\mathrm{RM}(3, 9)$ at $\delta = 0.1$**:
$\mathrm{RM}(3, 7)$ ($[128, 64, 16]$) achieves at least $21$-bit security and $\mathrm{RM}(3, 9)$
($[512, 130, 64]$) exceeds $128$-bit security ($147$-bit security). -/
theorem reedMuller_order_three_security_benchmarks :
    let q : ℝ := 9 / 20
    let hq0 : 0 ≤ q := by norm_num
    let hq1 : q ≤ 1 := by norm_num
    l1Norm ((outputDist (reedMullerExtractorGenerator 3 7)
        (iidBernoulliPMF (2 ^ 7) q hq0 hq1)).toProbDist -
        (PMF.uniformFintype (Fin _ → ZMod 2)).toProbDist) ≤ ((2 : ℝ) ^ 21)⁻¹ ∧
      l1Norm ((outputDist (reedMullerExtractorGenerator 3 9)
        (iidBernoulliPMF (2 ^ 9) q hq0 hq1)).toProbDist -
        (PMF.uniformFintype (Fin _ → ZMod 2)).toProbDist) ≤ ((2 : ℝ) ^ 128)⁻¹ := by
  dsimp only
  have hk37 : (∑ i ∈ Finset.range (3 + 1), Nat.choose 7 i) = 64 := by decide
  have hk39 : (∑ i ∈ Finset.range (3 + 1), Nat.choose 9 i) = 130 := by decide
  have h37 := reedMuller_security_of_pow_bound (r := 3) (m := 7) (s := 21) (by omega)
    (9 / 20) (by norm_num) (by norm_num) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hk37]; norm_num)
  have h39 := reedMuller_security_of_pow_bound (r := 3) (m := 9) (s := 128) (by omega)
    (9 / 20) (by norm_num) (by norm_num) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hk39]; norm_num)
  exact ⟨h37.1, h39.1⟩

/-- **Joint non-vacuity witness on $\mathrm{RM}(3, 8)$ ($[256, 93, 32]$)**: at $\delta = 1/10$
($q = 9/20$), `reedMullerExtractorGenerator 3 8` simultaneously satisfies the two-sided
`l1_bounds` security band, the minimum-distance lower bound
`minDist_term_le_eval_weightPolynomial_sub_one` with $A_{32} \ge 8$, the $59$-bit security
guarantee $\|\mathbf{P}_Y - \mathbf{P}_{U_{93}}\|_1 \le 2^{-59}$, and strict improvement over the
prior sum-of-biases bound. -/
theorem reedMuller_three_eight_joint_nonvacuity_witness :
    let G := reedMullerExtractorGenerator 3 8
    let k := ∑ i ∈ Finset.range (3 + 1), Nat.choose 8 i
    let q : ℝ := 9 / 20
    let hq0 : 0 ≤ q := by norm_num
    let hq1 : q ≤ 1 := by norm_num
    let P := outputDist G (iidBernoulliPMF (2 ^ 8) q hq0 hq1)
    let U := PMF.uniformFintype (Fin k → ZMod 2)
    G.rank = 93 ∧
      (Polynomial.eval ((1 / 10 : ℝ) ^ 2)
          ((G.generatedBy : Set (Fin (2 ^ 8) → ZMod 2)).weightPolynomial.map
            (Int.castRingHom ℝ)) - 1) /
        (Polynomial.eval (1 / 10 : ℝ)
          ((G.generatedBy : Set (Fin (2 ^ 8) → ZMod 2)).weightPolynomial.map
            (Int.castRingHom ℝ)) - 1) ≤
        l1Norm (P.toProbDist - U.toProbDist) ∧
      l1Norm (P.toProbDist - U.toProbDist) ≤
        Real.sqrt
          (Polynomial.eval ((1 / 10 : ℝ) ^ 2)
            ((G.generatedBy : Set (Fin (2 ^ 8) → ZMod 2)).weightPolynomial.map
              (Int.castRingHom ℝ)) - 1) ∧
      (8 : ℝ) * ((1 / 10 : ℝ) ^ 2) ^ 32 ≤
        ((G.generatedBy : Set (Fin (2 ^ 8) → ZMod 2)).weightDistribution 32 : ℝ) *
          ((1 / 10 : ℝ) ^ 2) ^ 32 ∧
      ((G.generatedBy : Set (Fin (2 ^ 8) → ZMod 2)).weightDistribution 32 : ℝ) *
          ((1 / 10 : ℝ) ^ 2) ^ 32 ≤
        Polynomial.eval ((1 / 10 : ℝ) ^ 2)
          ((G.generatedBy : Set (Fin (2 ^ 8) → ZMod 2)).weightPolynomial.map
            (Int.castRingHom ℝ)) - 1 ∧
      l1Norm (P.toProbDist - U.toProbDist) ≤ ((2 : ℝ) ^ 59)⁻¹ ∧
      Computability.statisticalDistance P U ≤ ((2 : ℝ) ^ 59)⁻¹ / 2 ∧
      Real.sqrt
          (Polynomial.eval ((1 / 10 : ℝ) ^ 2)
            ((G.generatedBy : Set (Fin (2 ^ 8) → ZMod 2)).weightPolynomial.map
              (Int.castRingHom ℝ)) - 1) <
        Polynomial.eval (1 / 10 : ℝ)
          ((G.generatedBy : Set (Fin (2 ^ 8) → ZMod 2)).weightPolynomial.map
            (Int.castRingHom ℝ)) - 1 := by
  dsimp only
  let G := reedMullerExtractorGenerator 3 8
  have hk38 : (∑ i ∈ Finset.range (3 + 1), Nat.choose 8 i) = 93 := by decide
  have hrank93 : G.rank = 93 := (reedMullerExtractorGenerator_rank 3 8).trans hk38
  have hband := reedMullerExtractorGenerator_l1_bounds (r := 3) (m := 8) (by omega)
    (9 / 20) (by norm_num) (by norm_num) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hband
  have hd_eq : Set.hammingMinDist (G.generatedBy : Set (Fin (2 ^ 8) → ZMod 2)) = 32 := by
    rw [reedMullerExtractorGenerator_hammingMinDist (by omega)]
    norm_num
  have hmin := minDist_term_le_eval_weightPolynomial_sub_one G (by rw [hrank93]; omega)
    (sq_nonneg (1 / 10 : ℝ))
  rw [hd_eq] at hmin
  have hAd8 :
      (8 : ℝ) ≤ ((G.generatedBy : Set (Fin (2 ^ 8) → ZMod 2)).weightDistribution 32 : ℝ) := by
    have h :=
      two_pow_le_weightDistribution_reedMullerExtractorGenerator (r := 3) (m := 8) (by omega)
    norm_num at h
    exact_mod_cast h
  have hAd_mul : (8 : ℝ) * ((1 / 10 : ℝ) ^ 2) ^ 32 ≤
      ((G.generatedBy : Set (Fin (2 ^ 8) → ZMod 2)).weightDistribution 32 : ℝ) *
        ((1 / 10 : ℝ) ^ 2) ^ 32 :=
    mul_le_mul_of_nonneg_right hAd8 (by positivity)
  have hsec := reedMuller_security_of_pow_bound (r := 3) (m := 8) (s := 59) (by omega)
    (9 / 20) (by norm_num) (by norm_num) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hk38]; norm_num)
  dsimp only at hsec
  have hstrict := sqrt_eval_sq_sub_one_lt_eval_sub_one_of_two_le_rank G
    (by rw [hrank93]; omega) (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨hrank93, hband.1, hband.2.1, hAd_mul, hmin, hsec.1, hsec.2, hstrict⟩

end ReedMullerExamples

end Papers.arxiv_2509_26393
