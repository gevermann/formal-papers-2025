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

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2509_26393.FourierDistribution
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Spectral Norm Bounds and Total Variation Security Bounds for Linear TRNG Correctors

This module formalizes the spectral $\ell_\infty$, $\ell_2$, and $\ell_1$ (total variation)
security characterizations and weight-enumerator bounds for linear TRNG correctors $Y = G \cdot X$
over $\mathbb{F}_2$ (`arXiv:2509.26393v2`, `ISITmain.tex`):

1. **Weight-enumerator polynomial bridges**: exact evaluation identities linking
   `Set.weightPolynomial` on `G.generatedBy` to codeword sums $\sum_{c \in C} x^{\mathrm{wt}(c)}$
   and coordinate products $\prod_i a^{c_i}$.
2. **Min-entropy condensing ($\ell_\infty$ norm)**: `linfty_bound` and `linfty_iid`, together with
   the explicit bias-aligned maximizer `extremalBiasInput`.
3. **Rényi extraction ($\ell_2$ distance)**: the repaired general-rank identity `l2_distance`, its
   full-rank specialization `l2_distance_of_rank_eq`, `l2_iid`, and `l2_iid_of_rank_eq`.
4. **Rank deficiency and $\ell_1$ / TV extraction bounds**: `l1_matrixrank`, `l1_upper_bound`,
   `l1_lower_mul_bound`, `l1_bounds`, `l1_lower_weak_bound`, and security/small-$\delta$/GV
   corollaries from the practical and asymptotic remarks.

## Main declarations

* `Papers.«arxiv-2509.26393».extremalBiasInput`,
  `Papers.«arxiv-2509.26393».eval_weightPolynomial_eq_sum_codewords`.
* `Papers.«arxiv-2509.26393».outputDist_indepBernoulli_le`,
  `Papers.«arxiv-2509.26393».outputDist_indepBernoulli_attained`,
  `Papers.«arxiv-2509.26393».linfty_bound`, `Papers.«arxiv-2509.26393».linfty_iid`.
* `Papers.«arxiv-2509.26393».l2_distance`,
  `Papers.«arxiv-2509.26393».l2_distance_of_rank_eq`, `Papers.«arxiv-2509.26393».l2_iid`,
  `Papers.«arxiv-2509.26393».l2_iid_of_rank_eq`.
* `Papers.«arxiv-2509.26393».l1_matrixrank`, `Papers.«arxiv-2509.26393».l1_upper_bound`,
  `Papers.«arxiv-2509.26393».l1_lower_mul_bound`, `Papers.«arxiv-2509.26393».l1_bounds`,
  `Papers.«arxiv-2509.26393».l1_lower_weak_bound`,
  `Papers.«arxiv-2509.26393».security_criterion_of_sqrt_le`,
  `Papers.«arxiv-2509.26393».tendsto_eval_weightPolynomial_sub_one_div_pow`,
  `Papers.«arxiv-2509.26393».tendsto_l1_ratio_lower_nhdsWithin`,
  `Papers.«arxiv-2509.26393».tendsto_l1_ratio_upper_nhdsWithin`,
  `Papers.«arxiv-2509.26393».two_pow_sub_mul_choose_le_one_of_gv`,
  `Papers.«arxiv-2509.26393».weightDistribution_minDist_le_of_binomial_le_gv`,
  `Papers.«arxiv-2509.26393».pow_le_two_pow_neg_iff_div_logb_le`,
  `Papers.«arxiv-2509.26393».pow_nat_le_two_pow_neg_iff_div_logb_le`.

## Source correspondence

Source: `arXiv:2509.26393v2` (`ISITmain.tex`, *Exact Bias of Linear TRNG Correctors: Spectral
Approach*):
- Section 4.2 (Theorem 3, Corollary 2): `extremalBiasInput`,
  `outputDist_indepBernoulli_le`, `outputDist_indepBernoulli_attained`, `linfty_bound`,
  `linfty_iid`.
- Section 4.3 (Theorem 4, Corollary 3): `l2_distance_of_rank_eq`, `l2_iid_of_rank_eq`, and
  their general-rank extensions `l2_distance` and `l2_iid`.
- Section 4.4 (Proposition 5, Theorem 6) and Section 4.5 (`Optimality Discussion`):
  `l1_matrixrank`, `l1_upper_bound`, `l1_lower_mul_bound`, `l1_bounds`, `l1_lower_weak_bound`,
  `security_criterion_of_sqrt_le`, `minDist_term_le_eval_weightPolynomial_sub_one`,
  `tendsto_eval_weightPolynomial_sub_one_div_pow`,
  `tendsto_l1_ratio_lower_nhdsWithin`, `tendsto_l1_ratio_upper_nhdsWithin`,
  `two_pow_sub_mul_choose_le_one_of_gv`, `weightDistribution_minDist_le_of_binomial_le_gv`,
  `pow_le_two_pow_neg_iff_div_logb_le`, `pow_nat_le_two_pow_neg_iff_div_logb_le`.

## Formalization Notes

In `ISITmain.tex` (v2), Section 4.3, Theorem 4, and Corollary 3 explicitly assume `rank(G) = k`,
which `l2_distance_of_rank_eq` and `l2_iid_of_rank_eq` formalize directly. The theorems
`l2_distance` and `l2_iid` generalize these identities to arbitrary-rank matrices $G$,
incorporating the additive offset $2^{-\mathrm{rank}(G)} - 2^{-k}$ when $\mathrm{rank}(G) < k$.
In Theorem 6 (`l1_bounds`), the implicit non-degeneracy hypotheses `0 < k` and `0 < δ` are
made explicit so that the denominator $W_G(\delta) - 1$ is strictly positive
(`l1_lower_mul_bound` avoids division).
-/

public section

namespace Papers.arxiv_2509_26393

open Matrix Filter
open scoped BigOperators ENNReal Topology

private lemma zmod_two_eq_zero_or_one' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma hammingNorm_eq_sum_val {n : ℕ} (c : Fin n → ZMod 2) :
    hammingNorm c = ∑ i : Fin n, (c i).val := by
  rw [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (1 : ZMod 2).val = 1 := by decide
  have h0 : (0 : ZMod 2).val = 0 := by decide
  rcases zmod_two_eq_zero_or_one' (c i) with hc | hc <;> simp [hc, h0, h1]

private lemma prod_pow_val_eq_pow_hammingNorm {n : ℕ} (a : ℝ) (c : Fin n → ZMod 2) :
    ∏ i : Fin n, a ^ (c i).val = a ^ hammingNorm c := by
  rw [hammingNorm_eq_sum_val, Finset.prod_pow_eq_pow_sum]

private lemma prod_pow_val_le_prod_pow_val {n : ℕ} {f g : Fin n → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) (c : Fin n → ZMod 2) :
    ∏ i : Fin n, f i ^ (c i).val ≤ ∏ i : Fin n, g i ^ (c i).val :=
  Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hf i) (c i).val)
    (fun i _ ↦ pow_le_pow_left₀ (hf i) (hfg i) (c i).val)

/-! ### Weight Polynomial Bridges -/

section WeightPolynomialBridges

/-- Evaluation of the real-cast one-variable weight enumerator polynomial `C.weightPolynomial`
equals the finite degree-sum $\sum_{w=0}^n A_w(C) x^w$. -/
lemma eval_weightPolynomial_eq_sum_range {n : ℕ} (C : Set (Fin n → ZMod 2)) (x : ℝ) :
    Polynomial.eval x (C.weightPolynomial.map (Int.castRingHom ℝ)) =
      ∑ w ∈ Finset.range (n + 1), (C.weightDistribution w : ℝ) * x ^ w := by
  rw [Set.weightPolynomial_def, Polynomial.map_sum, Polynomial.eval_finsetSum]
  simp only [Fintype.card_fin, Polynomial.map_monomial, eq_intCast,
    Int.cast_natCast, Polynomial.eval_monomial]

/-- Evaluation of the real-cast weight enumerator polynomial `C.weightPolynomial` equals the sum
of $x^{\mathrm{wt}(c)}$ over all codewords $c \in C$. -/
lemma eval_weightPolynomial_eq_sum_codewords {n : ℕ} (C : Set (Fin n → ZMod 2)) (x : ℝ) :
    Polynomial.eval x (C.weightPolynomial.map (Int.castRingHom ℝ)) =
      ∑ c ∈ (Set.toFinite C).toFinset, x ^ hammingNorm c := by
  classical
  have hfin := Set.toFinite C
  rw [eval_weightPolynomial_eq_sum_range]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := hammingNorm)
    (t := Finset.range (n + 1)) fun c _ ↦ by
      simpa using Finset.mem_range_succ_iff.mpr (hammingNorm_le_card_fintype (x := c))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcongr : ∑ c ∈ hfin.toFinset with hammingNorm c = w, x ^ hammingNorm c =
      ∑ _c ∈ hfin.toFinset with hammingNorm _c = w, x ^ w :=
    Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← Set.weightDistribution_eq_card_filter hfin w]

/-- If $0 \in C$, subtracting `1` removes the weight-zero codeword from the codeword sum of
`C.weightPolynomial`. -/
lemma eval_weightPolynomial_sub_one_eq_sum_erase {n : ℕ} {C : Set (Fin n → ZMod 2)} (h0 : 0 ∈ C)
    (x : ℝ) :
    Polynomial.eval x (C.weightPolynomial.map (Int.castRingHom ℝ)) - 1 =
      ∑ c ∈ (Set.toFinite C).toFinset.erase 0, x ^ hammingNorm c := by
  classical
  have hfin := Set.toFinite C
  have h0fin : (0 : Fin n → ZMod 2) ∈ hfin.toFinset := hfin.mem_toFinset.mpr h0
  rw [eval_weightPolynomial_eq_sum_codewords, ← Finset.add_sum_erase _ _ h0fin, hammingNorm_zero,
    pow_zero]
  ring

/-- For $0 \in C$ and $0 \le x$, $1 \le W_C(x)$. -/
lemma one_le_eval_weightPolynomial {n : ℕ} {C : Set (Fin n → ZMod 2)} (h0 : 0 ∈ C)
    {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ Polynomial.eval x (C.weightPolynomial.map (Int.castRingHom ℝ)) := by
  have hsub : 0 ≤ Polynomial.eval x (C.weightPolynomial.map (Int.castRingHom ℝ)) - 1 := by
    rw [eval_weightPolynomial_sub_one_eq_sum_erase h0]
    exact Finset.sum_nonneg fun c _ ↦ pow_nonneg hx _
  linarith

/-- For $0 \in C$ and $0 \le x$, $0 < W_C(x)$. -/
lemma eval_weightPolynomial_pos {n : ℕ} {C : Set (Fin n → ZMod 2)} (h0 : 0 ∈ C)
    {x : ℝ} (hx : 0 ≤ x) :
    0 < Polynomial.eval x (C.weightPolynomial.map (Int.castRingHom ℝ)) :=
  lt_of_lt_of_le zero_lt_one (one_le_eval_weightPolynomial h0 hx)

/-- Monotonicity of `W_C` on $[0, \infty)$. -/
lemma eval_weightPolynomial_mono {n : ℕ} (C : Set (Fin n → ZMod 2)) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    Polynomial.eval x (C.weightPolynomial.map (Int.castRingHom ℝ)) ≤
      Polynomial.eval y (C.weightPolynomial.map (Int.castRingHom ℝ)) := by
  rw [eval_weightPolynomial_eq_sum_codewords, eval_weightPolynomial_eq_sum_codewords]
  exact Finset.sum_le_sum fun c _ ↦ pow_le_pow_left₀ hx hxy _

/-- For a nontrivial linear code generated by a matrix `G` of positive rank and `0 < x`,
`0 < W_G(x) - 1`. -/
lemma eval_weightPolynomial_sub_one_pos_of_rank_pos {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : 0 < G.rank) {x : ℝ} (hx : 0 < x) :
    0 < Polynomial.eval x
      ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1 := by
  classical
  have h0 : (0 : Fin n → ZMod 2) ∈ (G.generatedBy : Set (Fin n → ZMod 2)) :=
    G.generatedBy.zero_mem
  rw [eval_weightPolynomial_sub_one_eq_sum_erase h0]
  have hfin := Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))
  have hbot : G.generatedBy ≠ ⊥ := by
    intro h
    have hdim := Matrix.finrank_generatedBy G
    rw [h, finrank_bot] at hdim
    omega
  have hadd : G.generatedBy.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hbot (Submodule.toAddSubgroup_injective h)
  obtain ⟨c, hc, hc0⟩ := G.generatedBy.toAddSubgroup.bot_or_exists_ne_zero.resolve_left hadd
  have hc_mem : c ∈ hfin.toFinset.erase 0 := Finset.mem_erase.mpr ⟨hc0, hfin.mem_toFinset.mpr hc⟩
  exact Finset.sum_pos' (fun d _ ↦ pow_nonneg hx.le _) ⟨c, hc_mem, pow_pos hx _⟩

end WeightPolynomialBridges

/-! ### Min-Entropy Condensing ($\ell_\infty$ Norm) -/

section LinftyBounds

/-- Canonical bias-aligned input vector $x^*$ with coordinates
$x^*_i = \mathbf{1}_{\delta_i < 0}$, achieving the maximum output probability in
`thm:linfty_bound`. -/
noncomputable def extremalBiasInput {n : ℕ} (δ : Fin n → ℝ) (i : Fin n) : ZMod 2 :=
  if δ i < 0 then 1 else 0

/-- Definitional unfolding of `extremalBiasInput`. -/
lemma extremalBiasInput_def {n : ℕ} (δ : Fin n → ℝ) (i : Fin n) :
    extremalBiasInput δ i = if δ i < 0 then 1 else 0 := by rfl

@[simp, grind =]
lemma extremalBiasInput_apply {n : ℕ} (δ : Fin n → ℝ) (i : Fin n) :
    extremalBiasInput δ i = if δ i < 0 then 1 else 0 := by rfl

private lemma bitSign_extremalBiasInput_mul {n : ℕ} (δ : Fin n → ℝ) (i : Fin n) :
    bitSign (extremalBiasInput δ i) * δ i = |δ i| := by
  rw [extremalBiasInput_apply]
  split_ifs with h
  · rw [bitSign_one, abs_of_neg h]
    ring
  · rw [bitSign_zero, abs_of_nonneg (not_lt.mp h), one_mul]

/-- Pointwise $\ell_\infty$ upper bound for independent Bernoulli inputs
$X_i \sim \mathrm{Bern}(p_i)$ with biases $\delta_i = 1 - 2p_i$. -/
theorem outputDist_indepBernoulli_le {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (y : Fin k → ZMod 2) :
    (outputDist G (indepBernoulliPMF p hp0 hp1) y).toReal ≤
      ((2 : ℝ) ^ G.rank)⁻¹ *
        ∑ c ∈ (Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))).toFinset,
          ∏ i : Fin n, |1 - 2 * p i| ^ (c i).val := by
  classical
  have hnonneg : 0 ≤ ((2 : ℝ) ^ G.rank)⁻¹ *
      ∑ c ∈ (Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))).toFinset,
        ∏ i : Fin n, |1 - 2 * p i| ^ (c i).val :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ ↦ Finset.prod_nonneg fun i _ ↦
      pow_nonneg (abs_nonneg _) _)
  by_cases hy : y ∈ Set.range (correctorMap G)
  · obtain ⟨x, rfl⟩ := hy
    rw [correctorMap_apply, dist_iid]
    have hpow :
        ∑ S : Finset (Fin k),
            ∏ i : Fin n, (bitSign (x i) * (1 - 2 * p i)) ^ (rowCombo G S i).val ≤
          ∑ S : Finset (Fin k), ∏ i : Fin n, |1 - 2 * p i| ^ (rowCombo G S i).val := by
      refine Finset.sum_le_sum fun S _ ↦ ?_
      refine (le_abs_self _).trans_eq ?_
      rw [Finset.abs_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [abs_pow, abs_mul, abs_bitSign, one_mul]
    have hmul :
        ((2 : ℝ) ^ k)⁻¹ *
            ∑ S : Finset (Fin k),
              ∏ i : Fin n, (bitSign (x i) * (1 - 2 * p i)) ^ (rowCombo G S i).val ≤
          ((2 : ℝ) ^ k)⁻¹ *
            ∑ S : Finset (Fin k), ∏ i : Fin n, |1 - 2 * p i| ^ (rowCombo G S i).val :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    refine hmul.trans_eq ?_
    rw [sum_powerset_eq_two_pow_sub_rank_mul_sum_generatedBy G
      (fun c ↦ ∏ i : Fin n, |1 - 2 * p i| ^ (c i).val)]
    have hrank : G.rank ≤ k := by simpa using Matrix.rank_le_card_height G
    have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - G.rank) * (2 : ℝ) ^ G.rank := by
      rw [← pow_add, Nat.sub_add_cancel hrank]
    rw [hsplit]
    have h1 : (2 : ℝ) ^ (k - G.rank) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ G.rank ≠ 0 := by positivity
    field_simp [h1, h2]
  · rw [outputDist_apply_eq_zero_of_notMem_range G _ hy]
    exact hnonneg

/-- Attainment of the $\ell_\infty$ formula for any input $x \in \mathbb{F}_2^n$ matching the
sign of $\delta_i = 1 - 2p_i$ wherever $\delta_i \neq 0$ (and arbitrary where $\delta_i = 0$). -/
theorem outputDist_indepBernoulli_attained {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (x : Fin n → ZMod 2)
    (hx_pos : ∀ i, 0 < 1 - 2 * p i → x i = 0)
    (hx_neg : ∀ i, 1 - 2 * p i < 0 → x i = 1) :
    (outputDist G (indepBernoulliPMF p hp0 hp1) (G *ᵥ x)).toReal =
      ((2 : ℝ) ^ G.rank)⁻¹ *
        ∑ c ∈ (Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))).toFinset,
          ∏ i : Fin n, |1 - 2 * p i| ^ (c i).val := by
  rw [dist_iid]
  have hterms : ∀ S : Finset (Fin k),
      (∏ i : Fin n, (bitSign (x i) * (1 - 2 * p i)) ^ (rowCombo G S i).val) =
        ∏ i : Fin n, |1 - 2 * p i| ^ (rowCombo G S i).val := by
    intro S
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    rcases lt_trichotomy (1 - 2 * p i) 0 with hneg | hzero | hpos
    · rw [hx_neg i hneg, bitSign_one, abs_of_neg hneg]
      ring
    · rw [hzero, mul_zero, abs_zero]
    · rw [hx_pos i hpos, bitSign_zero, one_mul, abs_of_pos hpos]
  simp_rw [hterms]
  rw [sum_powerset_eq_two_pow_sub_rank_mul_sum_generatedBy G
    (fun c ↦ ∏ i : Fin n, |1 - 2 * p i| ^ (c i).val)]
  have hrank : G.rank ≤ k := by simpa using Matrix.rank_le_card_height G
  have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - G.rank) * (2 : ℝ) ^ G.rank := by
    rw [← pow_add, Nat.sub_add_cancel hrank]
  rw [hsplit]
  have h1 : (2 : ℝ) ^ (k - G.rank) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ G.rank ≠ 0 := by positivity
  field_simp [h1, h2]

/-- **Exact $\ell_\infty$ discrepancy bound**: for independent $X_i \sim \mathrm{Bern}(p_i)$ with
$\delta_i = 1 - 2p_i$ and $Y = G X$,
$\|\mathbf{P}_Y\|_\infty = 2^{-\mathrm{rank}(G)} \sum_{c \in \mathrm{rowspan}(G)} \prod_i
|\delta_i|^{c_i}$, achieved at $y = G x^*$ with $x^* = \mathrm{extremalBiasInput}\,\delta$. -/
theorem linfty_bound {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    CommunicationComplexity.linfNorm (outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist =
        ((2 : ℝ) ^ G.rank)⁻¹ *
          ∑ c ∈ (Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))).toFinset,
            ∏ i : Fin n, |1 - 2 * p i| ^ (c i).val ∧
      IsGreatest
        (Set.range fun y ↦ (outputDist G (indepBernoulliPMF p hp0 hp1) y).toReal)
        (outputDist G (indepBernoulliPMF p hp0 hp1)
          (G *ᵥ extremalBiasInput (fun i ↦ 1 - 2 * p i))).toReal := by
  set M := ((2 : ℝ) ^ G.rank)⁻¹ *
    ∑ c ∈ (Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))).toFinset,
      ∏ i : Fin n, |1 - 2 * p i| ^ (c i).val
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ ↦ Finset.prod_nonneg fun i _ ↦
      pow_nonneg (abs_nonneg _) _)
  have hatt :
      (outputDist G (indepBernoulliPMF p hp0 hp1)
        (G *ᵥ extremalBiasInput (fun i ↦ 1 - 2 * p i))).toReal = M :=
    outputDist_indepBernoulli_attained G p hp0 hp1
      (extremalBiasInput (fun i ↦ 1 - 2 * p i))
      (fun i hi ↦ by simp [extremalBiasInput_apply, not_lt.mpr hi.le])
      (fun i hi ↦ by simp [extremalBiasInput_apply, hi])
  have hlinf :
      CommunicationComplexity.linfNorm (outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist =
        M := by
    refine le_antisymm ?_ ?_
    · rw [CommunicationComplexity.linfNorm_le_iff hM_nonneg]
      intro y
      rw [PMF.toProbDist_apply, abs_of_nonneg ENNReal.toReal_nonneg]
      exact outputDist_indepBernoulli_le G p hp0 hp1 y
    · rw [← hatt]
      exact (le_abs_self _).trans
        (CommunicationComplexity.abs_le_linfNorm
          (outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist
          (G *ᵥ extremalBiasInput (fun i ↦ 1 - 2 * p i)))
  refine ⟨hlinf, ?_, ?_⟩
  · exact ⟨G *ᵥ extremalBiasInput (fun i ↦ 1 - 2 * p i), rfl⟩
  · rintro _ ⟨y, rfl⟩
    rw [hatt]
    exact outputDist_indepBernoulli_le G p hp0 hp1 y

/-- Weight-enumerator upper bound on the $\ell_\infty$ norm when
$|\mathrm{bias}(X_i)| \le \delta$. -/
theorem linfty_indepBernoulli_le {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {δ : ℝ} (hδ : ∀ i, |1 - 2 * p i| ≤ δ) :
    CommunicationComplexity.linfNorm (outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist ≤
      ((2 : ℝ) ^ G.rank)⁻¹ *
        Polynomial.eval δ
          ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) := by
  rw [(linfty_bound G p hp0 hp1).1, eval_weightPolynomial_eq_sum_codewords]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [← prod_pow_val_eq_pow_hammingNorm δ c]
  exact prod_pow_val_le_prod_pow_val (fun _ ↦ abs_nonneg _) hδ c

/-- Exact weight-enumerator $\ell_\infty$ norm when every coin has
$|\mathrm{bias}(X_i)| = \delta$. -/
theorem linfty_eq_of_abs_bias_eq {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {δ : ℝ} (hδ : ∀ i, |1 - 2 * p i| = δ) :
    CommunicationComplexity.linfNorm (outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist =
      ((2 : ℝ) ^ G.rank)⁻¹ *
        Polynomial.eval δ
          ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) := by
  rw [(linfty_bound G p hp0 hp1).1, eval_weightPolynomial_eq_sum_codewords]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← prod_pow_val_eq_pow_hammingNorm δ c]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hδ i]

/-- **Maximum $\ell_\infty$ norm over bounded-bias independent coins**: for $0 \le \delta \le 1$,
$\max_{|\mathrm{bias}(X_i)| \le \delta} \|\mathbf{P}_Y\|_\infty = 2^{-\mathrm{rank}(G)}
W_G(\delta)$, achieved by i.i.d. coins with $|\mathrm{bias}(X_i)| = \delta$. -/
theorem linfty_iid {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsGreatest
        {r : ℝ | ∃ (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1),
          (∀ i, |1 - 2 * p i| ≤ δ) ∧
          r = CommunicationComplexity.linfNorm
            (outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist}
        (((2 : ℝ) ^ G.rank)⁻¹ *
          Polynomial.eval δ
            ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ))) ∧
      CommunicationComplexity.linfNorm
        (outputDist G (iidBernoulliPMF n ((1 - δ) / 2)
          (by linarith) (by linarith))).toProbDist =
        ((2 : ℝ) ^ G.rank)⁻¹ *
          Polynomial.eval δ
            ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map
              (Int.castRingHom ℝ)) := by
  have hq0 : 0 ≤ (1 - δ) / 2 := by linarith
  have hq1 : (1 - δ) / 2 ≤ 1 := by linarith
  have hbias : ∀ i : Fin n, |1 - 2 * ((1 - δ) / 2)| = δ := fun _ ↦ by
    rw [show 1 - 2 * ((1 - δ) / 2) = δ by ring, abs_of_nonneg hδ0]
  have hiid :
      CommunicationComplexity.linfNorm
          (outputDist G (iidBernoulliPMF n ((1 - δ) / 2) hq0 hq1)).toProbDist =
        ((2 : ℝ) ^ G.rank)⁻¹ *
          Polynomial.eval δ
            ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) := by
    rw [iidBernoulliPMF_def]
    exact linfty_eq_of_abs_bias_eq G (fun _ ↦ (1 - δ) / 2) (fun _ ↦ hq0) (fun _ ↦ hq1) hbias
  refine ⟨⟨⟨fun _ ↦ (1 - δ) / 2, fun _ ↦ hq0, fun _ ↦ hq1,
      fun i ↦ (hbias i).le, by simpa [iidBernoulliPMF_def] using hiid.symm⟩, ?_⟩, hiid⟩
  rintro _ ⟨p, hp0, hp1, hbound, rfl⟩
  exact linfty_indepBernoulli_le G p hp0 hp1 hbound

end LinftyBounds

/-! ### Rényi Entropy Extraction ($\ell_2$ Distance) -/

section L2Bounds

private lemma sum_prod_sq_pow_val {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (δ : Fin n → ℝ) :
    (∑ S : Finset (Fin k), ∏ i : Fin n, (δ i ^ 2) ^ (rowCombo G S i).val) =
      (2 : ℝ) ^ (k - G.rank) *
        ∑ c ∈ (Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))).toFinset,
          ∏ i : Fin n, (δ i ^ 2) ^ (c i).val :=
  sum_powerset_eq_two_pow_sub_rank_mul_sum_generatedBy G
    (fun c ↦ ∏ i : Fin n, (δ i ^ 2) ^ (c i).val)

/-- **Repaired exact $\ell_2$ distance identity**: for independent $X_i \sim \mathrm{Bern}(p_i)$
with biases $\delta_i = 1 - 2p_i$ and $Y = G X$,
$\|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_2^2 = 2^{-\mathrm{rank}(G)} \sum_{c \in \mathrm{rowspan}(G)}
\prod_i (\delta_i^2)^{c_i} - 2^{-k} = (2^{-\mathrm{rank}(G)} - 2^{-k}) + 2^{-\mathrm{rank}(G)}
\sum_{c \in \mathrm{rowspan}(G) \setminus \{0\}} \prod_i (\delta_i^2)^{c_i}$. -/
theorem l2_distance {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    l2NormSq ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) =
      ((2 : ℝ) ^ G.rank)⁻¹ *
          (∑ c ∈ (Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))).toFinset,
            ∏ i : Fin n, ((1 - 2 * p i) ^ 2) ^ (c i).val) -
        ((2 : ℝ) ^ k)⁻¹ := by
  classical
  rw [distance_isometry]
  have hfc : ∀ S : Finset (Fin k),
      (bitsFourierCoeff (outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist S) ^ 2 =
        (((2 : ℝ) ^ k)⁻¹) ^ 2 * ∏ i : Fin n, ((1 - 2 * p i) ^ 2) ^ (rowCombo G S i).val := by
    intro S
    rw [bitsFourierCoeff_outputDist_indepBernoulli, mul_pow, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact pow_right_comm (1 - 2 * p i) (rowCombo G S i).val 2
  have hsplit :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S ≠ ∅),
          (bitsFourierCoeff (outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist S) ^ 2 =
        (∑ S : Finset (Fin k),
            (bitsFourierCoeff (outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist S) ^ 2) -
          (bitsFourierCoeff (outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist ∅) ^ 2 := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun S : Finset (Fin k) ↦
        (bitsFourierCoeff (outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist S) ^ 2)
      (Finset.mem_univ (∅ : Finset (Fin k)))
    have hfilt : Finset.univ.erase (∅ : Finset (Fin k)) =
        Finset.univ.filter (fun S : Finset (Fin k) ↦ S ≠ ∅) := by
      ext S
      simp [Finset.mem_erase]
    rw [hfilt] at hadd
    linarith
  rw [hsplit, bitsFourierCoeff_probDist_empty]
  simp_rw [hfc]
  rw [← Finset.mul_sum, sum_prod_sq_pow_val]
  have hrank : G.rank ≤ k := by simpa using Matrix.rank_le_card_height G
  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - G.rank) * (2 : ℝ) ^ G.rank := by
    rw [← pow_add, Nat.sub_add_cancel hrank]
  have h1 : (2 : ℝ) ^ (k - G.rank) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ G.rank ≠ 0 := by positivity
  have hk : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [hpow]
  field_simp [hk, h1, h2]

/-- Equivalent form of `l2_distance` separating the zero codeword as
$(2^{-\mathrm{rank}(G)} - 2^{-k}) + 2^{-\mathrm{rank}(G)} \sum_{c \neq 0}
\prod_i (\delta_i^2)^{c_i}$. -/
theorem l2_distance_eq_offset_add_nonzero {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    l2NormSq ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) =
      (((2 : ℝ) ^ G.rank)⁻¹ - ((2 : ℝ) ^ k)⁻¹) +
        ((2 : ℝ) ^ G.rank)⁻¹ *
          ∑ c ∈ (Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))).toFinset.erase 0,
            ∏ i : Fin n, ((1 - 2 * p i) ^ 2) ^ (c i).val := by
  classical
  rw [l2_distance]
  have hfin := Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))
  have h0 : (0 : Fin n → ZMod 2) ∈ hfin.toFinset := hfin.mem_toFinset.mpr G.generatedBy.zero_mem
  rw [← Finset.add_sum_erase _ _ h0]
  have hzero : ∏ i : Fin n, ((1 - 2 * p i) ^ 2) ^ ((0 : Fin n → ZMod 2) i).val = 1 := by
    simp
  rw [hzero]
  ring

/-- **Full-rank $\ell_2$ distance identity**: when `G.rank = k`,
$\|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_2^2 = 2^{-k} \sum_{c \in \mathrm{rowspan}(G) \setminus \{0\}}
\prod_i (\delta_i^2)^{c_i}$. -/
theorem l2_distance_of_rank_eq {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hr : G.rank = k) (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    l2NormSq ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) =
      ((2 : ℝ) ^ k)⁻¹ *
        ∑ c ∈ (Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))).toFinset.erase 0,
          ∏ i : Fin n, ((1 - 2 * p i) ^ 2) ^ (c i).val := by
  rw [l2_distance_eq_offset_add_nonzero, hr, sub_self, zero_add]

/-- Weight-enumerator upper bound on the $\ell_2$ distance when
$|\mathrm{bias}(X_i)| \le \delta$. -/
theorem l2_indepBernoulli_le {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {δ : ℝ} (hδ : ∀ i, |1 - 2 * p i| ≤ δ) :
    l2Norm ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) ≤
      Real.sqrt
        (((2 : ℝ) ^ G.rank)⁻¹ *
          Polynomial.eval (δ ^ 2)
            ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
          ((2 : ℝ) ^ k)⁻¹) := by
  rw [l2Norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [l2_distance, eval_weightPolynomial_eq_sum_codewords]
  refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [← prod_pow_val_eq_pow_hammingNorm (δ ^ 2) c]
  refine prod_pow_val_le_prod_pow_val (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) c
  rw [← sq_abs (1 - 2 * p i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hδ i) 2

/-- Exact weight-enumerator $\ell_2$ distance when every coin has
$|\mathrm{bias}(X_i)| = \delta$. -/
theorem l2_eq_of_abs_bias_eq {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {δ : ℝ} (hδ : ∀ i, |1 - 2 * p i| = δ) :
    l2Norm ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) =
      Real.sqrt
        (((2 : ℝ) ^ G.rank)⁻¹ *
          Polynomial.eval (δ ^ 2)
            ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
          ((2 : ℝ) ^ k)⁻¹) := by
  rw [l2Norm_def, l2_distance, eval_weightPolynomial_eq_sum_codewords]
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← prod_pow_val_eq_pow_hammingNorm (δ ^ 2) c]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← sq_abs (1 - 2 * p i), hδ i]

/-- **Repaired maximum $\ell_2$ distance over bounded-bias independent coins**: for
$0 \le \delta \le 1$, $\max_{|\mathrm{bias}(X_i)| \le \delta} \|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_2
= \sqrt{2^{-\mathrm{rank}(G)} W_G(\delta^2) - 2^{-k}}$, achieved by i.i.d. coins with
$|\mathrm{bias}(X_i)| = \delta$. -/
theorem l2_iid {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsGreatest
        {r : ℝ | ∃ (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1),
          (∀ i, |1 - 2 * p i| ≤ δ) ∧
          r = l2Norm ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
            (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist)}
        (Real.sqrt
          (((2 : ℝ) ^ G.rank)⁻¹ *
            Polynomial.eval (δ ^ 2)
              ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
            ((2 : ℝ) ^ k)⁻¹)) ∧
      l2Norm ((outputDist G (iidBernoulliPMF n ((1 - δ) / 2)
          (by linarith) (by linarith))).toProbDist -
          (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) =
        Real.sqrt
          (((2 : ℝ) ^ G.rank)⁻¹ *
            Polynomial.eval (δ ^ 2)
              ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
            ((2 : ℝ) ^ k)⁻¹) := by
  have hq0 : 0 ≤ (1 - δ) / 2 := by linarith
  have hq1 : (1 - δ) / 2 ≤ 1 := by linarith
  have hbias : ∀ i : Fin n, |1 - 2 * ((1 - δ) / 2)| = δ := fun _ ↦ by
    rw [show 1 - 2 * ((1 - δ) / 2) = δ by ring, abs_of_nonneg hδ0]
  have hiid :
      l2Norm ((outputDist G (iidBernoulliPMF n ((1 - δ) / 2) hq0 hq1)).toProbDist -
          (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) =
        Real.sqrt
          (((2 : ℝ) ^ G.rank)⁻¹ *
            Polynomial.eval (δ ^ 2)
              ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
            ((2 : ℝ) ^ k)⁻¹) := by
    rw [iidBernoulliPMF_def]
    exact l2_eq_of_abs_bias_eq G (fun _ ↦ (1 - δ) / 2) (fun _ ↦ hq0) (fun _ ↦ hq1) hbias
  refine ⟨⟨⟨fun _ ↦ (1 - δ) / 2, fun _ ↦ hq0, fun _ ↦ hq1,
      fun i ↦ (hbias i).le, by simpa [iidBernoulliPMF_def] using hiid.symm⟩, ?_⟩, hiid⟩
  rintro _ ⟨p, hp0, hp1, hbound, rfl⟩
  exact l2_indepBernoulli_le G p hp0 hp1 hbound

/-- **Full-rank maximum $\ell_2$ distance corollary**: when `G.rank = k` and $0 \le \delta \le 1$,
$\max_{|\mathrm{bias}(X_i)| \le \delta} \|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_2
= \sqrt{2^{-k}(W_G(\delta^2) - 1)}$. -/
theorem l2_iid_of_rank_eq {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : G.rank = k)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsGreatest
        {r : ℝ | ∃ (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1),
          (∀ i, |1 - 2 * p i| ≤ δ) ∧
          r = l2Norm ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
            (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist)}
        (Real.sqrt
          (((2 : ℝ) ^ k)⁻¹ *
            (Polynomial.eval (δ ^ 2)
              ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
              1))) ∧
      l2Norm ((outputDist G (iidBernoulliPMF n ((1 - δ) / 2)
          (by linarith) (by linarith))).toProbDist -
          (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) =
        Real.sqrt
          (((2 : ℝ) ^ k)⁻¹ *
            (Polynomial.eval (δ ^ 2)
              ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
              1)) := by
  have h := l2_iid G hδ0 hδ1
  rw [hr, show ∀ w : ℝ, ((2 : ℝ) ^ k)⁻¹ * w - ((2 : ℝ) ^ k)⁻¹ =
    ((2 : ℝ) ^ k)⁻¹ * (w - 1) from fun w ↦ by ring] at h
  exact h

end L2Bounds

/-! ### Rank-Deficiency Obstruction and $\ell_1$ / Total Variation Bounds -/

section L1AndTVBounds

private lemma exists_ne_empty_rowCombo_eq_zero_of_rank_lt {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : G.rank < k) :
    ∃ S : Finset (Fin k), S ≠ ∅ ∧ rowCombo G S = 0 := by
  classical
  have hdim := LinearMap.finrank_range_add_finrank_ker G.vecMulLinear
  rw [← Matrix.generatedBy_def, Matrix.finrank_generatedBy G,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker G.vecMulLinear) := by omega
  have hker_ne : LinearMap.ker G.vecMulLinear ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  have hker_add : (LinearMap.ker G.vecMulLinear).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hker_ne (Submodule.toAddSubgroup_injective h)
  obtain ⟨v, hv, hv0⟩ :=
    (LinearMap.ker G.vecMulLinear).toAddSubgroup.bot_or_exists_ne_zero.resolve_left hker_add
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ v i ≠ 0
  have hSne : S ≠ ∅ := by
    intro hS
    apply hv0
    ext i
    have hi : i ∉ S := by rw [hS]; simp
    simpa [S] using hi
  refine ⟨S, hSne, ?_⟩
  rw [rowCombo_def]
  have hv_mem : v ∈ LinearMap.ker G.vecMulLinear := hv
  have hv_mul : v ᵥ* G = 0 := by
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hv_mem
    exact hv_mem
  rw [← hv_mul, Matrix.vecMul_eq_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ v i ≠ 0)]
  have h1 : ∑ i ∈ S, v i • G.row i = ∑ i ∈ S, G.row i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hvi : v i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hvi1 : v i = 1 := (zmod_two_eq_zero_or_one' (v i)).resolve_left hvi
    rw [hvi1, one_smul]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ v i ≠ 0), v i • G.row i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hvi : v i = 0 := by simpa using (Finset.mem_filter.mp hi).2
    rw [hvi, zero_smul]
  change ∑ i ∈ S, G.row i =
    ∑ i ∈ S, v i • G.row i + ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ v i ≠ 0), v i • G.row i
  rw [h1, h2, add_zero]

private lemma sum_univ_parityChar_eq_zero {k : ℕ} {S : Finset (Fin k)} (hS : S ≠ ∅) :
    ∑ y : Fin k → ZMod 2, parityChar S y = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  let flip : (Fin k → ZMod 2) ≃ (Fin k → ZMod 2) :=
    { toFun := fun y ↦ Function.update y i₀ (y i₀ + 1)
      invFun := fun y ↦ Function.update y i₀ (y i₀ + 1)
      left_inv := fun y ↦ by
        ext j
        by_cases hj : j = i₀
        · subst hj
          have h2 : (1 + 1 : ZMod 2) = 0 := by decide
          simp [add_assoc, h2]
        · simp [hj]
      right_inv := fun y ↦ by
        ext j
        by_cases hj : j = i₀
        · subst hj
          have h2 : (1 + 1 : ZMod 2) = 0 := by decide
          simp [add_assoc, h2]
        · simp [hj] }
  have hneg : ∀ y : Fin k → ZMod 2, parityChar S (flip y) = -parityChar S y := fun y ↦ by
    simp only [parityChar_def]
    rw [← Finset.mul_prod_erase S _ hi₀, ← Finset.mul_prod_erase S _ hi₀]
    have hrest : ∏ j ∈ S.erase i₀, bitSign (flip y j) = ∏ j ∈ S.erase i₀, bitSign (y j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp [flip, hne]
    have hhead : bitSign (flip y i₀) = -bitSign (y i₀) := by
      simp [flip, bitSign_add, bitSign_one]
    rw [hrest, hhead]
    ring
  have hcomp := Equiv.sum_comp flip (fun y ↦ parityChar S y)
  simp_rw [hneg, Finset.sum_neg_distrib] at hcomp
  linarith

/-- **Rank-deficiency obstruction (`\label{thm:l1_matrixrank}`)**: if `G.rank < k`, then for any
input distribution `P` on $\mathbb{F}_2^n$, the output $Y = G X$ has
$\|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_1 \ge 1$ and
$\|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_{TV} \ge 1/2$ (across all three total-variation notions). -/
theorem l1_matrixrank {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : G.rank < k)
    (P : PMF (Fin n → ZMod 2)) :
    1 ≤ l1Norm ((outputDist G P).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) ∧
      (1 / 2 : ℝ) ≤ ProbabilityTheory.finTvDist (outputDist G P).toProbDist
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist ∧
      (1 / 2 : ℝ) ≤ Computability.statisticalDistance (outputDist G P)
        (PMF.uniformFintype (Fin k → ZMod 2)) ∧
      1 ≤ MeasureTheory.tvDist (outputDist G P).toMeasure
        (PMF.uniformFintype (Fin k → ZMod 2)).toMeasure := by
  obtain ⟨S, hSne, hS0⟩ := exists_ne_empty_rowCombo_eq_zero_of_rank_lt G hr
  have hexp_out : ∑ y : Fin k → ZMod 2, (outputDist G P y).toReal * parityChar S y = 1 := by
    have hfc := bitsFourierCoeff_outputDist G P S
    rw [bitsFourierCoeff_def, hS0] at hfc
    simp_rw [PMF.toProbDist_apply] at hfc
    have hk : ((2 : ℝ) ^ k)⁻¹ ≠ 0 := by positivity
    simp only [zero_dotProduct, bitSign_zero, pmfExpect_const, mul_one] at hfc
    exact mul_left_cancel₀ hk (hfc.trans (mul_one _).symm)
  have hexp_unif :
      ∑ y : Fin k → ZMod 2, (PMF.uniformFintype (Fin k →
        ZMod 2) y).toReal * parityChar S y = 0 := by
    simp_rw [toReal_uniformFintype_bits_apply, ← Finset.mul_sum, sum_univ_parityChar_eq_zero hSne,
      mul_zero]
  have hl1 :
      1 ≤ l1Norm ((outputDist G P).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) := by
    calc (1 : ℝ) = |(∑ y : Fin k → ZMod 2, (outputDist G P y).toReal * parityChar S y) -
          (∑ y : Fin k → ZMod 2,
            (PMF.uniformFintype (Fin k → ZMod 2) y).toReal * parityChar S y)| := by
          rw [hexp_out, hexp_unif, sub_zero, abs_one]
      _ = |∑ y : Fin k → ZMod 2,
          ((outputDist G P y).toReal - (PMF.uniformFintype (Fin k → ZMod 2) y).toReal) *
          parityChar S y| := by
          congr 1
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ ≤ ∑ y : Fin k → ZMod 2,
          |((outputDist G P y).toReal - (PMF.uniformFintype (Fin k → ZMod 2) y).toReal) *
          parityChar S y| := Finset.abs_sum_le_sum_abs _ _
      _ = l1Norm ((outputDist G P).toProbDist -
          (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) := by
          rw [l1Norm_def]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hpar : |parityChar S y| = 1 := by
            rw [parityChar_def, Finset.abs_prod]
            exact Finset.prod_eq_one fun i _ ↦ abs_bitSign _
          rw [abs_mul, hpar, mul_one]
          rfl
  have hfin : (1 / 2 : ℝ) ≤ ProbabilityTheory.finTvDist (outputDist G P).toProbDist
      (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist := by
    linarith [l1Norm_sub_eq_two_mul_finTvDist (outputDist G P).toProbDist
      (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist]
  have hstat : (1 / 2 : ℝ) ≤ Computability.statisticalDistance (outputDist G P)
      (PMF.uniformFintype (Fin k → ZMod 2)) := by
    linarith [l1Norm_sub_eq_two_mul_statisticalDistance (outputDist G P)
      (PMF.uniformFintype (Fin k → ZMod 2))]
  have htv : 1 ≤ MeasureTheory.tvDist (outputDist G P).toMeasure
      (PMF.uniformFintype (Fin k → ZMod 2)).toMeasure := by
    rw [← l1Norm_sub_eq_tvDist]
    exact hl1
  exact ⟨hl1, hfin, hstat, htv⟩

private lemma surjective_mulVecLin_of_rank_eq {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hr : G.rank = k) :
    Function.Surjective (G *ᵥ · : (Fin n → ZMod 2) → (Fin k → ZMod 2)) := by
  have hrange : LinearMap.range G.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank, hr, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  intro y
  exact LinearMap.mem_range.mp (hrange ▸ Submodule.mem_top)

private lemma linfty_sub_uniform_le_of_rank_eq {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : G.rank = k)
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ i, |1 - 2 * p i| ≤ δ) :
    CommunicationComplexity.linfNorm
        ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
          (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) ≤
      ((2 : ℝ) ^ k)⁻¹ *
        (Polynomial.eval δ
          ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
          1) := by
  classical
  have hsurj := surjective_mulVecLin_of_rank_eq G hr
  have hW_nonneg : 0 ≤ ((2 : ℝ) ^ k)⁻¹ *
      (Polynomial.eval δ
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1) :=
    mul_nonneg (by positivity)
      (sub_nonneg.mpr (one_le_eval_weightPolynomial G.generatedBy.zero_mem hδ0))
  rw [CommunicationComplexity.linfNorm_le_iff hW_nonneg]
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [Pi.sub_apply, PMF.toProbDist_apply, PMF.toProbDist_apply, toReal_uniformFintype_bits_apply,
    dist_iid]
  have hsplit :
      ((2 : ℝ) ^ k)⁻¹ *
          (∑ S : Finset (Fin k),
            ∏ i : Fin n, (bitSign (x i) * (1 - 2 * p i)) ^ (rowCombo G S i).val) -
          ((2 : ℝ) ^ k)⁻¹ =
        ((2 : ℝ) ^ k)⁻¹ *
          ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
            ∏ i : Fin n, (bitSign (x i) * (1 - 2 * p i)) ^ (rowCombo G S i).val := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
    have h0 : ∏ i : Fin n, (bitSign (x i) * (1 - 2 * p i)) ^ (rowCombo G ∅ i).val = 1 := by
      simp
    rw [h0]
    ring
  rw [hsplit, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    |∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
        ∏ i : Fin n, (bitSign (x i) * (1 - 2 * p i)) ^ (rowCombo G S i).val|
        ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
            |∏ i : Fin n, (bitSign (x i) * (1 - 2 * p i)) ^ (rowCombo G S i).val| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
          ∏ i : Fin n, |1 - 2 * p i| ^ (rowCombo G S i).val := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.abs_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [abs_pow, abs_mul, abs_bitSign, one_mul]
    _ ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
          ∏ i : Fin n, δ ^ (rowCombo G S i).val := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        exact prod_pow_val_le_prod_pow_val (fun _ ↦ abs_nonneg _) hδ _
    _ = (∑ S : Finset (Fin k), ∏ i : Fin n, δ ^ (rowCombo G S i).val) - 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
        have h0 : ∏ i : Fin n, δ ^ (rowCombo G ∅ i).val = 1 := by simp
        rw [h0]
        ring
    _ = Polynomial.eval δ
          ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map
            (Int.castRingHom ℝ)) - 1 := by
        rw [sum_powerset_eq_two_pow_sub_rank_mul_sum_generatedBy G
          (fun c ↦ ∏ i : Fin n, δ ^ (c i).val), hr, Nat.sub_self, pow_zero, one_mul,
          eval_weightPolynomial_eq_sum_codewords]
        simp_rw [prod_pow_val_eq_pow_hammingNorm]

/-- **Upper $\ell_1$ bound (`\label{thm:l1_bounds}`, first inequality)**: for full-rank $G$
(`G.rank = k`) and independent coins $X_i \sim \mathrm{Bern}(p_i)$ with $|\mathrm{bias}(X_i)| \le
\delta$, $\|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_1 \le \sqrt{W_G(\delta^2) - 1}$ and
$d_{TV}(\mathbf{P}_Y, \mathbf{P}_{U_k}) \le \frac{1}{2}\sqrt{W_G(\delta^2) - 1}$. -/
theorem l1_upper_bound {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : G.rank = k)
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {δ : ℝ} (hδ : ∀ i, |1 - 2 * p i| ≤ δ) :
    l1Norm ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) ≤
      Real.sqrt
        (Polynomial.eval (δ ^ 2)
          ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
          1) := by
  have hcs := l1Norm_le_sqrt_card_mul_l2Norm
    ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
      (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist)
  have hcard : (Fintype.card (Fin k → ZMod 2) : ℝ) = (2 : ℝ) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    rfl
  rw [hcard] at hcs
  have hl2 := l2_indepBernoulli_le G p hp0 hp1 hδ
  rw [hr, show ∀ w : ℝ, ((2 : ℝ) ^ k)⁻¹ * w - ((2 : ℝ) ^ k)⁻¹ =
    ((2 : ℝ) ^ k)⁻¹ * (w - 1) from fun w ↦ by ring] at hl2
  refine hcs.trans ((mul_le_mul_of_nonneg_left hl2 (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [← Real.sqrt_mul (by positivity), ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ k ≠ 0), one_mul]

/-- **Division-free lower $\ell_1$ bound**: for full-rank $G$ (`G.rank = k`) and i.i.d. coins
$X_i \sim \mathrm{Bern}(q)$ with $|\mathrm{bias}(X_i)| = \delta$,
$W_G(\delta^2) - 1 \le (W_G(\delta) - 1) \|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_1$. -/
theorem l1_lower_mul_bound {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : G.rank = k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {δ : ℝ} (hδ : |1 - 2 * q| = δ) :
    Polynomial.eval (δ ^ 2)
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1 ≤
      (Polynomial.eval δ
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1) *
      l1Norm ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) := by
  have hδ0 : 0 ≤ δ := hδ ▸ abs_nonneg _
  have hholder := l2NormSq_le_linfNorm_mul_l1Norm
    ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
      (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist)
  have hl2 :
      l2NormSq ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
          (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) =
        ((2 : ℝ) ^ k)⁻¹ *
          (Polynomial.eval (δ ^ 2)
            ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
            1) := by
    have hnorm := l2_eq_of_abs_bias_eq G (fun _ ↦ q) (fun _ ↦ hq0) (fun _ ↦ hq1) (fun _ ↦ hδ)
    have hsq := congrArg (· ^ 2) hnorm
    rw [l2Norm_sq, hr, Real.sq_sqrt] at hsq
    · rw [iidBernoulliPMF_def, hsq]
      ring
    · rw [show ∀ w : ℝ, ((2 : ℝ) ^ k)⁻¹ * w - ((2 : ℝ) ^ k)⁻¹ =
        ((2 : ℝ) ^ k)⁻¹ * (w - 1) from fun w ↦ by ring]
      exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (one_le_eval_weightPolynomial G.generatedBy.zero_mem (sq_nonneg δ)))
  have hlinf := linfty_sub_uniform_le_of_rank_eq G hr (fun _ ↦ q) (fun _ ↦ hq0) (fun _ ↦ hq1)
    hδ0 (fun _ ↦ hδ.le)
  rw [← iidBernoulliPMF_def] at hlinf
  rw [hl2] at hholder
  have hbound :
      ((2 : ℝ) ^ k)⁻¹ *
          (Polynomial.eval (δ ^ 2)
            ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
            1) ≤
        ((2 : ℝ) ^ k)⁻¹ *
          ((Polynomial.eval δ
            ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
            1) *
          l1Norm ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
            (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist)) := by
    refine hholder.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlinf (l1Norm_nonneg _)
  exact le_of_mul_le_mul_left hbound (by positivity)

/-- **Two-sided $\ell_1$ security bounds (`\label{thm:l1_bounds}`)**: for full-rank $G$
(`G.rank = k > 0`) and i.i.d. coins $X_i \sim \mathrm{Bern}(q)$ with $|\mathrm{bias}(X_i)| =
\delta > 0$,
$\frac{W_G(\delta^2) - 1}{W_G(\delta) - 1} \le \|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_1 \le
\sqrt{W_G(\delta^2) - 1}$. -/
theorem l1_bounds {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : G.rank = k) (hk : 0 < k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ : |1 - 2 * q| = δ) :
    (Polynomial.eval (δ ^ 2)
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1) /
      (Polynomial.eval δ
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1) ≤
      l1Norm ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) ∧
      l1Norm ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) ≤
      Real.sqrt
        (Polynomial.eval (δ ^ 2)
          ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
          1) := by
  have hden : 0 < Polynomial.eval δ
      ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1 :=
    eval_weightPolynomial_sub_one_pos_of_rank_pos G (hr.symm ▸ hk) hδ0
  refine ⟨(div_le_iff₀ hden).mpr ?_, ?_⟩
  · simpa [mul_comm] using l1_lower_mul_bound G hr q hq0 hq1 hδ
  · rw [iidBernoulliPMF_def]
    exact l1_upper_bound G hr (fun _ ↦ q) (fun _ ↦ hq0) (fun _ ↦ hq1) (fun _ ↦ hδ.le)

/-- **Weak lower $\ell_1$ bound** (from the introduction and Figure 1): for full-rank $G$
(`G.rank = k`) and i.i.d. coins with $|\mathrm{bias}(X_i)| = \delta$,
$\frac{W_G(\delta^2) - 1}{W_G(\delta)} \le \|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_1$ without
requiring $\delta > 0$ or $k > 0$. -/
theorem l1_lower_weak_bound {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : G.rank = k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {δ : ℝ} (hδ : |1 - 2 * q| = δ) :
    (Polynomial.eval (δ ^ 2)
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1) /
      Polynomial.eval δ
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) ≤
      l1Norm ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) := by
  have hδ0 : 0 ≤ δ := hδ ▸ abs_nonneg _
  have hW_pos : 0 < Polynomial.eval δ
      ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) :=
    eval_weightPolynomial_pos G.generatedBy.zero_mem hδ0
  refine (div_le_iff₀ hW_pos).mpr ?_
  have hmul := l1_lower_mul_bound G hr q hq0 hq1 hδ
  have hstep :
      (Polynomial.eval δ
          ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1) *
          l1Norm ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
            (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) ≤
        Polynomial.eval δ
            ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) *
          l1Norm ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
            (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) :=
    mul_le_mul_of_nonneg_right (by linarith) (l1Norm_nonneg _)
  linarith [hmul, hstep]

end L1AndTVBounds

/-! ### Practical Security Criterion, Small-Bias Asymptotics, and Gilbert–Varshamov Tightness -/

section Remarks

/-- **Practical security criterion (Remark 1)**: if `G` is full rank and
$\sqrt{W_G(\delta^2) - 1} \le 2^{-s}$ for independent inputs with $|\mathrm{bias}(X_i)| \le \delta$,
then $\|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_1 \le 2^{-s}$ and
$d_{TV}(\mathbf{P}_Y, \mathbf{P}_{U_k}) \le \frac{1}{2} \cdot 2^{-s}$. -/
theorem security_criterion_of_sqrt_le {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hr : G.rank = k) (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {δ : ℝ} (hδ : ∀ i, |1 - 2 * p i| ≤ δ) (s : ℕ)
    (hs : Real.sqrt
        (Polynomial.eval (δ ^ 2)
          ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
          1) ≤ ((2 : ℝ) ^ s)⁻¹) :
    l1Norm ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) ≤ ((2 : ℝ) ^ s)⁻¹ ∧
      Computability.statisticalDistance (outputDist G (indepBernoulliPMF p hp0 hp1))
        (PMF.uniformFintype (Fin k → ZMod 2)) ≤ ((2 : ℝ) ^ s)⁻¹ / 2 := by
  have hl1 : l1Norm ((outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist -
      (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) ≤ ((2 : ℝ) ^ s)⁻¹ :=
    (l1_upper_bound G hr p hp0 hp1 hδ).trans hs
  have hstat : Computability.statisticalDistance (outputDist G (indepBernoulliPMF p hp0 hp1))
      (PMF.uniformFintype (Fin k → ZMod 2)) ≤ ((2 : ℝ) ^ s)⁻¹ / 2 := by
    linarith [l1Norm_sub_eq_two_mul_statisticalDistance
      (outputDist G (indepBernoulliPMF p hp0 hp1)) (PMF.uniformFintype (Fin k → ZMod 2))]
  exact ⟨hl1, hstat⟩

private lemma weightDistribution_eq_zero_of_lt_hammingMinDist {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) {w : ℕ} (hw0 : 0 < w)
    (hwd : w < Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2))) :
    (G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution w = 0 := by
  by_contra hne
  have hfin := Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))
  obtain ⟨c, hc, hcw⟩ := (Set.weightDistribution_ne_zero_iff hfin).mp hne
  have hc0 : c ≠ 0 := by
    intro hzero
    rw [hzero, hammingNorm_zero] at hcw
    omega
  have hmin := Set.hammingMinDist_le_hammingNorm G.generatedBy.zero_mem hc hc0
  omega

private lemma hammingMinDist_generatedBy_pos_of_rank_pos {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : 0 < G.rank) :
    0 < Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2)) := by
  have hbot : G.generatedBy ≠ ⊥ := fun h ↦ by
    have hdim := Matrix.finrank_generatedBy G
    rw [h, finrank_bot] at hdim
    omega
  have hadd : G.generatedBy.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hbot (Submodule.toAddSubgroup_injective h)
  obtain ⟨c, hc, hc0⟩ := G.generatedBy.toAddSubgroup.bot_or_exists_ne_zero.resolve_left hadd
  exact Set.hammingMinDist_pos_iff.mpr ⟨0, G.generatedBy.zero_mem, c, hc, hc0.symm⟩

private lemma weightDistribution_minDist_pos_of_rank_pos {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : 0 < G.rank) :
    0 < (G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution
      (Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2))) := by
  have hfin := Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))
  have hbot : G.generatedBy ≠ ⊥ := fun h ↦ by
    have hdim := Matrix.finrank_generatedBy G
    rw [h, finrank_bot] at hdim
    omega
  have hadd : G.generatedBy.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hbot (Submodule.toAddSubgroup_injective h)
  obtain ⟨c, hc, hc0, hcd⟩ := Set.exists_hammingNorm_eq_hammingMinDist hadd
  exact Nat.pos_of_ne_zero ((Set.weightDistribution_ne_zero_iff hfin).mpr ⟨c, hc, hcd⟩)

private lemma hammingMinDist_generatedBy_le_length_of_rank_pos {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : 0 < G.rank) :
    Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2)) ≤ n := by
  have hfin := Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))
  have hpos := weightDistribution_minDist_pos_of_rank_pos G hr
  obtain ⟨c, -, hcd⟩ := (Set.weightDistribution_ne_zero_iff hfin).mp hpos.ne'
  rw [← hcd]
  simpa using (hammingNorm_le_card_fintype (x := c))

private lemma eval_weightPolynomial_sub_one_eq_sum_Icc_minDist {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : 0 < G.rank) (x : ℝ) :
    Polynomial.eval x
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1 =
      ∑ w ∈ Finset.Icc (Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2))) n,
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution w : ℝ) * x ^ w := by
  set d := Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2))
  have hd_pos : 0 < d := hammingMinDist_generatedBy_pos_of_rank_pos G hr
  have hd_le : d ≤ n := hammingMinDist_generatedBy_le_length_of_rank_pos G hr
  rw [eval_weightPolynomial_eq_sum_range, Finset.sum_range_eq_add_Ico _ (by omega)]
  have h0 : (G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution 0 = 1 :=
    Set.weightDistribution_zero G.generatedBy.zero_mem
  rw [h0]
  simp only [Nat.cast_one, pow_zero, mul_one, add_sub_cancel_left]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (n + 1)) (fun w ↦ d ≤ w)]
  have hlo : ∑ w ∈ (Finset.Ico 1 (n + 1)).filter (fun w ↦ ¬ d ≤ w),
      ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution w : ℝ) * x ^ w = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    obtain ⟨hw_ico, hnot⟩ := Finset.mem_filter.mp hw
    have hw1 : 1 ≤ w := (Finset.mem_Ico.mp hw_ico).1
    rw [weightDistribution_eq_zero_of_lt_hammingMinDist G (by omega) (lt_of_not_ge hnot),
      Nat.cast_zero, zero_mul]
  rw [hlo, add_zero]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- **Minimum-distance term lower bound (Remark 2)**: when `G` has positive rank and $x \ge 0$,
$A_d x^d \le W_G(x) - 1$, where $d$ is the minimum distance of `G.generatedBy`. -/
theorem minDist_term_le_eval_weightPolynomial_sub_one {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : 0 < G.rank) {x : ℝ} (hx : 0 ≤ x) :
    ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution
        (Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2))) : ℝ) *
      x ^ Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2)) ≤
      Polynomial.eval x
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1 := by
  rw [eval_weightPolynomial_sub_one_eq_sum_Icc_minDist G hr]
  have hd_le : Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2)) ≤ n :=
    hammingMinDist_generatedBy_le_length_of_rank_pos G hr
  change ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution
      (Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2))) : ℝ) *
    x ^ Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2)) ≤
    ∑ w ∈ Finset.Icc (Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2))) n,
      ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution w : ℝ) * x ^ w
  exact Finset.single_le_sum
    (f := fun w ↦ ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution w : ℝ) * x ^ w)
    (fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _))
    (Finset.mem_Icc.mpr ⟨le_rfl, hd_le⟩)

/-- **Asymptotic minimum-distance scaling of $W_G(x) - 1$ (Remark 2)**: when `G` has positive
rank, $\frac{W_G(x) - 1}{x^d} \to A_d$ as $x \to 0^+$. -/
lemma tendsto_eval_weightPolynomial_sub_one_div_pow {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hr : 0 < G.rank) :
    Tendsto
      (fun x : ℝ ↦
        (Polynomial.eval x
          ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1) /
          x ^ Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2)))
      (𝓝[>] 0)
      (nhds ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution
        (Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2))) : ℝ)) := by
  set d := Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2))
  have hd_le : d ≤ n := hammingMinDist_generatedBy_le_length_of_rank_pos G hr
  have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
      (Polynomial.eval x
          ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1) /
          x ^ d =
        ∑ w ∈ Finset.Icc d n,
          ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution w : ℝ) * x ^ (w - d) := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    rw [eval_weightPolynomial_sub_one_eq_sum_Icc_minDist G hr, Finset.sum_div]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hdw : d ≤ w := (Finset.mem_Icc.mp hw).1
    rw [mul_div_assoc]
    congr 1
    conv_lhs =>
      lhs
      rw [show w = d + (w - d) from (Nat.add_sub_cancel' hdw).symm]
    rw [pow_add, mul_div_cancel_left₀ _ (pow_ne_zero d hx_ne)]
  have hlim : Tendsto
      (fun x : ℝ ↦ ∑ w ∈ Finset.Icc d n,
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution w : ℝ) * x ^ (w - d))
      (𝓝[>] 0)
      (nhds (∑ w ∈ Finset.Icc d n,
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution w : ℝ) *
          (if w = d then 1 else 0))) := by
    refine tendsto_finsetSum _ fun w hw ↦ ?_
    have hdw : d ≤ w := (Finset.mem_Icc.mp hw).1
    by_cases hwd : w = d
    · simp [hwd]
    · have hsub : 0 < w - d := by omega
      simp only [hwd, ite_false, mul_zero]
      have h0 : Tendsto (fun x : ℝ ↦ ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution w :
          ℝ) * x ^ (w - d)) (𝓝 0) (nhds 0) := by
        simpa [zero_pow hsub.ne'] using
          (tendsto_const_nhds.mul ((continuous_pow (w - d)).tendsto (0 : ℝ)))
      exact h0.mono_left nhdsWithin_le_nhds
  have htarget :
      (∑ w ∈ Finset.Icc d n,
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution w : ℝ) *
          (if w = d then (1 : ℝ) else 0)) =
      ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution d : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hd_le⟩)]
    have hrest : ∑ w ∈ (Finset.Icc d n).erase d,
        ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution w : ℝ) *
          (if w = d then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      simp [(Finset.mem_erase.mp hw).1]
    rw [hrest, add_zero]
    simp
  rw [htarget] at hlim
  exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun x hx ↦ (hcongr x hx).symm)

private lemma tendsto_sq_nhdsWithin_zero :
    Tendsto (fun δ : ℝ ↦ δ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  have hsq : Tendsto (fun δ : ℝ ↦ δ ^ 2) (𝓝 0) (nhds 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hsq.mono_left nhdsWithin_le_nhds)
    (Eventually.mono self_mem_nhdsWithin fun δ hδ ↦ sq_pos_of_pos hδ)

/-- **Small-$\delta$ lower bound asymptotics (Remark 3)**: as $\delta \to 0^+$, the lower bound in
`l1_bounds` is asymptotic to $\delta^d$, i.e.,
$\frac{(W_G(\delta^2) - 1) / (W_G(\delta) - 1)}{\delta^d} \to 1$. -/
theorem tendsto_l1_ratio_lower_nhdsWithin {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hr : 0 < G.rank) :
    Tendsto
      (fun δ : ℝ ↦
        ((Polynomial.eval (δ ^ 2)
            ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
            1) /
          (Polynomial.eval δ
            ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
            1)) /
          δ ^ Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2)))
      (𝓝[>] 0) (nhds 1) := by
  set d := Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2))
  set A_d := ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution d : ℝ)
  have hAd_pos : 0 < A_d := Nat.cast_pos.mpr (weightDistribution_minDist_pos_of_rank_pos G hr)
  have hnum_raw := tendsto_eval_weightPolynomial_sub_one_div_pow G hr
  have hnum := hnum_raw.comp tendsto_sq_nhdsWithin_zero
  have hdiv := hnum.div hnum_raw hAd_pos.ne'
  rw [div_self hAd_pos.ne'] at hdiv
  refine hdiv.congr' (Eventually.mono self_mem_nhdsWithin fun δ hδ ↦ ?_)
  dsimp only [Function.comp_def]
  have hpow_ne : δ ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hδ)
  have hsqd : (δ ^ 2) ^ d = δ ^ d * δ ^ d := by
    rw [← pow_mul, mul_comm, pow_mul, sq]
  change ((Polynomial.eval (δ ^ 2)
      ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1) /
      (δ ^ 2) ^ d) /
    ((Polynomial.eval δ
      ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1) /
      δ ^ d) = _
  rw [hsqd]
  field_simp [hpow_ne]

/-- **Small-$\delta$ upper bound asymptotics (Remark 3)**: as $\delta \to 0^+$, the upper bound in
`l1_bounds` is asymptotic to $\sqrt{A_d}\,\delta^d$, i.e.,
$\frac{\sqrt{W_G(\delta^2) - 1}}{\sqrt{A_d}\,\delta^d} \to 1$. -/
theorem tendsto_l1_ratio_upper_nhdsWithin {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hr : 0 < G.rank) :
    Tendsto
      (fun δ : ℝ ↦
        Real.sqrt
            (Polynomial.eval (δ ^ 2)
              ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
              1) /
          (Real.sqrt
              ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution
                (Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2))) : ℝ) *
            δ ^ Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2))))
      (𝓝[>] 0) (nhds 1) := by
  set d := Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2))
  set A_d := ((G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution d : ℝ)
  have hAd_pos : 0 < A_d := Nat.cast_pos.mpr (weightDistribution_minDist_pos_of_rank_pos G hr)
  have hnum_raw := tendsto_eval_weightPolynomial_sub_one_div_pow G hr
  have hlim : Tendsto
      (fun δ : ℝ ↦
        Real.sqrt
          ((Polynomial.eval (δ ^ 2)
              ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) -
              1) /
            (A_d * (δ ^ 2) ^ d)))
      (𝓝[>] 0) (nhds 1) := by
    have hdiv := (hnum_raw.comp tendsto_sq_nhdsWithin_zero).div_const A_d
    rw [div_self hAd_pos.ne'] at hdiv
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hdiv
    rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' (Eventually.mono self_mem_nhdsWithin fun δ _ ↦ ?_)
    dsimp only [Function.comp_def]
    rw [div_div, mul_comm ((δ ^ 2) ^ d) A_d]
  refine hlim.congr' (Eventually.mono self_mem_nhdsWithin fun δ hδ ↦ ?_)
  have hδ0 : 0 < δ := hδ
  have hpow_pos : 0 < δ ^ d := pow_pos hδ0 d
  have hnum_nn : 0 ≤ Polynomial.eval (δ ^ 2)
      ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1 :=
    sub_nonneg.mpr (one_le_eval_weightPolynomial G.generatedBy.zero_mem (sq_nonneg δ))
  rw [show A_d * (δ ^ 2) ^ d = (A_d * (δ ^ d) ^ 2) by
    rw [← pow_mul, mul_comm 2 d, pow_mul],
    Real.sqrt_div hnum_nn, Real.sqrt_mul hAd_pos.le, Real.sqrt_sq hpow_pos.le]

/-- **Gilbert–Varshamov binomial-entropy bound (Remark 3)**: for $n \ge 1$, $d \le n$, and
$k / n \le 1 - h_2(d / n)$, one has $2^{k - n} \binom{n}{d} \le 1$. -/
theorem two_pow_sub_mul_choose_le_one_of_gv {k n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n)
    (hgv : (k : ℝ) / n ≤ 1 - Real.qaryEntropyBase 2 ((d : ℝ) / n)) :
    (2 : ℝ) ^ k / (2 : ℝ) ^ n * (n.choose d : ℝ) ≤ 1 := by
  have hsphere := TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase (q := 2) (by decide) hn hd
  rw [TauCeti.hammingSphereVolume_def] at hsphere
  simp only [Nat.add_one_sub_one, one_pow, mul_one, Nat.cast_ofNat] at hsphere
  have hn0 : (0 : ℝ) < n := by positivity
  have hgv' : (k : ℝ) ≤ (1 - Real.qaryEntropyBase 2 ((d : ℝ) / n)) * (n : ℝ) :=
    (div_le_iff₀ hn0).mp hgv
  have hexp : (k : ℝ) - n + (n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n) ≤ 0 := by linarith
  calc (2 : ℝ) ^ k / (2 : ℝ) ^ n * (n.choose d : ℝ)
      ≤ (2 : ℝ) ^ ((k : ℝ) - n) *
          (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) := by
        refine mul_le_mul ?_ hsphere (Nat.cast_nonneg _) (by positivity)
        rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((k : ℝ) - n + (n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) :=
        (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = 1 := Real.rpow_zero 2

/-- **Gilbert–Varshamov binomial weight bound (Remark 3)**: for a binary linear code
`C : TauCeti.LinearCode (ZMod 2) (Fin n)` of length `n ≥ 1`, dimension $k = \dim_{\mathbb{F}_2}(C)$,
and minimum Hamming distance $d = d_{\min}(C)$ satisfying the Gilbert–Varshamov rate condition
$k / n \le 1 - h_2(d / n)$ and binomial-type weight bound
$A_d(C) \le c_0 \cdot 2^{k - n} \binom{n}{d}$ with $c_0 \ge 0$, one has $A_d(C) \le c_0$ and
$\sqrt{A_d(C)} \le \sqrt{c_0}$. -/
theorem weightDistribution_minDist_le_of_binomial_le_gv {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (hn : 1 ≤ n) (c₀ : ℝ) (hc₀ : 0 ≤ c₀) :
    let k := Module.finrank (ZMod 2) C
    let d := Set.hammingMinDist (C : Set (Fin n → ZMod 2))
    ((C : Set (Fin n → ZMod 2)).weightDistribution d : ℝ) ≤
      c₀ * ((2 : ℝ) ^ k / (2 : ℝ) ^ n) * (n.choose d : ℝ) →
    (k : ℝ) / n ≤ 1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) →
    ((C : Set (Fin n → ZMod 2)).weightDistribution d : ℝ) ≤ c₀ ∧
      Real.sqrt ((C : Set (Fin n → ZMod 2)).weightDistribution d : ℝ) ≤ Real.sqrt c₀ := by
  intro k d hbin hgv
  have hd : d ≤ n := by
    simpa [d] using Set.hammingMinDist_le_card (C := (C : Set (Fin n → ZMod 2)))
  have hpow_le : (2 : ℝ) ^ k / (2 : ℝ) ^ n * (n.choose d : ℝ) ≤ 1 :=
    two_pow_sub_mul_choose_le_one_of_gv hn hd hgv
  have hAd : ((C : Set (Fin n → ZMod 2)).weightDistribution d : ℝ) ≤ c₀ := by
    calc ((C : Set (Fin n → ZMod 2)).weightDistribution d : ℝ)
        ≤ c₀ * ((2 : ℝ) ^ k / (2 : ℝ) ^ n * (n.choose d : ℝ)) := by linarith
      _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left hpow_le hc₀
      _ = c₀ := mul_one c₀
  exact ⟨hAd, Real.sqrt_le_sqrt hAd⟩

/-- **Bias-threshold equivalence (Remark 3)**: for bias $0 < \delta < 1$ and security parameter
$s \in \mathbb{R}$, $\delta^d \le 2^{-s} \iff d \ge s / \log_2(1 / \delta)$. -/
theorem pow_le_two_pow_neg_iff_div_logb_le {δ s d : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ^ d ≤ (2 : ℝ) ^ (-s) ↔ s / Real.logb 2 (1 / δ) ≤ d := by
  have h1δ : 1 < 1 / δ := one_lt_one_div hδ0 hδ1
  have hlog_pos : 0 < Real.logb 2 (1 / δ) := Real.logb_pos (by norm_num) h1δ
  rw [Real.rpow_neg (by norm_num), le_inv_comm₀ (by positivity) (by positivity),
    one_div, ← Real.inv_rpow hδ0.le d, ← one_div,
    ← Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), div_le_iff₀ hlog_pos]

/-- **Natural-number minimum-distance bias threshold (Remark 3)**: for bias $0 < \delta < 1$,
security parameter $s \in \mathbb{R}$, and $d \in \mathbb{N}$,
$\delta^d \le 2^{-s} \iff d \ge s / \log_2(1 / \delta)$. -/
theorem pow_nat_le_two_pow_neg_iff_div_logb_le {δ s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (d : ℕ) :
    δ ^ d ≤ (2 : ℝ) ^ (-s) ↔ s / Real.logb 2 (1 / δ) ≤ (d : ℝ) := by
  rw [← Real.rpow_natCast δ d]
  exact pow_le_two_pow_neg_iff_div_logb_le hδ0 hδ1

end Remarks

end Papers.arxiv_2509_26393
