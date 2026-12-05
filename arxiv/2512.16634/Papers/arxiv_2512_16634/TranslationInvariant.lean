module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Michel, "Wasserstein error bounds for aggregations of continuous-time Markov chains",
arXiv:2512.16634 (2025-12-18), https://arxiv.org/abs/2512.16634. Original paper copyright (c)
2025 Fabian Michel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2512_16634.RicciCurvature

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Translation-Invariant CTMCs with Non-Negative Coarse Ricci Curvature

This module formalizes Section 3.1.4 (`\label{sssec:class_ctmc_nonneg_curv}`, Proposition
`\label{prop:transl_inv_ctmc_nonneg_ricci}`, and the immediately following Remark) of Fabian
Michel, *"Wasserstein error bounds for aggregations of continuous-time Markov chains"*
(`arXiv:2512.16634`), establishing:

1. **General contractive-projection truncation framework**:
   - Equivalence `translationInvariant_dist_iff_exists_sub_map` between
     additive translation invariance `dist (z₁ + j) (z₂ + j) = dist z₁ z₂` and subtraction
     metrics `dist z₁ z₂ = θ (z₁ - z₂)`.
   - Uniqueness predicate `IsUniqueClosestProj` for closest-point projections
     onto a finite subset `S : Finset G`.
   - Truncated one-step jump kernel `truncatedJumpMatrix` and CTMC generator
     `truncatedTransInvGenerator` for any jump rate `lam ≥ 0` and jump offset
     law `μJ : PMF G` (including infinite-support distributions on `ℤ^d`), with stochasticity
     (`isStochasticMatrix_truncatedJumpMatrix`), rate-kernel identification
     (`truncatedTransInvGenerator_eq_stdRateMatrix`), and generator validity
     (`isMarkovGenerator_truncatedTransInvGenerator`).
   - Synchronous coupling contraction and non-negative coarse Ricci curvature
     (`wassersteinVec_truncatedJumpMatrix_le`,
     `wassersteinVec_vecMul_exp_smul_truncatedTransInvGenerator_le`,
     `ricciCurvatureCTMC_truncatedTransInvGenerator_nonneg`,
     `minRicciCurvatureCTMC_truncatedTransInvGenerator_nonneg`, and the
     subtraction-norm Remark formulation
     `minRicciCurvatureCTMC_truncatedTransInvGenerator_nonneg_of_sub_map`).
2. **Axis-aligned integer boxes with Euclidean $L^2$ metric**:
   - Isometric embedding `intToEuclidean` from `PiLp 2 (fun _ : Fin d ↦ ℤ)`
     into `EuclideanSpace ℝ (Fin d)` and translation invariance of the Euclidean lattice metric.
   - Axis-aligned integer boxes `intAxisBox`, coordinate clamping
     `clampInt`, and box projection `boxProj`, proving
     uniqueness (`isUniqueClosestProj_boxProj`) and Euclidean
     non-expansiveness (`dist_boxProj_le`).
   - Non-negative Ricci curvature for truncated translation-invariant CTMCs on axis-aligned
     boxes (`minRicciCurvatureCTMC_truncatedTransInvGenerator_box_nonneg` and
     `wassersteinVec_vecMul_exp_smul_box_le`).
3. **Concrete 2D intended-domain and sharpness benchmarks**:
   - Non-degenerate 2D nearest-neighbor random walk truncated to `[-1, 1]^2 ⊆ ℤ^2`
     (`gridTwoStepPMF`, `minRicciCurvatureCTMC_gridTwo_nonneg`).
   - Sharpness witness `not_isMarkovGenerator_neg_rate_box` showing that
     `0 ≤ lam` cannot be dropped.

## Main declarations

* `Papers.«arxiv-2512.16634».translationInvariant_dist_iff_exists_sub_map`,
  `Papers.«arxiv-2512.16634».IsUniqueClosestProj`,
  `Papers.«arxiv-2512.16634».IsUniqueClosestProj.dist_le`,
  `Papers.«arxiv-2512.16634».IsUniqueClosestProj.apply_coe`.
* `Papers.«arxiv-2512.16634».truncatedJumpMatrix`,
  `Papers.«arxiv-2512.16634».isStochasticMatrix_truncatedJumpMatrix`,
  `Papers.«arxiv-2512.16634».truncatedJumpMatrix_eq_map_toProbDist`,
  `Papers.«arxiv-2512.16634».truncatedTransInvGenerator`,
  `Papers.«arxiv-2512.16634».truncatedTransInvGenerator_eq_stdRateMatrix`,
  `Papers.«arxiv-2512.16634».isMarkovGenerator_truncatedTransInvGenerator`.
* `Papers.«arxiv-2512.16634».isLipOne_mulVec_of_wassersteinVec_le`,
  `Papers.«arxiv-2512.16634».wassersteinVec_vecMul_le_of_row_le`,
  `Papers.«arxiv-2512.16634».wassersteinVec_vecMul_exp_smul_le_of_row_le`,
  `Papers.«arxiv-2512.16634».ricciCurvatureCTMC_nonneg_of_contraction`.
* `Papers.«arxiv-2512.16634».wassersteinVec_truncatedJumpMatrix_le`,
  `Papers.«arxiv-2512.16634».wassersteinVec_vecMul_exp_smul_truncatedTransInvGenerator_le`,
  `Papers.«arxiv-2512.16634».wassersteinVec_diracVec_exp_smul_truncatedTransInvGenerator_le`,
  `Papers.«arxiv-2512.16634».ricciCurvatureCTMC_truncatedTransInvGenerator_nonneg`,
  `Papers.«arxiv-2512.16634».minRicciCurvatureCTMC_truncatedTransInvGenerator_nonneg`,
  `Papers.«arxiv-2512.16634».minRicciCurvatureCTMC_truncatedTransInvGenerator_nonneg_of_sub_map`.
* `Papers.«arxiv-2512.16634».intToEuclidean`,
  `Papers.«arxiv-2512.16634».isometry_intToEuclidean`,
  `Papers.«arxiv-2512.16634».dist_add_right_piLp_int`, `Papers.«arxiv-2512.16634».clampInt`,
  `Papers.«arxiv-2512.16634».intAxisBox`, `Papers.«arxiv-2512.16634».mem_intAxisBox_iff`,
  `Papers.«arxiv-2512.16634».intAxisBox_nonempty`,
  `Papers.«arxiv-2512.16634».nontrivial_intAxisBox_iff`,
  `Papers.«arxiv-2512.16634».nontrivial_intAxisBox_of_lt`, `Papers.«arxiv-2512.16634».boxProj`,
  `Papers.«arxiv-2512.16634».isUniqueClosestProj_boxProj`,
  `Papers.«arxiv-2512.16634».dist_boxProj_le`.
* `Papers.«arxiv-2512.16634».isMarkovGenerator_truncatedTransInvGenerator_box`,
  `Papers.«arxiv-2512.16634».wassersteinVec_vecMul_exp_smul_box_le`,
  `Papers.«arxiv-2512.16634».ricciCurvatureCTMC_truncatedTransInvGenerator_box_nonneg`,
  `Papers.«arxiv-2512.16634».minRicciCurvatureCTMC_truncatedTransInvGenerator_box_nonneg`.
* `Papers.«arxiv-2512.16634».gridTwoStepPMF`,
  `Papers.«arxiv-2512.16634».minRicciCurvatureCTMC_gridTwo_nonneg`,
  `Papers.«arxiv-2512.16634».not_isMarkovGenerator_neg_rate_box`.

## Source correspondence

`main.tex`, `arXiv:2512.16634` (Section 3.1.4):
* Section `\label{sssec:class_ctmc_nonneg_curv}`:
  `intToEuclidean`, `isometry_intToEuclidean`, `intAxisBox`, `clampInt`, `boxProj`,
  `truncatedJumpMatrix`, `truncatedTransInvGenerator`,
  `truncatedTransInvGenerator_eq_stdRateMatrix`.
* Proposition `\label{prop:transl_inv_ctmc_nonneg_ricci}`:
  `isUniqueClosestProj_boxProj`, `dist_boxProj_le`,
  `isMarkovGenerator_truncatedTransInvGenerator_box`,
  `wassersteinVec_vecMul_exp_smul_box_le`,
  `ricciCurvatureCTMC_truncatedTransInvGenerator_box_nonneg`,
  `minRicciCurvatureCTMC_truncatedTransInvGenerator_box_nonneg`.
* Remark following Proposition `\label{prop:transl_inv_ctmc_nonneg_ricci}`:
  `translationInvariant_dist_iff_exists_sub_map`, `IsUniqueClosestProj`,
  `wassersteinVec_truncatedJumpMatrix_le`,
  `wassersteinVec_vecMul_exp_smul_truncatedTransInvGenerator_le`,
  `ricciCurvatureCTMC_truncatedTransInvGenerator_nonneg`,
  `minRicciCurvatureCTMC_truncatedTransInvGenerator_nonneg`,
  `minRicciCurvatureCTMC_truncatedTransInvGenerator_nonneg_of_sub_map`.

-/

@[expose] public section

open scoped BigOperators Matrix ENNReal NNReal Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2512_16634

/-! ### 1. General contractive-projection truncation and translation-invariant metrics -/

section ContractionHelpers

private lemma hasSum_poissonWeights {x : ℝ} :
    HasSum (fun n : ℕ ↦ Real.exp (-x) * (x ^ n / (n.factorial : ℝ))) 1 := by
  have hexp : HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have hmul := hexp.mul_left (Real.exp (-x))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul

private lemma wassersteinVec_diracVec_eq_dist {V : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace V] (r s : V) :
    wassersteinVec (diracVec r) (diracVec s) = dist r s := by
  refine le_antisymm ?_ ?_
  · have : Nonempty V := ⟨r⟩
    obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_wassersteinVec_eq
      (isProbDist_diracVec r).nonneg (isProbDist_diracVec s).nonneg
      ((isProbDist_diracVec r).sum_eq_one.trans (isProbDist_diracVec s).sum_eq_one.symm)
    rw [← hfeq, diracVec_sub_dotProduct]
    exact (le_abs_self _).trans (hf.isLipOne r s)
  · have hle := dotProduct_sub_le_wassersteinVec (isProbDist_diracVec r).nonneg
      (isProbDist_diracVec s).nonneg
      ((isProbDist_diracVec r).sum_eq_one.trans (isProbDist_diracVec s).sum_eq_one.symm)
      (isLipOne_dist_left s)
    rwa [diracVec_sub_dotProduct, dist_self, sub_zero] at hle

/-- If every row-pair Wasserstein distance of a stochastic matrix `P` satisfies
`wassersteinVec (P r) (P s) ≤ dist r s`, then `P *ᵥ f` is $1$-Lipschitz whenever `f` is
$1$-Lipschitz. -/
theorem isLipOne_mulVec_of_wassersteinVec_le {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {P : Matrix V V ℝ} (hP : IsStochasticMatrix P)
    (hcontr : ∀ r s : V, wassersteinVec (P r) (P s) ≤ dist r s) {f : V → ℝ} (hf : IsLipOne f) :
    IsLipOne (P *ᵥ f) := by
  rw [isLipOne_iff]
  intro r s
  have hdot : (P *ᵥ f) r - (P *ᵥ f) s = (P r - P s) ⬝ᵥ f := by
    rw [sub_dotProduct]
    rfl
  rw [hdot]
  have hpair := abs_dotProduct_sub_le_wassersteinVec (hP.nonneg r) (hP.nonneg s)
    ((hP.row_sum r).trans (hP.row_sum s).symm) hf
  exact hpair.trans (hcontr r s)

/-- One-step Wasserstein contraction on nonnegative equal-mass vectors for any row-stochastic
matrix `P` satisfying `wassersteinVec (P r) (P s) ≤ dist r s` for all `r, s`. -/
theorem wassersteinVec_vecMul_le_of_row_le {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {P : Matrix V V ℝ} (hP : IsStochasticMatrix P)
    (hcontr : ∀ r s : V, wassersteinVec (P r) (P s) ≤ dist r s)
    {p q : V → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hmass : ∑ x, p x = ∑ x, q x) :
    wassersteinVec (p ᵥ* P) (q ᵥ* P) ≤ wassersteinVec p q := by
  by_cases hne : Nonempty V
  · have hpP : ∀ x, 0 ≤ (p ᵥ* P) x := fun x ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (hP.nonneg i x)
    have hqP : ∀ x, 0 ≤ (q ᵥ* P) x := fun x ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq i) (hP.nonneg i x)
    have hsumP : ∑ x, (p ᵥ* P) x = ∑ x, (q ᵥ* P) x := by
      have hsum (u : V → ℝ) : ∑ x : V, (u ᵥ* P) x = ∑ i : V, u i := by
        simp only [Matrix.vecMul, dotProduct]
        rw [Finset.sum_comm]
        calc
          ∑ i : V, ∑ x : V, u i * P i x
              = ∑ i : V, u i * ∑ x : V, P i x :=
                Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
          _ = ∑ i : V, u i := Finset.sum_congr rfl fun i _ ↦ by rw [hP.row_sum i, mul_one]
      rw [hsum p, hsum q, hmass]
    obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_wassersteinVec_eq hpP hqP hsumP
    rw [← hfeq, ← Matrix.sub_vecMul, ← Matrix.dotProduct_mulVec]
    exact dotProduct_sub_le_wassersteinVec hp hq hmass
      (isLipOne_mulVec_of_wassersteinVec_le hP hcontr hf.isLipOne)
  · have hE : IsEmpty V := not_nonempty_iff.mp hne
    have h1 : p ᵥ* P = q ᵥ* P := funext fun x ↦ False.elim (hE.false x)
    rw [h1, wassersteinVec_self (fun x ↦ False.elim (hE.false x))]
    exact wassersteinVec_nonneg p q

/-- Multi-step Wasserstein contraction along `P ^ n` for any row-stochastic matrix `P` satisfying
`wassersteinVec (P r) (P s) ≤ dist r s`. -/
theorem wassersteinVec_vecMul_pow_le_of_row_le {V : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace V] {P : Matrix V V ℝ} (hP : IsStochasticMatrix P)
    (hcontr : ∀ r s : V, wassersteinVec (P r) (P s) ≤ dist r s)
    {p q : V → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hmass : ∑ x, p x = ∑ x, q x) (n : ℕ) :
    wassersteinVec (p ᵥ* P ^ n) (q ᵥ* P ^ n) ≤ wassersteinVec p q := by
  induction n generalizing p q with
  | zero => simp
  | succ n ih =>
    have hsum (u : V → ℝ) : ∑ x, (u ᵥ* P ^ n) x = ∑ i, u i := by
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      calc
        ∑ i, ∑ x, u i * (P ^ n) i x = ∑ i, u i * ∑ x, (P ^ n) i x :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
        _ = ∑ i, u i := Finset.sum_congr rfl fun i _ ↦ by rw [(hP.pow n).row_sum i, mul_one]
    rw [pow_succ, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    exact (wassersteinVec_vecMul_le_of_row_le hP hcontr
      (fun x ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) ((hP.pow n).nonneg i x))
      (fun x ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq i) ((hP.pow n).nonneg i x))
      ((hsum p).trans (hmass.trans (hsum q).symm))).trans (ih hp hq hmass)

private lemma isLipOne_exp_smul_mulVec_of_row_le {V : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace V] {P : Matrix V V ℝ} (hP : IsStochasticMatrix P)
    (hcontr : ∀ r s : V, wassersteinVec (P r) (P s) ≤ dist r s)
    {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ} (hf : IsLipOne f) :
    IsLipOne (NormedSpace.exp (t • (lam • (P - 1))) *ᵥ f) := by
  rw [isLipOne_iff]
  intro r s
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp only [zero_smul, smul_zero, NormedSpace.exp_zero, Matrix.one_mulVec]
    exact (isLipOne_iff f).mp hf r s
  · set Q : Matrix V V ℝ := lam • (P - 1)
    have huni : Matrix.uniformizedChain Q lam = P := by
      rw [Matrix.uniformizedChain_def, show Q = lam • (P - 1) from rfl,
        smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul, add_sub_cancel]
    let w : ℕ → ℝ := fun n ↦ Real.exp (-(lam * t)) * ((lam * t) ^ n / (n.factorial : ℝ))
    have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦
      mul_nonneg (Real.exp_nonneg _) (div_nonneg (pow_nonneg (mul_nonneg hlam_pos.le ht) n)
        (Nat.cast_nonneg _))
    have hw_sum : HasSum w 1 := hasSum_poissonWeights
    have hmulVec_sum (u : V) :
        HasSum (fun n : ℕ ↦ w n * (P ^ n *ᵥ f) u) ((NormedSpace.exp (t • Q) *ᵥ f) u) := by
      have hterm (j : V) : HasSum (fun n : ℕ ↦ w n * (P ^ n) u j * f j)
          (NormedSpace.exp (t • Q) u j * f j) := by
        have h := (Matrix.hasSum_exp_smul_uniformizedChain_apply Q hlam_pos.ne' t u j).mul_right
          (f j)
        rwa [huni] at h
      have htot := hasSum_sum (s := Finset.univ) fun j _ ↦ hterm j
      refine htot.congr_fun fun n ↦ ?_
      simp only [Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum]
    have hdiff_sum : HasSum (fun n : ℕ ↦ w n * ((P ^ n *ᵥ f) r - (P ^ n *ᵥ f) s))
        ((NormedSpace.exp (t • Q) *ᵥ f) r - (NormedSpace.exp (t • Q) *ᵥ f) s) := by
      simpa [mul_sub] using (hmulVec_sum r).sub (hmulVec_sum s)
    have hlip_pow : ∀ n : ℕ, ∀ g : V → ℝ, IsLipOne g → IsLipOne (P ^ n *ᵥ g) := fun n ↦ by
      induction n with
      | zero => intro g hg; simpa using hg
      | succ n ih =>
        intro g hg
        rw [pow_succ, ← Matrix.mulVec_mulVec]
        exact ih _ (isLipOne_mulVec_of_wassersteinVec_le hP hcontr hg)
    have hbound : ∀ n : ℕ, |(P ^ n *ᵥ f) r - (P ^ n *ᵥ f) s| ≤ dist r s := fun n ↦
      (isLipOne_iff _).mp (hlip_pow n f hf) r s
    have hdist_sum : HasSum (fun n : ℕ ↦ w n * dist r s) (dist r s) := by
      simpa [one_mul] using hw_sum.mul_right (dist r s)
    have hle_pos : (NormedSpace.exp (t • Q) *ᵥ f) r - (NormedSpace.exp (t • Q) *ᵥ f) s ≤
        dist r s :=
      hasSum_le (fun n ↦ mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbound n))
        (hw_nonneg n)) hdiff_sum hdist_sum
    have hle_neg : -((NormedSpace.exp (t • Q) *ᵥ f) r - (NormedSpace.exp (t • Q) *ᵥ f) s) ≤
        dist r s :=
      hasSum_le (fun n ↦ by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hbound n)) (hw_nonneg n))
        hdiff_sum.neg hdist_sum
    exact abs_le.mpr ⟨by linarith, hle_pos⟩

/-- Continuous-time semigroup Wasserstein contraction: for `Q = lam • (P - 1)` with `0 ≤ lam`,
`P` row-stochastic satisfying `wassersteinVec (P r) (P s) ≤ dist r s`, and any `0 ≤ t`,
`wassersteinVec (p ᵥ* exp (t • Q)) (q ᵥ* exp (t • Q)) ≤ wassersteinVec p q`. -/
theorem wassersteinVec_vecMul_exp_smul_le_of_row_le {V : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace V] {P : Matrix V V ℝ} (hP : IsStochasticMatrix P)
    (hcontr : ∀ r s : V, wassersteinVec (P r) (P s) ≤ dist r s)
    {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t)
    {p q : V → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    wassersteinVec (p ᵥ* NormedSpace.exp (t • (lam • (P - 1))))
        (q ᵥ* NormedSpace.exp (t • (lam • (P - 1)))) ≤
      wassersteinVec p q := by
  have : Nonempty V := hp.nonempty
  have hQ : (lam • (P - 1)).IsMarkovGenerator := by
    rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero,
        smul_eq_mul]
      exact mul_nonneg hlam (hP.nonneg i j)
    · simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hP.row_sum i]
      have hsum1 : ∑ j : V, (1 : Matrix V V ℝ) i j = 1 := by
        rw [Finset.sum_eq_single i (fun _ _ hji ↦ Matrix.one_apply_ne hji.symm) (by simp)]
        exact Matrix.one_apply_eq i
      rw [hsum1, sub_self, mul_zero]
  have hpt := isProbDist_vecMul_exp_smul hp hQ ht
  have hqt := isProbDist_vecMul_exp_smul hq hQ ht
  obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_wassersteinVec_eq hpt.nonneg hqt.nonneg
    (hpt.sum_eq_one.trans hqt.sum_eq_one.symm)
  rw [← hfeq, ← Matrix.sub_vecMul, ← Matrix.dotProduct_mulVec]
  exact dotProduct_sub_le_wassersteinVec hp.nonneg hq.nonneg
    (hp.sum_eq_one.trans hq.sum_eq_one.symm)
    (isLipOne_exp_smul_mulVec_of_row_le hP hcontr hlam ht hf.isLipOne)

/-- Non-negativity of CTMC coarse Ricci curvature `ricciCurvatureCTMC Q r s` from semigroup
Wasserstein non-expansiveness `W₁(δ_rᵀ exp(u Q), δ_sᵀ exp(u Q)) ≤ dist r s` for all `u ≥ 0`. -/
theorem ricciCurvatureCTMC_nonneg_of_contraction {V : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace V] {Q : Matrix V V ℝ} (hQ : Q.IsMarkovGenerator) {r s : V}
    (hcontr : ∀ u : ℝ, 0 ≤ u →
      wassersteinVec (diracVec r ᵥ* NormedSpace.exp (u • Q))
        (diracVec s ᵥ* NormedSpace.exp (u • Q)) ≤ dist r s) :
    0 ≤ ricciCurvatureCTMC Q r s := by
  have : Nonempty V := ⟨r⟩
  have hderiv := hasDerivWithinAt_wassersteinVec_exp_smul
    (isProbDist_diracVec r) (isProbDist_diracVec s) hQ
  have hslope : Tendsto
      (slope (fun u : ℝ ↦
        wassersteinVec (diracVec r ᵥ* NormedSpace.exp (u • Q))
          (diracVec s ᵥ* NormedSpace.exp (u • Q))) 0)
      (𝓝[>] 0)
      (𝓝 (optimalPotentialsDerivSup (diracVec r) (diracVec s)
        (diracVec r ᵥ* Q) (diracVec s ᵥ* Q))) :=
    (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)).mp hderiv
  have hderiv_le : derivWithin
      (fun u : ℝ ↦
        wassersteinVec (diracVec r ᵥ* NormedSpace.exp (u • Q))
          (diracVec s ᵥ* NormedSpace.exp (u • Q)))
      (Set.Ioi 0) 0 ≤ 0 := by
    rw [derivWithin_wassersteinVec_exp_smul_eq (isProbDist_diracVec r) (isProbDist_diracVec s) hQ]
    refine le_of_tendsto hslope (eventually_nhdsWithin_of_forall fun u (hu : (0 : ℝ) < u) ↦ ?_)
    rw [slope_def_field, sub_zero]
    have h0 : wassersteinVec (diracVec r ᵥ* NormedSpace.exp ((0 : ℝ) • Q))
        (diracVec s ᵥ* NormedSpace.exp ((0 : ℝ) • Q)) = dist r s := by
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one]
      exact wassersteinVec_diracVec_eq_dist r s
    rw [h0]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hcontr u hu.le)) hu.le
  rw [ricciCurvatureCTMC_def]
  exact div_nonneg (neg_nonneg.mpr hderiv_le) dist_nonneg

end ContractionHelpers

section GeneralRemark

/-- In any additive commutative group with a pseudometric, additive translation invariance
`dist (z₁ + j) (z₂ + j) = dist z₁ z₂` is equivalent to the existence of a nonnegative function
`θ : G → ℝ` such that `dist z₁ z₂ = θ (z₁ - z₂)` for all `z₁, z₂ : G`. -/
theorem translationInvariant_dist_iff_exists_sub_map {G : Type*} [AddCommGroup G]
    [PseudoMetricSpace G] :
    (∀ z₁ z₂ j : G, dist (z₁ + j) (z₂ + j) = dist z₁ z₂) ↔
      ∃ θ : G → ℝ, (∀ z : G, 0 ≤ θ z) ∧ ∀ z₁ z₂ : G, dist z₁ z₂ = θ (z₁ - z₂) := by
  refine ⟨fun htrans ↦ ⟨fun z ↦ dist z 0, fun _ ↦ dist_nonneg, fun z₁ z₂ ↦ ?_⟩, ?_⟩
  · simpa [sub_eq_add_neg] using (htrans z₁ z₂ (-z₂)).symm
  · rintro ⟨θ, _, hθ⟩ z₁ z₂ j
    rw [hθ (z₁ + j) (z₂ + j), hθ z₁ z₂, add_sub_add_right_eq_sub]

/-- A map `ρ : G → ↥S` is the unique closest-point projection onto `S` if for every `z : G` and
every `s : ↥S` distinct from `ρ z`, `dist z (ρ z : G) < dist z (s : G)`. -/
def IsUniqueClosestProj {G : Type*} [PseudoMetricSpace G] (S : Finset G) (ρ : G → ↥S) : Prop :=
  ∀ z : G, ∀ s : ↥S, s ≠ ρ z → dist z (ρ z : G) < dist z (s : G)

/-- Definitional expansion of `IsUniqueClosestProj`. -/
theorem isUniqueClosestProj_def {G : Type*} [PseudoMetricSpace G] (S : Finset G) (ρ : G → ↥S) :
    IsUniqueClosestProj S ρ = ∀ z : G, ∀ s : ↥S, s ≠ ρ z → dist z (ρ z : G) < dist z (s : G) :=
  rfl

/-- Characterization of `IsUniqueClosestProj`. -/
@[simp, grind =]
theorem isUniqueClosestProj_iff {G : Type*} [PseudoMetricSpace G] (S : Finset G) (ρ : G → ↥S) :
    IsUniqueClosestProj S ρ ↔ ∀ z : G, ∀ s : ↥S, s ≠ ρ z → dist z (ρ z : G) < dist z (s : G) :=
  Iff.rfl

/-- A unique closest-point projection minimizes distance to `z` over all points in `S`. -/
theorem IsUniqueClosestProj.dist_le {G : Type*} [PseudoMetricSpace G] {S : Finset G}
    {ρ : G → ↥S} (hρ : IsUniqueClosestProj S ρ) (z : G) (s : ↥S) :
    dist z (ρ z : G) ≤ dist z (s : G) := by
  by_cases hs : s = ρ z
  · rw [hs]
  · exact (hρ z s hs).le

/-- Any point `s : ↥S` achieving `dist z s ≤ dist z (ρ z)` must equal `ρ z`. -/
theorem IsUniqueClosestProj.eq_of_dist_le {G : Type*} [PseudoMetricSpace G] {S : Finset G}
    {ρ : G → ↥S} (hρ : IsUniqueClosestProj S ρ) {z : G} {s : ↥S}
    (hs : dist z (s : G) ≤ dist z (ρ z : G)) : s = ρ z := by
  by_contra hne
  exact (hρ z s hne).not_ge hs

/-- A unique closest-point projection fixes every element of `S`. -/
theorem IsUniqueClosestProj.apply_coe {G : Type*} [PseudoMetricSpace G] {S : Finset G}
    {ρ : G → ↥S} (hρ : IsUniqueClosestProj S ρ) (s : ↥S) : ρ (s : G) = s :=
  (hρ.eq_of_dist_le (by simp [dist_self])).symm

/-- One-step discrete-time jump transition matrix `P` of a translation-invariant chain with jump
offset distribution `μJ : PMF G` truncated onto `S : Finset G` via projection `ρ : G → ↥S`.
Entry `(r, r')` is `∑' j : G, if ρ (r + j) = r' then (μJ j).toReal else 0`. -/
noncomputable def truncatedJumpMatrix {G : Type*} [Add G] {S : Finset G} (ρ : G → ↥S)
    (μJ : PMF G) : Matrix ↥S ↥S ℝ :=
  Matrix.of fun (r r' : ↥S) ↦
    ∑' j : G, Set.indicator {j : G | ρ (r.1 + j) = r'} (fun j ↦ (μJ j).toReal) j

/-- Definitional expansion of `truncatedJumpMatrix`. -/
theorem truncatedJumpMatrix_def {G : Type*} [Add G] {S : Finset G} (ρ : G → ↥S) (μJ : PMF G) :
    truncatedJumpMatrix ρ μJ =
      Matrix.of fun (r r' : ↥S) ↦
        ∑' j : G, Set.indicator {j : G | ρ (r.1 + j) = r'} (fun j ↦ (μJ j).toReal) j :=
  rfl

/-- Entrywise evaluation of `truncatedJumpMatrix`. -/
theorem truncatedJumpMatrix_apply {G : Type*} [Add G] {S : Finset G} [DecidableEq ↥S]
    (ρ : G → ↥S) (μJ : PMF G) (r r' : ↥S) :
    truncatedJumpMatrix ρ μJ r r' =
      ∑' j : G, if ρ (r.1 + j) = r' then (μJ j).toReal else 0 := by
  rw [truncatedJumpMatrix_def, Matrix.of_apply]
  refine tsum_congr fun j ↦ ?_
  by_cases h : ρ (r.1 + j) = r'
  · simp [h]
  · simp [h]

private lemma summable_pmf_toReal {G : Type*} (μ : PMF G) : Summable (fun j : G ↦ (μ j).toReal) :=
  ENNReal.summable_toReal μ.tsum_coe_ne_top

private lemma hasSum_pmf_toReal {G : Type*} (μ : PMF G) : HasSum (fun j : G ↦ (μ j).toReal) 1 := by
  have htsum : ∑' j : G, (μ j).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe, ENNReal.toReal_one]
  exact htsum ▸ (summable_pmf_toReal μ).hasSum

private lemma summable_pmf_toReal_mul_bounded {G : Type*} (μ : PMF G) {g : G → ℝ}
    {C : ℝ} (hg : ∀ j : G, |g j| ≤ C) :
    Summable (fun j : G ↦ (μ j).toReal * g j) := by
  refine .of_norm_bounded (g := fun j : G ↦ (μ j).toReal * C)
    ((summable_pmf_toReal μ).mul_right C) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hg j) ENNReal.toReal_nonneg

private lemma summable_truncatedJump_term {G : Type*} [Add G] {S : Finset G} [DecidableEq ↥S]
    (ρ : G → ↥S) (μJ : PMF G) (r r' : ↥S) :
    Summable (fun j : G ↦ if ρ (r.1 + j) = r' then (μJ j).toReal else 0) := by
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (summable_pmf_toReal μJ)
  · split_ifs <;> positivity
  · split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_nonneg

/-- Every entry of `truncatedJumpMatrix ρ μJ` is nonnegative. -/
theorem truncatedJumpMatrix_nonneg {G : Type*} [Add G] {S : Finset G} (ρ : G → ↥S) (μJ : PMF G)
    (r r' : ↥S) : 0 ≤ truncatedJumpMatrix ρ μJ r r' := by
  classical
  rw [truncatedJumpMatrix_apply]
  refine tsum_nonneg fun j ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Every row of `truncatedJumpMatrix ρ μJ` sums to `1`. -/
theorem sum_truncatedJumpMatrix_row {G : Type*} [Add G] {S : Finset G} (ρ : G → ↥S)
    (μJ : PMF G) (r : ↥S) : ∑ r' : ↥S, truncatedJumpMatrix ρ μJ r r' = 1 := by
  classical
  simp_rw [truncatedJumpMatrix_apply]
  rw [← Summable.tsum_finsetSum fun r' _ ↦ summable_truncatedJump_term ρ μJ r r']
  have hpoint : ∀ j : G,
      (∑ r' : ↥S, if ρ (r.1 + j) = r' then (μJ j).toReal else 0) = (μJ j).toReal := fun j ↦ by
    rw [Finset.sum_eq_single (ρ (r.1 + j)) (fun r' _ hr' ↦ by simp [Ne.symm hr']) (by simp)]
    simp
  simp_rw [hpoint]
  exact (hasSum_pmf_toReal μJ).tsum_eq

/-- The truncated one-step jump matrix `truncatedJumpMatrix ρ μJ` is row-stochastic. -/
theorem isStochasticMatrix_truncatedJumpMatrix {G : Type*} [Add G] {S : Finset G} (ρ : G → ↥S)
    (μJ : PMF G) : IsStochasticMatrix (truncatedJumpMatrix ρ μJ) :=
  (isStochasticMatrix_iff _).mpr
    ⟨truncatedJumpMatrix_nonneg ρ μJ, sum_truncatedJumpMatrix_row ρ μJ⟩

/-- Identification of the `r`-th row of `truncatedJumpMatrix ρ μJ` with the pushforward `PMF`
distribution `μJ.map (fun j ↦ ρ (r + j))`. -/
theorem truncatedJumpMatrix_eq_map_toProbDist {G : Type*} [Add G] {S : Finset G} (ρ : G → ↥S)
    (μJ : PMF G) (r r' : ↥S) :
    truncatedJumpMatrix ρ μJ r r' = (μJ.map fun j : G ↦ ρ (r.1 + j)).toProbDist r' := by
  rw [PMF.toProbDist_apply, PMF.map_apply,
    ENNReal.tsum_toReal_eq (fun j ↦ by split_ifs <;> simp [μJ.apply_ne_top])]
  rw [truncatedJumpMatrix_def, Matrix.of_apply]
  refine tsum_congr fun j ↦ ?_
  by_cases h : ρ (r.1 + j) = r'
  · have hmem : j ∈ {j : G | ρ (r.1 + j) = r'} := h
    rw [Set.indicator_of_mem hmem, ite_eq_left h.symm]
  · have hnmem : j ∉ {j : G | ρ (r.1 + j) = r'} := h
    rw [Set.indicator_of_notMem hnmem, ite_eq_right (Ne.symm h), ENNReal.toReal_zero]

/-- Expected value of any potential `f : ↥S → ℝ` under one jump from `r` in
`truncatedJumpMatrix ρ μJ`: `P r ⬝ᵥ f = ∑' j, (μJ j).toReal * f (ρ (r + j))`. -/
theorem truncatedJumpMatrix_row_dotProduct {G : Type*} [Add G] {S : Finset G} (ρ : G → ↥S)
    (μJ : PMF G) (r : ↥S) (f : ↥S → ℝ) :
    truncatedJumpMatrix ρ μJ r ⬝ᵥ f = ∑' j : G, (μJ j).toReal * f (ρ (r.1 + j)) := by
  classical
  rw [dotProduct]
  have hterm : ∀ r' : ↥S, truncatedJumpMatrix ρ μJ r r' * f r' =
      ∑' j : G, if ρ (r.1 + j) = r' then (μJ j).toReal * f r' else 0 := fun r' ↦ by
    rw [truncatedJumpMatrix_apply, ← tsum_mul_right]
    refine tsum_congr fun j ↦ ?_
    split_ifs <;> simp
  simp_rw [hterm]
  have hsumm : ∀ r' : ↥S, Summable (fun j : G ↦
      if ρ (r.1 + j) = r' then (μJ j).toReal * f r' else 0) := fun r' ↦ by
    refine .of_norm_bounded (g := fun j : G ↦ (μJ j).toReal * |f r'|)
      ((summable_pmf_toReal μJ).mul_right |f r'|) fun j ↦ ?_
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    · simp [mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)]
  rw [← Summable.tsum_finsetSum fun r' _ ↦ hsumm r']
  refine tsum_congr fun j ↦ ?_
  rw [Finset.sum_eq_single (ρ (r.1 + j)) (fun r' _ hr' ↦ by simp [Ne.symm hr']) (by simp)]
  simp

/-- Continuous-time generator `Q = λ • (P - 1)` of a translation-invariant CTMC with jump rate
`lam`, jump offset law `μJ : PMF G`, and truncation projection `ρ : G → ↥S`. -/
noncomputable def truncatedTransInvGenerator {G : Type*} [Add G] {S : Finset G} [DecidableEq ↥S]
    (lam : ℝ) (ρ : G → ↥S) (μJ : PMF G) : Matrix ↥S ↥S ℝ :=
  lam • (truncatedJumpMatrix ρ μJ - 1)

/-- Definitional expansion of `truncatedTransInvGenerator`. -/
theorem truncatedTransInvGenerator_def {G : Type*} [Add G] {S : Finset G} [DecidableEq ↥S]
    (lam : ℝ) (ρ : G → ↥S) (μJ : PMF G) :
    truncatedTransInvGenerator lam ρ μJ = lam • (truncatedJumpMatrix ρ μJ - 1) :=
  rfl

/-- Entrywise evaluation of `truncatedTransInvGenerator`. -/
theorem truncatedTransInvGenerator_apply {G : Type*} [Add G] {S : Finset G} [DecidableEq ↥S]
    (lam : ℝ) (ρ : G → ↥S) (μJ : PMF G) (r r' : ↥S) :
    truncatedTransInvGenerator lam ρ μJ r r' =
      lam * (truncatedJumpMatrix ρ μJ r r' - (if r = r' then 1 else 0)) := by
  rw [truncatedTransInvGenerator_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul]

/-- The truncated generator `truncatedTransInvGenerator lam ρ μJ` coincides with the standard
conservative rate matrix `stdRateMatrix (fun r r' ↦ lam * truncatedJumpMatrix ρ μJ r r')`. -/
theorem truncatedTransInvGenerator_eq_stdRateMatrix {G : Type*} [Add G] {S : Finset G}
    [DecidableEq ↥S] (lam : ℝ) (ρ : G → ↥S) (μJ : PMF G) :
    truncatedTransInvGenerator lam ρ μJ =
      stdRateMatrix (fun r r' ↦ lam * truncatedJumpMatrix ρ μJ r r') := by
  ext r r'
  by_cases hrr : r = r'
  · subst hrr
    rw [truncatedTransInvGenerator_apply, ite_eq_left rfl, stdRateMatrix_diag]
    have hrow : truncatedJumpMatrix ρ μJ r r +
        ∑ k ∈ Finset.univ.erase r, truncatedJumpMatrix ρ μJ r k = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      exact sum_truncatedJumpMatrix_row ρ μJ r
    have hsub : truncatedJumpMatrix ρ μJ r r - 1 =
        -∑ k ∈ Finset.univ.erase r, truncatedJumpMatrix ρ μJ r k := by linarith
    rw [hsub, ← Finset.mul_sum]
    ring
  · rw [truncatedTransInvGenerator_apply, ite_eq_right hrr, sub_zero, stdRateMatrix_of_ne _ hrr]

/-- For every nonnegative jump rate `0 ≤ lam`, `truncatedTransInvGenerator lam ρ μJ` is a
conservative Markov generator. -/
theorem isMarkovGenerator_truncatedTransInvGenerator {G : Type*} [Add G] {S : Finset G}
    [DecidableEq ↥S] {lam : ℝ} (hlam : 0 ≤ lam) (ρ : G → ↥S) (μJ : PMF G) :
    (truncatedTransInvGenerator lam ρ μJ).IsMarkovGenerator := by
  rw [truncatedTransInvGenerator_eq_stdRateMatrix]
  exact isMarkovGenerator_stdRateMatrix fun r r' ↦
    mul_nonneg hlam (truncatedJumpMatrix_nonneg ρ μJ r r')

/-- Synchronous-coupling one-step Wasserstein contraction: if `dist` on `G` is translation
invariant and `ρ : G → ↥S` is non-expansive (`1`-Lipschitz), then
`W₁(P r, P s) ≤ dist r s` for `P = truncatedJumpMatrix ρ μJ`. -/
theorem wassersteinVec_truncatedJumpMatrix_le {G : Type*} [AddCommGroup G] [PseudoMetricSpace G]
    {S : Finset G} {ρ : G → ↥S}
    (htrans : ∀ z₁ z₂ j : G, dist (z₁ + j) (z₂ + j) = dist z₁ z₂)
    (hlip : ∀ z₁ z₂ : G, dist (ρ z₁ : G) (ρ z₂ : G) ≤ dist z₁ z₂)
    (μJ : PMF G) (r s : ↥S) :
    wassersteinVec (truncatedJumpMatrix ρ μJ r) (truncatedJumpMatrix ρ μJ s) ≤ dist r s := by
  have : Nonempty ↥S := ⟨r⟩
  have hP := isStochasticMatrix_truncatedJumpMatrix ρ μJ
  obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_wassersteinVec_eq (hP.nonneg r) (hP.nonneg s)
    ((hP.row_sum r).trans (hP.row_sum s).symm)
  rw [← hfeq, sub_dotProduct, truncatedJumpMatrix_row_dotProduct,
    truncatedJumpMatrix_row_dotProduct]
  have hsumm (u : ↥S) : Summable (fun j : G ↦ (μJ j).toReal * f (ρ ((u : G) + j))) :=
    summable_pmf_toReal_mul_bounded μJ fun j ↦ by
      rw [abs_of_nonneg (hf.nonneg _)]
      exact hf.le_stateDiam _
  rw [← (hsumm r).tsum_sub (hsumm s)]
  have hsum_dist : Summable (fun j : G ↦ (μJ j).toReal * dist r s) :=
    (summable_pmf_toReal μJ).mul_right (dist r s)
  have hle : ∑' j : G, ((μJ j).toReal * f (ρ ((r : G) + j)) -
        (μJ j).toReal * f (ρ ((s : G) + j))) ≤
      ∑' j : G, (μJ j).toReal * dist r s := by
    refine ((hsumm r).sub (hsumm s)).tsum_le_tsum (fun j ↦ ?_) hsum_dist
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hstep : f (ρ ((r : G) + j)) - f (ρ ((s : G) + j)) ≤
        dist (ρ ((r : G) + j)) (ρ ((s : G) + j)) :=
      (le_abs_self _).trans (hf.isLipOne _ _)
    exact hstep.trans ((hlip ((r : G) + j) ((s : G) + j)).trans_eq (htrans (r : G) (s : G) j))
  refine hle.trans_eq ?_
  rw [tsum_mul_right, (hasSum_pmf_toReal μJ).tsum_eq, one_mul]

/-- Semigroup Wasserstein contraction for any truncated translation-invariant CTMC whose ambient
metric is translation-invariant and whose projection `ρ` is non-expansive. -/
theorem wassersteinVec_vecMul_exp_smul_truncatedTransInvGenerator_le {G : Type*} [AddCommGroup G]
    [PseudoMetricSpace G] {S : Finset G} [DecidableEq ↥S] {ρ : G → ↥S}
    (htrans : ∀ z₁ z₂ j : G, dist (z₁ + j) (z₂ + j) = dist z₁ z₂)
    (hlip : ∀ z₁ z₂ : G, dist (ρ z₁ : G) (ρ z₂ : G) ≤ dist z₁ z₂)
    {lam : ℝ} (hlam : 0 ≤ lam) (μJ : PMF G) {t : ℝ} (ht : 0 ≤ t)
    {p q : ↥S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    wassersteinVec (p ᵥ* NormedSpace.exp (t • truncatedTransInvGenerator lam ρ μJ))
        (q ᵥ* NormedSpace.exp (t • truncatedTransInvGenerator lam ρ μJ)) ≤
      wassersteinVec p q := by
  rw [truncatedTransInvGenerator_def]
  exact wassersteinVec_vecMul_exp_smul_le_of_row_le (isStochasticMatrix_truncatedJumpMatrix ρ μJ)
    (wassersteinVec_truncatedJumpMatrix_le htrans hlip μJ) hlam ht hp hq

/-- Specialization of semigroup Wasserstein contraction to Dirac initial distributions
`δ_r, δ_s`. -/
theorem wassersteinVec_diracVec_exp_smul_truncatedTransInvGenerator_le {G : Type*} [AddCommGroup G]
    [PseudoMetricSpace G] {S : Finset G} [DecidableEq ↥S] {ρ : G → ↥S}
    (htrans : ∀ z₁ z₂ j : G, dist (z₁ + j) (z₂ + j) = dist z₁ z₂)
    (hlip : ∀ z₁ z₂ : G, dist (ρ z₁ : G) (ρ z₂ : G) ≤ dist z₁ z₂)
    {lam : ℝ} (hlam : 0 ≤ lam) (μJ : PMF G) {t : ℝ} (ht : 0 ≤ t) (r s : ↥S) :
    wassersteinVec (diracVec r ᵥ* NormedSpace.exp (t • truncatedTransInvGenerator lam ρ μJ))
        (diracVec s ᵥ* NormedSpace.exp (t • truncatedTransInvGenerator lam ρ μJ)) ≤
      dist r s :=
  (wassersteinVec_vecMul_exp_smul_truncatedTransInvGenerator_le htrans hlip hlam μJ ht
    (isProbDist_diracVec r) (isProbDist_diracVec s)).trans_eq (wassersteinVec_diracVec_eq_dist r s)

/-- Pairwise coarse Ricci curvature of `truncatedTransInvGenerator lam ρ μJ` is nonnegative for
every pair `r, s : ↥S` when `dist` is translation-invariant and `ρ` is non-expansive. -/
theorem ricciCurvatureCTMC_truncatedTransInvGenerator_nonneg {G : Type*} [AddCommGroup G]
    [PseudoMetricSpace G] {S : Finset G} [DecidableEq ↥S] {ρ : G → ↥S}
    (htrans : ∀ z₁ z₂ j : G, dist (z₁ + j) (z₂ + j) = dist z₁ z₂)
    (hlip : ∀ z₁ z₂ : G, dist (ρ z₁ : G) (ρ z₂ : G) ≤ dist z₁ z₂)
    {lam : ℝ} (hlam : 0 ≤ lam) (μJ : PMF G) (r s : ↥S) :
    0 ≤ ricciCurvatureCTMC (truncatedTransInvGenerator lam ρ μJ) r s :=
  ricciCurvatureCTMC_nonneg_of_contraction
    (isMarkovGenerator_truncatedTransInvGenerator hlam ρ μJ)
    fun _ hu ↦ wassersteinVec_diracVec_exp_smul_truncatedTransInvGenerator_le
      htrans hlip hlam μJ hu r s

/-- Global minimum coarse Ricci curvature `underline{κ}(Q) ≥ 0` for a truncated CTMC with
translation-invariant ambient metric and non-expansive projection `ρ : G → ↥S`. -/
theorem minRicciCurvatureCTMC_truncatedTransInvGenerator_nonneg {G : Type*} [AddCommGroup G]
    [MetricSpace G] {S : Finset G} [Nontrivial ↥S] [DecidableEq ↥S] {ρ : G → ↥S}
    (htrans : ∀ z₁ z₂ j : G, dist (z₁ + j) (z₂ + j) = dist z₁ z₂)
    (hlip : ∀ z₁ z₂ : G, dist (ρ z₁ : G) (ρ z₂ : G) ≤ dist z₁ z₂)
    {lam : ℝ} (hlam : 0 ≤ lam) (μJ : PMF G) :
    0 ≤ minRicciCurvatureCTMC (truncatedTransInvGenerator lam ρ μJ) :=
  (le_minRicciCurvatureCTMC_iff _ 0).mpr fun r s _ ↦
    ricciCurvatureCTMC_truncatedTransInvGenerator_nonneg htrans hlip hlam μJ r s

/-- Remark formulation: if the metric on `G` satisfies `dist z₁ z₂ = θ (z₁ - z₂)` for some
`θ : G → ℝ` and `ρ : G → ↥S` is non-expansive, then `underline{κ}(Q) ≥ 0`. -/
theorem minRicciCurvatureCTMC_truncatedTransInvGenerator_nonneg_of_sub_map {G : Type*}
    [AddCommGroup G] [MetricSpace G] {S : Finset G} [Nontrivial ↥S] [DecidableEq ↥S]
    {ρ : G → ↥S} (θ : G → ℝ) (hθ : ∀ z₁ z₂ : G, dist z₁ z₂ = θ (z₁ - z₂))
    (hlip : ∀ z₁ z₂ : G, dist (ρ z₁ : G) (ρ z₂ : G) ≤ dist z₁ z₂)
    {lam : ℝ} (hlam : 0 ≤ lam) (μJ : PMF G) :
    0 ≤ minRicciCurvatureCTMC (truncatedTransInvGenerator lam ρ μJ) :=
  minRicciCurvatureCTMC_truncatedTransInvGenerator_nonneg
    ((translationInvariant_dist_iff_exists_sub_map.mpr ⟨θ, fun z ↦ by
      have h0 : 0 ≤ dist z 0 := dist_nonneg
      simpa [hθ z 0] using h0, hθ⟩))
    hlip hlam μJ

end GeneralRemark

/-! ### 2. Integer lattice with Euclidean metric and axis-aligned box truncation -/

section EuclideanLatticeAndBox

/-- Canonical embedding of the Euclidean integer lattice `PiLp 2 (fun _ : Fin d ↦ ℤ)` into
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def intToEuclidean {d : ℕ} (z : PiLp 2 (fun _ : Fin d ↦ ℤ)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (z i : ℝ)

/-- Definitional expansion of `intToEuclidean`. -/
theorem intToEuclidean_def {d : ℕ} (z : PiLp 2 (fun _ : Fin d ↦ ℤ)) :
    intToEuclidean z = WithLp.toLp 2 fun i ↦ (z i : ℝ) :=
  rfl

/-- Coordinate evaluation of `intToEuclidean`. -/
@[simp, grind =]
theorem intToEuclidean_apply {d : ℕ} (z : PiLp 2 (fun _ : Fin d ↦ ℤ)) (i : Fin d) :
    intToEuclidean z i = (z i : ℝ) :=
  rfl

private lemma piLp_int_add_apply {d : ℕ} (x y : PiLp 2 (fun _ : Fin d ↦ ℤ)) (i : Fin d) :
    (x + y) i = x i + y i :=
  rfl

/-- Distance on `PiLp 2 (fun _ : Fin d ↦ ℤ)` equals `√(∑ i, ((x i : ℝ) - (y i : ℝ)) ^ 2)`. -/
theorem dist_piLp_int_eq_sqrt_sum {d : ℕ} (x y : PiLp 2 (fun _ : Fin d ↦ ℤ)) :
    dist x y = √(∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [PiLp.dist_eq_sum hp]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Int.dist_eq, Real.rpow_two, sq_abs]

private lemma dist_sq_piLp_int_eq {d : ℕ} (x y : PiLp 2 (fun _ : Fin d ↦ ℤ)) :
    dist x y ^ 2 = ∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2 := by
  rw [dist_piLp_int_eq_sqrt_sum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- `intToEuclidean` is an isometric embedding into `EuclideanSpace ℝ (Fin d)`. -/
theorem isometry_intToEuclidean (d : ℕ) : Isometry (intToEuclidean (d := d)) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [EuclideanSpace.dist_eq, dist_piLp_int_eq_sqrt_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intToEuclidean_apply, intToEuclidean_apply, Real.dist_eq, sq_abs]

/-- The metric on `PiLp 2 (fun _ : Fin d ↦ ℤ)` agrees with the Euclidean $L^2$ norm
`‖intToEuclidean x - intToEuclidean y‖`. -/
theorem dist_piLp_int_eq_norm {d : ℕ} (x y : PiLp 2 (fun _ : Fin d ↦ ℤ)) :
    dist x y = ‖intToEuclidean x - intToEuclidean y‖ := by
  rw [← dist_eq_norm, (isometry_intToEuclidean d).dist_eq x y]

/-- The Euclidean metric on `PiLp 2 (fun _ : Fin d ↦ ℤ)` is invariant under translations. -/
theorem dist_add_right_piLp_int {d : ℕ} (x y j : PiLp 2 (fun _ : Fin d ↦ ℤ)) :
    dist (x + j) (y + j) = dist x y := by
  simp only [dist_piLp_int_eq_sqrt_sum, piLp_int_add_apply, Int.cast_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Integer coordinate clamping of `z` onto the closed interval `[a, b]`. -/
def clampInt (a b z : ℤ) : ℤ :=
  max a (min b z)

/-- Definitional expansion of `clampInt`. -/
theorem clampInt_def (a b z : ℤ) : clampInt a b z = max a (min b z) :=
  rfl

/-- Lower bound `a ≤ clampInt a b z`. -/
theorem le_clampInt (a b z : ℤ) : a ≤ clampInt a b z :=
  le_max_left a (min b z)

/-- Upper bound `clampInt a b z ≤ b` whenever `a ≤ b`. -/
theorem clampInt_le {a b : ℤ} (hab : a ≤ b) (z : ℤ) : clampInt a b z ≤ b :=
  max_le hab (min_le_left b z)

/-- Clamping fixes every integer in `[a, b]`. -/
theorem clampInt_eq_self {a b z : ℤ} (ha : a ≤ z) (hb : z ≤ b) : clampInt a b z = z := by
  rw [clampInt_def, min_eq_right hb, max_eq_right ha]

/-- Strictly minimal distance property for 1D integer clamping: if `s ∈ [a, b]` and
`s ≠ clampInt a b z`, then `|(z : ℝ) - clampInt a b z| < |(z : ℝ) - s|`. -/
theorem abs_sub_clampInt_lt {a b s z : ℤ} (hab : a ≤ b) (hsa : a ≤ s) (hsb : s ≤ b)
    (hne : s ≠ clampInt a b z) :
    |(z : ℝ) - (clampInt a b z : ℝ)| < |(z : ℝ) - (s : ℝ)| := by
  have hint : |z - clampInt a b z| < |z - s| := by
    rcases lt_or_ge z a with hza | haz
    · have hc : clampInt a b z = a := by
        rw [clampInt_def, min_eq_right (hza.le.trans hab), max_eq_left hza.le]
      rw [hc] at hne ⊢
      rw [abs_of_neg (by omega), abs_of_neg (by omega)]
      omega
    · rcases le_or_gt z b with hzb | hbz
      · have hc : clampInt a b z = z := clampInt_eq_self haz hzb
        rw [hc] at hne ⊢
        rw [sub_self, abs_zero]
        exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
      · have hc : clampInt a b z = b := by
          rw [clampInt_def, min_eq_left hbz.le, max_eq_right hab]
        rw [hc] at hne ⊢
        rw [abs_of_pos (by omega), abs_of_pos (by omega)]
        omega
  exact_mod_cast hint

/-- 1D clamping is $1$-Lipschitz: `|(clampInt a b z₁ : ℝ) - clampInt a b z₂| ≤ |z₁ - z₂|`. -/
theorem abs_clampInt_sub_clampInt_le {a b : ℤ} (hab : a ≤ b) (z₁ z₂ : ℤ) :
    |(clampInt a b z₁ : ℝ) - (clampInt a b z₂ : ℝ)| ≤ |(z₁ : ℝ) - (z₂ : ℝ)| := by
  have hint : |clampInt a b z₁ - clampInt a b z₂| ≤ |z₁ - z₂| := by
    rcases le_total z₁ z₂ with h12 | h21
    · rw [abs_of_nonpos (sub_nonpos.mpr h12), abs_le]
      constructor <;> rw [clampInt_def, clampInt_def, max_def, min_def] <;> split_ifs <;> omega
    · rw [abs_of_nonneg (sub_nonneg.mpr h21), abs_le]
      constructor <;> rw [clampInt_def, clampInt_def, max_def, min_def] <;> split_ifs <;> omega
  exact_mod_cast hint

/-- Finite axis-aligned integer box `([l₁, u₁] × ... × [l_d, u_d]) ∩ ℤ^d` inside
`PiLp 2 (fun _ : Fin d ↦ ℤ)`. -/
def intAxisBox {d : ℕ} (l u : Fin d → ℤ) : Finset (PiLp 2 (fun _ : Fin d ↦ ℤ)) :=
  (Fintype.piFinset fun i : Fin d ↦ Finset.Icc (l i) (u i)).map
    (WithLp.equiv 2 (Fin d → ℤ)).symm.toEmbedding

/-- Definitional expansion of `intAxisBox`. -/
theorem intAxisBox_def {d : ℕ} (l u : Fin d → ℤ) :
    intAxisBox l u =
      (Fintype.piFinset fun i : Fin d ↦ Finset.Icc (l i) (u i)).map
        (WithLp.equiv 2 (Fin d → ℤ)).symm.toEmbedding :=
  rfl

/-- Membership characterization for `intAxisBox`. -/
@[simp, grind =]
theorem mem_intAxisBox_iff {d : ℕ} {l u : Fin d → ℤ} {z : PiLp 2 (fun _ : Fin d ↦ ℤ)} :
    z ∈ intAxisBox l u ↔ ∀ i : Fin d, l i ≤ z i ∧ z i ≤ u i := by
  rw [intAxisBox_def, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have hxi := (Fintype.mem_piFinset.mp hx) i
    simpa [Finset.mem_Icc] using hxi
  · intro hz
    refine ⟨z.ofLp, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (hz i), ?_⟩
    exact WithLp.toLp_ofLp 2 z

/-- Nonemptiness of `intAxisBox l u` whenever `l i ≤ u i` for every coordinate `i`. -/
theorem intAxisBox_nonempty {d : ℕ} {l u : Fin d → ℤ} (hl : ∀ i, l i ≤ u i) :
    (intAxisBox l u).Nonempty :=
  ⟨WithLp.toLp 2 l, mem_intAxisBox_iff.mpr fun i ↦ ⟨le_rfl, hl i⟩⟩

/-- Existence of a coordinate with `l i < u i` yields a `Nontrivial` box `↥(intAxisBox l u)`. -/
theorem nontrivial_intAxisBox_of_lt {d : ℕ} {l u : Fin d → ℤ} (hl : ∀ i, l i ≤ u i)
    (hlt : ∃ i, l i < u i) : Nontrivial ↥(intAxisBox l u) := by
  obtain ⟨i₀, hi₀⟩ := hlt
  refine ⟨⟨⟨WithLp.toLp 2 l, mem_intAxisBox_iff.mpr fun i ↦ ⟨le_rfl, hl i⟩⟩,
    ⟨WithLp.toLp 2 u, mem_intAxisBox_iff.mpr fun i ↦ ⟨hl i, le_rfl⟩⟩, ?_⟩⟩
  intro h
  have hc := congrArg (fun p : ↥(intAxisBox l u) ↦ (p : PiLp 2 (fun _ : Fin d ↦ ℤ)) i₀) h
  dsimp only [PiLp.toLp_apply] at hc
  exact hi₀.ne hc

/-- Characterization of nontriviality of `↥(intAxisBox l u)` when `∀ i, l i ≤ u i`. -/
theorem nontrivial_intAxisBox_iff {d : ℕ} {l u : Fin d → ℤ} (hl : ∀ i, l i ≤ u i) :
    Nontrivial ↥(intAxisBox l u) ↔ ∃ i, l i < u i := by
  refine ⟨fun ⟨⟨x, y, hxy⟩⟩ ↦ ?_, nontrivial_intAxisBox_of_lt hl⟩
  have hne : (x : PiLp 2 (fun _ : Fin d ↦ ℤ)) ≠ (y : PiLp 2 (fun _ : Fin d ↦ ℤ)) :=
    fun h ↦ hxy (Subtype.ext h)
  by_contra! hle
  apply hne
  apply PiLp.ext
  intro i
  have hxeq : u i = l i := le_antisymm (hle i) (hl i)
  have hx := mem_intAxisBox_iff.mp x.2 i
  have hy := mem_intAxisBox_iff.mp y.2 i
  have hxl : (x : PiLp 2 (fun _ : Fin d ↦ ℤ)) i = l i := le_antisymm (hx.2.trans_eq hxeq) hx.1
  have hyl : (y : PiLp 2 (fun _ : Fin d ↦ ℤ)) i = l i := le_antisymm (hy.2.trans_eq hxeq) hy.1
  exact hxl.trans hyl.symm

/-- Coordinate-wise closest-point projection `boxProj l u hl` from `PiLp 2 (fun _ : Fin d ↦ ℤ)`
onto `↥(intAxisBox l u)`. -/
def boxProj {d : ℕ} (l u : Fin d → ℤ) (hl : ∀ i, l i ≤ u i)
    (z : PiLp 2 (fun _ : Fin d ↦ ℤ)) : ↥(intAxisBox l u) :=
  ⟨WithLp.toLp 2 (fun i ↦ clampInt (l i) (u i) (z i)),
    mem_intAxisBox_iff.mpr fun i ↦ ⟨le_clampInt _ _ _, clampInt_le (hl i) _⟩⟩

/-- Definitional expansion of `boxProj`. -/
theorem boxProj_def {d : ℕ} (l u : Fin d → ℤ) (hl : ∀ i, l i ≤ u i)
    (z : PiLp 2 (fun _ : Fin d ↦ ℤ)) :
    boxProj l u hl z =
      ⟨WithLp.toLp 2 (fun i ↦ clampInt (l i) (u i) (z i)),
        mem_intAxisBox_iff.mpr fun i ↦ ⟨le_clampInt _ _ _, clampInt_le (hl i) _⟩⟩ :=
  rfl

/-- Coordinate evaluation of `boxProj`. -/
@[simp, grind =]
theorem boxProj_coe_apply {d : ℕ} (l u : Fin d → ℤ) (hl : ∀ i, l i ≤ u i)
    (z : PiLp 2 (fun _ : Fin d ↦ ℤ)) (i : Fin d) :
    (boxProj l u hl z : PiLp 2 (fun _ : Fin d ↦ ℤ)) i = clampInt (l i) (u i) (z i) :=
  rfl

/-- `boxProj` fixes every element of `intAxisBox l u`. -/
@[simp, grind =]
theorem boxProj_coe {d : ℕ} (l u : Fin d → ℤ) (hl : ∀ i, l i ≤ u i)
    (s : ↥(intAxisBox l u)) :
    boxProj l u hl (s : PiLp 2 (fun _ : Fin d ↦ ℤ)) = s := by
  ext i
  rw [boxProj_coe_apply]
  have hs := mem_intAxisBox_iff.mp s.2 i
  exact clampInt_eq_self hs.1 hs.2

/-- `boxProj l u hl` is the unique closest-point projection onto `intAxisBox l u` in the
Euclidean $L^2$ distance. -/
theorem isUniqueClosestProj_boxProj {d : ℕ} (l u : Fin d → ℤ) (hl : ∀ i, l i ≤ u i) :
    IsUniqueClosestProj (intAxisBox l u) (boxProj l u hl) := by
  rw [isUniqueClosestProj_iff]
  intro z s hs
  have hne : (s : PiLp 2 (fun _ : Fin d ↦ ℤ)) ≠
      (boxProj l u hl z : PiLp 2 (fun _ : Fin d ↦ ℤ)) :=
    fun h ↦ hs (Subtype.ext h)
  have hcoord : ∃ i₀ : Fin d,
      (s : PiLp 2 (fun _ : Fin d ↦ ℤ)) i₀ ≠
        (boxProj l u hl z : PiLp 2 (fun _ : Fin d ↦ ℤ)) i₀ := by
    by_contra! hall
    exact hne (PiLp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hcoord
  have hsq_le : ∀ i : Fin d,
      ((z i : ℝ) - ((boxProj l u hl z : PiLp 2 (fun _ : Fin d ↦ ℤ)) i : ℝ)) ^ 2 ≤
        ((z i : ℝ) - ((s : PiLp 2 (fun _ : Fin d ↦ ℤ)) i : ℝ)) ^ 2 := fun i ↦ by
    rw [boxProj_coe_apply]
    have hsi := mem_intAxisBox_iff.mp s.2 i
    by_cases heq : (s : PiLp 2 (fun _ : Fin d ↦ ℤ)) i = clampInt (l i) (u i) (z i)
    · rw [heq]
    · have hlt := abs_sub_clampInt_lt (hl i) hsi.1 hsi.2 heq
      rw [← sq_abs ((z i : ℝ) - (clampInt (l i) (u i) (z i) : ℝ)),
        ← sq_abs ((z i : ℝ) - ((s : PiLp 2 (fun _ : Fin d ↦ ℤ)) i : ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
  have hsq_lt :
      ((z i₀ : ℝ) - ((boxProj l u hl z : PiLp 2 (fun _ : Fin d ↦ ℤ)) i₀ : ℝ)) ^ 2 <
        ((z i₀ : ℝ) - ((s : PiLp 2 (fun _ : Fin d ↦ ℤ)) i₀ : ℝ)) ^ 2 := by
    rw [boxProj_coe_apply] at hi₀ ⊢
    have hsi₀ := mem_intAxisBox_iff.mp s.2 i₀
    have hlt := abs_sub_clampInt_lt (hl i₀) hsi₀.1 hsi₀.2 hi₀
    rw [← sq_abs ((z i₀ : ℝ) - (clampInt (l i₀) (u i₀) (z i₀) : ℝ)),
      ← sq_abs ((z i₀ : ℝ) - ((s : PiLp 2 (fun _ : Fin d ↦ ℤ)) i₀ : ℝ))]
    exact sq_lt_sq' (by linarith [abs_nonneg ((z i₀ : ℝ) - (clampInt (l i₀) (u i₀) (z i₀) : ℝ))])
      hlt
  have hsum_lt : dist z (boxProj l u hl z : PiLp 2 (fun _ : Fin d ↦ ℤ)) ^ 2 <
      dist z (s : PiLp 2 (fun _ : Fin d ↦ ℤ)) ^ 2 := by
    rw [dist_sq_piLp_int_eq, dist_sq_piLp_int_eq]
    exact Finset.sum_lt_sum (fun i _ ↦ hsq_le i) ⟨i₀, Finset.mem_univ i₀, hsq_lt⟩
  exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsum_lt

/-- `boxProj l u hl` is $1$-Lipschitz (non-expansive) in the Euclidean $L^2$ metric. -/
theorem dist_boxProj_le {d : ℕ} (l u : Fin d → ℤ) (hl : ∀ i, l i ≤ u i)
    (z₁ z₂ : PiLp 2 (fun _ : Fin d ↦ ℤ)) :
    dist (boxProj l u hl z₁ : PiLp 2 (fun _ : Fin d ↦ ℤ))
        (boxProj l u hl z₂ : PiLp 2 (fun _ : Fin d ↦ ℤ)) ≤
      dist z₁ z₂ := by
  rw [dist_piLp_int_eq_sqrt_sum, dist_piLp_int_eq_sqrt_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [boxProj_coe_apply, boxProj_coe_apply]
  have h1 := abs_clampInt_sub_clampInt_le (hl i) (z₁ i) (z₂ i)
  rw [← sq_abs ((clampInt (l i) (u i) (z₁ i) : ℝ) - (clampInt (l i) (u i) (z₂ i) : ℝ)),
    ← sq_abs ((z₁ i : ℝ) - (z₂ i : ℝ))]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- Subtype-distance version of Euclidean non-expansiveness for `boxProj`. -/
theorem dist_boxProj_subtype_le {d : ℕ} (l u : Fin d → ℤ) (hl : ∀ i, l i ≤ u i)
    (z₁ z₂ : PiLp 2 (fun _ : Fin d ↦ ℤ)) :
    dist (boxProj l u hl z₁) (boxProj l u hl z₂) ≤ dist z₁ z₂ :=
  dist_boxProj_le l u hl z₁ z₂

end EuclideanLatticeAndBox

/-! ### 3. Non-negative Ricci curvature for truncated translation-invariant CTMCs -/

section BoxMainTheorem

/-- For any jump rate `0 ≤ lam` and jump distribution `μJ`, the truncated translation-invariant
CTMC on an axis-aligned integer box has a valid Markov generator. -/
theorem isMarkovGenerator_truncatedTransInvGenerator_box {d : ℕ} {l u : Fin d → ℤ}
    (hl : ∀ i, l i ≤ u i) {lam : ℝ} (hlam : 0 ≤ lam) (μJ : PMF (PiLp 2 (fun _ : Fin d ↦ ℤ))) :
    (truncatedTransInvGenerator lam (boxProj l u hl) μJ).IsMarkovGenerator :=
  isMarkovGenerator_truncatedTransInvGenerator hlam (boxProj l u hl) μJ

/-- Semigroup Wasserstein contraction for a translation-invariant CTMC truncated to an
axis-aligned integer box `intAxisBox l u` under the Euclidean distance. -/
theorem wassersteinVec_vecMul_exp_smul_box_le {d : ℕ} {l u : Fin d → ℤ} (hl : ∀ i, l i ≤ u i)
    {lam : ℝ} (hlam : 0 ≤ lam) (μJ : PMF (PiLp 2 (fun _ : Fin d ↦ ℤ))) {t : ℝ} (ht : 0 ≤ t)
    {p q : ↥(intAxisBox l u) → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    wassersteinVec
        (p ᵥ* NormedSpace.exp (t • truncatedTransInvGenerator lam (boxProj l u hl) μJ))
        (q ᵥ* NormedSpace.exp (t • truncatedTransInvGenerator lam (boxProj l u hl) μJ)) ≤
      wassersteinVec p q :=
  wassersteinVec_vecMul_exp_smul_truncatedTransInvGenerator_le dist_add_right_piLp_int
    (dist_boxProj_le l u hl) hlam μJ ht hp hq

/-- Pairwise coarse Ricci curvature `κ(r, s) ≥ 0` for a translation-invariant CTMC truncated to
an axis-aligned integer box `intAxisBox l u` with the Euclidean distance. -/
theorem ricciCurvatureCTMC_truncatedTransInvGenerator_box_nonneg {d : ℕ} {l u : Fin d → ℤ}
    (hl : ∀ i, l i ≤ u i) {lam : ℝ} (hlam : 0 ≤ lam) (μJ : PMF (PiLp 2 (fun _ : Fin d ↦ ℤ)))
    (r s : ↥(intAxisBox l u)) :
    0 ≤ ricciCurvatureCTMC (truncatedTransInvGenerator lam (boxProj l u hl) μJ) r s :=
  ricciCurvatureCTMC_truncatedTransInvGenerator_nonneg dist_add_right_piLp_int
    (dist_boxProj_le l u hl) hlam μJ r s

/-- Global minimum coarse Ricci curvature `underline{κ}(Q) ≥ 0` for any translation-invariant
CTMC with jump rate `lam ≥ 0` and jump offset law `μJ` on `ℤ^d` truncated to a nontrivial
axis-aligned box `S = ([l₁, u₁] × ... × [l_d, u_d]) ∩ ℤ^d` with the Euclidean $L^2$ metric. -/
theorem minRicciCurvatureCTMC_truncatedTransInvGenerator_box_nonneg {d : ℕ} {l u : Fin d → ℤ}
    (hl : ∀ i, l i ≤ u i) [Nontrivial ↥(intAxisBox l u)] {lam : ℝ} (hlam : 0 ≤ lam)
    (μJ : PMF (PiLp 2 (fun _ : Fin d ↦ ℤ))) :
    0 ≤ minRicciCurvatureCTMC (truncatedTransInvGenerator lam (boxProj l u hl) μJ) :=
  minRicciCurvatureCTMC_truncatedTransInvGenerator_nonneg dist_add_right_piLp_int
    (dist_boxProj_le l u hl) hlam μJ

end BoxMainTheorem

/-! ### 4. Intended-domain 2D witness and rate-sign sharpness benchmark -/

section Benchmarks

/-- Symmetric nearest-neighbor jump distribution on `ℤ^2` supported on `{(±1, 0), (0, ±1)}`. -/
noncomputable def gridTwoStepPMF : PMF (PiLp 2 (fun _ : Fin 2 ↦ ℤ)) :=
  (PMF.ofFintype (fun _ : Fin 4 ↦ (1 / 4 : ℝ≥0∞)) (by
    rw [Fin.sum_univ_four, one_div]
    rw [show (4 : ℝ≥0∞)⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹ = 4 * 4⁻¹ by ring]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))).map
    (fun k : Fin 4 ↦ WithLp.toLp 2 (match k with
      | 0 => ![1, 0]
      | 1 => ![-1, 0]
      | 2 => ![0, 1]
      | 3 => ![0, -1]))

/-- Non-vacuous 2D benchmark: the symmetric nearest-neighbor CTMC on `[-1, 1]^2 ⊆ ℤ^2` with jump
rate `4` is a genuine Markov generator with nonnegative global Ricci curvature `0 ≤ underline{κ}(Q)`
and non-zero off-diagonal transition rate from `(0, 0)` to `(1, 0)`. -/
theorem minRicciCurvatureCTMC_gridTwo_nonneg :
    let l : Fin 2 → ℤ := fun _ ↦ -1
    let u : Fin 2 → ℤ := fun _ ↦ 1
    let hl : ∀ i : Fin 2, l i ≤ u i := fun _ ↦ by norm_num
    let _ : Nontrivial ↥(intAxisBox l u) :=
      nontrivial_intAxisBox_of_lt hl ⟨0, by norm_num⟩
    let Q := truncatedTransInvGenerator (4 : ℝ) (boxProj l u hl) gridTwoStepPMF
    let r₀ : ↥(intAxisBox l u) :=
      ⟨WithLp.toLp 2 ![0, 0], mem_intAxisBox_iff.mpr fun i ↦ by fin_cases i <;> norm_num⟩
    let r₁ : ↥(intAxisBox l u) :=
      ⟨WithLp.toLp 2 ![1, 0], mem_intAxisBox_iff.mpr fun i ↦ by fin_cases i <;> norm_num⟩
    Q.IsMarkovGenerator ∧ 0 < Q r₀ r₁ ∧ 0 ≤ minRicciCurvatureCTMC Q := by
  intro l u hl _ Q r₀ r₁
  have hgen : Q.IsMarkovGenerator :=
    isMarkovGenerator_truncatedTransInvGenerator_box hl (by norm_num) gridTwoStepPMF
  have hcurv : 0 ≤ minRicciCurvatureCTMC Q :=
    minRicciCurvatureCTMC_truncatedTransInvGenerator_box_nonneg hl (by norm_num) gridTwoStepPMF
  have hrate : 0 < Q r₀ r₁ := by
    classical
    have hne : r₀ ≠ r₁ := by
      intro h
      have hc := congrArg (fun p : ↥(intAxisBox l u) ↦ (p : PiLp 2 (fun _ : Fin 2 ↦ ℤ)) 0) h
      dsimp only [r₀, r₁] at hc
      norm_num at hc
    rw [show Q = truncatedTransInvGenerator (4 : ℝ) (boxProj l u hl) gridTwoStepPMF from rfl,
      truncatedTransInvGenerator_apply, ite_eq_right hne, sub_zero,
      truncatedJumpMatrix_eq_map_toProbDist, PMF.toProbDist_apply]
    have hmap : (gridTwoStepPMF.map
        (fun j : PiLp 2 (fun _ : Fin 2 ↦ ℤ) ↦
          boxProj l u hl ((r₀ : PiLp 2 (fun _ : Fin 2 ↦ ℤ)) + j))) r₁ = (1 / 4 : ℝ≥0∞) := by
      rw [gridTwoStepPMF, PMF.map_comp, PMF.map_apply, tsum_fintype]
      simp only [Function.comp_apply, PMF.ofFintype_apply]
      rw [Fin.sum_univ_four]
      have h0 : r₁ = boxProj l u hl ((r₀ : PiLp 2 (fun _ : Fin 2 ↦ ℤ)) +
          WithLp.toLp 2 ![1, 0]) := by
        ext i
        fin_cases i <;> simp [r₀, r₁, l, u, clampInt]
      have h1 : r₁ ≠ boxProj l u hl ((r₀ : PiLp 2 (fun _ : Fin 2 ↦ ℤ)) +
          WithLp.toLp 2 ![-1, 0]) := by
        intro h
        have hc := congrArg (fun p : ↥(intAxisBox l u) ↦ (p : PiLp 2 (fun _ : Fin 2 ↦ ℤ)) 0) h
        simp [r₀, r₁, l, u, clampInt] at hc
      have h2 : r₁ ≠ boxProj l u hl ((r₀ : PiLp 2 (fun _ : Fin 2 ↦ ℤ)) +
          WithLp.toLp 2 ![0, 1]) := by
        intro h
        have hc := congrArg (fun p : ↥(intAxisBox l u) ↦ (p : PiLp 2 (fun _ : Fin 2 ↦ ℤ)) 0) h
        simp [r₀, r₁, l, u, clampInt] at hc
      have h3 : r₁ ≠ boxProj l u hl ((r₀ : PiLp 2 (fun _ : Fin 2 ↦ ℤ)) +
          WithLp.toLp 2 ![0, -1]) := by
        intro h
        have hc := congrArg (fun p : ↥(intAxisBox l u) ↦ (p : PiLp 2 (fun _ : Fin 2 ↦ ℤ)) 0) h
        simp [r₀, r₁, l, u, clampInt] at hc
      rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
      simp [one_div]
    rw [hmap]
    norm_num
  exact ⟨hgen, hrate, hcurv⟩

/-- Sharpness witness for the nonnegative jump-rate hypothesis `0 ≤ lam`: on the two-state box
`[0, 1] ⊆ ℤ^1` with deterministic unit jump `1`, setting `lam = -1` fails
`Matrix.IsMarkovGenerator`. -/
theorem not_isMarkovGenerator_neg_rate_box :
    let l : Fin 1 → ℤ := fun _ ↦ 0
    let u : Fin 1 → ℤ := fun _ ↦ 1
    let hl : ∀ i : Fin 1, l i ≤ u i := fun _ ↦ by norm_num
    let μJ : PMF (PiLp 2 (fun _ : Fin 1 ↦ ℤ)) := PMF.pure (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1))
    ¬ (truncatedTransInvGenerator (-1 : ℝ) (boxProj l u hl) μJ).IsMarkovGenerator := by
  intro l u hl μJ hgen
  let r₀ : ↥(intAxisBox l u) :=
    ⟨WithLp.toLp 2 (fun _ ↦ 0), mem_intAxisBox_iff.mpr fun _ ↦ ⟨le_rfl, by norm_num⟩⟩
  let r₁ : ↥(intAxisBox l u) :=
    ⟨WithLp.toLp 2 (fun _ ↦ 1), mem_intAxisBox_iff.mpr fun _ ↦ ⟨by norm_num, le_rfl⟩⟩
  have hne : r₀ ≠ r₁ := by
    intro h
    have hc := congrArg (fun p : ↥(intAxisBox l u) ↦ (p : PiLp 2 (fun _ : Fin 1 ↦ ℤ)) 0) h
    dsimp only [r₀, r₁] at hc
    norm_num at hc
  have hoff := hgen.offDiag hne
  rw [truncatedTransInvGenerator_apply, ite_eq_right hne, sub_zero,
    truncatedJumpMatrix_eq_map_toProbDist, PMF.toProbDist_apply,
    show μJ = PMF.pure (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)) from rfl, PMF.pure_map] at hoff
  have hproj : boxProj l u hl ((r₀ : PiLp 2 (fun _ : Fin 1 ↦ ℤ)) +
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℤ))) = r₁ := by
    ext i
    simp [r₀, r₁, l, u, clampInt]
  rw [hproj, PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one] at hoff
  norm_num at hoff

end Benchmarks

end Papers.arxiv_2512_16634
