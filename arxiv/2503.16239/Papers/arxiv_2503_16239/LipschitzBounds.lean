module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih-Yu Chang, "Generalized Double Operator Integrals: Finite Dimensions", arXiv:2503.16239v1,
https://arxiv.org/abs/2503.16239. Original paper copyright (c) 2025 Shih-Yu Chang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2503_16239.Perturbation

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Lipschitz Estimations for Matrix Functions via GDOI (Theorem 7)

This module formalizes Section 5.5 (Theorem 7) of Shih-Yu Chang, *Generalized Double Operator
Integrals: Finite Dimensions* (`arXiv:2503.16239v1`), combining the perturbation formula from
`Perturbation.lean` with the GDOI norm bounds from `NormBounds.lean`:

1. Hermitian upper and lower Lipschitz bounds (`lipschitz_norm_le_of_isHermitian`,
   `lipschitz_norm_ge_min_of_isHermitian`, plus disjoint-spectra forms).
2. General non-Hermitian Lipschitz upper bounds (`lipschitz_norm_le`,
   `lipschitz_norm_le_disj`, `lipschitz_norm_le_of_bounds`) with explicit spectral-projector
   and nilpotent-power weights.
3. Unconditional reverse-triangle lower bounds (`lipschitz_norm_lower_bound_perm`,
   `exists_lipschitz_norm_lower_bound_sorted`).
4. Explicit `2 × 2` counterexamples (`counterexample_thm_lipschitz_upper`,
   `counterexample_thm_lipschitz_lower`) showing that the projector-free upper bound and
   `min` lower bound of Theorem 7 fail for non-Hermitian matrices with oblique spectral
   projectors.

## Main declarations

* `Papers.arxiv_2503_16239.lipschitz_norm_le_of_isHermitian`,
  `Papers.arxiv_2503_16239.lipschitz_norm_ge_min_of_isHermitian`,
  `Papers.arxiv_2503_16239.lipschitz_norm_le`,
  `Papers.arxiv_2503_16239.lipschitz_norm_le_of_bounds`,
  `Papers.arxiv_2503_16239.lipschitz_norm_lower_bound_perm`,
  `Papers.arxiv_2503_16239.exists_lipschitz_norm_lower_bound_sorted`,
  `Papers.arxiv_2503_16239.counterexample_thm_lipschitz_upper`,
  `Papers.arxiv_2503_16239.counterexample_thm_lipschitz_lower`.

## Source correspondence

* `SpecialCase_and_DOI_v6.tex` (`arXiv:2503.16239v1`):
  - Section 5.5, Theorem 7 (`\label{thm:Lipschitz Estimations}`, lines 1287–1351).

## Formalization Notes

* Theorem 7 (`\label{thm:Lipschitz Estimations}`, Eqs. `eq2`, `eq5`, lines 1307–1337): like
  Theorem 4, the projector-free upper bound (`eq2`) and `min` lower bound (`eq5`) hold for
  Hermitian matrices (`lipschitz_norm_le_of_isHermitian`, `lipschitz_norm_ge_min_of_isHermitian`)
  but fail for general non-Hermitian matrices due to oblique spectral projectors
  (`counterexample_thm_lipschitz_upper`, `counterexample_thm_lipschitz_lower`), while the general
  bound `lipschitz_norm_le` and sorted reverse-triangle lower bound
  `lipschitz_norm_lower_bound_perm` (`eq4`) hold unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2503_16239

open Complex Filter Finset Matrix Topology
open scoped Matrix.Norms.Frobenius

section LipschitzEstimations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma bivarPartialDeriv_dividedDiff_eq_div {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {lam₁ lam₂ : ℂ}
    (hl₁ : lam₁ ∈ Metric.ball (0 : ℂ) R) (hl₂ : lam₂ ∈ Metric.ball (0 : ℂ) R)
    (hne : lam₁ ≠ lam₂) (q₁ q₂ : ℕ) :
    bivarPartialDeriv q₁ q₂ (dividedDiff f) lam₁ lam₂ =
      bivarPartialDeriv q₁ q₂ (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) lam₁ lam₂ := by
  have hnb : (Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R) ∩
      (fun p : ℂ × ℂ ↦ p.1 - p.2) ⁻¹' ({0}ᶜ : Set ℂ) ∈ 𝓝 (lam₁, lam₂) :=
    ((Metric.isOpen_ball.prod Metric.isOpen_ball).inter
      (isOpen_compl_singleton.preimage (continuous_fst.sub continuous_snd))).mem_nhds
      ⟨⟨hl₁, hl₂⟩, sub_ne_zero.mpr hne⟩
  have hev : dividedDiff f =ᶠ[𝓝 (lam₁, lam₂)] fun p ↦ (f p.1 - f p.2) / (p.1 - p.2) := by
    filter_upwards [hnb] with p hp
    exact dividedDiff_eq_div hf hp.1.1 hp.1.2 (sub_ne_zero.mp hp.2)
  have h1 : (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ dividedDiff f (w₁, w₂)) lam₂) =ᶠ[𝓝 lam₁]
      fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ (f w₁ - f w₂) / (w₁ - w₂)) lam₂ := by
    rw [nhds_prod_eq] at hev
    obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Filter.eventually_prod_iff.mp hev
    filter_upwards [hp₁] with w₁ hw₁
    have hs : (fun w₂ ↦ dividedDiff f (w₁, w₂)) =ᶠ[𝓝 lam₂]
        fun w₂ ↦ (f w₁ - f w₂) / (w₁ - w₂) := by
      filter_upwards [hp₂] with w₂ hw₂
      exact hp₁₂ hw₁ hw₂
    exact hs.iteratedDeriv_eq q₂
  exact h1.iteratedDeriv_eq q₁

private lemma gdoiPartsVec_dividedDiff_eq_div {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R)
    (hdisj : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂) (Y : Matrix ι ι ℂ) :
    gdoiPartsVec (dividedDiff f) X₁ X₂ Y =
      gdoiPartsVec (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) X₁ X₂ Y := by
  have hPP : gdoiPartPP (dividedDiff f) X₁ X₂ Y =
      gdoiPartPP (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) X₁ X₂ Y := by
    rw [gdoiPartPP_def, gdoiPartPP_def]
    refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦ ?_
    rw [dividedDiff_eq_div hf (hX₁ lam₁ hl₁) (hX₂ lam₂ hl₂) (hdisj lam₁ hl₁ lam₂ hl₂)]
  have hPN : gdoiPartPN (dividedDiff f) X₁ X₂ Y =
      gdoiPartPN (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) X₁ X₂ Y := by
    rw [gdoiPartPN_def, gdoiPartPN_def]
    refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦
      Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [bivarPartialDeriv_dividedDiff_eq_div hf (hX₁ lam₁ hl₁) (hX₂ lam₂ hl₂)
      (hdisj lam₁ hl₁ lam₂ hl₂) 0 q₂]
  have hNP : gdoiPartNP (dividedDiff f) X₁ X₂ Y =
      gdoiPartNP (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) X₁ X₂ Y := by
    rw [gdoiPartNP_def, gdoiPartNP_def]
    refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦
      Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [bivarPartialDeriv_dividedDiff_eq_div hf (hX₁ lam₁ hl₁) (hX₂ lam₂ hl₂)
      (hdisj lam₁ hl₁ lam₂ hl₂) q₁ 0]
  have hNN : gdoiPartNN (dividedDiff f) X₁ X₂ Y =
      gdoiPartNN (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) X₁ X₂ Y := by
    rw [gdoiPartNN_def, gdoiPartNN_def]
    refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦
      Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [bivarPartialDeriv_dividedDiff_eq_div hf (hX₁ lam₁ hl₁) (hX₂ lam₂ hl₂)
      (hdisj lam₁ hl₁ lam₂ hl₂) q₁ q₂]
  rw [gdoiPartsVec_def, gdoiPartsVec_def, hPP, hPN, hNP, hNN]

/-- Hermitian Theorem 7 upper bound: for Hermitian matrices
`X₁, X₂` with spectra in `Metric.ball 0 R` and `f` analytic on `Metric.ball 0 R`, any uniform bound
`0 ≤ M` on `‖dividedDiff f (lam₁, lam₂)‖` over `eigFinset X₁ × eigFinset X₂` satisfies
`‖matrixFun f X₁ - matrixFun f X₂‖ ≤ M * ‖X₁ - X₂‖`. -/
theorem lipschitz_norm_le_of_isHermitian {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁_herm : X₁.IsHermitian) (hX₂_herm : X₂.IsHermitian)
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ‖dividedDiff f (lam₁, lam₂)‖ ≤ M) :
    ‖matrixFun f X₁ - matrixFun f X₂‖ ≤ M * ‖X₁ - X₂‖ := by
  rw [pert_formula_diff_dividedDiff hf hX₁ hX₂]
  exact gdoi_norm_le_of_isHermitian (dividedDiff f) hX₁_herm hX₂_herm (X₁ - X₂) hM0 hM

/-- Hermitian Theorem 7 upper bound in disjoint-spectra form:
when `X₁, X₂` are Hermitian with disjoint spectra in `Metric.ball 0 R`, any uniform bound `M ≥ 0`
on `‖(f lam₁ - f lam₂) / (lam₁ - lam₂)‖` gives
`‖matrixFun f X₁ - matrixFun f X₂‖ ≤ M * ‖X₁ - X₂‖`. -/
theorem lipschitz_norm_le_of_isHermitian_disj {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁_herm : X₁.IsHermitian) (hX₂_herm : X₂.IsHermitian)
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R)
    (hdisj : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      ‖(f lam₁ - f lam₂) / (lam₁ - lam₂)‖ ≤ M) :
    ‖matrixFun f X₁ - matrixFun f X₂‖ ≤ M * ‖X₁ - X₂‖ := by
  refine lipschitz_norm_le_of_isHermitian hf hX₁_herm hX₂_herm hX₁ hX₂ hM0 fun l₁ hl₁ l₂ hl₂ ↦ ?_
  rw [dividedDiff_eq_div hf (hX₁ l₁ hl₁) (hX₂ l₂ hl₂) (hdisj l₁ hl₁ l₂ hl₂)]
  exact hM l₁ hl₁ l₂ hl₂

/-- Hermitian Theorem 7 lower bound (`eq5:thm:Lipschitz Estimations`): for Hermitian matrices
`X₁, X₂` with spectra in `Metric.ball 0 R`, any lower bound `0 ≤ m ≤ ‖dividedDiff f (lam₁, lam₂)‖`
on `eigFinset X₁ × eigFinset X₂` satisfies
`m * ‖X₁ - X₂‖ ≤ ‖matrixFun f X₁ - matrixFun f X₂‖`. -/
theorem lipschitz_norm_ge_min_of_isHermitian {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁_herm : X₁.IsHermitian) (hX₂_herm : X₂.IsHermitian)
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R)
    {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, m ≤ ‖dividedDiff f (lam₁, lam₂)‖) :
    m * ‖X₁ - X₂‖ ≤ ‖matrixFun f X₁ - matrixFun f X₂‖ := by
  rw [pert_formula_diff_dividedDiff hf hX₁ hX₂]
  exact gdoi_norm_ge_min_of_isHermitian (dividedDiff f) hX₁_herm hX₂_herm (X₁ - X₂) hm0 hm

/-- Hermitian Theorem 7 lower bound in disjoint-spectra form (`eq5:thm:Lipschitz Estimations`):
when `X₁, X₂` are Hermitian with disjoint spectra in `Metric.ball 0 R`, any lower bound `0 ≤ m` on
`‖(f lam₁ - f lam₂) / (lam₁ - lam₂)‖` gives `m * ‖X₁ - X₂‖ ≤ ‖matrixFun f X₁ - matrixFun f X₂‖`. -/
theorem lipschitz_norm_ge_min_of_isHermitian_disj {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁_herm : X₁.IsHermitian) (hX₂_herm : X₂.IsHermitian)
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R)
    (hdisj : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂)
    {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      m ≤ ‖(f lam₁ - f lam₂) / (lam₁ - lam₂)‖) :
    m * ‖X₁ - X₂‖ ≤ ‖matrixFun f X₁ - matrixFun f X₂‖ := by
  refine lipschitz_norm_ge_min_of_isHermitian hf hX₁_herm hX₂_herm hX₁ hX₂ hm0
    fun l₁ hl₁ l₂ hl₂ ↦ ?_
  rw [dividedDiff_eq_div hf (hX₁ l₁ hl₁) (hX₂ l₂ hl₂) (hdisj l₁ hl₁ l₂ hl₂)]
  exact hm l₁ hl₁ l₂ hl₂

/-- General Theorem 7 Lipschitz upper bound (`eq2:thm:Lipschitz Estimations` with explicit spectral
projector norms) for arbitrary matrices `X₁, X₂` whose spectra lie in `Metric.ball 0 R`. -/
theorem lipschitz_norm_le {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R) :
    ‖matrixFun f X₁ - matrixFun f X₂‖ ≤
      ((∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ‖dividedDiff f (lam₁, lam₂)‖ * ‖spectralProj X₁ lam₁‖ * ‖spectralProj X₂ lam₂‖) +
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (‖bivarPartialDeriv 0 q₂ (dividedDiff f) lam₁ lam₂‖ / (q₂.factorial : ℝ)) *
            ‖spectralProj X₁ lam₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖) +
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          (‖bivarPartialDeriv q₁ 0 (dividedDiff f) lam₁ lam₂‖ / (q₁.factorial : ℝ)) *
            ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖spectralProj X₂ lam₂‖) +
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (‖bivarPartialDeriv q₁ q₂ (dividedDiff f) lam₁ lam₂‖ /
              ((q₁.factorial : ℝ) * (q₂.factorial : ℝ))) *
            ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖)) * ‖X₁ - X₂‖ := by
  rw [pert_formula_diff_dividedDiff hf hX₁ hX₂]
  exact gdoi_norm_le (dividedDiff f) X₁ X₂ (X₁ - X₂)

/-- Disjoint-spectra quotient form of Theorem 7 upper bound (`eq2:thm:Lipschitz Estimations` with
explicit spectral projector norms), stated directly in terms of the difference quotient
`(f z₁ - f z₂) / (z₁ - z₂)`. -/
theorem lipschitz_norm_le_disj {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R)
    (hdisj : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂) :
    let f1 : ℂ × ℂ → ℂ := fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)
    ‖matrixFun f X₁ - matrixFun f X₂‖ ≤
      ((∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ‖f1 (lam₁, lam₂)‖ * ‖spectralProj X₁ lam₁‖ * ‖spectralProj X₂ lam₂‖) +
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (‖bivarPartialDeriv 0 q₂ f1 lam₁ lam₂‖ / (q₂.factorial : ℝ)) *
            ‖spectralProj X₁ lam₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖) +
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          (‖bivarPartialDeriv q₁ 0 f1 lam₁ lam₂‖ / (q₁.factorial : ℝ)) *
            ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖spectralProj X₂ lam₂‖) +
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (‖bivarPartialDeriv q₁ q₂ f1 lam₁ lam₂‖ /
              ((q₁.factorial : ℝ) * (q₂.factorial : ℝ))) *
            ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖)) * ‖X₁ - X₂‖ := by
  dsimp only
  rw [pert_formula_diff hf hX₁ hX₂ hdisj]
  exact gdoi_norm_le (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) X₁ X₂ (X₁ - X₂)

/-- Uniform-bound specialization of `lipschitz_norm_le` matching the pulled-out coefficient form of
Theorem 7 (`eq2:thm:Lipschitz Estimations` with projector-norm weights). -/
theorem lipschitz_norm_le_of_bounds {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R)
    {M₀ : ℝ} {M₂ : ℕ → ℝ} {M₁ : ℕ → ℝ} {M₁₂ : ℕ → ℕ → ℝ}
    (hM₀ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ‖dividedDiff f (lam₁, lam₂)‖ ≤ M₀)
    (hM₂ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      ∀ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
        ‖bivarPartialDeriv 0 q₂ (dividedDiff f) lam₁ lam₂‖ / (q₂.factorial : ℝ) ≤ M₂ q₂)
    (hM₁ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      ∀ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
        ‖bivarPartialDeriv q₁ 0 (dividedDiff f) lam₁ lam₂‖ / (q₁.factorial : ℝ) ≤ M₁ q₁)
    (hM₁₂ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      ∀ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
      ∀ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
        ‖bivarPartialDeriv q₁ q₂ (dividedDiff f) lam₁ lam₂‖ /
            ((q₁.factorial : ℝ) * (q₂.factorial : ℝ)) ≤ M₁₂ q₁ q₂) :
    ‖matrixFun f X₁ - matrixFun f X₂‖ ≤
      (M₀ * (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
          (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) +
        (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
          (∑ lam₂ ∈ eigFinset X₂,
            ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
              M₂ q₂ * ‖(spectralNilp X₂ lam₂) ^ q₂‖) +
        (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) *
          (∑ lam₁ ∈ eigFinset X₁,
            ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
              M₁ q₁ * ‖(spectralNilp X₁ lam₁) ^ q₁‖) +
        ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
            M₁₂ q₁ q₂ * ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖) *
        ‖X₁ - X₂‖ := by
  rw [pert_formula_diff_dividedDiff hf hX₁ hX₂]
  exact gdoi_norm_le_of_bounds (dividedDiff f) X₁ X₂ (X₁ - X₂) hM₀ hM₂ hM₁ hM₁₂

/-- Unconditional Theorem 7 lower bound (`eq4:thm:Lipschitz Estimations`): for any permutation `σ`
of the four GDOI parts `gdoiPartsVec (dividedDiff f) X₁ X₂ (X₁ - X₂)`,
`max 0 (‖A_{σ 0}‖ - ∑ i : Fin 3, ‖A_{σ i.succ}‖) ≤ ‖matrixFun f X₁ - matrixFun f X₂‖`. -/
theorem lipschitz_norm_lower_bound_perm {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R)
    (σ : Equiv.Perm (Fin 4)) :
    max 0 (‖gdoiPartsVec (dividedDiff f) X₁ X₂ (X₁ - X₂) (σ 0)‖ -
        ∑ i : Fin 3, ‖gdoiPartsVec (dividedDiff f) X₁ X₂ (X₁ - X₂) (σ i.succ)‖) ≤
      ‖matrixFun f X₁ - matrixFun f X₂‖ := by
  rw [pert_formula_diff_dividedDiff hf hX₁ hX₂]
  exact gdoi_norm_lower_bound_perm (dividedDiff f) X₁ X₂ (X₁ - X₂) σ

/-- Existence of a norm-decreasing permutation `σ` satisfying Theorem 7
(`eq4:thm:Lipschitz Estimations`), together with its equality to `gdoiPartsVec` of the quotient
`(f p.1 - f p.2) / (p.1 - p.2)` when spectra are disjoint. -/
theorem exists_lipschitz_norm_lower_bound_sorted {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R) :
    ∃ σ : Equiv.Perm (Fin 4),
      Antitone (fun i ↦ ‖gdoiPartsVec (dividedDiff f) X₁ X₂ (X₁ - X₂) (σ i)‖) ∧
        max 0 (‖gdoiPartsVec (dividedDiff f) X₁ X₂ (X₁ - X₂) (σ 0)‖ -
            ∑ i : Fin 3, ‖gdoiPartsVec (dividedDiff f) X₁ X₂ (X₁ - X₂) (σ i.succ)‖) ≤
          ‖matrixFun f X₁ - matrixFun f X₂‖ := by
  rw [pert_formula_diff_dividedDiff hf hX₁ hX₂]
  exact exists_gdoi_norm_lower_bound_sorted (dividedDiff f) X₁ X₂ (X₁ - X₂)

/-- Disjoint-spectra sorted lower bound for Theorem 7 (`eq4:thm:Lipschitz Estimations`). -/
theorem exists_lipschitz_norm_lower_bound_sorted_disj {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Metric.ball (0 : ℂ) R)
    (hdisj : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂) :
    let f1 : ℂ × ℂ → ℂ := fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)
    ∃ σ : Equiv.Perm (Fin 4),
      Antitone (fun i ↦ ‖gdoiPartsVec f1 X₁ X₂ (X₁ - X₂) (σ i)‖) ∧
        max 0 (‖gdoiPartsVec f1 X₁ X₂ (X₁ - X₂) (σ 0)‖ -
            ∑ i : Fin 3, ‖gdoiPartsVec f1 X₁ X₂ (X₁ - X₂) (σ i.succ)‖) ≤
          ‖matrixFun f X₁ - matrixFun f X₂‖ := by
  dsimp only
  obtain ⟨σ, hanti, hle⟩ := exists_lipschitz_norm_lower_bound_sorted hf hX₁ hX₂
  rw [gdoiPartsVec_dividedDiff_eq_div hf hX₁ hX₂ hdisj] at hanti hle
  exact ⟨σ, hanti, hle⟩

private lemma ce_idemp_eigFinset (a : ℂ) :
    eigFinset (Matrix.of ![![(0 : ℂ), a], ![0, 1]]) = {0, 1} := by
  ext z
  rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det]
  have hdet :
      (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.of ![![(0 : ℂ), a], ![0, 1]]).det =
        z * (z - 1) := by
    simp [Matrix.det_fin_two]
  rw [hdet, isUnit_iff_ne_zero, not_not, mul_eq_zero, sub_eq_zero, Finset.mem_insert,
    Finset.mem_singleton]

private lemma ce_idemp_spectralProj_and_nilp (a : ℂ) :
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, a], ![0, 1]]
    spectralNilp X 0 = 0 ∧ spectralNilp X 1 = 0 ∧
      spectralProj X 0 = 1 - X ∧ spectralProj X 1 = X := by
  intro X
  have hXsq : X * (1 - X) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
  have h1X : (X - 1) * X = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
  have hnilp0 : (spectralNilp X 0) ^ 2 = 0 := by
    simpa only [Fintype.card_fin] using
      pow_card_eq_zero_of_isNilpotent (isNilpotent_spectralNilp X 0)
  have hnilp1 : (spectralNilp X 1) ^ 2 = 0 := by
    simpa only [Fintype.card_fin] using
      pow_card_eq_zero_of_isNilpotent (isNilpotent_spectralNilp X 1)
  have hP0_mul : X * spectralProj X 0 = spectralNilp X 0 := by
    simpa only [zero_smul, zero_add] using mul_spectralProj_eq X 0
  have hP1_mul : X * spectralProj X 1 = spectralProj X 1 + spectralNilp X 1 := by
    simpa only [one_smul] using mul_spectralProj_eq X 1
  have h00 : spectralNilp X 0 = 0 := by
    have hkill : spectralNilp X 0 * (1 - X) = 0 := by
      rw [spectralNilp_eq_sub_smul_mul_spectralProj, zero_smul, sub_zero, Matrix.mul_assoc,
        ← Matrix.mul_assoc X, (commute_self_spectralProj X 0).eq, Matrix.mul_assoc, hXsq, mul_zero]
    have hkill' : spectralNilp X 0 * (spectralProj X 0 - spectralNilp X 0) = 0 := by
      calc spectralNilp X 0 * (spectralProj X 0 - spectralNilp X 0)
          = spectralNilp X 0 * ((1 - X) * spectralProj X 0) := by rw [sub_mul, one_mul, hP0_mul]
        _ = (spectralNilp X 0 * (1 - X)) * spectralProj X 0 := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hkill, zero_mul]
    rw [mul_sub, spectralNilp_mul_spectralProj X 0 0, ite_eq_left rfl, ← sq, hnilp0,
      sub_zero] at hkill'
    exact hkill'
  have h11 : spectralNilp X 1 = 0 := by
    have hkill : spectralNilp X 1 * X = 0 := by
      rw [spectralNilp_eq_sub_smul_mul_spectralProj, one_smul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (X - 1),
        ((commute_self_spectralProj X 1).sub_left (Commute.one_left _)).eq,
        Matrix.mul_assoc, h1X, mul_zero]
    have hkill' : spectralNilp X 1 * (spectralProj X 1 + spectralNilp X 1) = 0 := by
      calc spectralNilp X 1 * (spectralProj X 1 + spectralNilp X 1)
          = spectralNilp X 1 * (X * spectralProj X 1) := by rw [hP1_mul]
        _ = (spectralNilp X 1 * X) * spectralProj X 1 := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hkill, zero_mul]
    rw [mul_add, spectralNilp_mul_spectralProj X 1 1, ite_eq_left rfl, ← sq, hnilp1,
      add_zero] at hkill'
    exact hkill'
  have heig := ce_idemp_eigFinset a
  have hsum := sum_spectralProj X
  rw [heig, Finset.sum_pair (by norm_num)] at hsum
  have hXeq := eq_sum_spectralProj_add_sum_spectralNilp X
  rw [heig, Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num), zero_smul,
    one_smul, h00, h11, add_zero, zero_add, add_zero] at hXeq
  exact ⟨h00, h11, eq_sub_of_add_eq (by rwa [← hXeq] at hsum), hXeq.symm⟩

private lemma ce_two_eigFinset :
    eigFinset ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = {2} := by
  ext z
  rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det, Finset.mem_singleton]
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fin.isValue, Fin.reduceEq, ite_true, ite_false, mul_one, mul_zero,
    sub_zero, mul_self_eq_zero, sub_eq_zero, isUnit_iff_ne_zero, not_not]

private lemma spectralNilp_eq_zero_scalar2 (lam : ℂ) :
    spectralNilp (((2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) lam = 0 := by
  have hH : (((2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  exact spectralNilp_eq_zero_of_isHermitian hH lam

/-- Counterexample showing that the literal projector-free upper bound of Theorem 7
(`eq2:thm:Lipschitz Estimations`) fails for non-Hermitian matrices: taking `X₁ = !![0, 1; 0, 1]`,
`X₂ = 2 • 1`, and `f z = -2 * z ^ 2 + 5 * z`, all nilpotent parts vanish, the spectra are disjoint
(`{0, 1}` and `{2}`), `‖(f lam₁ - f lam₂) / (lam₁ - lam₂)‖ = 1` everywhere on the spectra, yet
`‖matrixFun f X₁ - matrixFun f X₂‖ > ‖X₁ - X₂‖` (in fact `√14 > √6`). -/
theorem counterexample_thm_lipschitz_upper :
    ∃ (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℂ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f Set.univ ∧
      (∀ lam₁ ∈ eigFinset X₁, spectralNilp X₁ lam₁ = 0) ∧
      (∀ lam₂ ∈ eigFinset X₂, spectralNilp X₂ lam₂ = 0) ∧
      (∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂) ∧
      (∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
        ‖(f lam₁ - f lam₂) / (lam₁ - lam₂)‖ = 1) ∧
      ‖X₁ - X₂‖ < ‖matrixFun f X₁ - matrixFun f X₂‖ := by
  let X₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 1]]
  let X₂ : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℝ) : ℂ) • 1
  let f : ℂ → ℂ := fun z ↦ (-2 : ℂ) * z ^ 2 + (5 : ℂ) * z
  have hf_an : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦
    (analyticAt_const.mul (analyticAt_id.pow 2)).add (analyticAt_const.mul analyticAt_id)
  obtain ⟨hn0, hn1, _, hP1⟩ := ce_idemp_spectralProj_and_nilp 1
  have heig1 : eigFinset X₁ = {0, 1} := ce_idemp_eigFinset 1
  have heig2 : eigFinset X₂ = {2} := ce_two_eigFinset
  have hfX1 : matrixFun f X₁ = (3 : ℂ) • X₁ := by
    rw [matrixFun_eq_split]
    have h0sum : (∑ lam ∈ eigFinset X₁,
        ∑ q ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam)),
          (iteratedDeriv q f lam / (q.factorial : ℂ)) • (spectralNilp X₁ lam) ^ q) = 0 :=
      Finset.sum_eq_zero fun lam hl ↦ Finset.sum_eq_zero fun q hq ↦ by
        rw [heig1, Finset.mem_insert, Finset.mem_singleton] at hl
        have hlam0 : spectralNilp X₁ lam = 0 := by rcases hl with rfl | rfl <;> assumption
        rw [hlam0, zero_pow (Nat.ne_of_gt (Finset.mem_Ico.mp hq).1), smul_zero]
    rw [h0sum, add_zero, heig1, Finset.sum_pair (by norm_num), hP1]
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = 3 := by simp [f]; norm_num
    rw [hf0, hf1, zero_smul, zero_add]
  have hfX2 : matrixFun f X₂ = (2 : ℂ) • 1 := by
    rw [matrixFun_eq_split]
    have h0sum : (∑ lam ∈ eigFinset X₂,
        ∑ q ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam)),
          (iteratedDeriv q f lam / (q.factorial : ℂ)) • (spectralNilp X₂ lam) ^ q) = 0 :=
      Finset.sum_eq_zero fun lam _ ↦ Finset.sum_eq_zero fun q hq ↦ by
        rw [spectralNilp_eq_zero_scalar2 lam,
          zero_pow (Nat.ne_of_gt (Finset.mem_Ico.mp hq).1), smul_zero]
    have hP : spectralProj X₂ 2 = 1 := by
      have h := sum_spectralProj X₂; rwa [heig2, Finset.sum_singleton] at h
    rw [h0sum, add_zero, heig2, Finset.sum_singleton, hP]; simp [f]; ring_nf
  refine ⟨X₁, X₂, f, hf_an, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam hl; rw [heig1, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> assumption
  · intro lam _; exact spectralNilp_eq_zero_scalar2 lam
  · intro l₁ hl₁ l₂ hl₂
    rw [heig1, Finset.mem_insert, Finset.mem_singleton] at hl₁
    rw [heig2, Finset.mem_singleton] at hl₂; subst hl₂
    rcases hl₁ with rfl | rfl <;> norm_num
  · intro l₁ hl₁ l₂ hl₂
    rw [heig1, Finset.mem_insert, Finset.mem_singleton] at hl₁
    rw [heig2, Finset.mem_singleton] at hl₂; subst hl₂
    rcases hl₁ with rfl | rfl
    · simp [f]; norm_num
    · have hval : (f 1 - f 2) / ((1 : ℂ) - 2) = -1 := by simp [f]; norm_num
      rw [hval, norm_neg, norm_one]
  · have hnd : ‖X₁ - X₂‖ ^ 2 = 6 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [X₁, X₂, Complex.normSq_apply]; norm_num
    have hnf : ‖matrixFun f X₁ - matrixFun f X₂‖ ^ 2 = 14 := by
      rw [hfX1, hfX2, Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [X₁, Complex.normSq_apply]; norm_num
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hnd, hnf]; norm_num)

/-- Counterexample showing that the literal `min` lower bound of Theorem 7
(`eq5:thm:Lipschitz Estimations`) fails for non-Hermitian matrices: taking `X₁ = !![0, 2; 0, 1]`,
`X₂ = 2 • 1`, and `f z = z ^ 2 - z`, all nilpotent parts vanish (`A₂ = A₃ = A₄ = 0`), the
spectra are disjoint (`{0, 1}` and `{2}`), `(f lam₁ - f lam₂) / (lam₁ - lam₂)` is real and `≥ 1`
everywhere on the spectra, yet `‖matrixFun f X₁ - matrixFun f X₂‖ < 1 * ‖X₁ - X₂‖` (`√8 < 3`). -/
theorem counterexample_thm_lipschitz_lower :
    ∃ (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℂ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f Set.univ ∧
      (∀ lam₁ ∈ eigFinset X₁, spectralNilp X₁ lam₁ = 0) ∧
      (∀ lam₂ ∈ eigFinset X₂, spectralNilp X₂ lam₂ = 0) ∧
      (∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂) ∧
      (∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
        ((f lam₁ - f lam₂) / (lam₁ - lam₂)).im = 0 ∧
          1 ≤ ((f lam₁ - f lam₂) / (lam₁ - lam₂)).re) ∧
      ‖matrixFun f X₁ - matrixFun f X₂‖ < 1 * ‖X₁ - X₂‖ := by
  let X₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 2], ![0, 1]]
  let X₂ : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℝ) : ℂ) • 1
  let f : ℂ → ℂ := fun z ↦ z ^ 2 - z
  have hf_an : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ (analyticAt_id.pow 2).sub analyticAt_id
  obtain ⟨hn0, hn1, _, _⟩ := ce_idemp_spectralProj_and_nilp 2
  have heig1 : eigFinset X₁ = {0, 1} := ce_idemp_eigFinset 2
  have heig2 : eigFinset X₂ = {2} := ce_two_eigFinset
  have hfX1 : matrixFun f X₁ = 0 := by
    rw [matrixFun_eq_split]
    have h0sum : (∑ lam ∈ eigFinset X₁,
        ∑ q ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam)),
          (iteratedDeriv q f lam / (q.factorial : ℂ)) • (spectralNilp X₁ lam) ^ q) = 0 :=
      Finset.sum_eq_zero fun lam hl ↦ Finset.sum_eq_zero fun q hq ↦ by
        rw [heig1, Finset.mem_insert, Finset.mem_singleton] at hl
        have hlam0 : spectralNilp X₁ lam = 0 := by rcases hl with rfl | rfl <;> assumption
        rw [hlam0, zero_pow (Nat.ne_of_gt (Finset.mem_Ico.mp hq).1), smul_zero]
    rw [h0sum, add_zero, heig1, Finset.sum_pair (by norm_num)]; simp [f]
  have hfX2 : matrixFun f X₂ = (2 : ℂ) • 1 := by
    rw [matrixFun_eq_split]
    have h0sum : (∑ lam ∈ eigFinset X₂,
        ∑ q ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam)),
          (iteratedDeriv q f lam / (q.factorial : ℂ)) • (spectralNilp X₂ lam) ^ q) = 0 :=
      Finset.sum_eq_zero fun lam _ ↦ Finset.sum_eq_zero fun q hq ↦ by
        rw [spectralNilp_eq_zero_scalar2 lam,
          zero_pow (Nat.ne_of_gt (Finset.mem_Ico.mp hq).1), smul_zero]
    have hP : spectralProj X₂ 2 = 1 := by
      have h := sum_spectralProj X₂; rwa [heig2, Finset.sum_singleton] at h
    rw [h0sum, add_zero, heig2, Finset.sum_singleton, hP]; simp [f]; ring_nf
  refine ⟨X₁, X₂, f, hf_an, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam hl; rw [heig1, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> assumption
  · intro lam _; exact spectralNilp_eq_zero_scalar2 lam
  · intro l₁ hl₁ l₂ hl₂
    rw [heig1, Finset.mem_insert, Finset.mem_singleton] at hl₁
    rw [heig2, Finset.mem_singleton] at hl₂; subst hl₂
    rcases hl₁ with rfl | rfl <;> norm_num
  · intro l₁ hl₁ l₂ hl₂
    rw [heig1, Finset.mem_insert, Finset.mem_singleton] at hl₁
    rw [heig2, Finset.mem_singleton] at hl₂; subst hl₂
    rcases hl₁ with rfl | rfl
    · have hval : (f 0 - f 2) / ((0 : ℂ) - 2) = 1 := by simp [f]; norm_num
      rw [hval]; norm_num
    · have hval : (f 1 - f 2) / ((1 : ℂ) - 2) = 2 := by simp [f]; norm_num
      rw [hval]; norm_num
  · have hnd : ‖X₁ - X₂‖ ^ 2 = 9 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [X₁, X₂, Complex.normSq_apply]; norm_num
    have hnf : ‖matrixFun f X₁ - matrixFun f X₂‖ ^ 2 = 8 := by
      rw [hfX1, hfX2, zero_sub, norm_neg, Matrix.frobenius_norm_sq_eq_sum_normSq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Complex.normSq_apply]; norm_num
    rw [one_mul]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hnd, hnf]; norm_num)

end LipschitzEstimations

end Papers.arxiv_2503_16239
