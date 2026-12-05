module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih-Yu Chang, "Generalized Double Operator Integrals: Finite Dimensions", arXiv:2503.16239v1,
https://arxiv.org/abs/2503.16239. Original paper copyright (c) 2025 Shih-Yu Chang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2503_16239.LipschitzBounds

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Matrix Hölder Estimations via GDOI (Theorem 12)

This module formalizes Section 7.2 (Theorem 12) of Shih-Yu Chang, *Generalized Double Operator
Integrals: Finite Dimensions* (`arXiv:2503.16239v1`), extending the Lipschitz bounds of Section 5.5
(`LipschitzBounds.lean`) to `ω`-Hölder continuous functions using `AuxiliaryLemmas.lean`:

1. Hermitian Hölder estimates (`holder_norm_le_of_isHermitian` for all `ω : ℝ`, and
   `holder_norm_le_of_isHermitian_lt_one` for `0 < ω < 1` without a lower bound `ν ≤ ‖X₁ - X₂‖`).
2. General non-Hermitian projector- and nilpotent-weighted Hölder estimates (`holder_norm_le`,
   `holder_norm_le_of_bounds`).
3. Explicit `2 × 2` counterexample (`counterexample_thm_holder_upper`) showing that the literal
   projector-free Eq. (`eq2:thm:Lipschitz Estimations HO`) fails for non-Hermitian matrices with
   oblique spectral projectors.

## Main declarations

* `Papers.arxiv_2503_16239.holder_norm_le_of_isHermitian`,
  `Papers.arxiv_2503_16239.holder_norm_le_of_isHermitian_lt_one`: Hermitian Theorem 12.
* `Papers.arxiv_2503_16239.holder_norm_le`,
  `Papers.arxiv_2503_16239.holder_norm_le_of_bounds`: general projector-weighted Theorem 12.
* `Papers.arxiv_2503_16239.counterexample_thm_holder_upper`: non-Hermitian counterexample.

## Source correspondence

* `SpecialCase_and_DOI_v6.tex` (`arXiv:2503.16239v1`):
  - Section 7.2, Theorem 12 (`\label{thm:Lipschitz Estimations HO}`, lines 1861–1919).

## Formalization Notes

* Theorem 12 (`\label{thm:Lipschitz Estimations HO}`, Eq. `eq2`, lines 1888–1895):
  1. Like Theorem 7 (`LipschitzBounds.lean`), the literal statement omits the spectral projector
     norm weights `‖spectralProj X₁ lam₁‖` and `‖spectralProj X₂ lam₂‖` in the first three terms
     and fails for general non-Hermitian matrices even with vanishing nilpotents
     (`counterexample_thm_holder_upper`).
  2. Via Lemmas 7–8 (`AuxiliaryLemmas.lean`), the constant `C_{Λ, ω}` requires an explicit
     matrix-difference norm bound `‖X₁ - X₂‖ ≤ M` when `ω < 1` (automatic for Hermitian matrices
     via `2 * √(card ι) * R`, but false for general nilpotent matrices by
     `counterexample_lemma_matrix_diff_bound_unbounded_nilpotent`), and `C'_{Λ, ω}` requires a
     positive spectral separation `ν' ≤ ‖lam₁ - lam₂‖` when `ω < 1` and a finite `Metric.diam Λ`
     when `1 ≤ ω`.
-/

@[expose] public section

namespace Papers.arxiv_2503_16239

open Complex Filter Finset Matrix Topology
open scoped Matrix.Norms.Frobenius

section MatrixHolderEstimation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hermitian Theorem 12: for Hermitian matrices
`X₁, X₂` with disjoint spectra in `Λ ∩ Metric.ball 0 R`, `Λ ⊆ Metric.closedBall 0 R`,
`f` analytic on `Metric.ball 0 R` and `ω`-Hölder on `Λ`, `0 < ν ≤ ‖X₁ - X₂‖`, and
`0 < ν' ≤ ‖lam₁ - lam₂‖` across `eigFinset X₁ × eigFinset X₂`,
`‖matrixFun f X₁ - matrixFun f X₂‖ ≤`
`C * C' * Complex.domainHolderSeminorm ω Λ f * ‖X₁ - X₂‖ ^ ω`. -/
theorem holder_norm_le_of_isHermitian {f : ℂ → ℂ} {R ν ν' ω : ℝ} {Λ : Set ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) (hR : 0 ≤ R)
    {X₁ X₂ : Matrix ι ι ℂ} (hX₁_herm : X₁.IsHermitian) (hX₂_herm : X₂.IsHermitian)
    (hΛ : Λ ⊆ Metric.closedBall (0 : ℂ) R)
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Λ ∧ lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Λ ∧ lam ∈ Metric.ball (0 : ℂ) R)
    (hν : 0 < ν) (hlow : ν ≤ ‖X₁ - X₂‖)
    (hν' : 0 < ν') (hsep : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ν' ≤ ‖lam₁ - lam₂‖)
    (hf_hold : IsHolderOn ω Λ f) :
    let C : ℝ := if ω < 1 then (2 * Real.sqrt (Fintype.card ι) * R) ^ (1 - ω) else ν ^ (1 - ω)
    let C' : ℝ := if ω < 1 then ν' ^ (ω - 1) else (Metric.diam Λ) ^ (ω - 1)
    ‖matrixFun f X₁ - matrixFun f X₂‖ ≤
      C * C' * Complex.domainHolderSeminorm ω Λ f * ‖X₁ - X₂‖ ^ ω := by
  dsimp only
  let C : ℝ := if ω < 1 then (2 * Real.sqrt (Fintype.card ι) * R) ^ (1 - ω) else ν ^ (1 - ω)
  let C' : ℝ := if ω < 1 then ν' ^ (ω - 1) else (Metric.diam Λ) ^ (ω - 1)
  have hC'0 : 0 ≤ C' := by
    dsimp only [C']; split_ifs
    · exact Real.rpow_nonneg hν'.le _
    · exact Real.rpow_nonneg Metric.diam_nonneg _
  have hM0 : 0 ≤ C' * Complex.domainHolderSeminorm ω Λ f :=
    mul_nonneg hC'0 (Complex.domainHolderSeminorm_nonneg ω Λ f)
  have hbdd : Bornology.IsBounded Λ := (Metric.isBounded_closedBall).subset hΛ
  have hdisj : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂ := fun l₁ hl₁ l₂ hl₂ ↦
    sub_ne_zero.mp (norm_pos_iff.mp (hν'.trans_le (hsep l₁ hl₁ l₂ hl₂)))
  have hM : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      ‖(f lam₁ - f lam₂) / (lam₁ - lam₂)‖ ≤ C' * Complex.domainHolderSeminorm ω Λ f :=
    fun l₁ hl₁ l₂ hl₂ ↦ by
      rw [norm_div]
      exact lipschitzQuotient_le_domainHolderSeminorm hbdd (hX₁ l₁ hl₁).1 (hX₂ l₂ hl₂).1
        hν' (hsep l₁ hl₁ l₂ hl₂) hf_hold
  have hLip := lipschitz_norm_le_of_isHermitian_disj hf hX₁_herm hX₂_herm
    (fun l₁ hl₁ ↦ (hX₁ l₁ hl₁).2) (fun l₂ hl₂ ↦ (hX₂ l₂ hl₂).2) hdisj hM0 hM
  have hspec₁ : spectrum ℂ X₁ ⊆ Metric.closedBall (0 : ℂ) R := fun z hz ↦
    hΛ (hX₁ z (mem_eigFinset_iff.mpr hz)).1
  have hspec₂ : spectrum ℂ X₂ ⊆ Metric.closedBall (0 : ℂ) R := fun z hz ↦
    hΛ (hX₂ z (mem_eigFinset_iff.mpr hz)).1
  have hdiff := matrix_diff_le_const_rpow_of_isHermitian (ω := ω)
    hX₁_herm hX₂_herm hR hspec₁ hspec₂ hν hlow
  calc
    ‖matrixFun f X₁ - matrixFun f X₂‖
        ≤ (C' * Complex.domainHolderSeminorm ω Λ f) * ‖X₁ - X₂‖ := hLip
    _ ≤ (C' * Complex.domainHolderSeminorm ω Λ f) * (C * ‖X₁ - X₂‖ ^ ω) :=
        mul_le_mul_of_nonneg_left hdiff hM0
    _ = C * C' * Complex.domainHolderSeminorm ω Λ f * ‖X₁ - X₂‖ ^ ω := by ring

/-- When `0 < ω < 1`, the Hermitian Hölder bound holds without requiring a lower bound
`ν ≤ ‖X₁ - X₂‖` (since `‖X₁ - X₂‖ = 0` gives `X₁ = X₂` directly). -/
theorem holder_norm_le_of_isHermitian_lt_one {f : ℂ → ℂ} {R ν' ω : ℝ} {Λ : Set ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) (hR : 0 ≤ R) (hω0 : 0 < ω) (hω1 : ω < 1)
    {X₁ X₂ : Matrix ι ι ℂ} (hX₁_herm : X₁.IsHermitian) (hX₂_herm : X₂.IsHermitian)
    (hΛ : Λ ⊆ Metric.closedBall (0 : ℂ) R)
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Λ ∧ lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Λ ∧ lam ∈ Metric.ball (0 : ℂ) R)
    (hν' : 0 < ν') (hsep : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ν' ≤ ‖lam₁ - lam₂‖)
    (hf_hold : IsHolderOn ω Λ f) :
    ‖matrixFun f X₁ - matrixFun f X₂‖ ≤
      (2 * Real.sqrt (Fintype.card ι) * R) ^ (1 - ω) * ν' ^ (ω - 1) *
        Complex.domainHolderSeminorm ω Λ f * ‖X₁ - X₂‖ ^ ω := by
  by_cases hzero : ‖X₁ - X₂‖ = 0
  · have hEq : X₁ = X₂ := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    subst hEq
    simp only [sub_self, norm_zero, Real.zero_rpow hω0.ne', mul_zero, le_rfl]
  · have hpos : 0 < ‖X₁ - X₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have h := holder_norm_le_of_isHermitian hf hR hX₁_herm hX₂_herm hΛ hX₁ hX₂
      hpos le_rfl hν' hsep hf_hold
    simpa only [hω1, ↓reduceIte] using h

/-- General projector- and nilpotent-weighted Theorem 12:
for arbitrary matrices `X₁, X₂` with disjoint spectra in `Λ ∩ Metric.ball 0 R` (for bounded `Λ`),
`0 < ν ≤ ‖X₁ - X₂‖ ≤ M`, `0 < ν' ≤ ‖lam₁ - lam₂‖`, and `ω`-Hölder `f` on `Λ`,
`‖matrixFun f X₁ - matrixFun f X₂‖` is bounded by `‖X₁ - X₂‖ ^ ω` times the sum of the
Hölder-controlled `PP` projector term and the `PN`/`NP`/`NN` nilpotent derivative terms. -/
theorem holder_norm_le {f : ℂ → ℂ} {R ν M ν' ω : ℝ} {Λ : Set ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) (hbdd : Bornology.IsBounded Λ)
    {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Λ ∧ lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Λ ∧ lam ∈ Metric.ball (0 : ℂ) R)
    (hν : 0 < ν) (hlow : ν ≤ ‖X₁ - X₂‖) (hhigh : ‖X₁ - X₂‖ ≤ M)
    (hν' : 0 < ν') (hsep : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ν' ≤ ‖lam₁ - lam₂‖)
    (hf_hold : IsHolderOn ω Λ f) :
    let C : ℝ := if ω < 1 then M ^ (1 - ω) else ν ^ (1 - ω)
    let C' : ℝ := if ω < 1 then ν' ^ (ω - 1) else (Metric.diam Λ) ^ (ω - 1)
    let f1 : ℂ × ℂ → ℂ := fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)
    ‖matrixFun f X₁ - matrixFun f X₂‖ ≤
      (C * C' * Complex.domainHolderSeminorm ω Λ f *
          (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
          (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) +
        C * (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
            (‖bivarPartialDeriv 0 q₂ f1 lam₁ lam₂‖ / (q₂.factorial : ℝ)) *
              ‖spectralProj X₁ lam₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖) +
        C * (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
            (‖bivarPartialDeriv q₁ 0 f1 lam₁ lam₂‖ / (q₁.factorial : ℝ)) *
              ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖spectralProj X₂ lam₂‖) +
        C * (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
            (‖bivarPartialDeriv q₁ q₂ f1 lam₁ lam₂‖ /
                ((q₁.factorial : ℝ) * (q₂.factorial : ℝ))) *
              ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖)) *
        ‖X₁ - X₂‖ ^ ω := by
  dsimp only
  let C : ℝ := if ω < 1 then M ^ (1 - ω) else ν ^ (1 - ω)
  let C' : ℝ := if ω < 1 then ν' ^ (ω - 1) else (Metric.diam Λ) ^ (ω - 1)
  let f1 : ℂ × ℂ → ℂ := fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)
  have hM : 0 ≤ M := (hν.le.trans hlow).trans hhigh
  have hC0 : 0 ≤ C := by
    dsimp only [C]; split_ifs
    · exact Real.rpow_nonneg hM _
    · exact Real.rpow_nonneg hν.le _
  have hC'0 : 0 ≤ C' := by
    dsimp only [C']; split_ifs
    · exact Real.rpow_nonneg hν'.le _
    · exact Real.rpow_nonneg Metric.diam_nonneg _
  have hdisj : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, lam₁ ≠ lam₂ := fun l₁ hl₁ l₂ hl₂ ↦
    sub_ne_zero.mp (norm_pos_iff.mp (hν'.trans_le (hsep l₁ hl₁ l₂ hl₂)))
  have hLip := lipschitz_norm_le_disj hf (fun l₁ hl₁ ↦ (hX₁ l₁ hl₁).2)
    (fun l₂ hl₂ ↦ (hX₂ l₂ hl₂).2) hdisj
  have hPP_le :
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ‖f1 (lam₁, lam₂)‖ * ‖spectralProj X₁ lam₁‖ * ‖spectralProj X₂ lam₂‖) ≤
      (C' * Complex.domainHolderSeminorm ω Λ f) *
        (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
        (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) := by
    have hterm : ∀ l₁ ∈ eigFinset X₁, ∀ l₂ ∈ eigFinset X₂,
        ‖f1 (l₁, l₂)‖ * ‖spectralProj X₁ l₁‖ * ‖spectralProj X₂ l₂‖ ≤
          (C' * Complex.domainHolderSeminorm ω Λ f) *
            (‖spectralProj X₁ l₁‖ * ‖spectralProj X₂ l₂‖) := by
      intro l₁ hl₁ l₂ hl₂
      have hq : ‖f1 (l₁, l₂)‖ ≤ C' * Complex.domainHolderSeminorm ω Λ f := by
        dsimp only [f1]; rw [norm_div]
        exact lipschitzQuotient_le_domainHolderSeminorm hbdd (hX₁ l₁ hl₁).1 (hX₂ l₂ hl₂).1
          hν' (hsep l₁ hl₁ l₂ hl₂) hf_hold
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ‖f1 (lam₁, lam₂)‖ * ‖spectralProj X₁ lam₁‖ * ‖spectralProj X₂ lam₂‖)
          ≤ ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
              (C' * Complex.domainHolderSeminorm ω Λ f) *
                (‖spectralProj X₁ lam₁‖ * ‖spectralProj X₂ lam₂‖) :=
            Finset.sum_le_sum fun l₁ hl₁ ↦ Finset.sum_le_sum fun l₂ hl₂ ↦ hterm l₁ hl₁ l₂ hl₂
      _ = (C' * Complex.domainHolderSeminorm ω Λ f) *
            (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
            (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  have hK_le :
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
              ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖)) ≤
      (C' * Complex.domainHolderSeminorm ω Λ f *
          (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
          (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) +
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
              ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖)) := by
    linarith [hPP_le]
  have hK_nonneg : 0 ≤
      (C' * Complex.domainHolderSeminorm ω Λ f *
          (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
          (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) +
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
              ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖)) := by
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg hC'0 (Complex.domainHolderSeminorm_nonneg ω Λ f))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (mul_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _))
          (norm_nonneg _)
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (mul_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _))
          (norm_nonneg _)
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (mul_nonneg (div_nonneg (norm_nonneg _) (by positivity)) (norm_nonneg _))
            (norm_nonneg _)
  have hdiff := matrix_diff_le_const_rpow (X₁ := X₁) (X₂ := X₂) (ω := ω) hν hlow hhigh
  calc
    ‖matrixFun f X₁ - matrixFun f X₂‖
        ≤ _ * ‖X₁ - X₂‖ := hLip
    _ ≤ _ * ‖X₁ - X₂‖ := mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)
    _ ≤ _ * (C * ‖X₁ - X₂‖ ^ ω) := mul_le_mul_of_nonneg_left hdiff hK_nonneg
    _ = _ := by ring

/-- Uniform-bound specialization of `holder_norm_le` with pulled-out nilpotent bounds `Γ₁, Γ₂` and
spectral projector sums, matching the structure of Eq. (`eq2:thm:Lipschitz Estimations HO`) with
repaired projector weights. -/
theorem holder_norm_le_of_bounds {f : ℂ → ℂ} {R ν M ν' ω : ℝ} {Λ : Set ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) (hbdd : Bornology.IsBounded Λ)
    {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : ∀ lam ∈ eigFinset X₁, lam ∈ Λ ∧ lam ∈ Metric.ball (0 : ℂ) R)
    (hX₂ : ∀ lam ∈ eigFinset X₂, lam ∈ Λ ∧ lam ∈ Metric.ball (0 : ℂ) R)
    (hν : 0 < ν) (hlow : ν ≤ ‖X₁ - X₂‖) (hhigh : ‖X₁ - X₂‖ ≤ M)
    (hν' : 0 < ν') (hsep : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ν' ≤ ‖lam₁ - lam₂‖)
    (hf_hold : IsHolderOn ω Λ f)
    {Γ₁ Γ₂ M₁ M₂ : ℕ → ℝ} {M₁₂ : ℕ → ℕ → ℝ}
    (hΓ₁ : ∀ lam₁ ∈ eigFinset X₁, ∀ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
      ‖(spectralNilp X₁ lam₁) ^ q₁‖ ≤ Γ₁ q₁)
    (hΓ₂ : ∀ lam₂ ∈ eigFinset X₂, ∀ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
      ‖(spectralNilp X₂ lam₂) ^ q₂‖ ≤ Γ₂ q₂)
    (hM₂ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      ∀ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
        ‖bivarPartialDeriv 0 q₂ (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) lam₁ lam₂‖ /
          (q₂.factorial : ℝ) ≤ M₂ q₂)
    (hM₁ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      ∀ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
        ‖bivarPartialDeriv q₁ 0 (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) lam₁ lam₂‖ /
          (q₁.factorial : ℝ) ≤ M₁ q₁)
    (hM₁₂ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      ∀ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
      ∀ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
        ‖bivarPartialDeriv q₁ q₂ (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) lam₁ lam₂‖ /
          ((q₁.factorial : ℝ) * (q₂.factorial : ℝ)) ≤ M₁₂ q₁ q₂) :
    let C : ℝ := if ω < 1 then M ^ (1 - ω) else ν ^ (1 - ω)
    let C' : ℝ := if ω < 1 then ν' ^ (ω - 1) else (Metric.diam Λ) ^ (ω - 1)
    ‖matrixFun f X₁ - matrixFun f X₂‖ ≤
      (C * C' * Complex.domainHolderSeminorm ω Λ f *
          (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
          (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) +
        C * (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
          (∑ lam₂ ∈ eigFinset X₂,
            ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
              M₂ q₂ * Γ₂ q₂) +
        C * (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) *
          (∑ lam₁ ∈ eigFinset X₁,
            ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
              M₁ q₁ * Γ₁ q₁) +
        C * ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
            M₁₂ q₁ q₂ * Γ₁ q₁ * Γ₂ q₂) * ‖X₁ - X₂‖ ^ ω := by
  dsimp only
  let C : ℝ := if ω < 1 then M ^ (1 - ω) else ν ^ (1 - ω)
  let C' : ℝ := if ω < 1 then ν' ^ (ω - 1) else (Metric.diam Λ) ^ (ω - 1)
  have hM : 0 ≤ M := (hν.le.trans hlow).trans hhigh
  have hC0 : 0 ≤ C := by
    dsimp only [C]; split_ifs
    · exact Real.rpow_nonneg hM _
    · exact Real.rpow_nonneg hν.le _
  have hmain := holder_norm_le hf hbdd hX₁ hX₂ hν hlow hhigh hν' hsep hf_hold
  have h2 :
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (‖bivarPartialDeriv 0 q₂ (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) lam₁ lam₂‖ /
              (q₂.factorial : ℝ)) *
            ‖spectralProj X₁ lam₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖) ≤
      (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
        (∑ lam₂ ∈ eigFinset X₂,
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
            M₂ q₂ * Γ₂ q₂) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l₁ hl₁ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l₂ hl₂ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q₂ hq₂ ↦ ?_
    have hm := mul_le_mul (hM₂ l₁ hl₁ l₂ hl₂ q₂ hq₂) (hΓ₂ l₂ hl₂ q₂ hq₂) (norm_nonneg _)
      ((div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)).trans (hM₂ l₁ hl₁ l₂ hl₂ q₂ hq₂))
    calc
      (‖bivarPartialDeriv 0 q₂ (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) l₁ l₂‖ /
          (q₂.factorial : ℝ)) * ‖spectralProj X₁ l₁‖ * ‖(spectralNilp X₂ l₂) ^ q₂‖
          = ‖spectralProj X₁ l₁‖ *
              ((‖bivarPartialDeriv 0 q₂ (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) l₁ l₂‖ /
                (q₂.factorial : ℝ)) * ‖(spectralNilp X₂ l₂) ^ q₂‖) := by ring
      _ ≤ ‖spectralProj X₁ l₁‖ * (M₂ q₂ * Γ₂ q₂) :=
          mul_le_mul_of_nonneg_left hm (norm_nonneg _)
  have h3 :
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          (‖bivarPartialDeriv q₁ 0 (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) lam₁ lam₂‖ /
              (q₁.factorial : ℝ)) *
            ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖spectralProj X₂ lam₂‖) ≤
      (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) *
        (∑ lam₁ ∈ eigFinset X₁,
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
            M₁ q₁ * Γ₁ q₁) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun l₂ hl₂ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l₁ hl₁ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q₁ hq₁ ↦ ?_
    have hm := mul_le_mul (hM₁ l₁ hl₁ l₂ hl₂ q₁ hq₁) (hΓ₁ l₁ hl₁ q₁ hq₁) (norm_nonneg _)
      ((div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)).trans (hM₁ l₁ hl₁ l₂ hl₂ q₁ hq₁))
    calc
      (‖bivarPartialDeriv q₁ 0 (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) l₁ l₂‖ /
          (q₁.factorial : ℝ)) * ‖(spectralNilp X₁ l₁) ^ q₁‖ * ‖spectralProj X₂ l₂‖
          = ‖spectralProj X₂ l₂‖ *
              ((‖bivarPartialDeriv q₁ 0 (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) l₁ l₂‖ /
                (q₁.factorial : ℝ)) * ‖(spectralNilp X₁ l₁) ^ q₁‖) := by ring
      _ ≤ ‖spectralProj X₂ l₂‖ * (M₁ q₁ * Γ₁ q₁) :=
          mul_le_mul_of_nonneg_left hm (norm_nonneg _)
  have h4 :
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (‖bivarPartialDeriv q₁ q₂ (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) lam₁ lam₂‖ /
              ((q₁.factorial : ℝ) * (q₂.factorial : ℝ))) *
            ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖) ≤
      ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          M₁₂ q₁ q₂ * Γ₁ q₁ * Γ₂ q₂ := by
    refine Finset.sum_le_sum fun l₁ hl₁ ↦ Finset.sum_le_sum fun l₂ hl₂ ↦
      Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun q₂ hq₂ ↦ ?_
    have hdenom : 0 ≤ (q₁.factorial : ℝ) * (q₂.factorial : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h12 : ‖bivarPartialDeriv q₁ q₂ (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) l₁ l₂‖ /
          ((q₁.factorial : ℝ) * (q₂.factorial : ℝ)) * ‖(spectralNilp X₁ l₁) ^ q₁‖ ≤
        M₁₂ q₁ q₂ * Γ₁ q₁ :=
      mul_le_mul (hM₁₂ l₁ hl₁ l₂ hl₂ q₁ hq₁ q₂ hq₂) (hΓ₁ l₁ hl₁ q₁ hq₁) (norm_nonneg _)
        ((div_nonneg (norm_nonneg _) hdenom).trans (hM₁₂ l₁ hl₁ l₂ hl₂ q₁ hq₁ q₂ hq₂))
    have h12non : 0 ≤ ‖bivarPartialDeriv q₁ q₂ (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) l₁ l₂‖ /
        ((q₁.factorial : ℝ) * (q₂.factorial : ℝ)) * ‖(spectralNilp X₁ l₁) ^ q₁‖ :=
      mul_nonneg (div_nonneg (norm_nonneg _) hdenom) (norm_nonneg _)
    exact mul_le_mul h12 (hΓ₂ l₂ hl₂ q₂ hq₂) (norm_nonneg _) (h12non.trans h12)
  have hcomb :
      (C * C' * Complex.domainHolderSeminorm ω Λ f *
          (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
          (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) +
        C * (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
            (‖bivarPartialDeriv 0 q₂ (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) lam₁ lam₂‖ /
                (q₂.factorial : ℝ)) *
              ‖spectralProj X₁ lam₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖) +
        C * (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
            (‖bivarPartialDeriv q₁ 0 (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) lam₁ lam₂‖ /
                (q₁.factorial : ℝ)) *
              ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖spectralProj X₂ lam₂‖) +
        C * (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
            (‖bivarPartialDeriv q₁ q₂ (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) lam₁ lam₂‖ /
                ((q₁.factorial : ℝ) * (q₂.factorial : ℝ))) *
              ‖(spectralNilp X₁ lam₁) ^ q₁‖ * ‖(spectralNilp X₂ lam₂) ^ q₂‖)) ≤
      (C * C' * Complex.domainHolderSeminorm ω Λ f *
          (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
          (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) +
        C * (∑ lam₁ ∈ eigFinset X₁, ‖spectralProj X₁ lam₁‖) *
          (∑ lam₂ ∈ eigFinset X₂,
            ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
              M₂ q₂ * Γ₂ q₂) +
        C * (∑ lam₂ ∈ eigFinset X₂, ‖spectralProj X₂ lam₂‖) *
          (∑ lam₁ ∈ eigFinset X₁,
            ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
              M₁ q₁ * Γ₁ q₁) +
        C * ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
            M₁₂ q₁ q₂ * Γ₁ q₁ * Γ₂ q₂) := by
    have h2' := mul_le_mul_of_nonneg_left h2 hC0
    have h3' := mul_le_mul_of_nonneg_left h3 hC0
    have h4' := mul_le_mul_of_nonneg_left h4 hC0
    linarith
  exact hmain.trans (mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg (norm_nonneg _) ω))

private lemma ce_shifted_idemp_spectral (c : ℂ) (a : ℂ) :
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![c, a], ![0, c + 1]]
    eigFinset X = {c, c + 1} ∧ spectralNilp X c = 0 ∧ spectralNilp X (c + 1) = 0 ∧
      spectralProj X c = (1 : Matrix (Fin 2) (Fin 2) ℂ) - (X - c • 1) ∧
      spectralProj X (c + 1) = X - c • 1 := by
  intro X
  have heig : eigFinset X = {c, c + 1} := by
    ext z
    rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det]
    have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - X).det = (z - c) * (z - (c + 1)) := by
      simp [X, Matrix.det_fin_two]
    rw [hdet, isUnit_iff_ne_zero, not_not, mul_eq_zero, sub_eq_zero, sub_eq_zero,
      Finset.mem_insert, Finset.mem_singleton]
  let E : Matrix (Fin 2) (Fin 2) ℂ := X - c • 1
  have hE_idem : E * (1 - E) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, X, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  have h1E : (E - 1) * E = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, X, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  have hc_sub : X - c • (1 : Matrix (Fin 2) (Fin 2) ℂ) = E := rfl
  have hc1_sub : X - (c + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = E - 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, X, Matrix.sub_apply, Matrix.smul_apply]
  have hnilp_c : (spectralNilp X c) ^ 2 = 0 := by
    simpa only [Fintype.card_fin] using
      pow_card_eq_zero_of_isNilpotent (isNilpotent_spectralNilp X c)
  have hnilp_c1 : (spectralNilp X (c + 1)) ^ 2 = 0 := by
    simpa only [Fintype.card_fin] using
      pow_card_eq_zero_of_isNilpotent (isNilpotent_spectralNilp X (c + 1))
  have hc0 : spectralNilp X c = 0 := by
    have hkill : spectralNilp X c * (1 - E) = 0 := by
      rw [spectralNilp_eq_sub_smul_mul_spectralProj, hc_sub, Matrix.mul_assoc,
        ← Matrix.mul_assoc E,
        ((commute_self_spectralProj X c).sub_left (Commute.one_left _ |>.smul_left _)).eq,
        Matrix.mul_assoc, hE_idem, mul_zero]
    have hPc_mul : E * spectralProj X c = spectralNilp X c := by
      rw [sub_mul, smul_mul_assoc, one_mul, mul_spectralProj_eq]
      abel
    have hkill' : spectralNilp X c * (spectralProj X c - spectralNilp X c) = 0 := by
      calc spectralNilp X c * (spectralProj X c - spectralNilp X c)
          = spectralNilp X c * ((1 - E) * spectralProj X c) := by rw [sub_mul, one_mul, hPc_mul]
        _ = (spectralNilp X c * (1 - E)) * spectralProj X c := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hkill, zero_mul]
    rw [mul_sub, spectralNilp_mul_spectralProj X c c, ite_eq_left rfl, ← sq, hnilp_c,
      sub_zero] at hkill'
    exact hkill'
  have hc1 : spectralNilp X (c + 1) = 0 := by
    have hkill : spectralNilp X (c + 1) * E = 0 := by
      rw [spectralNilp_eq_sub_smul_mul_spectralProj, hc1_sub, Matrix.mul_assoc,
        ← Matrix.mul_assoc (E - 1),
        (((commute_self_spectralProj X (c + 1)).sub_left
          (Commute.one_left _ |>.smul_left _)).sub_left (Commute.one_left _)).eq,
        Matrix.mul_assoc, h1E, mul_zero]
    have hPc1_mul : (E - 1) * spectralProj X (c + 1) = spectralNilp X (c + 1) := by
      rw [← hc1_sub, sub_mul, smul_mul_assoc, one_mul, mul_spectralProj_eq]
      abel
    have hkill' : spectralNilp X (c + 1) *
        (spectralProj X (c + 1) + spectralNilp X (c + 1)) = 0 := by
      calc spectralNilp X (c + 1) * (spectralProj X (c + 1) + spectralNilp X (c + 1))
          = spectralNilp X (c + 1) * (E * spectralProj X (c + 1)) := by
            rw [← hPc1_mul, sub_mul, one_mul, add_sub_cancel]
        _ = (spectralNilp X (c + 1) * E) * spectralProj X (c + 1) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hkill, zero_mul]
    rw [mul_add, spectralNilp_mul_spectralProj X (c + 1) (c + 1), ite_eq_left rfl, ← sq,
      hnilp_c1, add_zero] at hkill'
    exact hkill'
  have hne : c ≠ c + 1 := fun h ↦
    one_ne_zero (add_left_cancel (a := c) (by simpa using h.symm))
  have hsum := sum_spectralProj X
  rw [heig, Finset.sum_pair hne] at hsum
  have hX := eq_sum_spectralProj_add_sum_spectralNilp X
  rw [heig, Finset.sum_pair hne, Finset.sum_pair hne, hc0, hc1, add_zero, add_zero] at hX
  have hP1 : spectralProj X (c + 1) = E := by
    calc spectralProj X (c + 1)
        = c • spectralProj X c + (c + 1) • spectralProj X (c + 1) -
            c • (spectralProj X c + spectralProj X (c + 1)) := by
          rw [add_smul, one_smul, smul_add]; abel
      _ = X - c • 1 := by rw [← hX, hsum]
  exact ⟨heig, hc0, hc1, eq_sub_of_add_eq (by rwa [hP1] at hsum), hP1⟩

/-- Counterexample showing that the literal projector-free Eq. (`eq2:thm:Lipschitz Estimations HO`)
of Theorem 12 fails for non-Hermitian matrices with oblique spectral projectors and vanishing
nilpotent parts: with `ω = 1`, `Λ = {0, 1, 2, 3}`, `X₁ = !![0, 10; 0, 1]`, `X₂ = !![2, 10; 0, 3]`,
and `f z = z - z * (z - 1) + (1 / 3) * z * (z - 1) * (z - 2)`, we have
`Complex.domainHolderSeminorm 1 Λ f ≤ 1`, `C = C' = 1`, and
`1 * 1 * Complex.domainHolderSeminorm 1 Λ f * ‖X₁ - X₂‖ ^ (1 : ℝ) <`
`‖matrixFun f X₁ - matrixFun f X₂‖` (in fact `√8 < √404`). -/
theorem counterexample_thm_holder_upper :
    ∃ (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℂ) (f : ℂ → ℂ) (Λ : Set ℂ),
      AnalyticOnNhd ℂ f Set.univ ∧
      Bornology.IsBounded Λ ∧
      (∀ lam₁ ∈ eigFinset X₁, lam₁ ∈ Λ) ∧
      (∀ lam₂ ∈ eigFinset X₂, lam₂ ∈ Λ) ∧
      (∀ lam₁ ∈ eigFinset X₁, spectralNilp X₁ lam₁ = 0) ∧
      (∀ lam₂ ∈ eigFinset X₂, spectralNilp X₂ lam₂ = 0) ∧
      (∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, 1 ≤ ‖lam₁ - lam₂‖) ∧
      1 ≤ ‖X₁ - X₂‖ ∧
      IsHolderOn 1 Λ f ∧
      Complex.domainHolderSeminorm 1 Λ f ≤ 1 ∧
      1 * 1 * Complex.domainHolderSeminorm 1 Λ f * ‖X₁ - X₂‖ ^ (1 : ℝ) <
        ‖matrixFun f X₁ - matrixFun f X₂‖ := by
  let X₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 10], ![0, 1]]
  let X₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 10], ![0, 3]]
  let f : ℂ → ℂ := fun z ↦ z - z * (z - 1) + (1 / 3 : ℂ) * z * (z - 1) * (z - 2)
  let Λ : Set ℂ := {(0 : ℂ), 1, 2, 3}
  have hf_an : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦
    (analyticAt_id.sub (analyticAt_id.mul (analyticAt_id.sub analyticAt_const))).add
      (((analyticAt_const.mul analyticAt_id).mul (analyticAt_id.sub analyticAt_const)).mul
        (analyticAt_id.sub analyticAt_const))
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by simp [f]
  have hf2 : f 2 = 0 := by simp [f]; ring
  have hf3 : f 3 = -1 := by simp [f]; norm_num
  have h21 : (2 : ℂ) + 1 = 3 := by norm_num
  obtain ⟨heig1, hN1_0, hN1_1, _, hP1_1⟩ := ce_shifted_idemp_spectral 0 10
  obtain ⟨heig2_raw, hN2_2_raw, hN2_3_raw, _, hP2_3_raw⟩ := ce_shifted_idemp_spectral 2 10
  have heig1' : eigFinset X₁ = {0, 1} := by simpa [X₁] using heig1
  have heig2' : eigFinset X₂ = {2, 3} := by
    change eigFinset (Matrix.of ![![(2 : ℂ), 10], ![0, 2 + 1]]) = {2, 2 + 1} at heig2_raw
    rwa [h21] at heig2_raw
  have hN2_2 : spectralNilp X₂ 2 = 0 := by
    change spectralNilp (Matrix.of ![![(2 : ℂ), 10], ![0, 2 + 1]]) 2 = 0 at hN2_2_raw
    rwa [h21] at hN2_2_raw
  have hN2_3 : spectralNilp X₂ 3 = 0 := by
    change spectralNilp (Matrix.of ![![(2 : ℂ), 10], ![0, 2 + 1]]) (2 + 1) = 0 at hN2_3_raw
    rwa [h21] at hN2_3_raw
  have hP2_3 : spectralProj X₂ 3 = X₂ - (2 : ℂ) • 1 := by
    change spectralProj (Matrix.of ![![(2 : ℂ), 10], ![0, 2 + 1]]) (2 + 1) =
      Matrix.of ![![(2 : ℂ), 10], ![0, 2 + 1]] - (2 : ℂ) • 1 at hP2_3_raw
    rwa [h21] at hP2_3_raw
  have hbdd : Bornology.IsBounded Λ := by
    change Bornology.IsBounded ({(0 : ℂ), 1, 2, 3} : Set ℂ)
    exact (((Set.finite_singleton (3 : ℂ)).insert 2).insert 1).insert 0 |>.isBounded
  have hf_lip : ∀ x ∈ Λ, ∀ y ∈ Λ, ‖f x - f y‖ ≤ 1 * ‖x - y‖ ^ (1 : ℝ) := by
    intro x hx y hy
    rw [Real.rpow_one, one_mul]
    simp only [Λ, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp only [hf0, hf1, hf2, hf3, sub_self, norm_zero, zero_sub, norm_neg, sub_zero] <;>
      norm_num
  have hfX1 : matrixFun f X₁ = X₁ := by
    rw [matrixFun_eq_split]
    have h0sum : (∑ lam ∈ eigFinset X₁,
        ∑ q ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam)),
          (iteratedDeriv q f lam / (q.factorial : ℂ)) • (spectralNilp X₁ lam) ^ q) = 0 :=
      Finset.sum_eq_zero fun lam hl ↦ Finset.sum_eq_zero fun q hq ↦ by
        rw [heig1', Finset.mem_insert, Finset.mem_singleton] at hl
        have hn : spectralNilp X₁ lam = 0 := by
          rcases hl with rfl | rfl
          · simpa [X₁] using hN1_0
          · simpa [X₁] using hN1_1
        rw [hn, zero_pow (Nat.ne_of_gt (Finset.mem_Ico.mp hq).1), smul_zero]
    rw [h0sum, add_zero, heig1', Finset.sum_pair (by norm_num), hf0, hf1, zero_smul, zero_add,
      one_smul]
    simpa [X₁] using hP1_1
  have hfX2 : matrixFun f X₂ = -(X₂ - (2 : ℂ) • 1) := by
    rw [matrixFun_eq_split]
    have h0sum : (∑ lam ∈ eigFinset X₂,
        ∑ q ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam)),
          (iteratedDeriv q f lam / (q.factorial : ℂ)) • (spectralNilp X₂ lam) ^ q) = 0 :=
      Finset.sum_eq_zero fun lam hl ↦ Finset.sum_eq_zero fun q hq ↦ by
        rw [heig2', Finset.mem_insert, Finset.mem_singleton] at hl
        have hn : spectralNilp X₂ lam = 0 := by
          rcases hl with rfl | rfl
          · exact hN2_2
          · exact hN2_3
        rw [hn, zero_pow (Nat.ne_of_gt (Finset.mem_Ico.mp hq).1), smul_zero]
    rw [h0sum, add_zero, heig2', Finset.sum_pair (by norm_num), hf2, hf3, zero_smul, zero_add,
      neg_one_smul, hP2_3]
  have hnd : ‖X₁ - X₂‖ ^ 2 = 8 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [X₁, X₂, Complex.normSq_apply]; norm_num
  have hnf : ‖matrixFun f X₁ - matrixFun f X₂‖ ^ 2 = 404 := by
    rw [hfX1, hfX2, Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [X₁, X₂, Complex.normSq_apply]; norm_num
  refine ⟨X₁, X₂, f, Λ, hf_an, hbdd, ?_, ?_, ?_, ?_, ?_, ?_, ⟨1, zero_le_one, hf_lip⟩, ?_, ?_⟩
  · intro lam hl
    rw [heig1', Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp [Λ]
  · intro lam hl
    rw [heig2', Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp [Λ]
  · intro lam hl
    rw [heig1', Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · simpa [X₁] using hN1_0
    · simpa [X₁] using hN1_1
  · intro lam hl
    rw [heig2', Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact hN2_2
    · exact hN2_3
  · intro l₁ hl₁ l₂ hl₂
    rw [heig1', Finset.mem_insert, Finset.mem_singleton] at hl₁
    rw [heig2', Finset.mem_insert, Finset.mem_singleton] at hl₂
    rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl <;> norm_num
  · exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by rw [hnd]; norm_num)
  · exact Complex.domainHolderSeminorm_le zero_le_one hf_lip
  · have hhs : Complex.domainHolderSeminorm 1 Λ f ≤ 1 :=
      Complex.domainHolderSeminorm_le zero_le_one hf_lip
    have hbound :
        1 * 1 * Complex.domainHolderSeminorm 1 Λ f * ‖X₁ - X₂‖ ^ (1 : ℝ) ≤ ‖X₁ - X₂‖ := by
      rw [one_mul, one_mul, Real.rpow_one]
      exact mul_le_of_le_one_left (norm_nonneg _) hhs
    have hlt : ‖X₁ - X₂‖ < ‖matrixFun f X₁ - matrixFun f X₂‖ :=
      (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hnd, hnf]; norm_num)
    exact hbound.trans_lt hlt

end MatrixHolderEstimation

end Papers.arxiv_2503_16239
