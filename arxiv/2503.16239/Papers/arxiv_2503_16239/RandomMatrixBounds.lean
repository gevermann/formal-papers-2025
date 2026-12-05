module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih-Yu Chang, "Generalized Double Operator Integrals: Finite Dimensions", arXiv:2503.16239v1,
https://arxiv.org/abs/2503.16239. Original paper copyright (c) 2025 Shih-Yu Chang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2503_16239.LipschitzBounds

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Tail Bounds for Lipschitz Estimation of Random Matrices (Theorem 11)

This module formalizes Section 7.1 (Theorem 11) of Shih-Yu Chang, *Generalized Double Operator
Integrals: Finite Dimensions* (`arXiv:2503.16239v1`), combining Markov's inequality with the
deterministic Lipschitz estimates of Section 5.5 (`LipschitzBounds.lean`):

1. Hermitian tail bounds (`lipschitz_tail_bound_random_hermitian`,
   `lipschitz_tail_bound_random_hermitian_disj`) with `B₂ = B₃ = B₄ = 0`.
2. General non-Hermitian tail bounds (`lipschitz_tail_bound_random_matrices`,
   `lipschitz_tail_bound_random_matrices_disj`) with explicit spectral-projector sums `C₁, C₂` and
   nilpotent-power bounds `Γ₁, Γ₂`.
3. Counterexample (`counterexample_thm_lipschitz_rm_projector_free`) showing that the literal
   projector-free Eq. (`eq2:thm:Lipschitz Estimations RM`) fails for genuinely random,
   non-constant, independent `2 × 2` matrices on `Bool × Bool` with oblique spectral projectors.

## Main declarations

* `Papers.arxiv_2503_16239.lipschitz_tail_bound_random_hermitian`,
  `Papers.arxiv_2503_16239.lipschitz_tail_bound_random_hermitian_disj`: Hermitian Theorem 11.
* `Papers.arxiv_2503_16239.lipschitz_tail_bound_random_matrices`,
  `Papers.arxiv_2503_16239.lipschitz_tail_bound_random_matrices_disj`: general projector-weighted
  Theorem 11.
* `Papers.arxiv_2503_16239.counterexample_thm_lipschitz_rm_projector_free`: independent
  random-matrix counterexample to the projector-free tail bound.

## Source correspondence

* `SpecialCase_and_DOI_v6.tex` (`arXiv:2503.16239v1`):
  - Section 7.1, Theorem 11 (`\label{thm:Lipschitz Estimations RM}`, lines 1645–1716).

## Formalization Notes

* Theorem 11 (`\label{thm:Lipschitz Estimations RM}`, Eqs. `eq2`, `eq2-1`, lines 1673–1684):
  1. Like Theorem 7 (`LipschitzBounds.lean`), the expressions `B₁, B₂, B₃` omit the spectral
     projector norm weights `‖spectralProj X₁ lam₁‖` and `‖spectralProj X₂ lam₂‖`, causing the
     literal bound to fail for independent non-constant random matrices with vanishing nilpotents
     (`counterexample_thm_lipschitz_rm_projector_free`).
  2. Pulling `B₁..B₄` outside `𝔼[·]` in `eq5` requires the spectral derivative bounds and
     nilpotent norm bounds `Γ₁, Γ₂` to hold a.e. (uniformly across `ω`), whereas independence of
     `X₁` and `X₂` is not needed.
-/

@[expose] public section

namespace Papers.arxiv_2503_16239

open Complex Filter Finset Matrix MeasureTheory Topology
open scoped Matrix.Norms.Frobenius ENNReal NNReal

section RandomMatrixTailBounds

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

private lemma tail_bound_of_ae_lipschitz {P : Measure Ω}
    {F : Ω → Matrix ι ι ℂ} {D : Ω → Matrix ι ι ℂ} {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ)
    (hae : ∀ᵐ ω ∂P, ‖F ω‖ ≤ B * ‖D ω‖)
    (hInt : Integrable (fun ω ↦ ‖D ω‖) P) :
    P.real {ω | δ ≤ ‖F ω‖} ≤ B * ((∫ ω, ‖D ω‖ ∂P) / δ) := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hzero : ∀ᵐ ω ∂P, ¬(δ ≤ ‖F ω‖) := hae.mono fun ω hω ↦ by linarith
    have hm : P {ω | δ ≤ ‖F ω‖} = 0 := by simpa only [not_not] using ae_iff.mp hzero
    simp [Measure.real, hm]
  · have hsub : {ω | δ ≤ ‖F ω‖} ≤ᵐ[P] {ω | δ / B ≤ ‖D ω‖} := by
      refine hae.mono fun ω hω hδF ↦ ?_
      change δ / B ≤ ‖D ω‖
      exact (div_le_iff₀' hBpos).mpr (hδF.trans hω)
    have hdivB : 0 < δ / B := div_pos hδ hBpos
    have hmono : P.real {ω | δ ≤ ‖F ω‖} ≤ P.real {ω | δ / B ≤ ‖D ω‖} :=
      ENNReal.toReal_mono (hInt.measure_ge_lt_top hdivB).ne (measure_mono_ae hsub)
    have hmarkov : (δ / B) * P.real {ω | δ / B ≤ ‖D ω‖} ≤ ∫ ω, ‖D ω‖ ∂P :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ norm_nonneg (D ω)) hInt (δ / B)
    have hreal : P.real {ω | δ / B ≤ ‖D ω‖} ≤ (∫ ω, ‖D ω‖ ∂P) / (δ / B) :=
      (le_div_iff₀' hdivB).mpr hmarkov
    have hrhs : (∫ ω, ‖D ω‖ ∂P) / (δ / B) = B * ((∫ ω, ‖D ω‖ ∂P) / δ) := by
      field_simp [hBpos.ne', hδ.ne']
    exact hmono.trans (hreal.trans_eq hrhs)

/-- Hermitian Theorem 11: for `P`-a.e. Hermitian random
matrices `X₁ ω, X₂ ω` whose spectra lie in `Metric.ball 0 R` and `‖dividedDiff f (lam₁, lam₂)‖`
is bounded a.e. by `B₁ ≥ 0`, Markov's inequality yields
`P.real {ω | δ ≤ ‖matrixFun f (X₁ ω) - matrixFun f (X₂ ω)‖} ≤ B₁ * (∫ ω, ‖X₁ ω - X₂ ω‖ ∂P) / δ`. -/
theorem lipschitz_tail_bound_random_hermitian {P : Measure Ω} {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) (X₁ X₂ : Ω → Matrix ι ι ℂ)
    {B₁ δ : ℝ} (hB₁0 : 0 ≤ B₁) (hδ : 0 < δ)
    (hHerm : ∀ᵐ ω ∂P, (X₁ ω).IsHermitian ∧ (X₂ ω).IsHermitian)
    (hSpec : ∀ᵐ ω ∂P,
      (∀ lam₁ ∈ eigFinset (X₁ ω), lam₁ ∈ Metric.ball (0 : ℂ) R) ∧
      (∀ lam₂ ∈ eigFinset (X₂ ω), lam₂ ∈ Metric.ball (0 : ℂ) R))
    (hB₁ : ∀ᵐ ω ∂P, ∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
      ‖dividedDiff f (lam₁, lam₂)‖ ≤ B₁)
    (hInt : Integrable (fun ω ↦ ‖X₁ ω - X₂ ω‖) P) :
    P.real {ω | δ ≤ ‖matrixFun f (X₁ ω) - matrixFun f (X₂ ω)‖} ≤
      B₁ * ((∫ ω, ‖X₁ ω - X₂ ω‖ ∂P) / δ) := by
  have hae : ∀ᵐ ω ∂P, ‖matrixFun f (X₁ ω) - matrixFun f (X₂ ω)‖ ≤ B₁ * ‖X₁ ω - X₂ ω‖ := by
    filter_upwards [hHerm, hSpec, hB₁] with ω ⟨h1, h2⟩ ⟨hs1, hs2⟩ hb
    exact lipschitz_norm_le_of_isHermitian hf h1 h2 hs1 hs2 hB₁0 hb
  exact tail_bound_of_ae_lipschitz hB₁0 hδ hae hInt

/-- Disjoint-spectra quotient form of Hermitian Theorem 11. -/
theorem lipschitz_tail_bound_random_hermitian_disj {P : Measure Ω} {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) (X₁ X₂ : Ω → Matrix ι ι ℂ)
    {B₁ δ : ℝ} (hB₁0 : 0 ≤ B₁) (hδ : 0 < δ)
    (hHerm : ∀ᵐ ω ∂P, (X₁ ω).IsHermitian ∧ (X₂ ω).IsHermitian)
    (hSpec : ∀ᵐ ω ∂P,
      (∀ lam₁ ∈ eigFinset (X₁ ω), lam₁ ∈ Metric.ball (0 : ℂ) R) ∧
      (∀ lam₂ ∈ eigFinset (X₂ ω), lam₂ ∈ Metric.ball (0 : ℂ) R))
    (hdisj : ∀ᵐ ω ∂P, ∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω), lam₁ ≠ lam₂)
    (hB₁ : ∀ᵐ ω ∂P, ∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
      ‖(f lam₁ - f lam₂) / (lam₁ - lam₂)‖ ≤ B₁)
    (hInt : Integrable (fun ω ↦ ‖X₁ ω - X₂ ω‖) P) :
    P.real {ω | δ ≤ ‖matrixFun f (X₁ ω) - matrixFun f (X₂ ω)‖} ≤
      B₁ * ((∫ ω, ‖X₁ ω - X₂ ω‖ ∂P) / δ) := by
  have hdd : ∀ᵐ ω ∂P, ∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
      ‖dividedDiff f (lam₁, lam₂)‖ ≤ B₁ := by
    filter_upwards [hSpec, hdisj, hB₁] with ω ⟨hs1, hs2⟩ hd hb lam₁ hl₁ lam₂ hl₂
    rw [dividedDiff_eq_div hf (hs1 lam₁ hl₁) (hs2 lam₂ hl₂) (hd lam₁ hl₁ lam₂ hl₂)]
    exact hb lam₁ hl₁ lam₂ hl₂
  exact lipschitz_tail_bound_random_hermitian hf X₁ X₂ hB₁0 hδ hHerm hSpec hdd hInt

/-- General projector- and nilpotent-weighted Theorem 11:
for random matrices `X₁ ω, X₂ ω` whose spectra lie a.e. in `Metric.ball 0 R`, with a.e. spectral
projector sums bounded by `C₁, C₂ ≥ 0`, nilpotent power sums
`∑ lam, ‖(spectralNilp (X_j ω) lam) ^ q‖` bounded a.e. by `Γ_j q ≥ 0`, and divided-difference
partial derivative bounds `M₀, M₁, M₂, M₁₂ ≥ 0`, Markov's inequality yields
`P.real {ω | δ ≤ ‖matrixFun f (X₁ ω) - matrixFun f (X₂ ω)‖} ≤`
`(B₁ + B₂ + B₃ + B₄) * ((∫ ω, ‖X₁ ω - X₂ ω‖ ∂P) / δ)`. -/
theorem lipschitz_tail_bound_random_matrices {P : Measure Ω} {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) (X₁ X₂ : Ω → Matrix ι ι ℂ)
    {C₁ C₂ M₀ δ : ℝ} {Γ₁ Γ₂ M₁ M₂ : ℕ → ℝ} {M₁₂ : ℕ → ℕ → ℝ}
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂) (hM₀0 : 0 ≤ M₀) (hδ : 0 < δ)
    (hΓ₁0 : ∀ q₁, 0 ≤ Γ₁ q₁) (hΓ₂0 : ∀ q₂, 0 ≤ Γ₂ q₂)
    (hM₁0 : ∀ q₁, 0 ≤ M₁ q₁) (hM₂0 : ∀ q₂, 0 ≤ M₂ q₂) (hM₁₂0 : ∀ q₁ q₂, 0 ≤ M₁₂ q₁ q₂)
    (hSpec : ∀ᵐ ω ∂P,
      (∀ lam₁ ∈ eigFinset (X₁ ω), lam₁ ∈ Metric.ball (0 : ℂ) R) ∧
      (∀ lam₂ ∈ eigFinset (X₂ ω), lam₂ ∈ Metric.ball (0 : ℂ) R))
    (hProj : ∀ᵐ ω ∂P,
      (∑ lam₁ ∈ eigFinset (X₁ ω), ‖spectralProj (X₁ ω) lam₁‖) ≤ C₁ ∧
      (∑ lam₂ ∈ eigFinset (X₂ ω), ‖spectralProj (X₂ ω) lam₂‖) ≤ C₂)
    (hNilp : ∀ᵐ ω ∂P,
      (∀ q₁ ∈ Finset.Ico 1 (Fintype.card ι),
        (∑ lam₁ ∈ eigFinset (X₁ ω), ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖) ≤ Γ₁ q₁) ∧
      (∀ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
        (∑ lam₂ ∈ eigFinset (X₂ ω), ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖) ≤ Γ₂ q₂))
    (hDeriv : ∀ᵐ ω ∂P,
      (∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
        ‖dividedDiff f (lam₁, lam₂)‖ ≤ M₀) ∧
      (∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
        ∀ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
          ‖bivarPartialDeriv 0 q₂ (dividedDiff f) lam₁ lam₂‖ / (q₂.factorial : ℝ) ≤ M₂ q₂) ∧
      (∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
        ∀ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
          ‖bivarPartialDeriv q₁ 0 (dividedDiff f) lam₁ lam₂‖ / (q₁.factorial : ℝ) ≤ M₁ q₁) ∧
      (∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
        ∀ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
        ∀ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
          ‖bivarPartialDeriv q₁ q₂ (dividedDiff f) lam₁ lam₂‖ /
            ((q₁.factorial : ℝ) * (q₂.factorial : ℝ)) ≤ M₁₂ q₁ q₂))
    (hInt : Integrable (fun ω ↦ ‖X₁ ω - X₂ ω‖) P) :
    let B₁ : ℝ := M₀ * C₁ * C₂
    let B₂ : ℝ := C₁ * ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι), M₂ q₂ * Γ₂ q₂
    let B₃ : ℝ := C₂ * ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι), M₁ q₁ * Γ₁ q₁
    let B₄ : ℝ := ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι),
      ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι), M₁₂ q₁ q₂ * Γ₁ q₁ * Γ₂ q₂
    P.real {ω | δ ≤ ‖matrixFun f (X₁ ω) - matrixFun f (X₂ ω)‖} ≤
      (B₁ + B₂ + B₃ + B₄) * ((∫ ω, ‖X₁ ω - X₂ ω‖ ∂P) / δ) := by
  dsimp only
  let B₁ : ℝ := M₀ * C₁ * C₂
  let B₂ : ℝ := C₁ * ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι), M₂ q₂ * Γ₂ q₂
  let B₃ : ℝ := C₂ * ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι), M₁ q₁ * Γ₁ q₁
  let B₄ : ℝ := ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι),
    ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι), M₁₂ q₁ q₂ * Γ₁ q₁ * Γ₂ q₂
  have hB0 : 0 ≤ B₁ + B₂ + B₃ + B₄ := by
    have hb1 : 0 ≤ B₁ := mul_nonneg (mul_nonneg hM₀0 hC₁0) hC₂0
    have hb2 : 0 ≤ B₂ := mul_nonneg hC₁0
      (Finset.sum_nonneg fun q₂ _ ↦ mul_nonneg (hM₂0 q₂) (hΓ₂0 q₂))
    have hb3 : 0 ≤ B₃ := mul_nonneg hC₂0
      (Finset.sum_nonneg fun q₁ _ ↦ mul_nonneg (hM₁0 q₁) (hΓ₁0 q₁))
    have hb4 : 0 ≤ B₄ := Finset.sum_nonneg fun q₁ _ ↦ Finset.sum_nonneg fun q₂ _ ↦
      mul_nonneg (mul_nonneg (hM₁₂0 q₁ q₂) (hΓ₁0 q₁)) (hΓ₂0 q₂)
    linarith
  have hae : ∀ᵐ ω ∂P, ‖matrixFun f (X₁ ω) - matrixFun f (X₂ ω)‖ ≤
      (B₁ + B₂ + B₃ + B₄) * ‖X₁ ω - X₂ ω‖ := by
    filter_upwards [hSpec, hProj, hNilp, hDeriv] with ω ⟨hs1, hs2⟩ ⟨hp1, hp2⟩ ⟨hn1, hn2⟩
      ⟨hd0, hd2, hd1, hd12⟩
    have h7 := lipschitz_norm_le_of_bounds hf hs1 hs2 hd0 hd2 hd1 hd12
    have hP1non : 0 ≤ ∑ lam₁ ∈ eigFinset (X₁ ω), ‖spectralProj (X₁ ω) lam₁‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hP2non : 0 ≤ ∑ lam₂ ∈ eigFinset (X₂ ω), ‖spectralProj (X₂ ω) lam₂‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hterm1 : M₀ * (∑ lam₁ ∈ eigFinset (X₁ ω), ‖spectralProj (X₁ ω) lam₁‖) *
        (∑ lam₂ ∈ eigFinset (X₂ ω), ‖spectralProj (X₂ ω) lam₂‖) ≤ B₁ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hp1 hp2 hP2non hC₁0) hM₀0 |>.trans_eq (by ring)
    have hN2sum : (∑ lam₂ ∈ eigFinset (X₂ ω),
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
            M₂ q₂ * ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖) ≤
        ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι), M₂ q₂ * Γ₂ q₂ := by
      have hsub : ∀ lam₂ ∈ eigFinset (X₂ ω),
          (∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
            M₂ q₂ * ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖) ≤
          ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
            M₂ q₂ * ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖ := fun lam₂ _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right (nilpotencyClass_spectralNilp_le_card (X₂ ω) lam₂))
          fun q₂ _ _ ↦ mul_nonneg (hM₂0 q₂) (norm_nonneg _)
      calc
        (∑ lam₂ ∈ eigFinset (X₂ ω),
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
            M₂ q₂ * ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖)
            ≤ ∑ lam₂ ∈ eigFinset (X₂ ω),
                ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
                  M₂ q₂ * ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖ := Finset.sum_le_sum hsub
        _ = ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
              M₂ q₂ * ∑ lam₂ ∈ eigFinset (X₂ ω), ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q₂ _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι), M₂ q₂ * Γ₂ q₂ :=
            Finset.sum_le_sum fun q₂ hq₂ ↦ mul_le_mul_of_nonneg_left (hn2 q₂ hq₂) (hM₂0 q₂)
    have hN1sum : (∑ lam₁ ∈ eigFinset (X₁ ω),
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
            M₁ q₁ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖) ≤
        ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι), M₁ q₁ * Γ₁ q₁ := by
      have hsub : ∀ lam₁ ∈ eigFinset (X₁ ω),
          (∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
            M₁ q₁ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖) ≤
          ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι),
            M₁ q₁ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ := fun lam₁ _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right (nilpotencyClass_spectralNilp_le_card (X₁ ω) lam₁))
          fun q₁ _ _ ↦ mul_nonneg (hM₁0 q₁) (norm_nonneg _)
      calc
        (∑ lam₁ ∈ eigFinset (X₁ ω),
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
            M₁ q₁ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖)
            ≤ ∑ lam₁ ∈ eigFinset (X₁ ω),
                ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι),
                  M₁ q₁ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ := Finset.sum_le_sum hsub
        _ = ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι),
              M₁ q₁ * ∑ lam₁ ∈ eigFinset (X₁ ω), ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q₁ _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι), M₁ q₁ * Γ₁ q₁ :=
            Finset.sum_le_sum fun q₁ hq₁ ↦ mul_le_mul_of_nonneg_left (hn1 q₁ hq₁) (hM₁0 q₁)
    have hterm2 : (∑ lam₁ ∈ eigFinset (X₁ ω), ‖spectralProj (X₁ ω) lam₁‖) *
        (∑ lam₂ ∈ eigFinset (X₂ ω),
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
            M₂ q₂ * ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖) ≤ B₂ :=
      mul_le_mul hp1 hN2sum (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hM₂0 _) (norm_nonneg _)) hC₁0
    have hterm3 : (∑ lam₂ ∈ eigFinset (X₂ ω), ‖spectralProj (X₂ ω) lam₂‖) *
        (∑ lam₁ ∈ eigFinset (X₁ ω),
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
            M₁ q₁ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖) ≤ B₃ :=
      mul_le_mul hp2 hN1sum (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hM₁0 _) (norm_nonneg _)) hC₂0
    have hterm4 : (∑ lam₁ ∈ eigFinset (X₁ ω), ∑ lam₂ ∈ eigFinset (X₂ ω),
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
            M₁₂ q₁ q₂ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ *
              ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖) ≤ B₄ := by
      have hsub : ∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
          (∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
            ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
              M₁₂ q₁ q₂ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ *
                ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖) ≤
          ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι), ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
            M₁₂ q₁ q₂ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ *
              ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖ := by
        intro lam₁ _ lam₂ _
        refine (Finset.sum_le_sum fun q₁ _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_right (nilpotencyClass_spectralNilp_le_card (X₂ ω) lam₂))
            fun q₂ _ _ ↦ mul_nonneg (mul_nonneg (hM₁₂0 q₁ q₂) (norm_nonneg _))
              (norm_nonneg _)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right (nilpotencyClass_spectralNilp_le_card (X₁ ω) lam₁))
          fun q₁ _ _ ↦ Finset.sum_nonneg fun q₂ _ ↦
            mul_nonneg (mul_nonneg (hM₁₂0 q₁ q₂) (norm_nonneg _)) (norm_nonneg _)
      calc
        (∑ lam₁ ∈ eigFinset (X₁ ω), ∑ lam₂ ∈ eigFinset (X₂ ω),
          ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
          ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
            M₁₂ q₁ q₂ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ *
              ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖)
            ≤ ∑ lam₁ ∈ eigFinset (X₁ ω), ∑ lam₂ ∈ eigFinset (X₂ ω),
                ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι),
                ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
                  M₁₂ q₁ q₂ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ *
                    ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖ :=
              Finset.sum_le_sum fun l₁ hl₁ ↦ Finset.sum_le_sum fun l₂ hl₂ ↦ hsub l₁ hl₁ l₂ hl₂
        _ = ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι), ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
              M₁₂ q₁ q₂ *
                (∑ lam₁ ∈ eigFinset (X₁ ω), ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖) *
                (∑ lam₂ ∈ eigFinset (X₂ ω), ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖) := by
            have hswap1 :
                (∑ lam₁ ∈ eigFinset (X₁ ω), ∑ lam₂ ∈ eigFinset (X₂ ω),
                  ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι), ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
                    M₁₂ q₁ q₂ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ *
                      ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖) =
                  ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι), ∑ lam₁ ∈ eigFinset (X₁ ω),
                    ∑ lam₂ ∈ eigFinset (X₂ ω), ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
                      M₁₂ q₁ q₂ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ *
                        ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖ := by
              calc (∑ lam₁ ∈ eigFinset (X₁ ω), ∑ lam₂ ∈ eigFinset (X₂ ω),
                    ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι), ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
                      M₁₂ q₁ q₂ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ *
                        ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖)
                  = ∑ lam₁ ∈ eigFinset (X₁ ω), ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι),
                      ∑ lam₂ ∈ eigFinset (X₂ ω), ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
                        M₁₂ q₁ q₂ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ *
                           ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖ :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = _ := Finset.sum_comm
            rw [hswap1]
            refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
            have hswap2 :
                (∑ lam₁ ∈ eigFinset (X₁ ω), ∑ lam₂ ∈ eigFinset (X₂ ω),
                  ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
                    M₁₂ q₁ q₂ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ *
                      ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖) =
                  ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι), ∑ lam₁ ∈ eigFinset (X₁ ω),
                    ∑ lam₂ ∈ eigFinset (X₂ ω),
                      M₁₂ q₁ q₂ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ *
                        ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖ := by
              calc (∑ lam₁ ∈ eigFinset (X₁ ω), ∑ lam₂ ∈ eigFinset (X₂ ω),
                    ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
                      M₁₂ q₁ q₂ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ *
                        ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖)
                  = ∑ lam₁ ∈ eigFinset (X₁ ω), ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
                      ∑ lam₂ ∈ eigFinset (X₂ ω),
                        M₁₂ q₁ q₂ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ *
                          ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖ :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = _ := Finset.sum_comm
            rw [hswap2]
            refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
            calc
              (∑ x ∈ eigFinset (X₁ ω), ∑ x_1 ∈ eigFinset (X₂ ω),
                  M₁₂ q₁ q₂ * ‖spectralNilp (X₁ ω) x ^ q₁‖ * ‖spectralNilp (X₂ ω) x_1 ^ q₂‖)
                  = ∑ x ∈ eigFinset (X₁ ω), (M₁₂ q₁ q₂ * ‖spectralNilp (X₁ ω) x ^ q₁‖) *
                      ∑ x_1 ∈ eigFinset (X₂ ω), ‖spectralNilp (X₂ ω) x_1 ^ q₂‖ := by
                    refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
              _ = (∑ x ∈ eigFinset (X₁ ω), M₁₂ q₁ q₂ * ‖spectralNilp (X₁ ω) x ^ q₁‖) *
                    ∑ x_1 ∈ eigFinset (X₂ ω), ‖spectralNilp (X₂ ω) x_1 ^ q₂‖ :=
                    (Finset.sum_mul _ _ _).symm
              _ = M₁₂ q₁ q₂ * (∑ lam₁ ∈ eigFinset (X₁ ω), ‖spectralNilp (X₁ ω) lam₁ ^ q₁‖) *
                    ∑ lam₂ ∈ eigFinset (X₂ ω), ‖spectralNilp (X₂ ω) lam₂ ^ q₂‖ := by
                    rw [← Finset.mul_sum]
        _ ≤ B₄ := by
            refine Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun q₂ hq₂ ↦ ?_
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul (hn1 q₁ hq₁) (hn2 q₂ hq₂)
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (hΓ₁0 q₁))
              (hM₁₂0 q₁ q₂) |>.trans_eq (by ring)
    have hcoeff :
        (M₀ * (∑ lam₁ ∈ eigFinset (X₁ ω), ‖spectralProj (X₁ ω) lam₁‖) *
            (∑ lam₂ ∈ eigFinset (X₂ ω), ‖spectralProj (X₂ ω) lam₂‖) +
          (∑ lam₁ ∈ eigFinset (X₁ ω), ‖spectralProj (X₁ ω) lam₁‖) *
            (∑ lam₂ ∈ eigFinset (X₂ ω),
              ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
                M₂ q₂ * ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖) +
          (∑ lam₂ ∈ eigFinset (X₂ ω), ‖spectralProj (X₂ ω) lam₂‖) *
            (∑ lam₁ ∈ eigFinset (X₁ ω),
              ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
                M₁ q₁ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖) +
          ∑ lam₁ ∈ eigFinset (X₁ ω), ∑ lam₂ ∈ eigFinset (X₂ ω),
            ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
            ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
              M₁₂ q₁ q₂ * ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖ *
                ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖) ≤ B₁ + B₂ + B₃ + B₄ := by
      linarith
    exact h7.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
  exact tail_bound_of_ae_lipschitz hB0 hδ hae hInt

/-- Disjoint-spectra quotient form of Theorem 11, stated with the difference quotient
`(f z₁ - f z₂) / (z₁ - z₂)` and its partial derivatives on disjoint `eigFinset` spectra. -/
theorem lipschitz_tail_bound_random_matrices_disj {P : Measure Ω} {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) (X₁ X₂ : Ω → Matrix ι ι ℂ)
    {C₁ C₂ M₀ δ : ℝ} {Γ₁ Γ₂ M₁ M₂ : ℕ → ℝ} {M₁₂ : ℕ → ℕ → ℝ}
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂) (hM₀0 : 0 ≤ M₀) (hδ : 0 < δ)
    (hΓ₁0 : ∀ q₁, 0 ≤ Γ₁ q₁) (hΓ₂0 : ∀ q₂, 0 ≤ Γ₂ q₂)
    (hM₁0 : ∀ q₁, 0 ≤ M₁ q₁) (hM₂0 : ∀ q₂, 0 ≤ M₂ q₂) (hM₁₂0 : ∀ q₁ q₂, 0 ≤ M₁₂ q₁ q₂)
    (hSpec : ∀ᵐ ω ∂P,
      (∀ lam₁ ∈ eigFinset (X₁ ω), lam₁ ∈ Metric.ball (0 : ℂ) R) ∧
      (∀ lam₂ ∈ eigFinset (X₂ ω), lam₂ ∈ Metric.ball (0 : ℂ) R))
    (hdisj : ∀ᵐ ω ∂P, ∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω), lam₁ ≠ lam₂)
    (hProj : ∀ᵐ ω ∂P,
      (∑ lam₁ ∈ eigFinset (X₁ ω), ‖spectralProj (X₁ ω) lam₁‖) ≤ C₁ ∧
      (∑ lam₂ ∈ eigFinset (X₂ ω), ‖spectralProj (X₂ ω) lam₂‖) ≤ C₂)
    (hNilp : ∀ᵐ ω ∂P,
      (∀ q₁ ∈ Finset.Ico 1 (Fintype.card ι),
        (∑ lam₁ ∈ eigFinset (X₁ ω), ‖(spectralNilp (X₁ ω) lam₁) ^ q₁‖) ≤ Γ₁ q₁) ∧
      (∀ q₂ ∈ Finset.Ico 1 (Fintype.card ι),
        (∑ lam₂ ∈ eigFinset (X₂ ω), ‖(spectralNilp (X₂ ω) lam₂) ^ q₂‖) ≤ Γ₂ q₂))
    (hDeriv : ∀ᵐ ω ∂P,
      let f1 : ℂ × ℂ → ℂ := fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)
      (∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω), ‖f1 (lam₁, lam₂)‖ ≤ M₀) ∧
      (∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
        ∀ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
          ‖bivarPartialDeriv 0 q₂ f1 lam₁ lam₂‖ / (q₂.factorial : ℝ) ≤ M₂ q₂) ∧
      (∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
        ∀ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
          ‖bivarPartialDeriv q₁ 0 f1 lam₁ lam₂‖ / (q₁.factorial : ℝ) ≤ M₁ q₁) ∧
      (∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
        ∀ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
        ∀ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
          ‖bivarPartialDeriv q₁ q₂ f1 lam₁ lam₂‖ /
            ((q₁.factorial : ℝ) * (q₂.factorial : ℝ)) ≤ M₁₂ q₁ q₂))
    (hInt : Integrable (fun ω ↦ ‖X₁ ω - X₂ ω‖) P) :
    let B₁ : ℝ := M₀ * C₁ * C₂
    let B₂ : ℝ := C₁ * ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι), M₂ q₂ * Γ₂ q₂
    let B₃ : ℝ := C₂ * ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι), M₁ q₁ * Γ₁ q₁
    let B₄ : ℝ := ∑ q₁ ∈ Finset.Ico 1 (Fintype.card ι),
      ∑ q₂ ∈ Finset.Ico 1 (Fintype.card ι), M₁₂ q₁ q₂ * Γ₁ q₁ * Γ₂ q₂
    P.real {ω | δ ≤ ‖matrixFun f (X₁ ω) - matrixFun f (X₂ ω)‖} ≤
      (B₁ + B₂ + B₃ + B₄) * ((∫ ω, ‖X₁ ω - X₂ ω‖ ∂P) / δ) := by
  have hddDeriv : ∀ᵐ ω ∂P,
      (∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
        ‖dividedDiff f (lam₁, lam₂)‖ ≤ M₀) ∧
      (∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
        ∀ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
          ‖bivarPartialDeriv 0 q₂ (dividedDiff f) lam₁ lam₂‖ / (q₂.factorial : ℝ) ≤ M₂ q₂) ∧
      (∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
        ∀ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
          ‖bivarPartialDeriv q₁ 0 (dividedDiff f) lam₁ lam₂‖ / (q₁.factorial : ℝ) ≤ M₁ q₁) ∧
      (∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
        ∀ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam₁)),
        ∀ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₂ ω) lam₂)),
          ‖bivarPartialDeriv q₁ q₂ (dividedDiff f) lam₁ lam₂‖ /
            ((q₁.factorial : ℝ) * (q₂.factorial : ℝ)) ≤ M₁₂ q₁ q₂) := by
    filter_upwards [hSpec, hdisj, hDeriv] with ω ⟨hs1, hs2⟩ hd ⟨hd0, hd2, hd1, hd12⟩
    have hb_eq : ∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω), ∀ q₁ q₂,
        bivarPartialDeriv q₁ q₂ (dividedDiff f) lam₁ lam₂ =
          bivarPartialDeriv q₁ q₂ (fun p ↦ (f p.1 - f p.2) / (p.1 - p.2)) lam₁ lam₂ := by
      intro lam₁ hl₁ lam₂ hl₂ q₁ q₂
      have hnb : (Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R) ∩
          (fun p : ℂ × ℂ ↦ p.1 - p.2) ⁻¹' ({0}ᶜ : Set ℂ) ∈ 𝓝 (lam₁, lam₂) :=
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).inter
          (isOpen_compl_singleton.preimage (continuous_fst.sub continuous_snd))).mem_nhds
          ⟨⟨hs1 lam₁ hl₁, hs2 lam₂ hl₂⟩, sub_ne_zero.mpr (hd lam₁ hl₁ lam₂ hl₂)⟩
      have hev : dividedDiff f =ᶠ[𝓝 (lam₁, lam₂)] fun p ↦ (f p.1 - f p.2) / (p.1 - p.2) := by
        filter_upwards [hnb] with p hp
        exact dividedDiff_eq_div hf hp.1.1 hp.1.2 (sub_ne_zero.mp hp.2)
      rw [nhds_prod_eq] at hev
      obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Filter.eventually_prod_iff.mp hev
      have h1 : (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ dividedDiff f (w₁, w₂)) lam₂) =ᶠ[𝓝 lam₁]
          fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ (f w₁ - f w₂) / (w₁ - w₂)) lam₂ := by
        filter_upwards [hp₁] with w₁ hw₁
        have hs : (fun w₂ ↦ dividedDiff f (w₁, w₂)) =ᶠ[𝓝 lam₂]
            fun w₂ ↦ (f w₁ - f w₂) / (w₁ - w₂) :=
          Filter.eventually_of_mem hp₂ fun w₂ hw₂ ↦ hp₁₂ hw₁ hw₂
        exact hs.iteratedDeriv_eq q₂
      exact h1.iteratedDeriv_eq q₁
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l₁ hl₁ l₂ hl₂
      rw [dividedDiff_eq_div hf (hs1 l₁ hl₁) (hs2 l₂ hl₂) (hd l₁ hl₁ l₂ hl₂)]
      exact hd0 l₁ hl₁ l₂ hl₂
    · intro l₁ hl₁ l₂ hl₂ q₂ hq₂
      rw [hb_eq l₁ hl₁ l₂ hl₂ 0 q₂]; exact hd2 l₁ hl₁ l₂ hl₂ q₂ hq₂
    · intro l₁ hl₁ l₂ hl₂ q₁ hq₁
      rw [hb_eq l₁ hl₁ l₂ hl₂ q₁ 0]; exact hd1 l₁ hl₁ l₂ hl₂ q₁ hq₁
    · intro l₁ hl₁ l₂ hl₂ q₁ hq₁ q₂ hq₂
      rw [hb_eq l₁ hl₁ l₂ hl₂ q₁ q₂]; exact hd12 l₁ hl₁ l₂ hl₂ q₁ hq₁ q₂ hq₂
  exact lipschitz_tail_bound_random_matrices hf X₁ X₂ hC₁0 hC₂0 hM₀0 hδ hΓ₁0 hΓ₂0
    hM₁0 hM₂0 hM₁₂0 hSpec hProj hNilp hddDeriv hInt

private lemma rm_ce_idemp_spectral (a : ℂ) :
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), a], ![0, 1]]
    eigFinset X = {0, 1} ∧ spectralNilp X 0 = 0 ∧ spectralNilp X 1 = 0 ∧
      spectralProj X 0 = 1 - X ∧ spectralProj X 1 = X := by
  intro X
  have heig : eigFinset X = {0, 1} := by
    ext z
    rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det]
    have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - X).det = z * (z - 1) := by
      simp [X, Matrix.det_fin_two]
    rw [hdet, isUnit_iff_ne_zero, not_not, mul_eq_zero, sub_eq_zero, Finset.mem_insert,
      Finset.mem_singleton]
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
  have hsum := sum_spectralProj X
  rw [heig, Finset.sum_pair (by norm_num)] at hsum
  have hXeq := eq_sum_spectralProj_add_sum_spectralNilp X
  rw [heig, Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num), zero_smul,
    one_smul, h00, h11, add_zero, zero_add, add_zero] at hXeq
  exact ⟨heig, h00, h11, eq_sub_of_add_eq (by rwa [← hXeq] at hsum), hXeq.symm⟩

private lemma rm_ce_diag_spectral (b₂ : Bool) :
    let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, if b₂ then (3 : ℂ) else 2]
    D.IsHermitian ∧ (∀ lam ∈ eigFinset D, lam = 2 ∨ lam = 3) := by
  intro D
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> cases b₂ <;> simp [D, Matrix.diagonal]
  · intro z hz
    rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det] at hz
    cases b₂
    · have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - D).det = (z - 2) * (z - 2) := by
        simp [D, Matrix.det_fin_two]
      rw [hdet, isUnit_iff_ne_zero, not_not, mul_self_eq_zero, sub_eq_zero] at hz
      exact Or.inl hz
    · have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - D).det = (z - 2) * (z - 3) := by
        simp [D, Matrix.det_fin_two]
      rw [hdet, isUnit_iff_ne_zero, not_not, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
      exact hz

/-- Counterexample showing that the literal projector-free Theorem 11
(`eq2:thm:Lipschitz Estimations RM`) fails for genuinely random, non-constant, independent `2 × 2`
matrices on `Bool × Bool` equipped with the uniform product probability measure `P = μ.prod μ`:
taking `R = 4`, `f z = -(z - 1) * (z - 2) * (z - 3) / 6`, `B₁ = 1 / 2`, `δ = 20`,
`X₁ (b₁, _) = !![0, if b₁ then 22 else 20; 0, 1]`, and
`X₂ (_, b₂) = diagonal ![2, if b₂ then 3 else 2]`, all nilpotent parts vanish (`B₂ = B₃ = B₄ = 0`),
the spectra lie in `Metric.ball 0 R` and are disjoint (`{0, 1}` vs. `⊆ {2, 3}`),
`‖(f lam₁ - f lam₂) / (lam₁ - lam₂)‖ ≤ B₁`, yet `P.real {ω | δ ≤ ‖f(X₁) - f(X₂)‖} = 1` whereas
`B₁ * ((∫ ω, ‖X₁ ω - X₂ ω‖ ∂P) / δ) ≤ 5 / 8 < 1`. -/
theorem counterexample_thm_lipschitz_rm_projector_free :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (X₁ X₂ : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ) (f : ℂ → ℂ) (R δ B₁ : ℝ),
      0 < R ∧
      0 < δ ∧
      0 ≤ B₁ ∧
      AnalyticOnNhd ℂ f Set.univ ∧
      ProbabilityTheory.IndepFun X₁ X₂ P ∧
      (∃ ω₁ ω₂, X₁ ω₁ ≠ X₁ ω₂) ∧
      (∃ ω₁ ω₂, X₂ ω₁ ≠ X₂ ω₂) ∧
      Integrable (fun ω ↦ ‖X₁ ω - X₂ ω‖) P ∧
      (∀ ω, ∀ lam₁ ∈ eigFinset (X₁ ω), lam₁ ∈ Metric.ball (0 : ℂ) R) ∧
      (∀ ω, ∀ lam₂ ∈ eigFinset (X₂ ω), lam₂ ∈ Metric.ball (0 : ℂ) R) ∧
      (∀ ω, ∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω), lam₁ ≠ lam₂) ∧
      (∀ ω, ∀ lam₁ ∈ eigFinset (X₁ ω), spectralNilp (X₁ ω) lam₁ = 0) ∧
      (∀ ω, ∀ lam₂ ∈ eigFinset (X₂ ω), spectralNilp (X₂ ω) lam₂ = 0) ∧
      (∀ ω, ∀ lam₁ ∈ eigFinset (X₁ ω), ∀ lam₂ ∈ eigFinset (X₂ ω),
        ‖(f lam₁ - f lam₂) / (lam₁ - lam₂)‖ ≤ B₁) ∧
      B₁ * ((∫ ω, ‖X₁ ω - X₂ ω‖ ∂P) / δ) <
        P.real {ω | δ ≤ ‖matrixFun f (X₁ ω) - matrixFun f (X₂ ω)‖} := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    simpa [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
  let P : Measure (Bool × Bool) := μ.prod μ
  let A₁ : Bool → Matrix (Fin 2) (Fin 2) ℂ :=
    fun b₁ ↦ Matrix.of ![![(0 : ℂ), if b₁ then (22 : ℂ) else 20], ![0, 1]]
  let A₂ : Bool → Matrix (Fin 2) (Fin 2) ℂ :=
    fun b₂ ↦ Matrix.diagonal ![2, if b₂ then (3 : ℂ) else 2]
  let X₁ : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ := fun ω ↦ A₁ ω.1
  let X₂ : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ := fun ω ↦ A₂ ω.2
  let f : ℂ → ℂ := fun z ↦ -(z - 1) * (z - 2) * (z - 3) / 6
  let R : ℝ := 4
  let δ : ℝ := 20
  let B₁ : ℝ := 1 / 2
  have hf_an : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ by
    have hp : AnalyticAt ℂ (fun w : ℂ ↦ -(w - 1) * (w - 2) * (w - 3) * (6 : ℂ)⁻¹) z :=
      (((analyticAt_id.sub analyticAt_const).neg.mul (analyticAt_id.sub analyticAt_const)).mul
        (analyticAt_id.sub analyticAt_const)).mul analyticAt_const
    exact hp.congr (Filter.Eventually.of_forall fun w ↦ by simp [f, div_eq_mul_inv])
  have hf0 : f 0 = 1 := by simp [f]; norm_num
  have hf1 : f 1 = 0 := by simp [f]
  have hf2 : f 2 = 0 := by simp [f]
  have hf3 : f 3 = 0 := by simp [f]
  have hindep : ProbabilityTheory.IndepFun X₁ X₂ P :=
    ProbabilityTheory.indepFun_prod (X := A₁) (Y := A₂)
      Measurable.of_discrete Measurable.of_discrete
  have hnorm_le : ∀ ω : Bool × Bool, ‖X₁ ω - X₂ ω‖ ≤ 25 := by
    rintro ⟨b₁, b₂⟩
    have hsq : ‖X₁ (b₁, b₂) - X₂ (b₁, b₂)‖ ^ 2 ≤ 25 ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
      cases b₁ <;> cases b₂ <;> simp [X₁, X₂, A₁, A₂, Complex.normSq_apply] <;> norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hInt : Integrable (fun ω ↦ ‖X₁ ω - X₂ ω‖) P :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 25
      (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hnorm_le ω)
  have hfX1 : ∀ ω : Bool × Bool, matrixFun f (X₁ ω) = 1 - X₁ ω := fun ω ↦ by
    obtain ⟨heig, hn0, hn1, hP0, _⟩ :=
      rm_ce_idemp_spectral (if ω.1 then (22 : ℂ) else 20)
    change eigFinset (X₁ ω) = {0, 1} at heig
    change spectralNilp (X₁ ω) 0 = 0 at hn0
    change spectralNilp (X₁ ω) 1 = 0 at hn1
    change spectralProj (X₁ ω) 0 = 1 - X₁ ω at hP0
    rw [matrixFun_eq_split]
    have h0sum : (∑ lam ∈ eigFinset (X₁ ω),
        ∑ q ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp (X₁ ω) lam)),
          (iteratedDeriv q f lam / (q.factorial : ℂ)) • (spectralNilp (X₁ ω) lam) ^ q) = 0 :=
      Finset.sum_eq_zero fun lam hl ↦ Finset.sum_eq_zero fun q hq ↦ by
        rw [heig, Finset.mem_insert, Finset.mem_singleton] at hl
        have hn : spectralNilp (X₁ ω) lam = 0 := by rcases hl with rfl | rfl <;> assumption
        rw [hn, zero_pow (Nat.ne_of_gt (Finset.mem_Ico.mp hq).1), smul_zero]
    rw [h0sum, add_zero, heig, Finset.sum_pair (by norm_num), hf0, hf1, one_smul, zero_smul,
      add_zero, hP0]
  have hfX2 : ∀ ω : Bool × Bool, matrixFun f (X₂ ω) = 0 := fun ω ↦ by
    obtain ⟨hH, hmem⟩ := rm_ce_diag_spectral ω.2
    change (X₂ ω).IsHermitian at hH
    change ∀ lam ∈ eigFinset (X₂ ω), lam = 2 ∨ lam = 3 at hmem
    rw [matrixFun_eq_of_isHermitian f hH]
    refine Finset.sum_eq_zero fun lam hl ↦ ?_
    rcases hmem lam hl with rfl | rfl <;> simp [hf2, hf3]
  refine ⟨P, inferInstance, X₁, X₂, f, R, δ, B₁, by norm_num, by norm_num, by norm_num, hf_an,
    hindep, ?_, ?_, hInt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(true, false), (false, false), fun h ↦ ?_⟩
    have h01 := congrFun (congrFun h 0) 1
    simp [X₁, A₁] at h01
  · refine ⟨(false, true), (false, false), fun h ↦ ?_⟩
    have h11 := congrFun (congrFun h 1) 1
    simp [X₂, A₂] at h11
  · intro ω lam₁ hl₁
    have heig : eigFinset (X₁ ω) = {0, 1} :=
      (rm_ce_idemp_spectral (if ω.1 then (22 : ℂ) else 20)).1
    rw [heig, Finset.mem_insert, Finset.mem_singleton] at hl₁
    rcases hl₁ with rfl | rfl <;> simp [Metric.mem_ball, R]
  · intro ω lam₂ hl₂
    rcases (rm_ce_diag_spectral ω.2).2 lam₂ hl₂ with rfl | rfl <;>
      simp [Metric.mem_ball, R] <;> norm_num
  · intro ω lam₁ hl₁ lam₂ hl₂
    have heig : eigFinset (X₁ ω) = {0, 1} :=
      (rm_ce_idemp_spectral (if ω.1 then (22 : ℂ) else 20)).1
    rw [heig, Finset.mem_insert, Finset.mem_singleton] at hl₁
    rcases hl₁ with rfl | rfl <;> rcases (rm_ce_diag_spectral ω.2).2 lam₂ hl₂ with rfl | rfl <;>
      norm_num
  · intro ω lam₁ hl₁
    obtain ⟨heig, hn0, hn1, _, _⟩ := rm_ce_idemp_spectral (if ω.1 then (22 : ℂ) else 20)
    change eigFinset (X₁ ω) = {0, 1} at heig
    rw [heig, Finset.mem_insert, Finset.mem_singleton] at hl₁
    rcases hl₁ with rfl | rfl
    · exact hn0
    · exact hn1
  · intro ω lam₂ _
    exact spectralNilp_eq_zero_of_isHermitian (rm_ce_diag_spectral ω.2).1 lam₂
  · intro ω lam₁ hl₁ lam₂ hl₂
    have heig : eigFinset (X₁ ω) = {0, 1} :=
      (rm_ce_idemp_spectral (if ω.1 then (22 : ℂ) else 20)).1
    rw [heig, Finset.mem_insert, Finset.mem_singleton] at hl₁
    rcases hl₁ with rfl | rfl <;> rcases (rm_ce_diag_spectral ω.2).2 lam₂ hl₂ with rfl | rfl <;>
      simp only [hf0, hf1, hf2, hf3, sub_zero, zero_div, norm_zero, B₁]
    · have hv : ((1 : ℂ) / ((0 : ℂ) - 2)) = -(1 / 2 : ℂ) := by norm_num
      rw [hv, norm_neg]; norm_num
    · have hv : ((1 : ℂ) / ((0 : ℂ) - 3)) = -(1 / 3 : ℂ) := by norm_num
      rw [hv, norm_neg]; norm_num
    · norm_num
    · norm_num
  · have hge : ∀ ω : Bool × Bool, δ ≤ ‖matrixFun f (X₁ ω) - matrixFun f (X₂ ω)‖ := by
      rintro ⟨b₁, b₂⟩
      rw [hfX1, hfX2, sub_zero]
      have hsq : δ ^ 2 ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) - X₁ (b₁, b₂)‖ ^ 2 := by
        rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two]
        cases b₁ <;> simp [X₁, A₁, δ, Complex.normSq_apply] <;> norm_num
      exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hsq
    have hmeas : P.real {ω | δ ≤ ‖matrixFun f (X₁ ω) - matrixFun f (X₂ ω)‖} = 1 := by
      have hset : {ω : Bool × Bool | δ ≤ ‖matrixFun f (X₁ ω) - matrixFun f (X₂ ω)‖} = Set.univ :=
        Set.eq_univ_of_forall hge
      rw [hset, probReal_univ]
    have hint_le : ∫ ω, ‖X₁ ω - X₂ ω‖ ∂P ≤ 25 := by
      calc ∫ ω, ‖X₁ ω - X₂ ω‖ ∂P
          ≤ ∫ _ : Bool × Bool, (25 : ℝ) ∂P :=
            integral_mono hInt (integrable_const (25 : ℝ)) hnorm_le
        _ = 25 := by rw [integral_const, probReal_univ, one_smul]
    rw [hmeas]
    have hcalc : B₁ * ((∫ ω, ‖X₁ ω - X₂ ω‖ ∂P) / δ) ≤ 5 / 8 := by
      dsimp only [B₁, δ]
      linarith
    linarith

end RandomMatrixTailBounds

end Papers.arxiv_2503_16239
