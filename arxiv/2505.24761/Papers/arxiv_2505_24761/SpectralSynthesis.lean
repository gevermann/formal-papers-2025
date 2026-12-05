module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "On Strong Markushevich bases
   $\{t^{\lambda_n}\}_{n=1}^{\infty}$ in their closed span in $L^2 (0, 1)$ and characterizing a
   subspace of $H^2 (\mathbb{D})$", arXiv:2505.24761, https://arxiv.org/abs/2505.24761. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24761.Biorthogonal

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spectral Synthesis for Multiplier and Dilation Operators on $\overline{M_\Lambda}$

Formalizes Markus's spectral synthesis theorem (`Theorem \ref{Compact}`), the class of compact
non-normal multiplier operators `T f = ∑' n, (u n * ⟪r_n, f⟫_ℂ) • e_n` on
`muntzSpanClosure Λ _` admitting spectral synthesis (`Theorem \ref{Spectral Synthesis}`), and the
dilation operator specialization `T_ρ f(x) = f(ρ x)` (`Corollary`).

## Main declarations

* `markusTheoremA`, `isMuntzExpCondition_neg_half_lt`,
  `markusSpectralSynthesis_muntzSpanClosure`: Theorem A specializing
  `ContinuousLinearMap.admitsSpectralSynthesis_iff_isHereditarilyComplete`.
* `muntzSynthOperator`, `hasSum_muntzSynthOperator`, `muntzDual_inner_muntzSynthOperator`,
  `muntzSynthOperator_analytic_rep`: bounded linear operator `T` on `muntzSpanClosure Λ _`,
  coefficient identity, and analytic continuation on `openSlitDiskOfRadius (2 / (ρ + 1))`.
* `muntzSynthFiniteApprox`, `isCompactOperator_muntzSynthOperator`,
  `muntzSynthOperator_apply_muntzSpanVec`, `adjoint_muntzSynthOperator_apply_muntzDual`,
  `ker_muntzSynthOperator_eq_bot`, `spectrum_muntzSynthOperator`,
  `eigenspace_muntzSynthOperator_simple`, `eq_span_muntzSpanVec_of_eigenvector`,
  `not_isStarNormal_muntzSynthOperator`, `admitsSpectralSynthesis_muntzSynthOperator`,
  `theorem_Spectral_Synthesis`: all seven items and combined conclusion of
  `Theorem \ref{Spectral Synthesis}`.
* `muntzDilationOperator`, `muntzDilationOperator_apply_muntzSpanVec`,
  `muntzDilationOperator_ae_eq`, `corollary_muntzDilationOperator`: dilation operator
  `T_ρ(f)(x) = f(ρ x)` (`Corollary`).

## Source correspondence

* `EliasZikkos2025_H2DLambda_May30.tex` (`arXiv:2505.24761`):
  - `Theorem \ref{Compact}` (L182-191): `markusTheoremA`,
    `markusSpectralSynthesis_muntzSpanClosure`.
  - `Theorem \ref{Spectral Synthesis}` & `\ref{operator}` (L199-211, L578-747):
    `muntzSynthOperator`, `muntzSynthOperator_analytic_rep`,
    `isCompactOperator_muntzSynthOperator`, `muntzSynthOperator_apply_muntzSpanVec`,
    `adjoint_muntzSynthOperator_apply_muntzDual`, `ker_muntzSynthOperator_eq_bot`,
    `spectrum_muntzSynthOperator`, `eigenspace_muntzSynthOperator_simple`,
    `not_isStarNormal_muntzSynthOperator`, `admitsSpectralSynthesis_muntzSynthOperator`,
    `theorem_Spectral_Synthesis`.
  - `Corollary` (L213-224): `muntzDilationOperator`, `muntzDilationOperator_apply_muntzSpanVec`,
    `muntzDilationOperator_ae_eq`, `corollary_muntzDilationOperator`.

## Formalization Notes

* In `EliasZikkos2025_H2DLambda_May30.tex` at L657, the finite-rank partial sums are written
  `T_m(f)(x) := ∑_{n=1}^m ⟨f, r_n⟩ u_n x^n`, a typo for `x^{λ_n}` (as used immediately at L661
  with `e_n(x) = x^{λ_n}`).
* As in `Biorthogonal.lean`, open complex-analyticity of `muntzSynthOperator_analytic_rep` holds
  on `openSlitDiskOfRadius (2 / (ρ + 1))` (excluding `0` and the negative slit), while uniform
  convergence on compact subsets and `HasSum` hold on `paperSlitDiskOfRadius (2 / (ρ + 1))`
  (including `0` and `[0, 1]`).
-/

public noncomputable section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2505_24761

local instance instCompleteSpace_muntzSpanClosure_spectral
    {Λ : ℕ → ℝ} {hΛ : ∀ k, -1 / 2 < Λ k} :
    CompleteSpace ↥(muntzSpanClosure Λ hΛ) :=
  (isClosed_muntzSpanClosure Λ hΛ).completeSpace_coe

private lemma muntz_inner_smul_left {Λ : ℕ → ℝ} {hΛ : ∀ k, -1 / 2 < Λ k}
    (r : ℂ) (x y : ↥(muntzSpanClosure Λ hΛ)) :
    ⟪r • x, y⟫_ℂ = starRingEnd ℂ r * ⟪x, y⟫_ℂ := by
  simpa [smul_eq_mul] using inner_smul_left_eq_star_smul (𝕜 := ℂ) (𝕝 := ℂ) x y r

private lemma muntz_inner_smul_right {Λ : ℕ → ℝ} {hΛ : ∀ k, -1 / 2 < Λ k}
    (r : ℂ) (x y : ↥(muntzSpanClosure Λ hΛ)) :
    ⟪x, r • y⟫_ℂ = r * ⟪x, y⟫_ℂ := by
  simpa [smul_eq_mul] using inner_smul_right_eq_smul (𝕜 := ℂ) (𝕝 := ℂ) x y r

/-- Any `IsMuntzExpCondition` sequence satisfies `-1 / 2 < Λ k`. -/
theorem isMuntzExpCondition_neg_half_lt {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (k : ℕ) : -1 / 2 < Λ k := by
  linarith [hΛ.pos k]

/-! ### 1. Markus's Spectral Synthesis Theorem (`Theorem \ref{Compact}`) -/

section MarkusTheorem

/-- **Markus's Spectral Synthesis Theorem (`Theorem \ref{Compact}`, Theorem A)**: for a compact
injective operator `T : H →L[ℂ] H` on a complete complex Hilbert space whose nonzero eigenvectors
are exhausted up to scalar multiples by a sequence `f : ℕ → H` with pairwise distinct eigenvalues
`μ : ℕ → ℂ`, `T` admits spectral synthesis if and only if `f` is hereditarily complete in `H`. -/
theorem markusTheoremA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    (hker : LinearMap.ker (T : H →ₗ[ℂ] H) = ⊥) {μ : ℕ → ℂ} {f : ℕ → H}
    (hf_ne : ∀ n, f n ≠ 0) (hf_eig : ∀ n, T (f n) = μ n • f n)
    (hμ_inj : Function.Injective μ)
    (hsimple : ∀ (ν : ℂ) (v : H), v ≠ 0 → T v = ν • v →
      ∃ n : ℕ, ν = μ n ∧ v ∈ Submodule.span ℂ {f n}) :
    T.AdmitsSpectralSynthesis ℂ ↔ InnerProductSpace.IsHereditarilyComplete ℂ f :=
  ContinuousLinearMap.admitsSpectralSynthesis_iff_isHereditarilyComplete
    hT hker hf_ne hf_eig hμ_inj hsimple

/-- Specialization of `markusTheoremA` to the closed Muntz subspace
`↥(muntzSpanClosure Λ _)`, which is separable (`separableSpace_muntzSpanClosure`) and
complete. -/
theorem markusSpectralSynthesis_muntzSpanClosure {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    {T : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ)) →L[ℂ]
      ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))}
    (hT : IsCompactOperator T)
    (hker : LinearMap.ker
      (T : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ)) →ₗ[ℂ]
        ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))) = ⊥)
    {μ : ℕ → ℂ} {f : ℕ → ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))}
    (hf_ne : ∀ n, f n ≠ 0) (hf_eig : ∀ n, T (f n) = μ n • f n)
    (hμ_inj : Function.Injective μ)
    (hsimple : ∀ (ν : ℂ)
      (v : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))),
      v ≠ 0 → T v = ν • v → ∃ n : ℕ, ν = μ n ∧ v ∈ Submodule.span ℂ {f n}) :
    T.AdmitsSpectralSynthesis ℂ ↔ InnerProductSpace.IsHereditarilyComplete ℂ f :=
  markusTheoremA hT hker hf_ne hf_eig hμ_inj hsimple

end MarkusTheorem

/-! ### 2. Construction and Analytic Representation of `muntzSynthOperator` -/

section OperatorConstruction

private lemma summable_rpow_muntzExp {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ q ^ Λ n) := by
  have hlog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  refine (hΛ.summable_exp_neg_mul hlog).congr fun n ↦ ?_
  rw [Real.rpow_def_of_pos hq0]
  congr 1; ring

private lemma exists_muntzSynth_coeff_bound {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n) :
    ∃ m > 0, ∀ n : ℕ,
      ‖u n‖ * ‖muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n‖ ≤
        m * ((ρ + 1) / 2) ^ Λ n := by
  let ε : ℝ := (1 - ρ) / (2 * ρ)
  have hε : 0 < ε := div_pos (by linarith) (mul_pos two_pos hρ0)
  obtain ⟨m, hm, hdual⟩ := norm_muntzDual_le hΛ hε
  have h1ερ : (1 + ε) * ρ = (ρ + 1) / 2 := by
    dsimp only [ε]; field_simp; ring
  refine ⟨m, hm, fun n ↦ ?_⟩
  calc ‖u n‖ * ‖muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n‖
      ≤ ρ ^ Λ n * (m * (1 + ε) ^ Λ n) :=
        mul_le_mul (hu_bd n) (hdual n) (norm_nonneg _) (Real.rpow_nonneg hρ0.le _)
    _ = m * ((1 + ε) ^ Λ n * ρ ^ Λ n) := by ring
    _ = m * ((1 + ε) * ρ) ^ Λ n := by
        rw [← Real.mul_rpow (by positivity) hρ0.le]
    _ = m * ((ρ + 1) / 2) ^ Λ n := by rw [h1ερ]

private lemma norm_muntzSynth_term_le {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) {ρ m : ℝ}
    (hbd : ∀ n : ℕ, ‖u n‖ * ‖muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n‖ ≤
      m * ((ρ + 1) / 2) ^ Λ n)
    (f : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))) (n : ℕ) :
    ‖(u n * ⟪(muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n : Lp ℂ 2 unitOpenMeasure),
      (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) •
        muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) n‖ ≤
      (m * ‖f‖) * ((ρ + 1) / 2) ^ Λ n := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  have he_le : ‖muntzSpanVec Λ hΛpos n‖ ≤ 1 := by
    change ‖(muntzSpanVec Λ hΛpos n : Lp ℂ 2 unitOpenMeasure)‖ ≤ 1
    rw [coe_muntzSpanVec]
    exact norm_muntzUnitLp_le_one (hΛ.pos n).le (hΛpos n)
  have hcs : ‖⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
      (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ‖ ≤ ‖muntzDual Λ hΛpos n‖ * ‖f‖ :=
    @norm_inner_le_norm ℂ (Lp ℂ 2 unitOpenMeasure) _ _ _ _ _
  rw [norm_smul, norm_mul]
  calc (‖u n‖ * ‖⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
          (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ‖) * ‖muntzSpanVec Λ hΛpos n‖
      ≤ (‖u n‖ * (‖muntzDual Λ hΛpos n‖ * ‖f‖)) * 1 := by
        gcongr
    _ ≤ (m * ((ρ + 1) / 2) ^ Λ n) * ‖f‖ := by
        simpa only [mul_one, mul_assoc] using mul_le_mul_of_nonneg_right (hbd n) (norm_nonneg f)
    _ = (m * ‖f‖) * ((ρ + 1) / 2) ^ Λ n := by ring

private lemma summable_muntzSynth_terms {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n)
    (f : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))) :
    Summable (fun n : ℕ ↦
      (u n * ⟪(muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n : Lp ℂ 2 unitOpenMeasure),
        (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) •
          muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) n) := by
  obtain ⟨m, -, hbd⟩ := exists_muntzSynth_coeff_bound hΛ u hρ0 hρ1 hu_bd
  have hdom : Summable (fun n : ℕ ↦ (m * ‖f‖) * ((ρ + 1) / 2) ^ Λ n) :=
    (summable_rpow_muntzExp hΛ (by linarith) (by linarith)).mul_left (m * ‖f‖)
  exact Summable.of_norm_bounded hdom fun n ↦ norm_muntzSynth_term_le hΛ u hbd f n

private lemma norm_tsum_muntzSynth_tail_le {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) {ρ m₀ : ℝ}
    (hq_sum : Summable (fun n : ℕ ↦ ((ρ + 1) / 2) ^ Λ n))
    (hbd : ∀ n : ℕ, ‖u n‖ * ‖muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n‖ ≤
      m₀ * ((ρ + 1) / 2) ^ Λ n)
    (f : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))) (m : ℕ) :
    ‖∑' k : ℕ, (u (k + m) * ⟪(muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) (k + m) :
      Lp ℂ 2 unitOpenMeasure), (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) •
        muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) (k + m)‖ ≤
      (m₀ * ∑' k : ℕ, ((ρ + 1) / 2) ^ Λ (k + m)) * ‖f‖ := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  have hdom_tail : Summable (fun k : ℕ ↦ (m₀ * ‖f‖) * ((ρ + 1) / 2) ^ Λ (k + m)) :=
    ((summable_nat_add_iff m).mpr hq_sum).mul_left (m₀ * ‖f‖)
  have hterm_bd : ∀ k : ℕ,
      ‖(u (k + m) * ⟪(muntzDual Λ hΛpos (k + m) : Lp ℂ 2 unitOpenMeasure),
        (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) • muntzSpanVec Λ hΛpos (k + m)‖ ≤
        (m₀ * ‖f‖) * ((ρ + 1) / 2) ^ Λ (k + m) := fun k ↦
    norm_muntzSynth_term_le hΛ u hbd f (k + m)
  have hnorm_tail : Summable (fun k : ℕ ↦
      ‖(u (k + m) * ⟪(muntzDual Λ hΛpos (k + m) : Lp ℂ 2 unitOpenMeasure),
        (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) • muntzSpanVec Λ hΛpos (k + m)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hdom_tail
  calc ‖∑' k : ℕ, (u (k + m) * ⟪(muntzDual Λ hΛpos (k + m) : Lp ℂ 2 unitOpenMeasure),
          (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) • muntzSpanVec Λ hΛpos (k + m)‖
      ≤ ∑' k : ℕ, ‖(u (k + m) * ⟪(muntzDual Λ hΛpos (k + m) : Lp ℂ 2 unitOpenMeasure),
          (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) • muntzSpanVec Λ hΛpos (k + m)‖ :=
        norm_tsum_le_tsum_norm hnorm_tail
    _ ≤ ∑' k : ℕ, (m₀ * ‖f‖) * ((ρ + 1) / 2) ^ Λ (k + m) :=
        hnorm_tail.tsum_le_tsum hterm_bd hdom_tail
    _ = (m₀ * ‖f‖) * ∑' k : ℕ, ((ρ + 1) / 2) ^ Λ (k + m) := tsum_mul_left
    _ = (m₀ * ∑' k : ℕ, ((ρ + 1) / 2) ^ Λ (k + m)) * ‖f‖ := by ring

private lemma exists_muntzSynth_opNorm_bound {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ)),
      ‖∑' n : ℕ, (u n * ⟪(muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n :
        Lp ℂ 2 unitOpenMeasure), (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) •
          muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) n‖ ≤ C * ‖f‖ := by
  obtain ⟨m, hm, hbd⟩ := exists_muntzSynth_coeff_bound hΛ u hρ0 hρ1 hu_bd
  have hq0 : 0 < (ρ + 1) / 2 := by linarith
  have hq_sum : Summable (fun n : ℕ ↦ ((ρ + 1) / 2) ^ Λ n) :=
    summable_rpow_muntzExp hΛ hq0 (by linarith)
  refine ⟨m * ∑' n : ℕ, ((ρ + 1) / 2) ^ Λ n,
    mul_nonneg hm.le (tsum_nonneg fun _ ↦ Real.rpow_nonneg hq0.le _), fun f ↦ ?_⟩
  simpa only [add_zero] using norm_tsum_muntzSynth_tail_le hΛ u hq_sum hbd f 0

/-- The bounded linear multiplier operator
`T f = ∑' n, (u n * ⟪r_n, f⟫_ℂ) • e_n` on `muntzSpanClosure Λ _`
(`Theorem \ref{Spectral Synthesis}`, Eq. `\ref{operator}`). -/
def muntzSynthOperator {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n) :
    ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ)) →L[ℂ]
      ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ)) :=
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑' n : ℕ,
        (u n * ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
          (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) • muntzSpanVec Λ hΛpos n
      map_add' := fun f g ↦ by
        have hf := summable_muntzSynth_terms hΛ u hρ0 hρ1 hu_bd f
        have hg := summable_muntzSynth_terms hΛ u hρ0 hρ1 hu_bd g
        rw [← hf.tsum_add hg]
        refine tsum_congr fun n ↦ ?_
        change (u n * ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
          (f : Lp ℂ 2 unitOpenMeasure) + (g : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) • _ = _
        rw [inner_add_right, mul_add, add_smul]
      map_smul' := fun c f ↦ by
        have hf := summable_muntzSynth_terms hΛ u hρ0 hρ1 hu_bd f
        rw [RingHom.id_apply, ← (hf.hasSum.const_smul c).tsum_eq]
        refine tsum_congr fun n ↦ ?_
        have hsm : ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
            ((c • f : ↥(muntzSpanClosure Λ hΛpos)) : Lp ℂ 2 unitOpenMeasure)⟫_ℂ =
            c * ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
              (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ :=
          inner_smul_right_eq_smul (𝕜 := ℂ) (𝕝 := ℂ) _ _ _
        rw [hsm, ← mul_assoc, mul_comm (u n) c, mul_assoc, smul_smul] }
    (Classical.choose (exists_muntzSynth_opNorm_bound hΛ u hρ0 hρ1 hu_bd))
    (Classical.choose_spec (exists_muntzSynth_opNorm_bound hΛ u hρ0 hρ1 hu_bd)).2

/-- Definitional unfolding of `muntzSynthOperator`. -/
theorem muntzSynthOperator_def {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n)
    (f : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))) :
    muntzSynthOperator hΛ u hρ0 hρ1 hu_bd f =
      ∑' n : ℕ, (u n * ⟪(muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n :
        Lp ℂ 2 unitOpenMeasure), (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) •
          muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) n := by rfl

/-- Evaluation formula for `muntzSynthOperator`. -/
@[simp, grind =]
theorem muntzSynthOperator_apply {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n)
    (f : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))) :
    muntzSynthOperator hΛ u hρ0 hρ1 hu_bd f =
      ∑' n : ℕ, (u n * ⟪(muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n :
        Lp ℂ 2 unitOpenMeasure), (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) •
          muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) n := by rfl

/-- Norm-convergent `HasSum` expansion of `muntzSynthOperator hΛ u hρ0 hρ1 hu_bd f` in
`↥(muntzSpanClosure Λ _)`. -/
theorem hasSum_muntzSynthOperator {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n)
    (f : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))) :
    HasSum (fun n : ℕ ↦
      (u n * ⟪(muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n : Lp ℂ 2 unitOpenMeasure),
        (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) •
          muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) n)
      (muntzSynthOperator hΛ u hρ0 hρ1 hu_bd f) := by
  rw [muntzSynthOperator_apply]
  exact (summable_muntzSynth_terms hΛ u hρ0 hρ1 hu_bd f).hasSum

/-- Dual coefficient identity for `muntzSynthOperator`:
`⟪r_k, T f⟫_ℂ = u k * ⟪r_k, f⟫_ℂ`. -/
theorem muntzDual_inner_muntzSynthOperator {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n)
    (f : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))) (k : ℕ) :
    ⟪muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) k,
      muntzSynthOperator hΛ u hρ0 hρ1 hu_bd f⟫_ℂ =
      u k * ⟪(muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) k : Lp ℂ 2 unitOpenMeasure),
        (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  let L := innerSL ℂ (muntzDual Λ hΛpos k)
  have hs := (hasSum_muntzSynthOperator hΛ u hρ0 hρ1 hu_bd f).map L L.continuous
  have hterm : (⇑L ∘ fun n : ℕ ↦ (u n * ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
      (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) • muntzSpanVec Λ hΛpos n) =
      fun n : ℕ ↦ if n = k then
        u k * ⟪(muntzDual Λ hΛpos k : Lp ℂ 2 unitOpenMeasure),
          (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ else 0 := by
    ext n; dsimp only [Function.comp_apply, L]
    rw [innerSL_apply_apply, muntz_inner_smul_right, muntzDual_inner_muntzSpanVec hΛ k n]
    by_cases hnk : n = k <;> simp [hnk]
  rw [hterm] at hs
  exact hs.unique (hasSum_ite_eq k
    (u k * ⟪(muntzDual Λ hΛpos k : Lp ℂ 2 unitOpenMeasure), (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ))

private lemma ofReal_mem_paperSlitDiskOfRadius_of_gt_one {R : ℝ} (hR : 1 < R)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (t : ℂ) ∈ paperSlitDiskOfRadius R := by
  rw [mem_paperSlitDiskOfRadius_iff]
  refine ⟨?_, fun hneg ↦ ?_⟩
  · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] using ht1.trans hR
  · simp only [Complex.ofReal_re] at hneg; linarith [ht0, hneg.2.2]

/-- Analytic continuation and uniform series representation of `muntzSynthOperator` on
`openSlitDiskOfRadius (2 / (ρ + 1))` and `paperSlitDiskOfRadius (2 / (ρ + 1))`. -/
theorem muntzSynthOperator_analytic_rep {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n)
    (f : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))) :
    ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (openSlitDiskOfRadius (2 / (ρ + 1))) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ paperSlitDiskOfRadius (2 / (ρ + 1)) →
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N,
            (u n * ⟪(muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n :
              Lp ℂ 2 unitOpenMeasure), (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) * z ^ (Λ n : ℂ))
          F atTop K) ∧
      (∀ z ∈ paperSlitDiskOfRadius (2 / (ρ + 1)), HasSum (fun n : ℕ ↦
        (u n * ⟪(muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n :
          Lp ℂ 2 unitOpenMeasure), (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) * z ^ (Λ n : ℂ)) (F z)) ∧
      ((muntzSynthOperator hΛ u hρ0 hρ1 hu_bd f : Lp ℂ 2 unitOpenMeasure) : ℝ → ℂ) =ᵐ[
        unitOpenMeasure] fun t : ℝ ↦ F (t : ℂ) := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  let c : ℕ → ℂ := fun n ↦
    u n * ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure), (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ
  let F : ℂ → ℂ := fun z ↦ ∑' n : ℕ, c n * z ^ (Λ n : ℂ)
  obtain ⟨m, hm, hbd⟩ := exists_muntzSynth_coeff_bound hΛ u hρ0 hρ1 hu_bd
  have hc_bd : ∀ n : ℕ, ‖c n‖ ≤ (m * ‖f‖) * ((ρ + 1) / 2) ^ Λ n := fun n ↦ by
    have hcs : ‖⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
        (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ‖ ≤ ‖muntzDual Λ hΛpos n‖ * ‖f‖ :=
      @norm_inner_le_norm ℂ (Lp ℂ 2 unitOpenMeasure) _ _ _ _ _
    calc ‖c n‖ = ‖u n‖ * ‖⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
            (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ‖ := norm_mul _ _
      _ ≤ (‖u n‖ * ‖muntzDual Λ hΛpos n‖) * ‖f‖ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
      _ ≤ (m * ((ρ + 1) / 2) ^ Λ n) * ‖f‖ := mul_le_mul_of_nonneg_right (hbd n) (norm_nonneg _)
      _ = (m * ‖f‖) * ((ρ + 1) / 2) ^ Λ n := by ring
  have hdom_r : ∀ r : ℝ, 0 < r → r < 2 / (ρ + 1) →
      Summable (fun n : ℕ ↦ (m * ‖f‖) * (((ρ + 1) / 2) * r) ^ Λ n) := fun r hr0 hr ↦ by
    have hq1 : ((ρ + 1) / 2) * r < 1 :=
      (mul_lt_mul_of_pos_left hr (by linarith)).trans_eq (by field_simp)
    exact (summable_rpow_muntzExp hΛ (mul_pos (by linarith) hr0) hq1).mul_left (m * ‖f‖)
  have hterm_r : ∀ (z : ℂ) (r : ℝ), ‖z‖ ≤ r → ∀ n : ℕ,
      ‖c n * z ^ (Λ n : ℂ)‖ ≤ (m * ‖f‖) * (((ρ + 1) / 2) * r) ^ Λ n := fun z r hzr n ↦ by
    have hΛn : 0 ≤ Λ n := (hΛ.pos n).le
    rw [norm_mul, Complex.norm_cpow_real]
    calc ‖c n‖ * ‖z‖ ^ Λ n
        ≤ ((m * ‖f‖) * ((ρ + 1) / 2) ^ Λ n) * r ^ Λ n := by gcongr; exact hc_bd n
      _ = (m * ‖f‖) * (((ρ + 1) / 2) * r) ^ Λ n := by
          rw [mul_assoc, ← Real.mul_rpow (by linarith) ((norm_nonneg z).trans hzr)]
  have hunif : ∀ K : Set ℂ, IsCompact K → K ⊆ paperSlitDiskOfRadius (2 / (ρ + 1)) →
      TendstoUniformlyOn
        (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * z ^ (Λ n : ℂ)) F atTop K := by
    intro K hK hK_sub
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    · obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
      have hz₀_lt : ‖z₀‖ < 2 / (ρ + 1) := (mem_paperSlitDiskOfRadius_iff.mp (hK_sub hz₀K)).1
      by_cases h0 : ‖z₀‖ = 0
      · refine tendstoUniformlyOn_tsum_nat summable_zero fun n z hzK ↦ ?_
        have hz_eq0 : z = 0 :=
          norm_eq_zero.mp (le_antisymm ((hz₀max hzK).trans_eq h0) (norm_nonneg _))
        rw [hz_eq0, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (hΛ.pos n).ne'), mul_zero,
          norm_zero]
      · exact tendstoUniformlyOn_tsum_nat (hdom_r ‖z₀‖ (lt_of_le_of_ne (norm_nonneg _)
          (Ne.symm h0)) hz₀_lt) fun n z hzK ↦ hterm_r z ‖z₀‖ (hz₀max hzK) n
  have hopen := isOpen_openSlitDiskOfRadius (2 / (ρ + 1))
  have hloc : TendstoLocallyUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * z ^ (Λ n : ℂ))
      F atTop (openSlitDiskOfRadius (2 / (ρ + 1))) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mpr fun K hK_sub hK ↦
      hunif K hK (hK_sub.trans (openSlitDiskOfRadius_subset_paperSlitDiskOfRadius (2 / (ρ + 1))))
  have hFdiff : ∀ᶠ N : ℕ in atTop, DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * z ^ (Λ n : ℂ))
      (openSlitDiskOfRadius (2 / (ρ + 1))) :=
    Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun n _ ↦
      (analyticOnNhd_const.mul (analyticOnNhd_id.cpow analyticOnNhd_const fun z hz ↦
        (mem_openSlitDiskOfRadius_iff.mp hz).1)).differentiableOn
  have hF_ana : AnalyticOnNhd ℂ F (openSlitDiskOfRadius (2 / (ρ + 1))) :=
    (hloc.differentiableOn hFdiff hopen).analyticOnNhd hopen
  have hhasSum : ∀ z ∈ paperSlitDiskOfRadius (2 / (ρ + 1)),
      HasSum (fun n : ℕ ↦ c n * z ^ (Λ n : ℂ)) (F z) := fun z hz ↦ by
    have hsum_z : Summable (fun n : ℕ ↦ c n * z ^ (Λ n : ℂ)) := by
      by_cases hz0 : z = 0
      · subst hz0; exact (summable_zero (α := ℂ)).congr fun n ↦ by
          rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (hΛ.pos n).ne'), mul_zero]
      · exact Summable.of_norm_bounded (hdom_r ‖z‖ (norm_pos_iff.mpr hz0)
          (mem_paperSlitDiskOfRadius_iff.mp hz).1) fun n ↦ hterm_r z ‖z‖ le_rfl n
    rw [hsum_z.hasSum_iff_tendsto_nat, Metric.tendsto_nhds]
    intro η hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (hunif {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)) η hη] with N hN
    simpa [dist_comm] using hN z rfl
  obtain ⟨F₁, -, -, hsum₁, hae₁⟩ :=
    biorthogonalsystem_I hΛ (muntzSynthOperator hΛ u hρ0 hρ1 hu_bd f).2
  have h1_lt : (1 : ℝ) < 2 / (ρ + 1) := (one_lt_div (by linarith)).mpr (by linarith)
  refine ⟨F, hF_ana, hunif, hhasSum, ?_⟩
  filter_upwards [hae₁, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  have hs1 := hsum₁ (t : ℂ) (ofReal_mem_paperSlitDisk ⟨ht_mem.1.le, ht_mem.2⟩)
  have hcoeff : ∀ n : ℕ, ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
      (muntzSynthOperator hΛ u hρ0 hρ1 hu_bd f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ = c n := fun n ↦
    muntzDual_inner_muntzSynthOperator hΛ u hρ0 hρ1 hu_bd f n
  exact ht.trans ((hs1.congr_fun fun n ↦ by rw [hcoeff n]).unique (hhasSum (t : ℂ)
    (ofReal_mem_paperSlitDiskOfRadius_of_gt_one h1_lt ht_mem.1 ht_mem.2)))

end OperatorConstruction

/-! ### 3. Spectral Properties and Synthesis (`Theorem \ref{Spectral Synthesis}`) -/

section SpectralSynthesisTheorem

/-- Finite-rank partial sum approximation `T_m f = ∑ n < m, (u n * ⟪r_n, f⟫_ℂ) • e_n` of
`muntzSynthOperator` on `muntzSpanClosure Λ _` (`Theorem \ref{Spectral Synthesis}` proof). -/
def muntzSynthFiniteApprox {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    (u : ℕ → ℂ) (m : ℕ) :
    ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ)) →L[ℂ]
      ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ)) :=
  ∑ n ∈ Finset.range m,
    (u n • innerSL ℂ (muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n)).smulRight
      (muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) n)

/-- Definitional unfolding of `muntzSynthFiniteApprox`. -/
theorem muntzSynthFiniteApprox_def {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    (u : ℕ → ℂ) (m : ℕ) :
    muntzSynthFiniteApprox hΛ u m =
      ∑ n ∈ Finset.range m,
        (u n • innerSL ℂ (muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n)).smulRight
          (muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) n) := by
  rfl

/-- Evaluation formula for `muntzSynthFiniteApprox`. -/
@[simp, grind =]
theorem muntzSynthFiniteApprox_apply {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    (u : ℕ → ℂ) (m : ℕ)
    (f : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))) :
    muntzSynthFiniteApprox hΛ u m f =
      ∑ n ∈ Finset.range m,
        (u n * ⟪(muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n : Lp ℂ 2 unitOpenMeasure),
          (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) •
            muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) n := by
  rw [muntzSynthFiniteApprox_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  rfl

/-- Each finite-rank partial sum `muntzSynthFiniteApprox hΛ u m` is a compact operator. -/
theorem isCompactOperator_muntzSynthFiniteApprox {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) (m : ℕ) :
    IsCompactOperator (muntzSynthFiniteApprox hΛ u m) := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  rw [muntzSynthFiniteApprox_def]
  induction m with
  | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact isCompactOperator_zero
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hrank : IsCompactOperator
          (u m • innerSL ℂ (muntzDual Λ hΛpos m) :
            ↥(muntzSpanClosure Λ hΛpos) →L[ℂ] ℂ) :=
        isCompactOperator_of_locallyCompactSpace_dom _
      exact ih.add (hrank.continuous_comp (continuous_id.smul continuous_const))

private lemma clm_tendsto_of_tendsto_opNorm {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {F : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H}
    (h : Tendsto (fun m : ℕ ↦ ‖F m - T‖) atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 T) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr h

/-- Operator-norm convergence of `muntzSynthFiniteApprox hΛ u m` to `muntzSynthOperator`. -/
theorem tendsto_muntzSynthFiniteApprox {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n) :
    Tendsto (muntzSynthFiniteApprox hΛ u) atTop
      (𝓝 (muntzSynthOperator hΛ u hρ0 hρ1 hu_bd)) := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  obtain ⟨m₀, hm₀, hbd⟩ := exists_muntzSynth_coeff_bound hΛ u hρ0 hρ1 hu_bd
  have hq0 : 0 < (ρ + 1) / 2 := by linarith
  have hq_sum : Summable (fun n : ℕ ↦ ((ρ + 1) / 2) ^ Λ n) :=
    summable_rpow_muntzExp hΛ hq0 (by linarith)
  let T := muntzSynthOperator hΛ u hρ0 hρ1 hu_bd
  have hnorm_le : ∀ m : ℕ, ‖muntzSynthFiniteApprox hΛ u m - T‖ ≤
      m₀ * ∑' k : ℕ, ((ρ + 1) / 2) ^ Λ (k + m) := fun m ↦ by
    have htail_nn : 0 ≤ m₀ * ∑' k : ℕ, ((ρ + 1) / 2) ^ Λ (k + m) :=
      mul_nonneg hm₀.le (tsum_nonneg fun _ ↦ Real.rpow_nonneg hq0.le _)
    refine opNorm_le_bound _ htail_nn fun f ↦ ?_
    have hf_sum := summable_muntzSynth_terms hΛ u hρ0 hρ1 hu_bd f
    have hsub_eq : (muntzSynthFiniteApprox hΛ u m - T) f =
        -(∑' k : ℕ, (u (k + m) * ⟪(muntzDual Λ hΛpos (k + m) : Lp ℂ 2 unitOpenMeasure),
          (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) • muntzSpanVec Λ hΛpos (k + m)) := by
      rw [sub_apply, muntzSynthFiniteApprox_apply, muntzSynthOperator_apply,
        ← hf_sum.sum_add_tsum_nat_add m]
      abel
    rw [hsub_eq, norm_neg]
    exact norm_tsum_muntzSynth_tail_le hΛ u hq_sum hbd f m
  have htend_tail : Tendsto (fun m : ℕ ↦ m₀ * ∑' k : ℕ, ((ρ + 1) / 2) ^ Λ (k + m))
      atTop (𝓝 0) := by
    have hsub_tend : Tendsto (fun m : ℕ ↦ (∑' n : ℕ, ((ρ + 1) / 2) ^ Λ n) -
        ∑ n ∈ Finset.range m, ((ρ + 1) / 2) ^ Λ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' n : ℕ, ((ρ + 1) / 2) ^ Λ n)).sub
        hq_sum.hasSum.tendsto_sum_nat
    simp_rw [fun m ↦ eq_sub_of_add_eq' (hq_sum.sum_add_tsum_nat_add m)]
    simpa using hsub_tend.const_mul m₀
  exact clm_tendsto_of_tendsto_opNorm
    (squeeze_zero (fun _ ↦ opNorm_nonneg _) hnorm_le htend_tail)

/-- **Item 1 (`Theorem \ref{Spectral Synthesis}`)**: `muntzSynthOperator` is compact. -/
theorem isCompactOperator_muntzSynthOperator {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n) :
    IsCompactOperator (muntzSynthOperator hΛ u hρ0 hρ1 hu_bd) :=
  isCompactOperator_of_tendsto (tendsto_muntzSynthFiniteApprox hΛ u hρ0 hρ1 hu_bd)
    (Eventually.of_forall (isCompactOperator_muntzSynthFiniteApprox hΛ u))

/-- **Item 2 (`Theorem \ref{Spectral Synthesis}`)**: each `muntzSpanVec Λ _ k` is an eigenvector
of `muntzSynthOperator` with eigenvalue `u k`. -/
theorem muntzSynthOperator_apply_muntzSpanVec {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n) (k : ℕ) :
    muntzSynthOperator hΛ u hρ0 hρ1 hu_bd
        (muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) k) =
      u k • muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) k := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  have hs := hasSum_muntzSynthOperator hΛ u hρ0 hρ1 hu_bd (muntzSpanVec Λ hΛpos k)
  have hterm : (fun n : ℕ ↦
      (u n * ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
        (muntzSpanVec Λ hΛpos k : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) • muntzSpanVec Λ hΛpos n) =
      fun n : ℕ ↦ if n = k then u k • muntzSpanVec Λ hΛpos k else 0 := by
    ext n
    have hin : ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
        (muntzSpanVec Λ hΛpos k : Lp ℂ 2 unitOpenMeasure)⟫_ℂ =
        ⟪muntzDual Λ hΛpos n, muntzSpanVec Λ hΛpos k⟫_ℂ := rfl
    rw [hin, muntzDual_inner_muntzSpanVec hΛ n k]
    by_cases hnk : n = k
    · subst hnk; simp
    · have hkn : k ≠ n := fun h ↦ hnk h.symm
      simp [hnk, hkn]
  rw [hterm] at hs
  exact hs.unique (hasSum_ite_eq k (u k • muntzSpanVec Λ hΛpos k))

/-- **Item 3 (`Theorem \ref{Spectral Synthesis}`)**: each dual vector `muntzDual Λ _ k` is an
eigenvector of `(muntzSynthOperator ...).adjoint` with eigenvalue `star (u k)`. -/
theorem adjoint_muntzSynthOperator_apply_muntzDual {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n) (k : ℕ) :
    (muntzSynthOperator hΛ u hρ0 hρ1 hu_bd).adjoint
        (muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) k) =
      star (u k) • muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) k := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  let T := muntzSynthOperator hΛ u hρ0 hρ1 hu_bd
  refine sub_eq_zero.mp ((InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero.mp
    (isCompleteFamily_muntzSpanVec Λ hΛpos))
    (T.adjoint (muntzDual Λ hΛpos k) - star (u k) • muntzDual Λ hΛpos k) fun n ↦ ?_)
  rw [inner_sub_right, adjoint_inner_right,
    muntzSynthOperator_apply_muntzSpanVec hΛ u hρ0 hρ1 hu_bd n,
    muntz_inner_smul_left, muntz_inner_smul_right, starRingEnd_apply]
  by_cases hnk : n = k
  · subst hnk; rw [sub_self]
  · rw [(isBiorthogonal_muntzDual hΛ).inner_ne hnk, mul_zero, mul_zero, sub_self]

/-- **Item 4 (`Theorem \ref{Spectral Synthesis}`)**: if `u n ≠ 0` for all `n`, then
`muntzSynthOperator` has trivial kernel. -/
theorem ker_muntzSynthOperator_eq_bot {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) (hu_ne : ∀ n : ℕ, u n ≠ 0)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n) :
    LinearMap.ker ((muntzSynthOperator hΛ u hρ0 hρ1 hu_bd :
      ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ)) →L[ℂ]
        ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))) :
      ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ)) →ₗ[ℂ]
        ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))) = ⊥ := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  let T := muntzSynthOperator hΛ u hρ0 hρ1 hu_bd
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker, coe_coe] at hf
  refine (InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero.mp
    (isCompleteFamily_muntzDual hΛ)) f fun n ↦ ?_
  have hinner : u n * ⟪muntzDual Λ hΛpos n, f⟫_ℂ = 0 := by
    calc u n * ⟪muntzDual Λ hΛpos n, f⟫_ℂ
        = ⟪star (u n) • muntzDual Λ hΛpos n, f⟫_ℂ := by
          rw [muntz_inner_smul_left, starRingEnd_apply, star_star]
      _ = ⟪T.adjoint (muntzDual Λ hΛpos n), f⟫_ℂ := by
          rw [adjoint_muntzSynthOperator_apply_muntzDual hΛ u hρ0 hρ1 hu_bd n]
      _ = ⟪muntzDual Λ hΛpos n, T f⟫_ℂ := adjoint_inner_left T f (muntzDual Λ hΛpos n)
      _ = 0 := by rw [hf, inner_zero_right]
  exact (mul_eq_zero.mp hinner).resolve_left (hu_ne n)

private lemma inner_muntzDual_eq_zero_of_eigenvector {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n)
    {ν : ℂ} {v : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))}
    (hv_eig : muntzSynthOperator hΛ u hρ0 hρ1 hu_bd v = ν • v) {n : ℕ} (hνu : ν ≠ u n) :
    ⟪muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n, v⟫_ℂ = 0 := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  let T := muntzSynthOperator hΛ u hρ0 hρ1 hu_bd
  have heq : ν * ⟪muntzDual Λ hΛpos n, v⟫_ℂ = u n * ⟪muntzDual Λ hΛpos n, v⟫_ℂ := by
    calc ν * ⟪muntzDual Λ hΛpos n, v⟫_ℂ
        = ⟪muntzDual Λ hΛpos n, ν • v⟫_ℂ := (muntz_inner_smul_right _ _ _).symm
      _ = ⟪muntzDual Λ hΛpos n, T v⟫_ℂ := by rw [hv_eig]
      _ = ⟪T.adjoint (muntzDual Λ hΛpos n), v⟫_ℂ :=
          (adjoint_inner_left T v (muntzDual Λ hΛpos n)).symm
      _ = ⟪star (u n) • muntzDual Λ hΛpos n, v⟫_ℂ := by
          rw [adjoint_muntzSynthOperator_apply_muntzDual hΛ u hρ0 hρ1 hu_bd n]
      _ = u n * ⟪muntzDual Λ hΛpos n, v⟫_ℂ := by
          rw [muntz_inner_smul_left, starRingEnd_apply, star_star]
  exact (mul_eq_zero.mp (by rw [sub_mul, heq, sub_self])).resolve_left (sub_ne_zero.mpr hνu)

/-- **Item 5 (`Theorem \ref{Spectral Synthesis}`)**: the spectrum of `muntzSynthOperator` equals
`insert 0 (Set.range u)`. -/
theorem spectrum_muntzSynthOperator {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n) :
    spectrum ℂ (muntzSynthOperator hΛ u hρ0 hρ1 hu_bd) = insert 0 (Set.range u) := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  have htend_rho : Tendsto (fun n : ℕ ↦ ρ ^ Λ n) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (Real.log_neg hρ0 hρ1)
      hΛ.tendsto_atTop)).congr fun n ↦ (Real.rpow_def_of_pos hρ0 (Λ n)).symm
  have htend_u : Tendsto u atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hu_bd htend_rho)
  have honly : ∀ (ν : ℂ) (v : ↥(muntzSpanClosure Λ hΛpos)),
      ν ≠ 0 → v ≠ 0 → muntzSynthOperator hΛ u hρ0 hρ1 hu_bd v = ν • v → ν ∈ Set.range u := by
    intro ν v _ hv_ne hv_eig
    by_contra hnot
    exact hv_ne ((InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero.mp
      (isCompleteFamily_muntzDual hΛ)) v fun n ↦
        inner_muntzDual_eq_zero_of_eigenvector hΛ u hρ0 hρ1 hu_bd hv_eig fun h ↦ hnot ⟨n, h.symm⟩)
  exact spectrum_eq_insert_zero_range_of_isCompactOperator
    (isCompactOperator_muntzSynthOperator hΛ u hρ0 hρ1 hu_bd)
    (muntzSpanVec_ne_zero Λ hΛpos)
    (muntzSynthOperator_apply_muntzSpanVec hΛ u hρ0 hρ1 hu_bd)
    htend_u honly

/-- **Item 6 (`Theorem \ref{Spectral Synthesis}`, explicit eigenvector form)**: when `u` is
injective, any vector `v` satisfying `T v = u k • v` equals `⟪r_k, v⟫_ℂ • e_k`. -/
theorem eigenspace_muntzSynthOperator_simple {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) (hu_inj : Function.Injective u)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n)
    {k : ℕ} {v : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))}
    (hv : muntzSynthOperator hΛ u hρ0 hρ1 hu_bd v = u k • v) :
    v = ⟪muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) k, v⟫_ℂ •
      muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) k := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  refine sub_eq_zero.mp ((InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero.mp
    (isCompleteFamily_muntzDual hΛ))
    (v - ⟪muntzDual Λ hΛpos k, v⟫_ℂ • muntzSpanVec Λ hΛpos k) fun n ↦ ?_)
  rw [inner_sub_right, muntz_inner_smul_right, muntzDual_inner_muntzSpanVec hΛ n k]
  by_cases hkn : k = n
  · subst hkn; simp
  · simp only [hkn, ↓reduceIte, mul_zero, sub_zero]
    exact inner_muntzDual_eq_zero_of_eigenvector hΛ u hρ0 hρ1 hu_bd hv (hu_inj.ne hkn)

/-- **Item 6 (`Theorem \ref{Spectral Synthesis}`, simplicity over all nonzero eigenvectors)**:
when `u` is injective, any nonzero eigenvector `v` with `T v = ν • v` has `ν = u k` and
`v ∈ Submodule.span ℂ {e_k}` for some `k : ℕ`. -/
theorem eq_span_muntzSpanVec_of_eigenvector {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) (hu_inj : Function.Injective u)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n)
    (ν : ℂ) (v : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ)))
    (hv_ne : v ≠ 0) (hv_eig : muntzSynthOperator hΛ u hρ0 hρ1 hu_bd v = ν • v) :
    ∃ k : ℕ, ν = u k ∧
      v ∈ Submodule.span ℂ {muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) k} := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  have hν_range : ν ∈ Set.range u := by
    by_contra hnot
    exact hv_ne ((InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero.mp
      (isCompleteFamily_muntzDual hΛ)) v fun n ↦
        inner_muntzDual_eq_zero_of_eigenvector hΛ u hρ0 hρ1 hu_bd hv_eig fun h ↦ hnot ⟨n, h.symm⟩)
  obtain ⟨k, rfl⟩ := hν_range
  refine ⟨k, rfl, Submodule.mem_span_singleton.mpr ⟨⟪muntzDual Λ hΛpos k, v⟫_ℂ, ?_⟩⟩
  exact (eigenspace_muntzSynthOperator_simple hΛ u hu_inj hρ0 hρ1 hu_bd hv_eig).symm

private lemma inner_eq_zero_of_isStarNormal_eigenvector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsStarNormal T)
    {μ ν : ℂ} (hμν : μ ≠ ν) {u v : H} (hu : T u = μ • u) (hv : T v = ν • v) :
    ⟪u, v⟫_ℂ = 0 := by
  let S : H →L[ℂ] H := T - μ • (1 : H →L[ℂ] H)
  have hcomm : Commute T (star (μ • (1 : H →L[ℂ] H))) := by
    rw [star_smul, star_one]; exact (Commute.one_right T).smul_right (star μ)
  have hμ_norm : IsStarNormal (μ • (1 : H →L[ℂ] H)) := by
    refine ⟨?_⟩; rw [star_smul, star_one]
    exact ((Commute.one_left (1 : H →L[ℂ] H)).smul_left (star μ)).smul_right μ
  have hS_norm : IsStarNormal S := hcomm.isStarNormal_sub
  have hSadj : S.adjoint u = 0 := (hS_norm.adjoint_apply_eq_zero_iff u).mpr (by simp [S, hu])
  have hSadj_eq : S.adjoint = T.adjoint - star μ • (1 : H →L[ℂ] H) := by
    rw [← star_eq_adjoint, star_sub, star_smul, star_one, star_eq_adjoint]
  rw [hSadj_eq, sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hSadj
  have hinner_eq : ν * ⟪u, v⟫_ℂ = μ * ⟪u, v⟫_ℂ := by
    calc ν * ⟪u, v⟫_ℂ = ⟪u, ν • v⟫_ℂ := (inner_smul_right _ _ _).symm
      _ = ⟪u, T v⟫_ℂ := by rw [hv]
      _ = ⟪T.adjoint u, v⟫_ℂ := (adjoint_inner_left T v u).symm
      _ = ⟪star μ • u, v⟫_ℂ := by rw [hSadj]
      _ = μ * ⟪u, v⟫_ℂ := by rw [inner_smul_left, starRingEnd_apply, star_star]
  exact (mul_eq_zero.mp (by rw [sub_mul, hinner_eq, sub_self])).resolve_left
    (sub_ne_zero.mpr hμν.symm)

/-- **Item 7 (`Theorem \ref{Spectral Synthesis}`)**: when `u` is injective,
`muntzSynthOperator` is not normal. -/
theorem not_isStarNormal_muntzSynthOperator {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) (hu_inj : Function.Injective u)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n) :
    ¬ IsStarNormal (muntzSynthOperator hΛ u hρ0 hρ1 hu_bd) := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  intro hnorm
  have horth : ⟪muntzSpanVec Λ hΛpos 0, muntzSpanVec Λ hΛpos 1⟫_ℂ = 0 :=
    inner_eq_zero_of_isStarNormal_eigenvector hnorm (hu_inj.ne zero_ne_one)
      (muntzSynthOperator_apply_muntzSpanVec hΛ u hρ0 hρ1 hu_bd 0)
      (muntzSynthOperator_apply_muntzSpanVec hΛ u hρ0 hρ1 hu_bd 1)
  have hinner_val : ⟪muntzSpanVec Λ hΛpos 0, muntzSpanVec Λ hΛpos 1⟫_ℂ =
      (((1 / (Λ 0 + Λ 1 + 1) : ℝ)) : ℂ) := by
    change ⟪(muntzSpanVec Λ hΛpos 0 : Lp ℂ 2 unitOpenMeasure),
        (muntzSpanVec Λ hΛpos 1 : Lp ℂ 2 unitOpenMeasure)⟫_ℂ = _
    rw [coe_muntzSpanVec, coe_muntzSpanVec, inner_muntzUnitLp]
  rw [hinner_val] at horth
  exact Complex.ofReal_ne_zero.mpr (div_ne_zero one_ne_zero (by linarith [hΛ.pos 0, hΛ.pos 1]))
    horth

/-- When `u` is pointwise nonzero and injective with `‖u n‖ ≤ ρ ^ Λ n`,
`muntzSynthOperator` admits spectral synthesis in `muntzSpanClosure Λ _`. -/
theorem admitsSpectralSynthesis_muntzSynthOperator {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) (hu_ne : ∀ n : ℕ, u n ≠ 0)
    (hu_inj : Function.Injective u) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n) :
    (muntzSynthOperator hΛ u hρ0 hρ1 hu_bd).AdmitsSpectralSynthesis ℂ :=
  (markusSpectralSynthesis_muntzSpanClosure hΛ
    (isCompactOperator_muntzSynthOperator hΛ u hρ0 hρ1 hu_bd)
    (ker_muntzSynthOperator_eq_bot hΛ u hu_ne hρ0 hρ1 hu_bd)
    (muntzSpanVec_ne_zero Λ (isMuntzExpCondition_neg_half_lt hΛ))
    (muntzSynthOperator_apply_muntzSpanVec hΛ u hρ0 hρ1 hu_bd) hu_inj
    (eq_span_muntzSpanVec_of_eigenvector hΛ u hu_inj hρ0 hρ1 hu_bd)).mpr
    (biorthogonalsystem_IV hΛ)

/-- **Theorem `\ref{Spectral Synthesis}`**: for `u : ℕ → ℂ` with distinct nonzero entries
satisfying `‖u n‖ ≤ ρ ^ Λ n` (`0 < ρ < 1`), the operator `muntzSynthOperator hΛ u hρ0 hρ1 hu_bd`
is compact, not normal, and admits spectral synthesis. -/
theorem theorem_Spectral_Synthesis {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (u : ℕ → ℂ) (hu_ne : ∀ n : ℕ, u n ≠ 0)
    (hu_inj : Function.Injective u) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ ρ ^ Λ n) :
    IsCompactOperator (muntzSynthOperator hΛ u hρ0 hρ1 hu_bd) ∧
      ¬ IsStarNormal (muntzSynthOperator hΛ u hρ0 hρ1 hu_bd) ∧
      (muntzSynthOperator hΛ u hρ0 hρ1 hu_bd).AdmitsSpectralSynthesis ℂ :=
  ⟨isCompactOperator_muntzSynthOperator hΛ u hρ0 hρ1 hu_bd,
    not_isStarNormal_muntzSynthOperator hΛ u hu_inj hρ0 hρ1 hu_bd,
    admitsSpectralSynthesis_muntzSynthOperator hΛ u hu_ne hu_inj hρ0 hρ1 hu_bd⟩

end SpectralSynthesisTheorem

/-! ### 4. The Dilation Operator `T_ρ` (`Corollary`) -/

section DilationOperator

/-- The dilation operator `T_ρ(f)(x) = f(ρ x)` on `muntzSpanClosure Λ _` for `0 < ρ < 1`,
realized as `muntzSynthOperator` with multiplier sequence `u n = ρ ^ Λ n` (`Corollary`). -/
def muntzDilationOperator {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ)) →L[ℂ]
      ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ)) :=
  muntzSynthOperator hΛ (fun n : ℕ ↦ ((ρ ^ Λ n : ℝ) : ℂ)) hρ0 hρ1 fun n ↦ by
    rw [Complex.norm_of_nonneg (Real.rpow_nonneg hρ0.le _)]

/-- Definitional unfolding of `muntzDilationOperator`. -/
theorem muntzDilationOperator_def {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    muntzDilationOperator hΛ hρ0 hρ1 =
      muntzSynthOperator hΛ (fun n : ℕ ↦ ((ρ ^ Λ n : ℝ) : ℂ)) hρ0 hρ1 fun n ↦ by
        rw [Complex.norm_of_nonneg (Real.rpow_nonneg hρ0.le _)] := by rfl

/-- Evaluation formula for `muntzDilationOperator`. -/
@[simp, grind =]
theorem muntzDilationOperator_apply {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (f : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))) :
    muntzDilationOperator hΛ hρ0 hρ1 f =
      ∑' n : ℕ, (((ρ ^ Λ n : ℝ) : ℂ) * ⟪(muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n :
        Lp ℂ 2 unitOpenMeasure), (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) •
          muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) n := by
  rw [muntzDilationOperator_def, muntzSynthOperator_apply]

/-- Action of `muntzDilationOperator` on Muntz power vectors:
`T_ρ(e_k) = ρ ^ Λ k • e_k`. -/
theorem muntzDilationOperator_apply_muntzSpanVec {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (k : ℕ) :
    muntzDilationOperator hΛ hρ0 hρ1
        (muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) k) =
      ((ρ ^ Λ k : ℝ) : ℂ) • muntzSpanVec Λ (isMuntzExpCondition_neg_half_lt hΛ) k := by
  rw [muntzDilationOperator_def]
  exact muntzSynthOperator_apply_muntzSpanVec hΛ _ hρ0 hρ1 _ k

/-- Almost-everywhere dilation identity: for every `f ∈ muntzSpanClosure Λ _` and its
`biorthogonalsystem_I` analytic extension `F`, `T_ρ f(t) = F(ρ * t)` a.e. on `(0, 1)`. -/
theorem muntzDilationOperator_ae_eq {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (f : ↥(muntzSpanClosure Λ (isMuntzExpCondition_neg_half_lt hΛ))) {F : ℂ → ℂ}
    (hF : ∀ z ∈ paperSlitDisk, HasSum (fun n : ℕ ↦
      ⟪(muntzDual Λ (isMuntzExpCondition_neg_half_lt hΛ) n : Lp ℂ 2 unitOpenMeasure),
        (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ * z ^ (Λ n : ℂ)) (F z)) :
    ((muntzDilationOperator hΛ hρ0 hρ1 f : Lp ℂ 2 unitOpenMeasure) : ℝ → ℂ) =ᵐ[
      unitOpenMeasure] fun t : ℝ ↦ F ((ρ * t : ℝ) : ℂ) := by
  have hΛpos := isMuntzExpCondition_neg_half_lt hΛ
  obtain ⟨G, -, -, hG_sum, hG_ae⟩ := muntzSynthOperator_analytic_rep hΛ
    (fun n : ℕ ↦ ((ρ ^ Λ n : ℝ) : ℂ)) hρ0 hρ1
    (fun n ↦ by rw [Complex.norm_of_nonneg (Real.rpow_nonneg hρ0.le _)]) f
  have h1_lt : (1 : ℝ) < 2 / (ρ + 1) := (one_lt_div (by linarith)).mpr (by linarith)
  rw [muntzDilationOperator_def]
  filter_upwards [hG_ae, ae_restrict_mem measurableSet_Ioo] with t ht_G ht_mem
  have hρt_mem : ρ * t ∈ Set.Ico (0 : ℝ) 1 := ⟨mul_nonneg hρ0.le ht_mem.1.le,
    (mul_le_mul_of_nonneg_left ht_mem.2.le hρ0.le).trans_lt (by linarith)⟩
  have hF_congr : HasSum (fun n : ℕ ↦ (((ρ ^ Λ n : ℝ) : ℂ) *
      ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure), (f : Lp ℂ 2 unitOpenMeasure)⟫_ℂ) *
      (t : ℂ) ^ (Λ n : ℂ)) (F ((ρ * t : ℝ) : ℂ)) := by
    refine (hF ((ρ * t : ℝ) : ℂ) (ofReal_mem_paperSlitDisk hρt_mem)).congr_fun fun n ↦ ?_
    rw [← Complex.ofReal_cpow hρt_mem.1, Real.mul_rpow hρ0.le ht_mem.1.le, Complex.ofReal_mul,
      Complex.ofReal_cpow ht_mem.1.le]; ring
  exact ht_G.trans ((hG_sum (t : ℂ)
    (ofReal_mem_paperSlitDiskOfRadius_of_gt_one h1_lt ht_mem.1 ht_mem.2)).unique hF_congr)

/-- **Corollary (`T_ρ`)**: for every `0 < ρ < 1`, the dilation operator
`muntzDilationOperator hΛ hρ0 hρ1` on `muntzSpanClosure Λ _` is compact, not normal, and admits
spectral synthesis. -/
theorem corollary_muntzDilationOperator {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsCompactOperator (muntzDilationOperator hΛ hρ0 hρ1) ∧
      ¬ IsStarNormal (muntzDilationOperator hΛ hρ0 hρ1) ∧
      (muntzDilationOperator hΛ hρ0 hρ1).AdmitsSpectralSynthesis ℂ := by
  have hu_ne : ∀ n : ℕ, ((ρ ^ Λ n : ℝ) : ℂ) ≠ 0 := fun n ↦
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hρ0 _).ne'
  have hu_inj : Function.Injective (fun n : ℕ ↦ ((ρ ^ Λ n : ℝ) : ℂ)) := by
    intro m n hmn
    have hreal : ρ ^ Λ m = ρ ^ Λ n := Complex.ofReal_injective hmn
    rw [Real.rpow_def_of_pos hρ0, Real.rpow_def_of_pos hρ0] at hreal
    exact hΛ.strictMono.injective
      (mul_left_cancel₀ (Real.log_neg hρ0 hρ1).ne (Real.exp_injective hreal))
  rw [muntzDilationOperator_def]
  exact theorem_Spectral_Synthesis hΛ (fun n : ℕ ↦ ((ρ ^ Λ n : ℝ) : ℂ)) hu_ne hu_inj
    hρ0 hρ1 _

end DilationOperator

end Papers.arxiv_2505_24761
