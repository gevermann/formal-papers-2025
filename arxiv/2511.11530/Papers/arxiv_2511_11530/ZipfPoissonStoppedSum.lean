module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Pérez-Casany, Ariel Duarte-López, and
   Jordi Valero, "Exploring the Zipf Distribution Through the Lens of Mixtures", arXiv:2511.11530
   (v1), https://arxiv.org/abs/2511.11530v1. Original paper copyright (c) 2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2511_11530/README.md.
-/

public import PaperLib.Probability.Distributions.MixedZTPoisson.StoppedSum
public import Papers.arxiv_2511_11530.ZTPMixture

import PaperLib.Probability.Distributions.CountConvergence
import TauCeti.Probability.Distributions.CompoundPoisson.Moments

/-!
# Section 3 (Corollary 1): Zipf-Poisson Stopped Sum as a Mixed Poisson Distribution

Formalization of Section 3 Corollary 1 (`\label{sec_zipfContrib}`, lines 327–336) from Marta
Pérez-Casany, Ariel Duarte-López, and Jordi Valero, *Exploring the Zipf Distribution Through the
Lens of Mixtures* (`arXiv:2511.11530v1`), proving that the Zipf-Poisson Stopped Sum (`Zipf-PSS`)
distribution `TauCeti.Probability.compoundPoissonMeasure r (TauCeti.Probability.zipfMeasure α)`
is a Mixed Poisson (`ProbabilityTheory.IsMixedPoisson`) distribution.

## Main declarations

- **Zipf-PSS law and generating function**:
  - `Papers.arxiv_2511_11530.zipfPSSMeasure`, `Papers.arxiv_2511_11530.zipfPSSMeasure_def`,
    `Papers.arxiv_2511_11530.zipfPSSMeasure_zero`,
    `Papers.arxiv_2511_11530.isProbabilityMeasure_zipfPSSMeasure`,
    `Papers.arxiv_2511_11530.pgf_zipfPSSMeasure`,
    `Papers.arxiv_2511_11530.pgf_zipfPSSMeasure_eq_polylog`:
    the Zipf-Poisson Stopped Sum law `compoundPoissonMeasure r (zipfMeasure α)`, rate-zero
    degeneration, probability normalization for `1 < α`, and PGF formula
    `exp (r * (Li_α(z) / Li_α(1) - 1))`.
- **Moments and overdispersion of Zipf-PSS**:
  - `Papers.arxiv_2511_11530.integrable_natCast_zipfPSSMeasure_iff`,
    `Papers.arxiv_2511_11530.integrable_natCast_zipfPSSMeasure`,
    `Papers.arxiv_2511_11530.integral_natCast_zipfPSSMeasure`,
    `Papers.arxiv_2511_11530.memLp_two_natCast_zipfPSSMeasure`,
    `Papers.arxiv_2511_11530.variance_natCast_zipfPSSMeasure`,
    `Papers.arxiv_2511_11530.integral_lt_variance_zipfPSSMeasure`:
    first-moment threshold `2 < α`, mean `r * (ζ(α - 1) / ζ(α))`, square-integrability for
    `3 < α`, variance `r * (ζ(α - 2) / ζ(α))`, and strict overdispersion `E[S] < Var(S)` for
    `3 < α` and `r ≠ 0`.
- **Zero-truncation preservation and Mixed Poisson representation (Corollary 1)**:
  - `Papers.arxiv_2511_11530.zipfMeasure_singleton_zero_ne_one`,
    `Papers.arxiv_2511_11530.cond_compl_zero_zipfMeasure`,
    `Papers.arxiv_2511_11530.zipfPSSMixingMeasure`,
    `Papers.arxiv_2511_11530.zipfPSSMixingMeasure_def`,
    `Papers.arxiv_2511_11530.isProbabilityMeasure_zipfPSSMixingMeasure`,
    `Papers.arxiv_2511_11530.zipfPSSMeasure_eq_mixedPoissonMeasure`,
    `Papers.arxiv_2511_11530.isMixedPoisson_zipfPSSMeasure_of_one_lt`,
    `Papers.arxiv_2511_11530.isMixedPoisson_zipfPSSMeasure`,
    `Papers.arxiv_2511_11530.isMixedPoisson_zipfPSSMeasure_of_real_pos`:
    equality of `zipfMeasure α` with its zero-truncated version `(zipfMeasure α)[|{0}ᶜ]`,
    explicit subordinator mixing law `zipfPSSMixingMeasure α r` on `ℝ≥0`, measure-level mixed
    Poisson identity for `1 < α`, general `IsMixedPoisson` membership for `1 < α`, and the
    Corollary 1 specializations for `2 < α` and `0 < r` (both `ℝ≥0` and `ℝ` positive rate forms).
- **Concrete benchmark witnesses**:
  - `Papers.arxiv_2511_11530.zipfPSS_two_one_isMixedPoisson_witness`:
    infinite-mean witness at `α = 2, r = 1` verifying `IsMixedPoisson (zipfPSSMeasure 2 1)` and
    non-integrability of the count.
  - `Papers.arxiv_2511_11530.zipfPSS_four_two_overdispersed_witness`:
    finite-variance witness at `α = 4, r = 2` verifying `IsMixedPoisson (zipfPSSMeasure 4 2)`,
    exact mean `2 * ζ(3) / ζ(4)`, exact variance `2 * ζ(2) / ζ(4)`, and strict overdispersion.

## Source correspondence

- `template.tex` (`arXiv:2511.11530v1`, Section 3
  `\label{sec_zipfContrib}`, lines 327–336):
  - Zipf-PSS definition (`\cite{duarte2020zipf}`, lines 139, 327, 334):
    `zipfPSSMeasure`, `zipfPSSMeasure_def`, `zipfPSSMeasure_zero`,
    `isProbabilityMeasure_zipfPSSMeasure`, `pgf_zipfPSSMeasure`, `pgf_zipfPSSMeasure_eq_polylog`.
  - Finite mean for `α > 2` (line 334) and second-moment / overdispersion regime `α > 3`:
    `integrable_natCast_zipfPSSMeasure_iff`, `integrable_natCast_zipfPSSMeasure`,
    `integral_natCast_zipfPSSMeasure`, `memLp_two_natCast_zipfPSSMeasure`,
    `variance_natCast_zipfPSSMeasure`, `integral_lt_variance_zipfPSSMeasure`.
  - Zero-truncation invariance of Zipf (line 334):
    `zipfMeasure_singleton_zero_ne_one`, `cond_compl_zero_zipfMeasure`.
  - Corollary 1 (`\label{sec_zipfContrib}`, lines 329–336) via Valero et al. (2013) Theorem 3:
    `zipfPSSMixingMeasure`, `isProbabilityMeasure_zipfPSSMixingMeasure`,
    `zipfPSSMeasure_eq_mixedPoissonMeasure`, `isMixedPoisson_zipfPSSMeasure_of_one_lt`,
    `isMixedPoisson_zipfPSSMeasure`, `isMixedPoisson_zipfPSSMeasure_of_real_pos`.

## Formalization notes

None (the finite-mean condition `2 < α` and positive-rate condition `0 < r` in Corollary 1 are not
needed for the subordinator sufficiency proof, which yields `IsMixedPoisson` for all `1 < α` and
all `r : ℝ≥0`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2511_11530

/-! ### Zipf-PSS Law and Probability-Generating Function -/

/-- The Zipf-Poisson Stopped Sum (`Zipf-PSS`) distribution with Zipf exponent `α` and Poisson rate
`r`, defined as the compound Poisson law `compoundPoissonMeasure r (zipfMeasure α)` on `ℕ`. -/
def zipfPSSMeasure (α : ℝ) (r : ℝ≥0) : Measure ℕ :=
  TauCeti.Probability.compoundPoissonMeasure r (TauCeti.Probability.zipfMeasure α)

/-- Definitional unfolding of `Papers.arxiv_2511_11530.zipfPSSMeasure`. -/
lemma zipfPSSMeasure_def (α : ℝ) (r : ℝ≥0) :
    zipfPSSMeasure α r =
      TauCeti.Probability.compoundPoissonMeasure r (TauCeti.Probability.zipfMeasure α) :=
  rfl

/-- At Poisson rate `0`, `zipfPSSMeasure α 0` degenerates to the point mass `Measure.dirac 0`. -/
@[simp]
theorem zipfPSSMeasure_zero (α : ℝ) : zipfPSSMeasure α 0 = Measure.dirac 0 := by
  rw [zipfPSSMeasure_def, TauCeti.Probability.compoundPoissonMeasure_zero]

/-- For `1 < α` and any rate `r : ℝ≥0`, `zipfPSSMeasure α r` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_zipfPSSMeasure {α : ℝ} (hα : 1 < α) (r : ℝ≥0) :
    IsProbabilityMeasure (zipfPSSMeasure α r) := by
  have hprob := isProbabilityMeasure_zipf hα
  rw [zipfPSSMeasure_def]
  infer_instance

/-- On `|z| ≤ 1`, the PGF of `zipfPSSMeasure α r` for `1 < α` is
`exp (r * (pgf id (zipfMeasure α) z - 1))`. -/
theorem pgf_zipfPSSMeasure {α : ℝ} (hα : 1 < α) (r : ℝ≥0) {z : ℝ} (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf id (zipfPSSMeasure α r) z =
      Real.exp
        ((r : ℝ) * (TauCeti.Probability.pgf id (TauCeti.Probability.zipfMeasure α) z - 1)) := by
  have hprob := isProbabilityMeasure_zipf hα
  rw [zipfPSSMeasure_def]
  exact pgf_compoundPoissonMeasure_of_abs_le_one r (TauCeti.Probability.zipfMeasure α) hz

/-- Polylogarithm PGF formula for `zipfPSSMeasure α r`: for `1 < α` and `|z| < 1`,
`pgf id (zipfPSSMeasure α r) z = exp (r * ((polylog α z / polylog α 1).re - 1))`. -/
theorem pgf_zipfPSSMeasure_eq_polylog {α : ℝ} (hα : 1 < α) (r : ℝ≥0) {z : ℝ} (hz : |z| < 1) :
    TauCeti.Probability.pgf id (zipfPSSMeasure α r) z =
      Real.exp ((r : ℝ) *
        ((Complex.polylog (α : ℂ) (z : ℂ) / Complex.polylog (α : ℂ) 1).re - 1)) := by
  rw [pgf_zipfPSSMeasure hα r hz.le, zipf_pgf_eq_polylog_div hα hz.le]

/-! ### Moments, Variance, and Strict Overdispersion of Zipf-PSS -/

/-- Exact first-moment threshold for `zipfPSSMeasure α r` at positive rate `r ≠ 0`:
for `1 < α`, the count is integrable if and only if `2 < α`. -/
theorem integrable_natCast_zipfPSSMeasure_iff {α : ℝ} (hα : 1 < α) {r : ℝ≥0} (hr : r ≠ 0) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (zipfPSSMeasure α r) ↔ 2 < α := by
  have hprob := isProbabilityMeasure_zipf hα
  have hmap : (zipfPSSMeasure α r).map (Nat.cast : ℕ → ℝ) =
      TauCeti.Probability.compoundPoissonMeasure r
        ((TauCeti.Probability.zipfMeasure α).map (Nat.cast : ℕ → ℝ)) := by
    rw [zipfPSSMeasure_def]
    exact TauCeti.Probability.map_compoundPoissonMeasure r (TauCeti.Probability.zipfMeasure α)
      (Nat.castAddMonoidHom ℝ) Measurable.of_discrete
  have hmem := TauCeti.Probability.memLp_id_compoundPoissonMeasure_iff
    (μ := (TauCeti.Probability.zipfMeasure α).map (Nat.cast : ℕ → ℝ))
    (p := 1) (by simp) hr
  rw [memLp_one_iff_integrable, memLp_one_iff_integrable, ← hmap, zipf_mean_integrable_iff hα]
    at hmem
  exact (integrable_map_measure aestronglyMeasurable_id
    Measurable.of_discrete.aemeasurable).symm.trans hmem

/-- For `2 < α` and any rate `r : ℝ≥0`, `zipfPSSMeasure α r` has a finite first moment on `ℕ`. -/
theorem integrable_natCast_zipfPSSMeasure {α : ℝ} (hα : 2 < α) (r : ℝ≥0) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (zipfPSSMeasure α r) := by
  have hα1 : 1 < α := by linarith
  have hprob := isProbabilityMeasure_zipf hα1
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (TauCeti.Probability.zipfMeasure α) :=
    (zipf_mean_natCast_integrable_iff hα1).mpr hα
  rw [zipfPSSMeasure_def]
  exact integrable_natCast_compoundPoissonMeasure r hint

/-- For `2 < α` and any rate `r : ℝ≥0`, the mean of `zipfPSSMeasure α r` equals
`(r : ℝ) * ((riemannZeta (α - 1)).re / (riemannZeta α).re)`. -/
theorem integral_natCast_zipfPSSMeasure {α : ℝ} (hα : 2 < α) (r : ℝ≥0) :
    ∫ k : ℕ, (k : ℝ) ∂zipfPSSMeasure α r =
      (r : ℝ) * ((riemannZeta (α - 1)).re / (riemannZeta α).re) := by
  have hα1 : 1 < α := by linarith
  have hprob := isProbabilityMeasure_zipf hα1
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (TauCeti.Probability.zipfMeasure α) :=
    (zipf_mean_natCast_integrable_iff hα1).mpr hα
  rw [zipfPSSMeasure_def, integral_natCast_compoundPoissonMeasure r hint,
    zipf_mean_natCast_eq hα]

/-- For `3 < α` and any rate `r : ℝ≥0`, `zipfPSSMeasure α r` has finite second moment (`L²`). -/
theorem memLp_two_natCast_zipfPSSMeasure {α : ℝ} (hα : 3 < α) (r : ℝ≥0) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (zipfPSSMeasure α r) := by
  have hα1 : 1 < α := by linarith
  have hprob := isProbabilityMeasure_zipf hα1
  have hmem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (TauCeti.Probability.zipfMeasure α) :=
    (zipf_var_natCast_finite_iff hα1).mpr hα
  rw [zipfPSSMeasure_def]
  exact memLp_two_natCast_compoundPoissonMeasure r hmem

/-- For `3 < α` and any rate `r : ℝ≥0`, the variance of `zipfPSSMeasure α r` equals
`(r : ℝ) * ((riemannZeta (α - 2)).re / (riemannZeta α).re)`. -/
theorem variance_natCast_zipfPSSMeasure {α : ℝ} (hα : 3 < α) (r : ℝ≥0) :
    variance (fun k : ℕ ↦ (k : ℝ)) (zipfPSSMeasure α r) =
      (r : ℝ) * ((riemannZeta (α - 2)).re / (riemannZeta α).re) := by
  have hα1 : 1 < α := by linarith
  have hprob := isProbabilityMeasure_zipf hα1
  have hmem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (TauCeti.Probability.zipfMeasure α) :=
    (zipf_var_natCast_finite_iff hα1).mpr hα
  have hsq : ∫ k : ℕ, (k : ℝ) ^ 2 ∂TauCeti.Probability.zipfMeasure α =
      (riemannZeta (α - 2)).re / (riemannZeta α).re := by
    simpa using zipf_moment_natCast_eq (α := α) (k := 2) (by norm_num; linarith)
  rw [zipfPSSMeasure_def, variance_natCast_compoundPoissonMeasure r hmem, hsq]

/-- Strict overdispersion of `zipfPSSMeasure α r`: for `3 < α` and positive rate `r ≠ 0`,
`E[S] < Var(S)`. -/
theorem integral_lt_variance_zipfPSSMeasure {α : ℝ} (hα : 3 < α) {r : ℝ≥0} (hr : r ≠ 0) :
    ∫ k : ℕ, (k : ℝ) ∂zipfPSSMeasure α r <
      variance (fun k : ℕ ↦ (k : ℝ)) (zipfPSSMeasure α r) := by
  have hα1 : 1 < α := by linarith
  have hα2 : 2 < α := by linarith
  rw [integral_natCast_zipfPSSMeasure hα2 r, variance_natCast_zipfPSSMeasure hα r]
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hζ_pos : 0 < (riemannZeta α).re := zero_lt_one.trans (one_lt_riemannZeta_re_of_one_lt hα1)
  have hanti : (riemannZeta (α - 1)).re < (riemannZeta (α - 2)).re := by
    simpa [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat] using
      riemannZeta_re_strictAntiOn (Set.mem_Ioi.mpr (by linarith : 1 < α - 2))
        (Set.mem_Ioi.mpr (by linarith : 1 < α - 1)) (by linarith : α - 2 < α - 1)
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hanti hζ_pos) hr_pos

/-! ### Zero-Truncation Invariance and Mixed Poisson Representation (Corollary 1) -/

/-- Every `zipfMeasure α` puts zero mass at `0`, so `zipfMeasure α {0} ≠ 1`. -/
theorem zipfMeasure_singleton_zero_ne_one (α : ℝ) :
    TauCeti.Probability.zipfMeasure α {0} ≠ 1 := by
  rw [TauCeti.Probability.zipfMeasure_singleton_zero]
  exact zero_ne_one

/-- Zero-truncation preservation for `zipfMeasure α`: for `1 < α`, conditioning `zipfMeasure α`
on `{0}ᶜ` leaves `zipfMeasure α` unchanged. -/
theorem cond_compl_zero_zipfMeasure {α : ℝ} (hα : 1 < α) :
    (TauCeti.Probability.zipfMeasure α)[|{0}ᶜ] = TauCeti.Probability.zipfMeasure α := by
  have hprob := isProbabilityMeasure_zipf hα
  have hcompl : TauCeti.Probability.zipfMeasure α ({0} : Set ℕ)ᶜ = 1 := by
    simp [prob_compl_eq_one_sub (measurableSet_singleton 0)]
  have hae : ∀ᵐ k : ℕ ∂TauCeti.Probability.zipfMeasure α, k ∈ ({0} : Set ℕ)ᶜ :=
    (TauCeti.Probability.ae_pos_zipfMeasure α).mono fun _ hk ↦ hk.ne'
  rw [ProbabilityTheory.cond, hcompl, inv_one, one_smul,
    Measure.restrict_eq_self_of_ae_mem hae]

/-- Explicit Mixed Poisson mixing measure on `ℝ≥0` for `zipfPSSMeasure α r`, given by the
unit-time subordinator law `compoundPoissonMixedZTPMixingMeasure r (zipfMeasure α)
(zipfZTPMixMeasure α)`. -/
def zipfPSSMixingMeasure (α : ℝ) (r : ℝ≥0) : Measure ℝ≥0 :=
  compoundPoissonMixedZTPMixingMeasure r (TauCeti.Probability.zipfMeasure α)
    (zipfZTPMixMeasure α)

/-- Definitional unfolding of `Papers.arxiv_2511_11530.zipfPSSMixingMeasure`. -/
lemma zipfPSSMixingMeasure_def (α : ℝ) (r : ℝ≥0) :
    zipfPSSMixingMeasure α r =
      compoundPoissonMixedZTPMixingMeasure r (TauCeti.Probability.zipfMeasure α)
        (zipfZTPMixMeasure α) :=
  rfl

/-- For `1 < α` and any rate `r : ℝ≥0`, `zipfPSSMixingMeasure α r` is a probability measure on
`ℝ≥0`. -/
theorem isProbabilityMeasure_zipfPSSMixingMeasure {α : ℝ} (hα : 1 < α) (r : ℝ≥0) :
    IsProbabilityMeasure (zipfPSSMixingMeasure α r) := by
  have hprob_z := isProbabilityMeasure_zipf hα
  have hprob_mix := isProbabilityMeasure_zipfZTPMixMeasure hα
  rw [zipfPSSMixingMeasure_def]
  exact isProbabilityMeasure_compoundPoissonMixedZTPMixingMeasure r
    (TauCeti.Probability.zipfMeasure α) (zipfZTPMixMeasure α)

/-- Explicit Mixed Poisson identity for `zipfPSSMeasure α r`: for `1 < α` and any `r : ℝ≥0`,
`zipfPSSMeasure α r = TauCeti.Probability.mixedPoissonMeasure (zipfPSSMixingMeasure α r)`. -/
theorem zipfPSSMeasure_eq_mixedPoissonMeasure {α : ℝ} (hα : 1 < α) (r : ℝ≥0) :
    zipfPSSMeasure α r =
      TauCeti.Probability.mixedPoissonMeasure (zipfPSSMixingMeasure α r) := by
  have hprob_z := isProbabilityMeasure_zipf hα
  have hprob_mix := isProbabilityMeasure_zipfZTPMixMeasure hα
  have hcond : (TauCeti.Probability.zipfMeasure α)[|{0}ᶜ] =
      mixedZTPoissonMeasure (zipfZTPMixMeasure α) := by
    rw [cond_compl_zero_zipfMeasure hα, zipfMeasure_eq_mixedZTPoissonMeasure hα]
  rw [zipfPSSMeasure_def, zipfPSSMixingMeasure_def]
  exact compoundPoissonMeasure_eq_mixedPoissonMeasure_of_cond_compl_zero r
    (zipfMeasure_singleton_zero_ne_one α) hcond

/-- General Mixed Poisson membership for `zipfPSSMeasure α r`: for every `1 < α` and `r : ℝ≥0`,
`zipfPSSMeasure α r` is a Mixed Poisson distribution (`IsMixedPoisson`). -/
theorem isMixedPoisson_zipfPSSMeasure_of_one_lt {α : ℝ} (hα : 1 < α) (r : ℝ≥0) :
    IsMixedPoisson (zipfPSSMeasure α r) :=
  ⟨zipfPSSMixingMeasure α r, isProbabilityMeasure_zipfPSSMixingMeasure hα r,
    zipfPSSMeasure_eq_mixedPoissonMeasure hα r⟩

/-- Mixed Poisson membership under the stronger hypotheses `2 < α` and `0 < r`:
`zipfPSSMeasure α r` is a Mixed Poisson distribution with finite strictly positive first
moment. -/
theorem isMixedPoisson_zipfPSSMeasure {α : ℝ} (hα : 2 < α) {r : ℝ≥0} (hr : 0 < r) :
    IsMixedPoisson (zipfPSSMeasure α r) ∧
      Integrable (fun k : ℕ ↦ (k : ℝ)) (zipfPSSMeasure α r) ∧
      0 < ∫ k : ℕ, (k : ℝ) ∂zipfPSSMeasure α r := by
  have hα1 : 1 < α := by linarith
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hζ1 : 0 < (riemannZeta ((α - 1 : ℝ) : ℂ)).re :=
    zero_lt_one.trans (one_lt_riemannZeta_re_of_one_lt (by linarith))
  have hζ0 : 0 < (riemannZeta (α : ℂ)).re :=
    zero_lt_one.trans (one_lt_riemannZeta_re_of_one_lt hα1)
  refine ⟨isMixedPoisson_zipfPSSMeasure_of_one_lt hα1 r,
    integrable_natCast_zipfPSSMeasure hα r, ?_⟩
  rw [integral_natCast_zipfPSSMeasure hα r]
  simpa using mul_pos hr_pos (div_pos hζ1 hζ0)

/-- Corollary 1 (real positive rate form): for any `2 < α` and `0 < lam`, the Zipf-Poisson
Stopped Sum distribution `zipfPSSMeasure α ⟨lam, hlam.le⟩` is a Mixed Poisson distribution
with finite strictly positive first moment. -/
theorem isMixedPoisson_zipfPSSMeasure_of_real_pos {α lam : ℝ} (hα : 2 < α) (hlam : 0 < lam) :
    IsMixedPoisson (zipfPSSMeasure α ⟨lam, hlam.le⟩) ∧
      Integrable (fun k : ℕ ↦ (k : ℝ)) (zipfPSSMeasure α ⟨lam, hlam.le⟩) ∧
      0 < ∫ k : ℕ, (k : ℝ) ∂zipfPSSMeasure α ⟨lam, hlam.le⟩ :=
  isMixedPoisson_zipfPSSMeasure hα (Subtype.mk_lt_mk.mpr hlam)

/-! ### Concrete Benchmark Witnesses -/

/-- Infinite-mean benchmark witness at `α = 2, r = 1`: `zipfPSSMeasure 2 1` is a genuine Mixed
Poisson distribution with explicit probability mixing measure `zipfPSSMixingMeasure 2 1`, even
though its first moment is infinite. -/
theorem zipfPSS_two_one_isMixedPoisson_witness :
    IsProbabilityMeasure (zipfPSSMixingMeasure 2 1) ∧
      zipfPSSMeasure 2 1 =
        TauCeti.Probability.mixedPoissonMeasure (zipfPSSMixingMeasure 2 1) ∧
      IsMixedPoisson (zipfPSSMeasure 2 1) ∧
      ¬ Integrable (fun k : ℕ ↦ (k : ℝ)) (zipfPSSMeasure 2 1) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  refine ⟨isProbabilityMeasure_zipfPSSMixingMeasure h2 1,
    zipfPSSMeasure_eq_mixedPoissonMeasure h2 1,
    isMixedPoisson_zipfPSSMeasure_of_one_lt h2 1, ?_⟩
  rw [integrable_natCast_zipfPSSMeasure_iff h2 one_ne_zero]
  norm_num

/-- Finite-variance benchmark witness at `α = 4, r = 2`: `zipfPSSMeasure 4 2` is a Mixed Poisson
distribution with exact mean `2 * ζ(3) / ζ(4)`, exact variance `2 * ζ(2) / ζ(4)`, and strict
overdispersion `E[S] < Var(S)`. -/
theorem zipfPSS_four_two_overdispersed_witness :
    IsMixedPoisson (zipfPSSMeasure 4 2) ∧
      ∫ k : ℕ, (k : ℝ) ∂zipfPSSMeasure 4 2 =
        2 * ((riemannZeta 3).re / (riemannZeta 4).re) ∧
      variance (fun k : ℕ ↦ (k : ℝ)) (zipfPSSMeasure 4 2) =
        2 * ((riemannZeta 2).re / (riemannZeta 4).re) ∧
      ∫ k : ℕ, (k : ℝ) ∂zipfPSSMeasure 4 2 <
        variance (fun k : ℕ ↦ (k : ℝ)) (zipfPSSMeasure 4 2) := by
  have h4_2 : (2 : ℝ) < 4 := by norm_num
  have h4_3 : (3 : ℝ) < 4 := by norm_num
  have h2_pos : (0 : ℝ≥0) < 2 := by norm_num
  refine ⟨(isMixedPoisson_zipfPSSMeasure h4_2 h2_pos).1, ?_, ?_,
    integral_lt_variance_zipfPSSMeasure h4_3 (by norm_num)⟩
  · simpa [show ((4 : ℂ) - 1) = 3 by norm_num] using integral_natCast_zipfPSSMeasure h4_2 2
  · simpa [show ((4 : ℂ) - 2) = 2 by norm_num] using variance_natCast_zipfPSSMeasure h4_3 2

end Papers.arxiv_2511_11530

end
