module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Delattre, Nicolas Fournier, "Markov
   Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm",
   arXiv:2501.08800, https://arxiv.org/abs/2501.08800, DOI: https://doi.org/10.1137/25m1726200.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.AsynchronousContractionExt

/-!
# General Asynchronous Convergence Result (Section 4)

This module provides paper-namespace recalls of Section 4 of Sylvain Delattre and
Nicolas Fournier, *Markov Decision Processes: On the Convergence of the Monte-Carlo First-Visit
Algorithm* (`arXiv:2501.08800`), backed directly by the paper-independent proofs in
`PaperLib.Probability.StochasticApproximation.AsynchronousContraction`:

1. **Assumption 10**: `OneSidedAsyncContraction`, recalling
   `ProbabilityTheory.IsOneSidedAsyncContraction`.
2. **Proposition 11**: `ae_tendsto_of_oneSidedAsyncContraction`, recalling
   `ProbabilityTheory.ae_tendsto_of_isOneSidedAsyncContraction_crossFiltration`, together with
   `stronglyMeasurable_iter_of_crossFiltration` recalling
   `ProbabilityTheory.stronglyMeasurable_of_crossFiltration_recursion`.
3. **Lemma 12**: `ae_tendsto_zero_of_random_robbinsMonro`, recalling
   `ProbabilityTheory.ae_tendsto_zero_of_random_robbinsMonro`.

## Main declarations

* `Papers.arxiv_2501_08800.OneSidedAsyncContraction`.
* `Papers.arxiv_2501_08800.ae_tendsto_of_oneSidedAsyncContraction`.
* `Papers.arxiv_2501_08800.stronglyMeasurable_iter_of_crossFiltration`.
* `Papers.arxiv_2501_08800.ae_tendsto_zero_of_random_robbinsMonro`.

## Source correspondence

* Section 4 (`\label{agp}`, Assumption 10 `\label{cgt}`, Proposition 11 `\label{gprop}`,
  Lemma 12 `\label{rm}`) in `3revision.tex` (lines 827–1040).
* Appendix A (`\label{qpkr}`, proof of Lemma 12 `\label{rm}`) in `3revision.tex` (lines 1714–1744).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2501_08800

/-- Paper-namespace recall of **Assumption 10** (`3revision.tex`, lines 833–846):
one-sided asynchronous contraction condition for $\mathcal{M} : \mathbf{F}(\mathcal{Y}, [0, 1])
\times \mathbf{F}(\mathcal{Y}, \mathbb{R}) \to \mathbf{F}(\mathcal{Y}, \mathbb{R})$ around $f_*$
with constants $\rho \in [0, 1)$ and $\beta \ge 0$. -/
abbrev OneSidedAsyncContraction {Y : Type*} [Fintype Y]
    (ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) (fStar : Y → ℝ) (ρ β : ℝ) : Prop :=
  ProbabilityTheory.IsOneSidedAsyncContraction ℳ fStar ρ β

/-- Paper-namespace recall of **Proposition 11** (`3revision.tex`, lines 855–889):
almost-sure coordinatewise convergence $\hat f_k(y) \to f_*(y)$ for all $y \in \mathcal{Y}$ under
Assumption 10 and a cross-coordinate family of $\sigma$-fields $(\mathcal{I}^k_y)_{k, y}$. -/
theorem ae_tendsto_of_oneSidedAsyncContraction
    {Ω Y : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype Y]
    {ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)} {fStar : Y → ℝ} {ρ β : ℝ}
    (hℳ : OneSidedAsyncContraction ℳ fStar ρ β)
    (ℐ : ℕ → Y → MeasurableSpace Ω)
    (hℐ_le : ∀ k y, ℐ k y ≤ m0) (hℐ_step : ∀ k y y', ℐ k y ≤ ℐ (k + 1) y')
    {fHat η ξ lam : ℕ → Ω → Y → ℝ}
    (hη_mem : ∀ k y, ∀ᵐ ω ∂μ, η k ω y ∈ Set.Icc 0 1)
    (hη_zero : ∀ y, ∀ᵐ ω ∂μ, Tendsto (fun k ↦ η k ω y) atTop (𝓝 0))
    (hlam_meas : ∀ k y, StronglyMeasurable[ℐ k y] (fun ω ↦ lam k ω y))
    (hlam_mem : ∀ k y, ∀ᵐ ω ∂μ, lam k ω y ∈ Set.Icc 0 1)
    (hlam_ns : ∀ y, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ lam k ω y))
    (hlam_sq : ∀ y, ∀ᵐ ω ∂μ, Summable (fun k ↦ (lam k ω y) ^ 2))
    (hξ_meas : ∀ k y, StronglyMeasurable[ℐ (k + 1) y] (fun ω ↦ ξ (k + 1) ω y))
    (hξ_L2 : ∀ k y, MemLp (fun ω ↦ ξ (k + 1) ω y) 2 μ)
    (hξ_zero : ∀ k y, μ[fun ω ↦ ξ (k + 1) ω y | ℐ k y] =ᵐ[μ] 0)
    (hξ_sq : ∃ C : ℝ, ∀ k y, μ[fun ω ↦ (ξ (k + 1) ω y) ^ 2 | ℐ k y] ≤ᵐ[μ] fun _ ↦ C)
    (hf_rec : ∀ k y, (fun ω ↦ fHat (k + 1) ω y) =ᵐ[μ]
      fun ω ↦ fHat k ω y +
        lam k ω y * (ℳ (η k ω) (fHat k ω) y - fHat k ω y + ξ (k + 1) ω y)) :
    ∀ᵐ ω ∂μ, ∀ y, Tendsto (fun k ↦ fHat k ω y) atTop (𝓝 (fStar y)) :=
  ProbabilityTheory.ae_tendsto_of_isOneSidedAsyncContraction_crossFiltration
    hℳ ℐ hℐ_le hℐ_step hη_mem hη_zero hlam_meas hlam_mem hlam_ns hlam_sq
    hξ_meas hξ_L2 hξ_zero hξ_sq hf_rec

/-- Inductive measurability of $\hat f_k(y)$ with respect to $\mathcal{I}^k_y$ in the first line of
the proof of Proposition 11 (`3revision.tex`, lines 923–924). -/
theorem stronglyMeasurable_iter_of_crossFiltration
    {Ω Y : Type*} {ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)}
    (ℐ : ℕ → Y → MeasurableSpace Ω) (hℐ_step : ∀ k y' y, ℐ k y' ≤ ℐ (k + 1) y)
    (hℳ_meas : ∀ y, Measurable (fun p : (Y → ℝ) × (Y → ℝ) ↦ ℳ p.1 p.2 y))
    {fHat η ξ lam : ℕ → Ω → Y → ℝ}
    (hf0 : ∀ y, StronglyMeasurable[ℐ 0 y] (fun ω ↦ fHat 0 ω y))
    (hη_meas : ∀ k y, StronglyMeasurable[ℐ k y] (fun ω ↦ η k ω y))
    (hlam_meas : ∀ k y, StronglyMeasurable[ℐ k y] (fun ω ↦ lam k ω y))
    (hξ_meas : ∀ k y, StronglyMeasurable[ℐ (k + 1) y] (fun ω ↦ ξ (k + 1) ω y))
    (hf_rec : ∀ k ω y, fHat (k + 1) ω y =
      fHat k ω y + lam k ω y * (ℳ (η k ω) (fHat k ω) y - fHat k ω y + ξ (k + 1) ω y)) :
    ∀ k y, StronglyMeasurable[ℐ k y] (fun ω ↦ fHat k ω y) :=
  ProbabilityTheory.stronglyMeasurable_of_crossFiltration_recursion
    ℐ hℐ_step hℳ_meas hf0 hη_meas hlam_meas hξ_meas hf_rec

/-- Paper-namespace recall of **Lemma 12** (`3revision.tex`, lines 910–920):
scalar random-step Robbins–Monro almost-sure convergence $Z_k \to 0$. -/
theorem ae_tendsto_zero_of_random_robbinsMonro
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ m0} {Z θ ζ : ℕ → Ω → ℝ}
    (hθ_adp : StronglyAdapted 𝒢 θ) (hθ_mem : ∀ k, ∀ᵐ ω ∂μ, θ k ω ∈ Set.Icc 0 1)
    (hθ_ns : ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ θ k ω))
    (hθ_sq : ∀ᵐ ω ∂μ, Summable (fun k ↦ (θ k ω) ^ 2))
    (hζ_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ζ (k + 1)))
    (hζ_L2 : ∀ k, MemLp (ζ (k + 1)) 2 μ)
    (hζ_zero : ∀ k, μ[ζ (k + 1) | 𝒢 k] =ᵐ[μ] 0)
    (hζ_sq : ∃ C : ℝ, ∀ k, μ[fun ω ↦ (ζ (k + 1) ω) ^ 2 | 𝒢 k] ≤ᵐ[μ] fun _ ↦ C)
    (hZ_rec : ∀ k, Z (k + 1) =ᵐ[μ] fun ω ↦ (1 - θ k ω) * Z k ω + θ k ω * ζ (k + 1) ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Z k ω) atTop (𝓝 0) :=
  ProbabilityTheory.ae_tendsto_zero_of_random_robbinsMonro
    hθ_adp hθ_mem hθ_ns hθ_sq hζ_meas hζ_L2 hζ_zero hζ_sq hZ_rec

end Papers.arxiv_2501_08800
