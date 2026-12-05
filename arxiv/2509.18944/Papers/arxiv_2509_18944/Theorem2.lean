module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadya Nabahi, Vladimir Shpilrain, "Easy estimates of Lyapunov exponents for random products of
matrices", arXiv:2509.18944v5 (2026-07-28), https://arxiv.org/abs/2509.18944. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Ergodic.ExtendedSubadditive
public import Papers.arxiv_2509_18944.Theorem1

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.Convex.Integral

/-!
# Lyapunov Exponents, Norm Invariance, and Upper-Bound Principles (`arXiv:2509.18944v5`)

This module formalizes the maximal Lyapunov exponent, matrix-norm invariance, `n`-th root growth
characterization, upper-bound principles, and the main theorem bounding the Lyapunov exponent by
the logarithm of the Perron–Frobenius eigenvalue of the expectation matrix following Nabahi and
Shpilrain (`arXiv:2509.18944v5`):

1. **Extended subadditive cocycle and maximal Lyapunov exponent**:
   `logNormCocycle` evaluates `MeasureTheory.erealLog` on the submultiplicative scaled max norm
   `scaledMaxNorm (randMatProd mats n ω)` without positivity restrictions (taking value `⊥` when
   the product vanishes). Over a finite discrete alphabet, it forms an extended subadditive cocycle
   over the one-sided shift (`isExtendedSubadditiveCocycle_logNormCocycle`), and its normalized
   trajectory converges `prodLaw ν`-almost everywhere to the deterministic constant
   `lyapunovExponent mats ν ∈ [-∞, ∞)` (`ae_tendsto_erealLog_scaledMaxNorm_div_lyapunovExponent`).
2. **Norm invariance and `n`-th root limit**:
   By finite-dimensional norm equivalence (`exists_norm_equiv_matrixMaxNorm`), the almost-sure
   logarithmic growth rate `(1 / n) * erealLog ‖W_n‖` and `n`-th root limit `‖W_n‖ ^ (1 / n)` are
   independent of the chosen vector-space norm on `Matrix ι ι ℝ`
   (`ae_tendsto_erealLog_norm_div_lyapunovExponent`, `ae_tendsto_rpow_inv_norm_lyapunovExponent`).
3. **Submultiplicative finite-step and Borel–Cantelli upper bounds**:
   `lyapunovExponent_le_div_integral_log_of_submult` bounds the Lyapunov exponent above by
   `(1 / n) * ∫ log ‖W_n‖` at any horizon `n ≥ 1` where `‖W_n‖ > 0` for a submultiplicative norm,
   using Birkhoff's pointwise ergodic theorem along `(shift κ)^[n]`. When expected max norms grow at
   most geometrically (`∫ matrixMaxNorm W_n ≤ c₂ * μ ^ n`), Markov's inequality and Borel–Cantelli
   yield `lyapunovExponent mats ν ≤ Real.log μ` without assuming nonzero sample products
   (`lyapunovExponent_le_erealLog_of_integral_matrixMaxNorm_le`).
4. **Jensen's inequality and Kingman intermediate chain**:
   Under positive sample products, `ConcaveOn.le_map_integral` on `Set.Ici δ` yields
   `∫ log F(n) ≤ log (∫ F(n))` (`integral_log_matrixMaxNorm_le_log_integral`,
   `integral_log_scaledMaxNorm_le_log_integral`), and under bounded-below normalized expectations
   the extended Lyapunov exponent agrees with Kingman's real subadditive time constant
   (`lyapunovExponent_eq_subadditiveConstant_log_scaledMaxNorm`).
5. **Main Lyapunov exponent upper bound (`\label{thm2}`, arbitrary real and nonnegative factors)**:
   Combining `Theorem1` (`expected_matrixMaxNorm_le_const_mul_perronRoot_abs_add_eps`) with
   `lyapunovExponent_le_erealLog_of_integral_matrixMaxNorm_le` proves
   `lyapunovExponent mats ν ≤ erealLog (Matrix.perronRoot (absExpectationMatrix mats ν))` and
   `lyapunovExponent mats ν ≤ (Real.log μ : EReal)` for arbitrary signed real factor matrices
   (`lyapunovExponent_le_erealLog_perronRoot_abs`, `lyapunovExponent_le_erealLog`,
   `ae_tendsto_erealLog_norm_le_log`) without distinct-eigenvalue hypotheses, together with binary
   `(A, B, p)` specializations (`binaryLyapunovExponent_le_erealLog_perronRoot_abs`,
   `binaryLyapunovExponent_le_erealLog`), nonnegative specializations
   (`lyapunovExponent_le_erealLog_of_nonneg`, `lyapunovExponent_le_erealLog_of_nonneg_of_pos`,
   `binaryLyapunovExponent_le_erealLog_of_nonneg`,
   `binaryLyapunovExponent_le_erealLog_of_nonneg_of_pos`,
   `ae_tendsto_erealLog_norm_le_log_of_nonneg_of_pos`), and concrete `2 × 2` non-vacuity witnesses
   (`exists_signed_binaryLyapunovExponent_le_log_witness`,
   `exists_binaryLyapunovExponent_le_log_witness`).

## Main declarations

* `Papers.arxiv_2509_18944.logNormCocycle`,
  `Papers.arxiv_2509_18944.isExtendedSubadditiveCocycle_logNormCocycle`
* `Papers.arxiv_2509_18944.lyapunovExponent`,
  `Papers.arxiv_2509_18944.binaryLyapunovExponent`,
  `Papers.arxiv_2509_18944.ae_tendsto_erealLog_scaledMaxNorm_div_lyapunovExponent`
* `Papers.arxiv_2509_18944.ae_tendsto_erealLog_matrixMaxNorm_div_lyapunovExponent`,
  `Papers.arxiv_2509_18944.ae_tendsto_erealLog_norm_div_lyapunovExponent`,
  `Papers.arxiv_2509_18944.ae_tendsto_erealLog_norm_div_lyapunovExponent_of_linearEquiv`,
  `Papers.arxiv_2509_18944.ae_tendsto_rpow_inv_norm_lyapunovExponent_of_linearEquiv`,
  `Papers.arxiv_2509_18944.ae_tendsto_rpow_inv_norm_lyapunovExponent`,
  `Papers.arxiv_2509_18944.log_ite_exp_lyapunovExponent_of_ne_bot`
* `Papers.arxiv_2509_18944.lyapunovExponent_le_div_integral_log_of_submult`,
  `Papers.arxiv_2509_18944.lyapunovExponent_le_erealLog_of_integral_matrixMaxNorm_le`
* `Papers.arxiv_2509_18944.integral_log_matrixMaxNorm_le_log_integral`,
  `Papers.arxiv_2509_18944.integral_log_scaledMaxNorm_le_log_integral`,
  `Papers.arxiv_2509_18944.lyapunovExponent_eq_subadditiveConstant_log_scaledMaxNorm`,
  `Papers.arxiv_2509_18944.lyapunovExponent_le_div_log_integral_scaledMaxNorm`
* `Papers.arxiv_2509_18944.lyapunovExponent_le_erealLog_perronRoot_abs`,
  `Papers.arxiv_2509_18944.lyapunovExponent_le_erealLog`,
  `Papers.arxiv_2509_18944.ae_tendsto_erealLog_norm_le_log`,
  `Papers.arxiv_2509_18944.lyapunovExponent_le_erealLog_of_nonneg`,
  `Papers.arxiv_2509_18944.lyapunovExponent_le_erealLog_of_nonneg_of_pos`,
  `Papers.arxiv_2509_18944.ae_tendsto_erealLog_norm_le_log_of_nonneg_of_pos`
* `Papers.arxiv_2509_18944.binaryLyapunovExponent_le_erealLog_perronRoot_abs`,
  `Papers.arxiv_2509_18944.binaryLyapunovExponent_le_erealLog`,
  `Papers.arxiv_2509_18944.binaryLyapunovExponent_le_erealLog_of_nonneg`,
  `Papers.arxiv_2509_18944.binaryLyapunovExponent_le_erealLog_of_nonneg_of_pos`
* `Papers.arxiv_2509_18944.exists_signed_binaryLyapunovExponent_le_log_witness`,
  `Papers.arxiv_2509_18944.exists_binaryLyapunovExponent_le_log_witness`

## Source correspondence

* `Lyapunov_exp.tex` (`arXiv:2509.18944v5`, 2026-07-28):
  * `Theorem 1` (`\label{thm2}`, L103-110): upper bound `λ ≤ log μ` with probability 1 for random
    products of arbitrary real matrices `A, B` via `M̄ = p |A| + (1 - p) |B|` (and its
    generalization to finite collections `{A_1, …, A_k}` at L110), formalized in
    `lyapunovExponent_le_erealLog_perronRoot_abs`, `lyapunovExponent_le_erealLog`,
    `ae_tendsto_erealLog_norm_le_log`, `binaryLyapunovExponent_le_erealLog_perronRoot_abs`,
    `binaryLyapunovExponent_le_erealLog`, and their nonnegative specializations
    `lyapunovExponent_le_erealLog_of_nonneg`, `lyapunovExponent_le_erealLog_of_nonneg_of_pos`,
    `ae_tendsto_erealLog_norm_le_log_of_nonneg_of_pos`,
    `binaryLyapunovExponent_le_erealLog_of_nonneg`, and
    `binaryLyapunovExponent_le_erealLog_of_nonneg_of_pos`.
  * `Section 3` (`\label{upper}`, L283-326):
    Furstenberg–Kesten logarithmic and `n`-th root formulas for the maximal Lyapunov exponent
    across matrix norms, Kingman subadditive time-constant inequality, Jensen's inequality on
    `log F(n)`, and upper bounds from
    expected norm growth.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Topology Papers.arxiv_2509_18944

namespace Papers.arxiv_2509_18944

/-! ### Part 1: Finite-prefix measurability, integrability, and positivity helpers -/

section PrefixHelpers

private lemma nonempty_of_isProbabilityMeasure {κ : Type*} [MeasurableSpace κ]
    (ν : Measure κ) [IsProbabilityMeasure ν] : Nonempty κ := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have huniv : (Set.univ : Set κ) = ∅ := Set.eq_empty_of_isEmpty Set.univ
  have h1 : ν Set.univ = 1 := measure_univ
  rw [huniv, measure_empty] at h1
  exact zero_ne_one h1

private def extendPrefix {κ : Type*} (n : ℕ) (c₀ : κ) (u : Finset.range n → κ) : ℕ → κ :=
  fun k ↦ if hk : k < n then u ⟨k, Finset.mem_range.mpr hk⟩ else c₀

private lemma randMatProd_extendPrefix_restrict {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (mats : κ → Matrix ι ι ℝ) (n : ℕ) (c₀ : κ) (ω : ℕ → κ) :
    randMatProd mats n (extendPrefix n c₀ ((Finset.range n).restrict ω)) =
      randMatProd mats n ω :=
  randMatProd_congr mats n fun k hk ↦ by simp [extendPrefix, hk]

private lemma measurable_comp_randMatProd {κ ι α : Type*} [MeasurableSpace κ] [Finite κ]
    [DiscreteMeasurableSpace κ] [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (mats : κ → Matrix ι ι ℝ) (n : ℕ) (ψ : Matrix ι ι ℝ → α) :
    Measurable (fun ω : ℕ → κ ↦ ψ (randMatProd mats n ω)) := by
  rcases isEmpty_or_nonempty κ with hemp | hne
  · exact Measurable.of_discrete
  · obtain ⟨c₀⟩ := hne
    have hres : Measurable ((Finset.range n).restrict : (ℕ → κ) → (Finset.range n → κ)) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1
    have hfin : Measurable (fun u : Finset.range n → κ ↦
        ψ (randMatProd mats n (extendPrefix n c₀ u))) :=
      Measurable.of_discrete
    have heq : (fun ω : ℕ → κ ↦ ψ (randMatProd mats n ω)) =
        (fun u : Finset.range n → κ ↦ ψ (randMatProd mats n (extendPrefix n c₀ u))) ∘
          (Finset.range n).restrict := by
      funext ω
      simp [randMatProd_extendPrefix_restrict]
    rw [heq]
    exact hfin.comp hres

private lemma integrable_comp_randMatProd {κ ι : Type*} [MeasurableSpace κ] [Finite κ]
    [DiscreteMeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) (n : ℕ) (ψ : Matrix ι ι ℝ → ℝ) :
    Integrable (fun ω : ℕ → κ ↦ ψ (randMatProd mats n ω)) (prodLaw ν) := by
  rcases isEmpty_or_nonempty κ with hemp | hne
  · exact Integrable.of_finite
  · obtain ⟨c₀⟩ := hne
    cases nonempty_fintype (Finset.range n → κ)
    refine Integrable.of_bound (measurable_comp_randMatProd mats n ψ).aestronglyMeasurable
      (∑ u : Finset.range n → κ, |ψ (randMatProd mats n (extendPrefix n c₀ u))|)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, ← randMatProd_extendPrefix_restrict mats n c₀ ω]
    exact Finset.single_le_sum
      (f := fun u : Finset.range n → κ ↦ |ψ (randMatProd mats n (extendPrefix n c₀ u))|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ((Finset.range n).restrict ω))

private lemma exists_pos_le_comp_randMatProd {κ ι : Type*} [MeasurableSpace κ] [Finite κ]
    [Fintype ι] [DecidableEq ι] (mats : κ → Matrix ι ι ℝ) (ν : Measure κ)
    [IsProbabilityMeasure ν] (n : ℕ) {ψ : Matrix ι ι ℝ → ℝ}
    (hpos : ∀ ω : ℕ → κ, 0 < ψ (randMatProd mats n ω)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ω : ℕ → κ, δ ≤ ψ (randMatProd mats n ω) := by
  have : Nonempty κ := nonempty_of_isProbabilityMeasure ν
  obtain ⟨c₀⟩ := ‹Nonempty κ›
  cases nonempty_fintype (Finset.range n → κ)
  let g : (Finset.range n → κ) → ℝ := fun u ↦ ψ (randMatProd mats n (extendPrefix n c₀ u))
  refine ⟨Finset.univ.inf' Finset.univ_nonempty g, ?_, fun ω ↦ ?_⟩
  · rw [Finset.lt_inf'_iff]
    exact fun u _ ↦ hpos (extendPrefix n c₀ u)
  · rw [← randMatProd_extendPrefix_restrict mats n c₀ ω]
    exact Finset.inf'_le g (Finset.mem_univ ((Finset.range n).restrict ω))

end PrefixHelpers

/-! ### Part 2: Extended subadditive cocycle and maximal Lyapunov exponent -/

section LyapunovDefs

section CocycleAlgebraic

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extended-real logarithmic norm cocycle `erealLog (scaledMaxNorm (randMatProd mats n ω))`
taking values in `[-∞, ∞)` without requiring invertibility or positivity of matrix products. -/
noncomputable def logNormCocycle (mats : κ → Matrix ι ι ℝ) (n : ℕ) (ω : ℕ → κ) : EReal :=
  MeasureTheory.erealLog (scaledMaxNorm (randMatProd mats n ω))

/-- Explicit unfolding of `logNormCocycle`. -/
theorem logNormCocycle_def (mats : κ → Matrix ι ι ℝ) :
    logNormCocycle mats =
      fun n ω ↦ MeasureTheory.erealLog (scaledMaxNorm (randMatProd mats n ω)) := by
  rfl

/-- Pointwise evaluation of `logNormCocycle`. -/
theorem logNormCocycle_apply (mats : κ → Matrix ι ι ℝ) (n : ℕ) (ω : ℕ → κ) :
    logNormCocycle mats n ω =
      MeasureTheory.erealLog (scaledMaxNorm (randMatProd mats n ω)) := by
  rfl

/-- `logNormCocycle` never takes the value `⊤`. -/
theorem logNormCocycle_ne_top (mats : κ → Matrix ι ι ℝ) (n : ℕ) (ω : ℕ → κ) :
    logNormCocycle mats n ω ≠ ⊤ :=
  MeasureTheory.erealLog_ne_top _

/-- Pointwise subadditivity of `logNormCocycle` along iterates of the one-sided shift. -/
theorem logNormCocycle_add_le (mats : κ → Matrix ι ι ℝ) (m n : ℕ) (ω : ℕ → κ) :
    logNormCocycle mats (m + n) ω ≤
      logNormCocycle mats m ω + logNormCocycle mats n ((TauCeti.Probability.shift κ)^[m] ω) := by
  rw [logNormCocycle_apply, logNormCocycle_apply, logNormCocycle_apply, randMatProd_add,
    ← MeasureTheory.erealLog_mul (scaledMaxNorm_nonneg _) (scaledMaxNorm_nonneg _)]
  exact MeasureTheory.erealLog_mono (scaledMaxNorm_mul_le _ _)

end CocycleAlgebraic

section CocycleMeasure

variable {κ ι : Type*} [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]

/-- Over a finite discrete alphabet `κ`, `logNormCocycle mats` is an extended subadditive cocycle
over `TauCeti.Probability.shift κ` with respect to `prodLaw ν`. -/
theorem isExtendedSubadditiveCocycle_logNormCocycle [Finite κ] [DiscreteMeasurableSpace κ]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) :
    MeasureTheory.IsExtendedSubadditiveCocycle (TauCeti.Probability.shift κ)
      (logNormCocycle mats) (prodLaw ν) := by
  refine MeasureTheory.IsExtendedSubadditiveCocycle.of_forall_le
    (fun n _ ↦ measurable_comp_randMatProd mats n (MeasureTheory.erealLog ∘ scaledMaxNorm))
    (fun n _ ω ↦ logNormCocycle_ne_top mats n ω)
    (integrable_comp_randMatProd mats ν 1
      (fun M ↦ max (MeasureTheory.erealLog (scaledMaxNorm M)).toReal 0))
    (fun m n _ _ ω ↦ logNormCocycle_add_le mats m n ω)

/-- Maximal Lyapunov exponent `λ ∈ [-∞, ∞)` of the i.i.d. random matrix product driven by `mats`
and `ν`, defined as the infimum over truncation slopes `M : ℕ` of Kingman's subadditive constant
for `truncatedCocycle (logNormCocycle mats) M` under `prodLaw ν`. -/
noncomputable def lyapunovExponent (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) : EReal :=
  ⨅ M : ℕ,
    (MeasureTheory.subadditiveConstant
      (MeasureTheory.truncatedCocycle (logNormCocycle mats) M) (prodLaw ν) : EReal)

/-- Explicit unfolding of `lyapunovExponent`. -/
theorem lyapunovExponent_def (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) :
    lyapunovExponent mats ν =
      ⨅ M : ℕ,
        (MeasureTheory.subadditiveConstant
          (MeasureTheory.truncatedCocycle (logNormCocycle mats) M) (prodLaw ν) : EReal) := by
  rfl

/-- `lyapunovExponent mats ν` never takes the value `⊤`. -/
@[simp]
theorem lyapunovExponent_ne_top (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) :
    lyapunovExponent mats ν ≠ ⊤ := by
  have hle : lyapunovExponent mats ν ≤
      (MeasureTheory.subadditiveConstant
        (MeasureTheory.truncatedCocycle (logNormCocycle mats) 0) (prodLaw ν) : EReal) :=
    iInf_le (fun M : ℕ ↦ (MeasureTheory.subadditiveConstant
      (MeasureTheory.truncatedCocycle (logNormCocycle mats) M) (prodLaw ν) : EReal)) 0
  exact (hle.trans_lt (EReal.coe_lt_top _)).ne

/-- `lyapunovExponent mats ν` is strictly less than `⊤`. -/
@[simp]
theorem lyapunovExponent_lt_top (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) :
    lyapunovExponent mats ν < ⊤ :=
  (lyapunovExponent_ne_top mats ν).lt_top

/-- **Almost-sure convergence to the Lyapunov exponent** (in `scaledMaxNorm`): for a probability
measure `ν` on a finite discrete alphabet `κ`, `erealLog (scaledMaxNorm (randMatProd mats n ω)) / n`
converges `prodLaw ν`-almost everywhere to `lyapunovExponent mats ν`. -/
theorem ae_tendsto_erealLog_scaledMaxNorm_div_lyapunovExponent
    [Finite κ] [DiscreteMeasurableSpace κ]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂(prodLaw ν),
      Tendsto
        (fun n : ℕ ↦
          MeasureTheory.erealLog (scaledMaxNorm (randMatProd mats n ω)) / (n : EReal))
        atTop (𝓝 (lyapunovExponent mats ν)) := by
  have hT := measurePreserving_shift_prodLaw ν
  have herg := ergodic_shift_prodLaw ν
  have hF := isExtendedSubadditiveCocycle_logNormCocycle mats ν
  have hconst : ∀ᵐ ω ∂(prodLaw ν), ∀ M : ℕ,
      MeasureTheory.subadditiveLimit (TauCeti.Probability.shift κ)
        (MeasureTheory.truncatedCocycle (logNormCocycle mats) M) (prodLaw ν) ω =
        MeasureTheory.subadditiveConstant
          (MeasureTheory.truncatedCocycle (logNormCocycle mats) M) (prodLaw ν) :=
    ae_all_iff.mpr fun M ↦
      herg.subadditiveLimit_ae_eq_subadditiveConstant
        (hT.isSubadditiveCocycle_truncatedCocycle hF M)
        (hT.bddBelow_integral_div_truncatedCocycle hF M)
  filter_upwards [MeasureTheory.ae_tendsto_extendedSubadditiveLimit hT hF, hconst] with ω ht hM
  have hlim_eq : MeasureTheory.extendedSubadditiveLimit (TauCeti.Probability.shift κ)
      (logNormCocycle mats) (prodLaw ν) ω = lyapunovExponent mats ν := by
    rw [MeasureTheory.extendedSubadditiveLimit_def, lyapunovExponent_def]
    exact iInf_congr fun M ↦ congrArg Real.toEReal (hM M)
  simpa only [logNormCocycle_apply, hlim_eq] using ht

end CocycleMeasure

section BinaryLyapunov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Maximal Lyapunov exponent of the binary i.i.d. random matrix product choosing `A` with
probability `p` and `B` with probability `1 - p`. -/
noncomputable def binaryLyapunovExponent (A B : Matrix ι ι ℝ) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : EReal :=
  lyapunovExponent (boolMatChoice A B) (binaryLaw p hp0 hp1)

/-- Explicit unfolding of `binaryLyapunovExponent`. -/
theorem binaryLyapunovExponent_def (A B : Matrix ι ι ℝ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryLyapunovExponent A B p hp0 hp1 =
      lyapunovExponent (boolMatChoice A B) (binaryLaw p hp0 hp1) := by
  rfl

/-- `binaryLyapunovExponent` never takes the value `⊤`. -/
@[simp]
theorem binaryLyapunovExponent_ne_top (A B : Matrix ι ι ℝ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryLyapunovExponent A B p hp0 hp1 ≠ ⊤ :=
  lyapunovExponent_ne_top _ _

/-- `binaryLyapunovExponent` is strictly less than `⊤`. -/
@[simp]
theorem binaryLyapunovExponent_lt_top (A B : Matrix ι ι ℝ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryLyapunovExponent A B p hp0 hp1 < ⊤ :=
  lyapunovExponent_lt_top _ _

end BinaryLyapunov

end LyapunovDefs

/-! ### Part 3: Matrix norm invariance and `n`-th root limit -/

section NormInvarianceHelpers

private lemma add_coe_div_natCast_ereal {r : ℝ} {x : EReal} (hx : x ≠ ⊤) {n : ℕ} (hn : 1 ≤ n) :
    ((r : EReal) + x) / (n : EReal) = ((r / (n : ℝ) : ℝ) : EReal) + x / (n : EReal) := by
  have hn_pos : (0 : EReal) < (n : EReal) := by
    rw [← EReal.coe_natCast, EReal.coe_pos]
    exact Nat.cast_pos.mpr hn
  induction x with
  | bot =>
    rw [EReal.add_bot, EReal.bot_div_of_pos_ne_top hn_pos (EReal.coe_ne_top n), EReal.add_bot]
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_natCast, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_add,
      add_div]
  | top => exact (hx rfl).elim

private lemma tendsto_erealLog_div_of_bounds {u v : ℕ → ℝ} {c C : ℝ} {L : EReal}
    (hu : ∀ n, 0 ≤ u n) (hc : 0 < c) (hC : 0 < C)
    (hlo : ∀ n, c * u n ≤ v n) (hhi : ∀ n, v n ≤ C * u n) (hL : L ≠ ⊤)
    (ht : Tendsto (fun n : ℕ ↦ MeasureTheory.erealLog (u n) / (n : EReal)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ MeasureTheory.erealLog (v n) / (n : EReal)) atTop (𝓝 L) := by
  have hbound : ∀ {n : ℕ}, 1 ≤ n →
      ((Real.log c / (n : ℝ) : ℝ) : EReal) + MeasureTheory.erealLog (u n) / (n : EReal) ≤
        MeasureTheory.erealLog (v n) / (n : EReal) ∧
      MeasureTheory.erealLog (v n) / (n : EReal) ≤
        ((Real.log C / (n : ℝ) : ℝ) : EReal) + MeasureTheory.erealLog (u n) / (n : EReal) := by
    intro n hn
    have hn_nonneg : (0 : EReal) ≤ (n : EReal) := by
      rw [← EReal.coe_natCast, EReal.coe_nonneg]
      exact Nat.cast_nonneg n
    have h1 : ((Real.log c : EReal) + MeasureTheory.erealLog (u n)) / (n : EReal) ≤
        MeasureTheory.erealLog (v n) / (n : EReal) := by
      refine EReal.monotone_div_right_of_nonneg hn_nonneg ?_
      rw [← MeasureTheory.erealLog_of_pos hc, ← MeasureTheory.erealLog_mul hc.le (hu n)]
      exact MeasureTheory.erealLog_mono (hlo n)
    have h2 : MeasureTheory.erealLog (v n) / (n : EReal) ≤
        ((Real.log C : EReal) + MeasureTheory.erealLog (u n)) / (n : EReal) := by
      refine EReal.monotone_div_right_of_nonneg hn_nonneg ?_
      rw [← MeasureTheory.erealLog_of_pos hC, ← MeasureTheory.erealLog_mul hC.le (hu n)]
      exact MeasureTheory.erealLog_mono (hhi n)
    rw [add_coe_div_natCast_ereal (MeasureTheory.erealLog_ne_top _) hn] at h1 h2
    exact ⟨h1, h2⟩
  have hzero : ∀ a : ℝ, Tendsto (fun n : ℕ ↦ a / (n : ℝ)) atTop (𝓝 0) := fun a ↦
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hdiv_ne_top : ∀ (t : ℝ) {n : ℕ}, 1 ≤ n →
      MeasureTheory.erealLog t / (n : EReal) ≠ ⊤ := by
    intro t n hn htop
    have hle0 : MeasureTheory.erealLog t / (n : EReal) ≤
        ((max (MeasureTheory.erealLog t).toReal 0 / (n : ℝ) : ℝ) : EReal) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hle_pos : MeasureTheory.erealLog t ≤
          ((max (MeasureTheory.erealLog t).toReal 0 : ℝ) : EReal) := by
        rcases eq_bot_or_bot_lt (MeasureTheory.erealLog t) with hb | hb
        · rw [hb]; exact bot_le
        · rw [← EReal.coe_toReal (MeasureTheory.erealLog_ne_top t) hb.ne', EReal.coe_le_coe_iff]
          exact le_max_left _ _
      have hn_nn : (0 : EReal) ≤ (n : EReal) := by
        rw [← EReal.coe_natCast, EReal.coe_nonneg]
        positivity
      refine (EReal.monotone_div_right_of_nonneg hn_nn hle_pos).trans_eq ?_
      change ((max (MeasureTheory.erealLog t).toReal 0 : ℝ) : EReal) / ((n : ℝ) : EReal) = _
      rw [← EReal.coe_div]
    rw [htop] at hle0
    exact EReal.coe_ne_top _ (top_le_iff.mp hle0)
  by_cases hbot : L = ⊥
  · rw [hbot, EReal.tendsto_nhds_bot_iff_real] at ht ⊢
    intro x
    have hC1 : ∀ᶠ n : ℕ in atTop, Real.log C / (n : ℝ) < 1 :=
      (hzero (Real.log C)).eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [eventually_ge_atTop 1, hC1, ht (x - 1)] with n hn hCn hun
    refine (hbound hn).2.trans_lt ?_
    have hle1 : ((Real.log C / (n : ℝ) : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr hCn.le
    rcases eq_bot_or_bot_lt (MeasureTheory.erealLog (u n) / (n : EReal)) with hb | hpos_b
    · rw [hb, EReal.add_bot]
      exact EReal.bot_lt_coe x
    · have hnt : MeasureTheory.erealLog (u n) / (n : EReal) ≠ ⊤ :=
        (hun.trans (EReal.coe_lt_top _)).ne
      let y : ℝ := (MeasureTheory.erealLog (u n) / (n : EReal)).toReal
      have hy : (y : EReal) = MeasureTheory.erealLog (u n) / (n : EReal) :=
        EReal.coe_toReal hnt hpos_b.ne'
      rw [← hy] at hun ⊢
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith [EReal.coe_lt_coe_iff.mp hun]
  · let r : ℝ := L.toReal
    have hr : (r : EReal) = L := EReal.coe_toReal hL hbot
    rw [← hr] at ht ⊢
    have hne_bot : ∀ᶠ n : ℕ in atTop, MeasureTheory.erealLog (u n) / (n : EReal) ≠ ⊥ := by
      filter_upwards [ht.eventually (Ioi_mem_nhds
        (EReal.coe_lt_coe_iff.mpr (sub_one_lt r)))] with n hn
      exact ((EReal.bot_lt_coe (r - 1)).trans hn).ne'
    have hreal : Tendsto (fun n : ℕ ↦ (MeasureTheory.erealLog (u n) / (n : EReal)).toReal)
        atTop (𝓝 r) := by
      rw [tendsto_order]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · filter_upwards [eventually_ge_atTop 1, hne_bot,
          ht.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr ha))] with n hn hnb hn_gt
        rwa [← EReal.coe_lt_coe_iff, EReal.coe_toReal (hdiv_ne_top (u n) hn) hnb]
      · filter_upwards [hne_bot,
          ht.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr hb))] with n hnb hlt
        have hnt : MeasureTheory.erealLog (u n) / (n : EReal) ≠ ⊤ :=
          (hlt.trans (EReal.coe_lt_top b)).ne
        rwa [← EReal.coe_lt_coe_iff, EReal.coe_toReal hnt hnb]
    have hlo_lim : Tendsto
        (fun n : ℕ ↦ ((Real.log c / (n : ℝ) +
          (MeasureTheory.erealLog (u n) / (n : EReal)).toReal : ℝ) : EReal))
        atTop (𝓝 (r : EReal)) := by
      refine EReal.tendsto_coe.mpr ?_
      simpa only [zero_add] using (hzero (Real.log c)).add hreal
    have hhi_lim : Tendsto
        (fun n : ℕ ↦ ((Real.log C / (n : ℝ) +
          (MeasureTheory.erealLog (u n) / (n : EReal)).toReal : ℝ) : EReal))
        atTop (𝓝 (r : EReal)) := by
      refine EReal.tendsto_coe.mpr ?_
      simpa only [zero_add] using (hzero (Real.log C)).add hreal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hne_bot] with n hn hnb
      rw [EReal.coe_add, EReal.coe_toReal (hdiv_ne_top (u n) hn) hnb]
      exact (hbound hn).1
    · filter_upwards [eventually_ge_atTop 1, hne_bot] with n hn hnb
      rw [EReal.coe_add, EReal.coe_toReal (hdiv_ne_top (u n) hn) hnb]
      exact (hbound hn).2

private lemma tendsto_rpow_inv_of_tendsto_erealLog_div {x : ℕ → ℝ} {L : EReal}
    (hx : ∀ n, 0 ≤ x n) (hL : L ≠ ⊤)
    (ht : Tendsto (fun n : ℕ ↦ MeasureTheory.erealLog (x n) / (n : EReal)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (x n) ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 (if L = ⊥ then 0 else Real.exp L.toReal)) := by
  by_cases hbot : L = ⊥
  · simp only [hbot, ↓reduceIte]
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (Real.rpow_nonneg (hx n) _),
      fun ε hε ↦ ?_⟩
    rw [hbot, EReal.tendsto_nhds_bot_iff_real] at ht
    filter_upwards [eventually_ge_atTop 1, ht (Real.log ε)] with n hn hlt
    have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rcases (hx n).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hn0]
      exact hε
    · rw [MeasureTheory.erealLog_of_pos hpos, ← EReal.coe_natCast, ← EReal.coe_div,
        EReal.coe_lt_coe_iff] at hlt
      rw [Real.rpow_def_of_pos hpos, ← div_eq_mul_inv, ← Real.exp_log hε]
      exact Real.exp_lt_exp.mpr hlt
  · simp only [hbot, ↓reduceIte]
    let r : ℝ := L.toReal
    have hr : (r : EReal) = L := EReal.coe_toReal hL hbot
    rw [← hr] at ht
    have hgt : ∀ᶠ n : ℕ in atTop, ((r - 1 : ℝ) : EReal) <
        MeasureTheory.erealLog (x n) / (n : EReal) :=
      ht.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr (sub_one_lt r)))
    have hx_pos : ∀ᶠ n : ℕ in atTop, 0 < x n := by
      filter_upwards [eventually_ge_atTop 1, hgt] with n _ hn_gt
      by_contra hle
      rw [not_lt] at hle
      rw [MeasureTheory.erealLog_of_nonpos hle] at hn_gt
      have hn_pos : (0 : EReal) < (n : EReal) := by
        rw [← EReal.coe_natCast, EReal.coe_pos]
        positivity
      rw [EReal.bot_div_of_pos_ne_top hn_pos (EReal.coe_ne_top n)] at hn_gt
      exact not_lt_bot hn_gt
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (x n) / (n : ℝ)) atTop (𝓝 r) := by
      rw [tendsto_order]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · filter_upwards [hx_pos,
          ht.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr ha))] with n hpos hlt
        rwa [MeasureTheory.erealLog_of_pos hpos, ← EReal.coe_natCast, ← EReal.coe_div,
          EReal.coe_lt_coe_iff] at hlt
      · filter_upwards [hx_pos,
          ht.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr hb))] with n hpos hlt
        rwa [MeasureTheory.erealLog_of_pos hpos, ← EReal.coe_natCast, ← EReal.coe_div,
          EReal.coe_lt_coe_iff] at hlt
    refine (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr' ?_
    filter_upwards [hx_pos] with n hpos
    rw [Function.comp_apply, Real.rpow_def_of_pos hpos, div_eq_mul_inv]

end NormInvarianceHelpers

section NormInvariance

variable {κ ι : Type*} [MeasurableSpace κ] [Finite κ] [DiscreteMeasurableSpace κ]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Almost-sure convergence in `matrixMaxNorm`**: on a nonempty index type `ι`,
`erealLog (matrixMaxNorm (randMatProd mats n ω)) / n` converges `prodLaw ν`-almost everywhere to
`lyapunovExponent mats ν`. -/
theorem ae_tendsto_erealLog_matrixMaxNorm_div_lyapunovExponent
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂(prodLaw ν),
      Tendsto
        (fun n : ℕ ↦
          MeasureTheory.erealLog (matrixMaxNorm (randMatProd mats n ω)) / (n : EReal))
        atTop (𝓝 (lyapunovExponent mats ν)) := by
  have hd : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  filter_upwards [ae_tendsto_erealLog_scaledMaxNorm_div_lyapunovExponent mats ν] with ω ht
  exact tendsto_erealLog_div_of_bounds
    (fun n ↦ scaledMaxNorm_nonneg _) (inv_pos.mpr hd) (inv_pos.mpr hd)
    (fun n ↦ by rw [scaledMaxNorm_def, inv_mul_cancel_left₀ hd.ne'])
    (fun n ↦ by rw [scaledMaxNorm_def, inv_mul_cancel_left₀ hd.ne'])
    (lyapunovExponent_ne_top mats ν) ht

/-- Binary specialization of `ae_tendsto_erealLog_matrixMaxNorm_div_lyapunovExponent`. -/
theorem ae_tendsto_erealLog_matrixMaxNorm_div_binaryLyapunovExponent
    (A B : Matrix ι ι ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ ω ∂(binaryProdLaw p hp0 hp1),
      Tendsto
        (fun n : ℕ ↦
          MeasureTheory.erealLog (matrixMaxNorm (binaryRandMatProd A B n ω)) / (n : EReal))
        atTop (𝓝 (binaryLyapunovExponent A B p hp0 hp1)) := by
  rw [binaryProdLaw_def, binaryRandMatProd_def, binaryLyapunovExponent_def]
  exact ae_tendsto_erealLog_matrixMaxNorm_div_lyapunovExponent (boolMatChoice A B)
    (binaryLaw p hp0 hp1)

/-- **Norm invariance via linear equivalence**: for any normed space `E` linearly equivalent to
`Matrix ι ι ℝ` via `e : Matrix ι ι ℝ ≃ₗ[ℝ] E`, `erealLog ‖e (randMatProd mats n ω)‖ / n` converges
`prodLaw ν`-almost everywhere to `lyapunovExponent mats ν`. -/
theorem ae_tendsto_erealLog_norm_div_lyapunovExponent_of_linearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Matrix ι ι ℝ ≃ₗ[ℝ] E)
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂(prodLaw ν),
      Tendsto
        (fun n : ℕ ↦ MeasureTheory.erealLog ‖e (randMatProd mats n ω)‖ / (n : EReal))
        atTop (𝓝 (lyapunovExponent mats ν)) := by
  obtain ⟨c, C, hc, hC, hbounds⟩ := exists_norm_equiv_matrixMaxNorm_of_linearEquiv e
  filter_upwards [ae_tendsto_erealLog_matrixMaxNorm_div_lyapunovExponent mats ν] with ω ht
  exact tendsto_erealLog_div_of_bounds (fun n ↦ matrixMaxNorm_nonneg _) hc hC
    (fun n ↦ (hbounds _).1) (fun n ↦ (hbounds _).2) (lyapunovExponent_ne_top mats ν) ht

/-- **Matrix norm invariance of the Lyapunov exponent**: for every compatible
vector-space norm on `Matrix ι ι ℝ`, `erealLog ‖randMatProd mats n ω‖ / n` converges
`prodLaw ν`-almost everywhere to `lyapunovExponent mats ν`. -/
theorem ae_tendsto_erealLog_norm_div_lyapunovExponent
    [instN : NormedAddCommGroup (Matrix ι ι ℝ)] [instS : NormedSpace ℝ (Matrix ι ι ℝ)]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν]
    (hAdd : ∀ A B : Matrix ι ι ℝ, instN.add A B = Matrix.of fun i j ↦ A i j + B i j := by
      intros; ext; rfl)
    (hSMul : ∀ (r : ℝ) (A : Matrix ι ι ℝ), instS.smul r A = Matrix.of fun i j ↦ r * A i j := by
      intros; ext; rfl) :
    ∀ᵐ ω ∂(prodLaw ν),
      Tendsto
        (fun n : ℕ ↦ MeasureTheory.erealLog ‖randMatProd mats n ω‖ / (n : EReal))
        atTop (𝓝 (lyapunovExponent mats ν)) := by
  obtain ⟨c, C, hc, hC, hbounds⟩ := exists_norm_equiv_matrixMaxNorm hAdd hSMul
  filter_upwards [ae_tendsto_erealLog_matrixMaxNorm_div_lyapunovExponent mats ν] with ω ht
  exact tendsto_erealLog_div_of_bounds (fun n ↦ matrixMaxNorm_nonneg _) hc hC
    (fun n ↦ (hbounds _).1) (fun n ↦ (hbounds _).2) (lyapunovExponent_ne_top mats ν) ht

/-- **Almost-sure `n`-th root convergence in `matrixMaxNorm`**:
`(matrixMaxNorm (randMatProd mats n ω)) ^ (n⁻¹)` converges `prodLaw ν`-almost everywhere to
`if lyapunovExponent mats ν = ⊥ then 0 else Real.exp (lyapunovExponent mats ν).toReal`. -/
theorem ae_tendsto_rpow_inv_matrixMaxNorm_lyapunovExponent
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂(prodLaw ν),
      Tendsto (fun n : ℕ ↦ (matrixMaxNorm (randMatProd mats n ω)) ^ ((n : ℝ)⁻¹)) atTop
        (𝓝 (if lyapunovExponent mats ν = ⊥ then 0
          else Real.exp (lyapunovExponent mats ν).toReal)) := by
  filter_upwards [ae_tendsto_erealLog_matrixMaxNorm_div_lyapunovExponent mats ν] with ω ht
  exact tendsto_rpow_inv_of_tendsto_erealLog_div (fun n ↦ matrixMaxNorm_nonneg _)
    (lyapunovExponent_ne_top mats ν) ht

/-- **Almost-sure `n`-th root convergence via linear equivalence**: for any
`e : Matrix ι ι ℝ ≃ₗ[ℝ] E`, `‖e (randMatProd mats n ω)‖ ^ (n⁻¹)` converges `prodLaw ν`-almost
everywhere to
`if lyapunovExponent mats ν = ⊥ then 0 else Real.exp (lyapunovExponent mats ν).toReal`. -/
theorem ae_tendsto_rpow_inv_norm_lyapunovExponent_of_linearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Matrix ι ι ℝ ≃ₗ[ℝ] E)
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂(prodLaw ν),
      Tendsto (fun n : ℕ ↦ ‖e (randMatProd mats n ω)‖ ^ ((n : ℝ)⁻¹)) atTop
        (𝓝 (if lyapunovExponent mats ν = ⊥ then 0
          else Real.exp (lyapunovExponent mats ν).toReal)) := by
  filter_upwards [ae_tendsto_erealLog_norm_div_lyapunovExponent_of_linearEquiv e mats ν] with ω ht
  exact tendsto_rpow_inv_of_tendsto_erealLog_div (fun _ ↦ norm_nonneg _)
    (lyapunovExponent_ne_top mats ν) ht

/-- **Almost-sure `n`-th root convergence across matrix norms**: for every
compatible vector-space norm on `Matrix ι ι ℝ`, `‖randMatProd mats n ω‖ ^ (n⁻¹)` converges
`prodLaw ν`-almost everywhere to
`if lyapunovExponent mats ν = ⊥ then 0 else Real.exp (lyapunovExponent mats ν).toReal`. -/
theorem ae_tendsto_rpow_inv_norm_lyapunovExponent
    [instN : NormedAddCommGroup (Matrix ι ι ℝ)] [instS : NormedSpace ℝ (Matrix ι ι ℝ)]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν]
    (hAdd : ∀ A B : Matrix ι ι ℝ, instN.add A B = Matrix.of fun i j ↦ A i j + B i j := by
      intros; ext; rfl)
    (hSMul : ∀ (r : ℝ) (A : Matrix ι ι ℝ), instS.smul r A = Matrix.of fun i j ↦ r * A i j := by
      intros; ext; rfl) :
    ∀ᵐ ω ∂(prodLaw ν),
      Tendsto (fun n : ℕ ↦ ‖randMatProd mats n ω‖ ^ ((n : ℝ)⁻¹)) atTop
        (𝓝 (if lyapunovExponent mats ν = ⊥ then 0
          else Real.exp (lyapunovExponent mats ν).toReal)) := by
  filter_upwards [ae_tendsto_erealLog_norm_div_lyapunovExponent mats ν hAdd hSMul] with ω ht
  exact tendsto_rpow_inv_of_tendsto_erealLog_div (fun _ ↦ norm_nonneg _)
    (lyapunovExponent_ne_top mats ν) ht

end NormInvariance

section LyapunovLogIdentity

variable {κ ι : Type*} [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]

/-- Unconditional extended-logarithmic identity `erealLog L = lyapunovExponent mats ν` for the
asymptotic `n`-th root growth rate `L`. -/
theorem erealLog_ite_exp_lyapunovExponent (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) :
    MeasureTheory.erealLog
      (if lyapunovExponent mats ν = ⊥ then 0
        else Real.exp (lyapunovExponent mats ν).toReal) =
      lyapunovExponent mats ν := by
  by_cases hbot : lyapunovExponent mats ν = ⊥
  · simp [hbot]
  · rw [ite_eq_right hbot, MeasureTheory.erealLog_of_pos (Real.exp_pos _), Real.log_exp,
      EReal.coe_toReal (lyapunovExponent_ne_top mats ν) hbot]

/-- Real logarithmic identity `Real.log L = (lyapunovExponent mats ν).toReal` when
`lyapunovExponent mats ν ≠ ⊥`. -/
theorem log_ite_exp_lyapunovExponent_of_ne_bot (mats : κ → Matrix ι ι ℝ) (ν : Measure κ)
    (hbot : lyapunovExponent mats ν ≠ ⊥) :
    Real.log (if lyapunovExponent mats ν = ⊥ then 0
      else Real.exp (lyapunovExponent mats ν).toReal) =
      (lyapunovExponent mats ν).toReal := by
  rw [ite_eq_right hbot, Real.log_exp]

end LyapunovLogIdentity

/-! ### Part 4: Submultiplicative finite-step upper bound -/

section SubmultiplicativeUpperBound

private lemma submult_fn_randMatProd_mul_le {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (mats : κ → Matrix ι ι ℝ) {Nrm : Matrix ι ι ℝ → ℝ} (hnn : ∀ M, 0 ≤ Nrm M)
    (hSub : ∀ A B, Nrm (A * B) ≤ Nrm A * Nrm B) (n k : ℕ) (ω : ℕ → κ) :
    Nrm (randMatProd mats ((k + 1) * n) ω) ≤
      ∏ j ∈ Finset.range (k + 1),
        Nrm (randMatProd mats n (((TauCeti.Probability.shift κ)^[n])^[j] ω)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (k + 1 + 1) * n = (k + 1) * n + n := by ring
    have hshift : (TauCeti.Probability.shift κ)^[(k + 1) * n] ω =
        ((TauCeti.Probability.shift κ)^[n])^[k + 1] ω := by
      rw [mul_comm (k + 1) n, Function.iterate_mul]
    rw [hsplit, randMatProd_add, hshift, Finset.prod_range_succ]
    exact (hSub _ _).trans (mul_le_mul_of_nonneg_right ih (hnn _))

private lemma lyapunovExponent_le_div_integral_log_of_submult_fn
    {κ ι : Type*} [MeasurableSpace κ] [Finite κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] (mats : κ → Matrix ι ι ℝ) (ν : Measure κ)
    [IsProbabilityMeasure ν] {Nrm : Matrix ι ι ℝ → ℝ}
    (hnn : ∀ M, 0 ≤ Nrm M) (hSub : ∀ A B, Nrm (A * B) ≤ Nrm A * Nrm B)
    (hLim : ∀ᵐ ω ∂(prodLaw ν),
      Tendsto (fun N : ℕ ↦ MeasureTheory.erealLog (Nrm (randMatProd mats N ω)) / (N : EReal))
        atTop (𝓝 (lyapunovExponent mats ν)))
    {n : ℕ} (hn : 1 ≤ n) (hpos : ∀ ω : ℕ → κ, 0 < Nrm (randMatProd mats n ω)) :
    lyapunovExponent mats ν ≤
      (((∫ ω, Real.log (Nrm (randMatProd mats n ω)) ∂(prodLaw ν)) / (n : ℝ) : ℝ) : EReal) := by
  let T : (ℕ → κ) → (ℕ → κ) := TauCeti.Probability.shift κ
  let f : (ℕ → κ) → ℝ := fun ω ↦ Real.log (Nrm (randMatProd mats n ω))
  have hf_int : Integrable f (prodLaw ν) :=
    integrable_comp_randMatProd mats ν n (fun M ↦ Real.log (Nrm M))
  have hTn : MeasurePreserving (T^[n]) (prodLaw ν) (prodLaw ν) :=
    (measurePreserving_shift_prodLaw ν).iterate n
  have hmul_top : Tendsto (fun m : ℕ ↦ m * n) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_right m hn) tendsto_id
  have hdom : ∀ (k : ℕ) (ω : ℕ → κ),
      MeasureTheory.erealLog (Nrm (randMatProd mats ((k + 1) * n) ω)) /
          (((k + 1) * n : ℕ) : EReal) ≤
        ((birkhoffAverage ℝ (T^[n]) f (k + 1) ω / (n : ℝ) : ℝ) : EReal) := by
    intro k ω
    have hprod_pos : 0 < ∏ j ∈ Finset.range (k + 1), Nrm (randMatProd mats n ((T^[n])^[j] ω)) :=
      Finset.prod_pos fun j _ ↦ hpos _
    have hlog_le : MeasureTheory.erealLog (Nrm (randMatProd mats ((k + 1) * n) ω)) ≤
        ((birkhoffSum (T^[n]) f (k + 1) ω : ℝ) : EReal) := by
      calc
        MeasureTheory.erealLog (Nrm (randMatProd mats ((k + 1) * n) ω))
          ≤ MeasureTheory.erealLog
              (∏ j ∈ Finset.range (k + 1), Nrm (randMatProd mats n ((T^[n])^[j] ω))) :=
            MeasureTheory.erealLog_mono (submult_fn_randMatProd_mul_le mats hnn hSub n k ω)
        _ = (Real.log
              (∏ j ∈ Finset.range (k + 1), Nrm (randMatProd mats n ((T^[n])^[j] ω))) : EReal) :=
            MeasureTheory.erealLog_of_pos hprod_pos
        _ = ((birkhoffSum (T^[n]) f (k + 1) ω : ℝ) : EReal) := by
            rw [Real.log_prod (fun j _ ↦ (hpos _).ne')]
            rfl
    have hkn_nn : (0 : EReal) ≤ (((k + 1) * n : ℕ) : EReal) := by
      rw [← EReal.coe_natCast, EReal.coe_nonneg]
      exact Nat.cast_nonneg _
    refine (EReal.monotone_div_right_of_nonneg hkn_nn hlog_le).trans_eq ?_
    change ((birkhoffSum (T^[n]) f (k + 1) ω : ℝ) : EReal) /
        ((((k + 1) * n : ℕ) : ℝ) : EReal) = _
    rw [← EReal.coe_div]
    congr 1
    rw [birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul, div_div, Nat.cast_mul]
  have hae_ce : ∀ᵐ ω ∂(prodLaw ν),
      lyapunovExponent mats ν ≤
        (((prodLaw ν)[f | MeasurableSpace.invariants (T^[n])] ω / (n : ℝ) : ℝ) : EReal) := by
    filter_upwards [hLim, hTn.ae_tendsto_birkhoffAverage_condExp hf_int] with ω ht hb
    have ht' := ht.comp (hmul_top.comp (tendsto_add_atTop_nat 1))
    have hb' := EReal.tendsto_coe.mpr ((hb.comp (tendsto_add_atTop_nat 1)).div_const (n : ℝ))
    exact le_of_tendsto_of_tendsto ht' hb' (Eventually.of_forall fun k ↦ hdom k ω)
  by_cases hbot : lyapunovExponent mats ν = ⊥
  · rw [hbot]
    exact bot_le
  · let r : ℝ := (lyapunovExponent mats ν).toReal
    have hr : (r : EReal) = lyapunovExponent mats ν :=
      EReal.coe_toReal (lyapunovExponent_ne_top mats ν) hbot
    rw [← hr] at hae_ce ⊢
    rw [EReal.coe_le_coe_iff]
    have hae_real : ∀ᵐ ω ∂(prodLaw ν),
        r ≤ (prodLaw ν)[f | MeasurableSpace.invariants (T^[n])] ω / (n : ℝ) :=
      hae_ce.mono fun _ h ↦ EReal.coe_le_coe_iff.mp h
    have hint_le := integral_mono_ae (integrable_const r)
      (integrable_condExp.div_const (n : ℝ)) hae_real
    simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
      integral_div, integral_condExp (MeasurableSpace.invariants_le (T^[n]))] using hint_le

/-- Finite-step upper bound on `lyapunovExponent` in `scaledMaxNorm` at any horizon `n ≥ 1` where
all length-`n` products have strictly positive `scaledMaxNorm`. -/
theorem lyapunovExponent_le_div_integral_log_scaledMaxNorm
    {κ ι : Type*} [MeasurableSpace κ] [Finite κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [DecidableEq ι]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ ω : ℕ → κ, 0 < scaledMaxNorm (randMatProd mats n ω)) :
    lyapunovExponent mats ν ≤
      (((∫ ω, Real.log (scaledMaxNorm (randMatProd mats n ω)) ∂(prodLaw ν)) /
        (n : ℝ) : ℝ) : EReal) :=
  lyapunovExponent_le_div_integral_log_of_submult_fn mats ν scaledMaxNorm_nonneg
    scaledMaxNorm_mul_le (ae_tendsto_erealLog_scaledMaxNorm_div_lyapunovExponent mats ν) hn hpos

/-- **Submultiplicative finite-step upper bound on the Lyapunov exponent**: for any compatible
submultiplicative norm `‖·‖` on `Matrix ι ι ℝ` (`[Nonempty ι]`) and any horizon `n ≥ 1` such that
`0 < ‖randMatProd mats n ω‖` for all `ω`, `lyapunovExponent mats ν` is bounded above by
`((∫ ω, Real.log ‖randMatProd mats n ω‖ ∂(prodLaw ν)) / n : EReal)`. -/
theorem lyapunovExponent_le_div_integral_log_of_submult
    {κ ι : Type*} [MeasurableSpace κ] [Finite κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [instN : NormedAddCommGroup (Matrix ι ι ℝ)] [instS : NormedSpace ℝ (Matrix ι ι ℝ)]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν]
    (hSubmult : ∀ A B : Matrix ι ι ℝ, ‖A * B‖ ≤ ‖A‖ * ‖B‖)
    {n : ℕ} (hn : 1 ≤ n) (hpos : ∀ ω : ℕ → κ, 0 < ‖randMatProd mats n ω‖)
    (hAdd : ∀ A B : Matrix ι ι ℝ, instN.add A B = Matrix.of fun i j ↦ A i j + B i j := by
      intros; ext; rfl)
    (hSMul : ∀ (r : ℝ) (A : Matrix ι ι ℝ), instS.smul r A = Matrix.of fun i j ↦ r * A i j := by
      intros; ext; rfl) :
    lyapunovExponent mats ν ≤
      (((∫ ω, Real.log ‖randMatProd mats n ω‖ ∂(prodLaw ν)) / (n : ℝ) : ℝ) : EReal) :=
  lyapunovExponent_le_div_integral_log_of_submult_fn mats ν norm_nonneg hSubmult
    (ae_tendsto_erealLog_norm_div_lyapunovExponent mats ν hAdd hSMul) hn hpos

/-- Binary specialization of `lyapunovExponent_le_div_integral_log_of_submult`. -/
theorem binaryLyapunovExponent_le_div_integral_log_of_submult
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [instN : NormedAddCommGroup (Matrix ι ι ℝ)] [instS : NormedSpace ℝ (Matrix ι ι ℝ)]
    (A B : Matrix ι ι ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hSubmult : ∀ M₁ M₂ : Matrix ι ι ℝ, ‖M₁ * M₂‖ ≤ ‖M₁‖ * ‖M₂‖)
    {n : ℕ} (hn : 1 ≤ n) (hpos : ∀ ω : ℕ → Bool, 0 < ‖binaryRandMatProd A B n ω‖)
    (hAdd : ∀ M₁ M₂ : Matrix ι ι ℝ, instN.add M₁ M₂ = Matrix.of fun i j ↦ M₁ i j + M₂ i j := by
      intros; ext; rfl)
    (hSMul : ∀ (r : ℝ) (M : Matrix ι ι ℝ), instS.smul r M = Matrix.of fun i j ↦ r * M i j := by
      intros; ext; rfl) :
    binaryLyapunovExponent A B p hp0 hp1 ≤
      (((∫ ω, Real.log ‖binaryRandMatProd A B n ω‖ ∂(binaryProdLaw p hp0 hp1)) /
        (n : ℝ) : ℝ) : EReal) := by
  rw [binaryLyapunovExponent_def, binaryProdLaw_def, binaryRandMatProd_def]
  rw [binaryRandMatProd_def] at hpos
  exact lyapunovExponent_le_div_integral_log_of_submult (boolMatChoice A B) (binaryLaw p hp0 hp1)
    hSubmult hn hpos hAdd hSMul

end SubmultiplicativeUpperBound

/-! ### Part 5: Borel–Cantelli / expectation-growth upper bound -/

section BorelCantelliUpperBound

variable {κ ι : Type*} [MeasurableSpace κ] [Finite κ] [DiscreteMeasurableSpace κ]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Borel–Cantelli expectation-growth upper bound**: if `∫ ω, matrixMaxNorm (randMatProd mats n ω)
∂(prodLaw ν) ≤ c₂ * μ ^ n` for all `n : ℕ` with `0 < μ` and `0 < c₂`, then
`lyapunovExponent mats ν ≤ (Real.log μ : EReal)`. -/
theorem lyapunovExponent_le_erealLog_of_integral_matrixMaxNorm_le
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν]
    {μ c₂ : ℝ} (hμ : 0 < μ) (hc₂ : 0 < c₂)
    (hbound : ∀ n : ℕ, ∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν) ≤ c₂ * μ ^ n) :
    lyapunovExponent mats ν ≤ (Real.log μ : EReal) := by
  suffices hε_le : ∀ {ε : ℝ}, 0 < ε → lyapunovExponent mats ν ≤ (Real.log (μ + ε) : EReal) by
    have hadd : Tendsto (fun q : ℕ ↦ μ + 1 / ((q : ℝ) + 1)) atTop (𝓝 μ) := by
      simpa only [add_zero, one_div] using
        (tendsto_const_nhds (x := μ)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hlog : Tendsto (fun q : ℕ ↦ (Real.log (μ + 1 / ((q : ℝ) + 1)) : EReal))
        atTop (𝓝 (Real.log μ : EReal)) :=
      EReal.tendsto_coe.mpr ((Real.continuousAt_log hμ.ne').tendsto.comp hadd)
    exact ge_of_tendsto' hlog fun q ↦ hε_le (by positivity)
  intro ε hε
  let r : ℝ := μ + ε
  have hr : 0 < r := by positivity
  let s : ℕ → Set (ℕ → κ) := fun n ↦ {ω | r ^ n ≤ matrixMaxNorm (randMatProd mats n ω)}
  have hmarkov : ∀ n : ℕ, (prodLaw ν) (s n) ≤ ENNReal.ofReal (c₂ * (μ / r) ^ n) := by
    intro n
    have hrn : 0 < r ^ n := pow_pos hr n
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ matrixMaxNorm_nonneg _)
      (integrable_matrixMaxNorm_randMatProd mats ν n) (r ^ n)
    have hreal : (prodLaw ν).real (s n) ≤ c₂ * (μ / r) ^ n := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ hrn, mul_comm]
      exact hm.trans (hbound n)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (prodLaw ν) (s n)), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsum : Summable (fun n : ℕ ↦ c₂ * (μ / r) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hμ.le hr.le)
      ((div_lt_one hr).mpr (lt_add_of_pos_right μ hε))).mul_left c₂
  have htsum_ne_top : (∑' n : ℕ, (prodLaw ν) (s n)) ≠ ⊤ := by
    have hle : (∑' n : ℕ, (prodLaw ν) (s n)) ≤
        ∑' n : ℕ, ENNReal.ofReal (c₂ * (μ / r) ^ n) := tsum_le_tsum hmarkov
    have heq : (∑' n : ℕ, ENNReal.ofReal (c₂ * (μ / r) ^ n)) =
        ENNReal.ofReal (∑' n : ℕ, c₂ * (μ / r) ^ n) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum).symm
    exact (hle.trans_lt (heq ▸ ENNReal.ofReal_lt_top)).ne
  obtain ⟨ω, ht, hnot⟩ :=
    ((ae_tendsto_erealLog_matrixMaxNorm_div_lyapunovExponent mats ν).and
      (MeasureTheory.ae_eventually_notMem htsum_ne_top)).exists
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 1, hnot] with n hn hn_not
  have hlt : matrixMaxNorm (randMatProd mats n ω) < r ^ n := not_le.mp hn_not
  have hlog : MeasureTheory.erealLog (matrixMaxNorm (randMatProd mats n ω)) ≤
      (((n : ℝ) * Real.log r : ℝ) : EReal) := by
    calc
      MeasureTheory.erealLog (matrixMaxNorm (randMatProd mats n ω))
        ≤ MeasureTheory.erealLog (r ^ n) := MeasureTheory.erealLog_mono hlt.le
      _ = (Real.log (r ^ n) : EReal) := MeasureTheory.erealLog_of_pos (pow_pos hr n)
      _ = (((n : ℝ) * Real.log r : ℝ) : EReal) := by rw [Real.log_pow]
  have hn_nn : (0 : EReal) ≤ (n : EReal) := by
    rw [← EReal.coe_natCast, EReal.coe_nonneg]
    exact Nat.cast_nonneg n
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (EReal.monotone_div_right_of_nonneg hn_nn hlog).trans_eq ?_
  change (((n : ℝ) * Real.log r : ℝ) : EReal) / ((n : ℝ) : EReal) = _
  rw [← EReal.coe_div]
  congr 1
  exact mul_div_cancel_left₀ _ hn0

/-- Binary specialization of `lyapunovExponent_le_erealLog_of_integral_matrixMaxNorm_le`. -/
theorem binaryLyapunovExponent_le_erealLog_of_integral_matrixMaxNorm_le
    (A B : Matrix ι ι ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {μ c₂ : ℝ} (hμ : 0 < μ) (hc₂ : 0 < c₂)
    (hbound : ∀ n : ℕ,
      ∫ ω, matrixMaxNorm (binaryRandMatProd A B n ω) ∂(binaryProdLaw p hp0 hp1) ≤ c₂ * μ ^ n) :
    binaryLyapunovExponent A B p hp0 hp1 ≤ (Real.log μ : EReal) := by
  rw [binaryLyapunovExponent_def]
  rw [binaryProdLaw_def, binaryRandMatProd_def] at hbound
  exact lyapunovExponent_le_erealLog_of_integral_matrixMaxNorm_le
    (boolMatChoice A B) (binaryLaw p hp0 hp1) hμ hc₂ hbound

end BorelCantelliUpperBound

/-! ### Part 6: Jensen's inequality and Kingman intermediate chain -/

section JensenAndKingmanChain

variable {κ ι : Type*} [MeasurableSpace κ] [Finite κ] [DiscreteMeasurableSpace κ]
  [Fintype ι] [DecidableEq ι]

private lemma integral_log_comp_randMatProd_le_log_integral
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] (n : ℕ)
    {ψ : Matrix ι ι ℝ → ℝ} (hpos : ∀ ω : ℕ → κ, 0 < ψ (randMatProd mats n ω)) :
    ∫ ω, Real.log (ψ (randMatProd mats n ω)) ∂(prodLaw ν) ≤
      Real.log (∫ ω, ψ (randMatProd mats n ω) ∂(prodLaw ν)) := by
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_le_comp_randMatProd mats ν n hpos
  have hg : ConcaveOn ℝ (Set.Ici δ) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ici_subset_Ioi.mpr hδ) (convex_Ici δ)
  have hgc : ContinuousOn Real.log (Set.Ici δ) :=
    Real.continuousOn_log.mono fun x (hx : δ ≤ x) ↦ (hδ.trans_le hx).ne'
  exact hg.le_map_integral hgc isClosed_Ici (ae_of_all _ hmem)
    (integrable_comp_randMatProd mats ν n ψ)
    (integrable_comp_randMatProd mats ν n (Real.log ∘ ψ))

/-- **Jensen's inequality for `matrixMaxNorm`**: when every length-`n` random product has positive
`matrixMaxNorm`, `∫ log (matrixMaxNorm W_n) ≤ log (∫ matrixMaxNorm W_n)`. -/
theorem integral_log_matrixMaxNorm_le_log_integral
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] (n : ℕ)
    (hpos : ∀ ω : ℕ → κ, 0 < matrixMaxNorm (randMatProd mats n ω)) :
    ∫ ω, Real.log (matrixMaxNorm (randMatProd mats n ω)) ∂(prodLaw ν) ≤
      Real.log (∫ ω, matrixMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)) :=
  integral_log_comp_randMatProd_le_log_integral mats ν n hpos

/-- **Jensen's inequality for `scaledMaxNorm`**: when every length-`n` random product has positive
`scaledMaxNorm`, `∫ log (scaledMaxNorm W_n) ≤ log (∫ scaledMaxNorm W_n)`. -/
theorem integral_log_scaledMaxNorm_le_log_integral
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] (n : ℕ)
    (hpos : ∀ ω : ℕ → κ, 0 < scaledMaxNorm (randMatProd mats n ω)) :
    ∫ ω, Real.log (scaledMaxNorm (randMatProd mats n ω)) ∂(prodLaw ν) ≤
      Real.log (∫ ω, scaledMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)) :=
  integral_log_comp_randMatProd_le_log_integral mats ν n hpos

/-- Under positive sample products for all horizons `n ≥ 1`,
`fun n ω ↦ Real.log (scaledMaxNorm (randMatProd mats n ω))` is an integrable real-valued
subadditive cocycle over `TauCeti.Probability.shift κ` with respect to `prodLaw ν`. -/
theorem isSubadditiveCocycle_log_scaledMaxNorm
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ)
    (hpos : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ω : ℕ → κ, 0 < scaledMaxNorm (randMatProd mats n ω)) :
    MeasureTheory.IsSubadditiveCocycle (TauCeti.Probability.shift κ)
      (fun n ω ↦ Real.log (scaledMaxNorm (randMatProd mats n ω))) (prodLaw ν) := by
  refine MeasureTheory.IsSubadditiveCocycle.of_forall_le
    (fun n _ ↦ integrable_comp_randMatProd mats ν n (Real.log ∘ scaledMaxNorm))
    (fun m n hm hn ω ↦ ?_)
  rw [randMatProd_add, ← Real.log_mul (hpos hm ω).ne' (hpos hn _).ne']
  exact Real.log_le_log (by rw [← randMatProd_add]; exact hpos (by omega) ω)
    (scaledMaxNorm_mul_le _ _)

/-- **Kingman identification of the Lyapunov exponent**: when every positive-length
sample product has strictly positive `scaledMaxNorm` and the normalized logarithmic expectations are
bounded below, `lyapunovExponent mats ν` equals Kingman's real subadditive constant
`MeasureTheory.subadditiveConstant (fun n ω ↦ Real.log (scaledMaxNorm (randMatProd mats n ω)))`. -/
theorem lyapunovExponent_eq_subadditiveConstant_log_scaledMaxNorm
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν]
    (hpos : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ω : ℕ → κ, 0 < scaledMaxNorm (randMatProd mats n ω))
    (hbdd : BddBelow ((fun n : ℕ ↦
      (∫ ω, Real.log (scaledMaxNorm (randMatProd mats n ω)) ∂(prodLaw ν)) / (n : ℝ)) ''
        Set.Ici 1)) :
    lyapunovExponent mats ν =
      (MeasureTheory.subadditiveConstant
        (fun n ω ↦ Real.log (scaledMaxNorm (randMatProd mats n ω))) (prodLaw ν) : EReal) := by
  have hcoc := isSubadditiveCocycle_log_scaledMaxNorm mats ν hpos
  have hae_real := (ergodic_shift_prodLaw ν).ae_tendsto_div_subadditiveConstant hcoc hbdd
  obtain ⟨ω, ht_ext, ht_real⟩ :=
    ((ae_tendsto_erealLog_scaledMaxNorm_div_lyapunovExponent mats ν).and hae_real).exists
  have ht_coe : Tendsto
      (fun n : ℕ ↦ MeasureTheory.erealLog (scaledMaxNorm (randMatProd mats n ω)) / (n : EReal))
      atTop
      (𝓝 (MeasureTheory.subadditiveConstant
        (fun n ω ↦ Real.log (scaledMaxNorm (randMatProd mats n ω))) (prodLaw ν) : EReal)) := by
    refine (EReal.tendsto_coe.mpr ht_real).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [MeasureTheory.erealLog_of_pos (hpos hn ω), ← EReal.coe_natCast, ← EReal.coe_div]
  exact tendsto_nhds_unique ht_ext ht_coe

/-- Fekete convergence `(1 / n) * ∫ log (scaledMaxNorm W_n) → subadditiveConstant` in `\label{eq1}`
and `\label{eq2}` under positive products and bounded-below normalized expectations. -/
theorem tendsto_integral_log_scaledMaxNorm_div_subadditiveConstant
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν]
    (hpos : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ω : ℕ → κ, 0 < scaledMaxNorm (randMatProd mats n ω))
    (hbdd : BddBelow ((fun n : ℕ ↦
      (∫ ω, Real.log (scaledMaxNorm (randMatProd mats n ω)) ∂(prodLaw ν)) / (n : ℝ)) ''
        Set.Ici 1)) :
    Tendsto
      (fun n : ℕ ↦
        (∫ ω, Real.log (scaledMaxNorm (randMatProd mats n ω)) ∂(prodLaw ν)) / (n : ℝ))
      atTop
      (𝓝 (MeasureTheory.subadditiveConstant
        (fun n ω ↦ Real.log (scaledMaxNorm (randMatProd mats n ω))) (prodLaw ν))) :=
  (isSubadditiveCocycle_log_scaledMaxNorm mats ν hpos).tendsto_integral_div_subadditiveConstant
    (measurePreserving_shift_prodLaw ν) hbdd

/-- Real-valued Kingman–Jensen upper bound: under positive sample products and
bounded-below normalized expectations, Kingman's subadditive constant for `log (scaledMaxNorm W_n)`
is at most `Real.log (∫ scaledMaxNorm W_n) / n` for every `n ≥ 1`. -/
theorem subadditiveConstant_log_scaledMaxNorm_le_div_log_integral
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν]
    (hpos : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ω : ℕ → κ, 0 < scaledMaxNorm (randMatProd mats n ω))
    (hbdd : BddBelow ((fun n : ℕ ↦
      (∫ ω, Real.log (scaledMaxNorm (randMatProd mats n ω)) ∂(prodLaw ν)) / (n : ℝ)) ''
        Set.Ici 1))
    {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.subadditiveConstant
        (fun m ω ↦ Real.log (scaledMaxNorm (randMatProd mats m ω))) (prodLaw ν) ≤
      Real.log (∫ ω, scaledMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)) / (n : ℝ) :=
  (MeasureTheory.subadditiveConstant_le_integral_div hbdd hn).trans
    (div_le_div_of_nonneg_right
      (integral_log_scaledMaxNorm_le_log_integral mats ν n (hpos hn)) (Nat.cast_nonneg n))

/-- **Combined finite-horizon Kingman–Jensen upper bound (`\label{eq1}`–`\label{eq2}`)**: for any
horizon `n ≥ 1` where every length-`n` product has positive `scaledMaxNorm`,
`lyapunovExponent mats ν ≤ ((Real.log (∫ scaledMaxNorm W_n) / n : ℝ) : EReal)`. -/
theorem lyapunovExponent_le_div_log_integral_scaledMaxNorm
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ ω : ℕ → κ, 0 < scaledMaxNorm (randMatProd mats n ω)) :
    lyapunovExponent mats ν ≤
      ((Real.log (∫ ω, scaledMaxNorm (randMatProd mats n ω) ∂(prodLaw ν)) / (n : ℝ) : ℝ) : EReal) :=
  (lyapunovExponent_le_div_integral_log_scaledMaxNorm mats ν hn hpos).trans
    (EReal.coe_le_coe_iff.mpr
      (div_le_div_of_nonneg_right
        (integral_log_scaledMaxNorm_le_log_integral mats ν n hpos) (Nat.cast_nonneg n)))

/-- Intended-domain verification for `\label{eq1}`–`\label{eq2}`: when every matrix `mats c` has
strictly positive entries on a nonempty index type `ι`, every positive-length product has strictly
positive `scaledMaxNorm` and the normalized expectations of `log (scaledMaxNorm W_n)` are bounded
below. -/
theorem bddBelow_integral_div_log_scaledMaxNorm_of_pos [Nonempty ι]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν]
    (hpos_entry : ∀ c i j, 0 < mats c i j) :
    (∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ω : ℕ → κ, 0 < scaledMaxNorm (randMatProd mats n ω)) ∧
      BddBelow ((fun n : ℕ ↦
        (∫ ω, Real.log (scaledMaxNorm (randMatProd mats n ω)) ∂(prodLaw ν)) / (n : ℝ)) ''
          Set.Ici 1) := by
  have : Nonempty κ := nonempty_of_isProbabilityMeasure ν
  obtain ⟨c₀⟩ := ‹Nonempty κ›
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  cases nonempty_fintype κ
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun c : κ ↦
    Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦
      Finset.univ.inf' Finset.univ_nonempty fun j : ι ↦ mats c i j
  have hδ_pos : 0 < δ := by
    simp only [δ, Finset.lt_inf'_iff]
    exact fun c _ i _ j _ ↦ hpos_entry c i j
  have hδ_le : ∀ c i j, δ ≤ mats c i j := fun c i j ↦
    (Finset.inf'_le _ (Finset.mem_univ c)).trans
      ((Finset.inf'_le _ (Finset.mem_univ i)).trans (Finset.inf'_le _ (Finset.mem_univ j)))
  have hprod_ge : ∀ (n : ℕ), 1 ≤ n → ∀ (ω : ℕ → κ) (i j : ι),
      δ ^ n ≤ randMatProd mats n ω i j := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      intro ω i j
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
      · simpa only [zero_add, randMatProd_one, pow_one] using hδ_le (ω 0) i j
      · rw [randMatProd_succ, Matrix.mul_apply, pow_succ]
        have hnn : ∀ l : ι, 0 ≤ randMatProd mats m ω i l * mats (ω m) l j := fun l ↦
          mul_nonneg (randMatProd_nonneg (fun c a b ↦ (hpos_entry c a b).le) m ω i l)
            (hpos_entry (ω m) l j).le
        exact (mul_le_mul (ih hm ω i i₀) (hδ_le (ω m) i₀ j) hδ_pos.le
          (randMatProd_nonneg (fun c a b ↦ (hpos_entry c a b).le) m ω i i₀)).trans
          (Finset.single_le_sum (fun l _ ↦ hnn l) (Finset.mem_univ i₀))
  have hnorm_ge : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ω : ℕ → κ,
      δ ^ n ≤ scaledMaxNorm (randMatProd mats n ω) := fun n hn ω ↦
    ((hprod_ge n hn ω i₀ i₀).trans (le_abs_self _)).trans
      ((abs_apply_le_matrixMaxNorm _ i₀ i₀).trans (matrixMaxNorm_le_scaledMaxNorm _))
  refine ⟨fun n hn ω ↦ (pow_pos hδ_pos n).trans_le (hnorm_ge hn ω), ⟨Real.log δ, ?_⟩⟩
  rintro _ ⟨n, hn, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hn_pos, mul_comm]
  calc
    (n : ℝ) * Real.log δ
      = ∫ _ : ℕ → κ, (n : ℝ) * Real.log δ ∂(prodLaw ν) := by
          simp
    _ ≤ ∫ ω, Real.log (scaledMaxNorm (randMatProd mats n ω)) ∂(prodLaw ν) :=
          integral_mono (integrable_const _)
            (integrable_comp_randMatProd mats ν n (Real.log ∘ scaledMaxNorm))
            fun ω ↦ by
              rw [← Real.log_pow]
              exact Real.log_le_log (pow_pos hδ_pos n) (hnorm_ge hn ω)

end JensenAndKingmanChain

/-! ### Part 7: Theorem 1 for arbitrary real and nonnegative matrices -/

section LyapunovMainBound

section GeneralAlphabet

variable {κ ι : Type*} [MeasurableSpace κ] [Finite κ] [DiscreteMeasurableSpace κ]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Lyapunov exponent upper bound via absolute expectation Perron root**: for
arbitrary real factor matrices `mats : κ → Matrix ι ι ℝ` on a nonempty finite index type `ι` and any
probability measure `ν` on a finite discrete alphabet `κ`, `lyapunovExponent mats ν` is bounded
above by `MeasureTheory.erealLog (Matrix.perronRoot (absExpectationMatrix mats ν))`. -/
theorem lyapunovExponent_le_erealLog_perronRoot_abs
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] :
    lyapunovExponent mats ν ≤
      MeasureTheory.erealLog (Matrix.perronRoot (absExpectationMatrix mats ν)) := by
  set ρ : ℝ := Matrix.perronRoot (absExpectationMatrix mats ν)
  have hρ_nn : 0 ≤ ρ := Matrix.perronRoot_nonneg _
  have hε_le : ∀ {ε : ℝ}, 0 < ε → lyapunovExponent mats ν ≤ (Real.log (ρ + ε) : EReal) := by
    intro ε hε
    obtain ⟨c₂, hc₂, hbound⟩ :=
      expected_matrixMaxNorm_le_const_mul_perronRoot_abs_add_eps (mats := mats) (ν := ν) hε
    exact lyapunovExponent_le_erealLog_of_integral_matrixMaxNorm_le mats ν
      (by linarith) hc₂ hbound
  rcases eq_or_lt_of_le hρ_nn with hρ0 | hρ_pos
  · rw [← hρ0, MeasureTheory.erealLog_zero, le_bot_iff]
    by_contra hbot
    have h_all : ∀ r : ℝ, lyapunovExponent mats ν ≤ (r : EReal) := fun r ↦ by
      have h := hε_le (Real.exp_pos r)
      rwa [← hρ0, zero_add, Real.log_exp] at h
    have hle : ((lyapunovExponent mats ν).toReal : EReal) ≤
        (((lyapunovExponent mats ν).toReal - 1 : ℝ) : EReal) := by
      rw [EReal.coe_toReal (lyapunovExponent_ne_top mats ν) hbot]
      exact h_all ((lyapunovExponent mats ν).toReal - 1)
    rw [EReal.coe_le_coe_iff] at hle
    linarith
  · rw [MeasureTheory.erealLog_of_pos hρ_pos]
    have hadd : Tendsto (fun q : ℕ ↦ ρ + 1 / ((q : ℝ) + 1)) atTop (𝓝 ρ) := by
      simpa only [add_zero, one_div] using
        (tendsto_const_nhds (x := ρ)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hlog : Tendsto (fun q : ℕ ↦ (Real.log (ρ + 1 / ((q : ℝ) + 1)) : EReal))
        atTop (𝓝 (Real.log ρ : EReal)) :=
      EReal.tendsto_coe.mpr ((Real.continuousAt_log hρ_pos.ne').tendsto.comp hadd)
    exact ge_of_tendsto' hlog fun q ↦ hε_le (by positivity)

/-- **Lyapunov exponent upper bound for arbitrary real matrices**: for arbitrary
real factor matrices `mats : κ → Matrix ι ι ℝ` on a nonempty finite index type `ι` and any
probability measure `ν` on a finite discrete alphabet `κ`, if `μ` is the largest positive
eigenvalue of `absExpectationMatrix mats ν`, then
`lyapunovExponent mats ν ≤ (Real.log μ : EReal)`. -/
theorem lyapunovExponent_le_erealLog
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] {μ : ℝ}
    (hμ : IsLargestPosEigenvalue (absExpectationMatrix mats ν) μ) :
    lyapunovExponent mats ν ≤ (Real.log μ : EReal) := by
  have hμ_eq : μ = Matrix.perronRoot (absExpectationMatrix mats ν) :=
    (abs_root_le_of_nonneg_of_isLargestPosEigenvalue (absExpectationMatrix_nonneg mats ν) hμ).1
  have hle := lyapunovExponent_le_erealLog_perronRoot_abs mats ν
  rwa [← hμ_eq, MeasureTheory.erealLog_of_pos hμ.1] at hle

/-- **Almost-sure Lyapunov exponent upper bound across matrix norms**: for arbitrary real factor
matrices `mats : κ → Matrix ι ι ℝ` on a nonempty
finite index type `ι`, if `μ` is the largest positive eigenvalue of
`absExpectationMatrix mats ν`, then for any compatible vector-space norm on `Matrix ι ι ℝ`,
`erealLog ‖randMatProd mats n ω‖ / n` converges `prodLaw ν`-almost surely to
`lyapunovExponent mats ν ≤ (Real.log μ : EReal)`. -/
theorem ae_tendsto_erealLog_norm_le_log
    [instN : NormedAddCommGroup (Matrix ι ι ℝ)] [instS : NormedSpace ℝ (Matrix ι ι ℝ)]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] {μ : ℝ}
    (hμ : IsLargestPosEigenvalue (absExpectationMatrix mats ν) μ)
    (hAdd : ∀ A B : Matrix ι ι ℝ, instN.add A B = Matrix.of fun i j ↦ A i j + B i j := by
      intros; ext; rfl)
    (hSMul : ∀ (r : ℝ) (A : Matrix ι ι ℝ), instS.smul r A = Matrix.of fun i j ↦ r * A i j := by
      intros; ext; rfl) :
    ∀ᵐ ω ∂(prodLaw ν),
      Tendsto (fun n : ℕ ↦ MeasureTheory.erealLog ‖randMatProd mats n ω‖ / (n : EReal))
        atTop (𝓝 (lyapunovExponent mats ν)) ∧
      lyapunovExponent mats ν ≤ (Real.log μ : EReal) := by
  have hle := lyapunovExponent_le_erealLog mats ν hμ
  filter_upwards [ae_tendsto_erealLog_norm_div_lyapunovExponent mats ν hAdd hSMul] with ω ht
  exact ⟨ht, hle⟩

/-- **Nonnegative Lyapunov exponent upper bound**: for entrywise nonnegative
factor matrices `mats : κ → Matrix ι ι ℝ` on a nonempty finite index type `ι`, if `μ` is the
largest positive eigenvalue of `expectationMatrix mats ν`, then
`lyapunovExponent mats ν ≤ (Real.log μ : EReal)`. -/
theorem lyapunovExponent_le_erealLog_of_nonneg
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] {μ : ℝ}
    (hm : ∀ c i j, 0 ≤ mats c i j)
    (hμ : IsLargestPosEigenvalue (expectationMatrix mats ν) μ) :
    lyapunovExponent mats ν ≤ (Real.log μ : EReal) := by
  rw [← absExpectationMatrix_eq_of_nonneg hm] at hμ
  exact lyapunovExponent_le_erealLog mats ν hμ

omit [Finite κ] [DiscreteMeasurableSpace κ] [DecidableEq ι] in
/-- Strict positivity of `Matrix.perronRoot (expectationMatrix mats ν)` when every entry of
`expectationMatrix mats ν` is strictly positive. -/
private lemma perronRoot_expectationMatrix_pos_of_pos
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ)
    (hpos : ∀ i j, 0 < (expectationMatrix mats ν) i j) :
    0 < Matrix.perronRoot (expectationMatrix mats ν) := by
  classical
  obtain ⟨_, c₂, _, _, hbounds⟩ := pow_entryMax_theta_of_pos hpos
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 := (hbounds 1).2 i₀ i₀
  rw [pow_one, pow_one] at h1
  have hpos_i₀ : 0 < (expectationMatrix mats ν) i₀ i₀ := hpos i₀ i₀
  refine lt_of_le_of_ne (Matrix.perronRoot_nonneg _) ?_
  intro h0
  rw [← h0, mul_zero] at h1
  exact hpos_i₀.not_ge h1

/-- **Nonnegative Lyapunov exponent upper bound for strictly positive expectation**: for
entrywise nonnegative factor matrices `mats : κ → Matrix ι ι ℝ` on a
nonempty finite index type `ι`, if `expectationMatrix mats ν` has strictly positive entries
(without assuming distinct eigenvalues), then
`lyapunovExponent mats ν ≤ (Real.log (Matrix.perronRoot (expectationMatrix mats ν)) : EReal)`. -/
theorem lyapunovExponent_le_erealLog_of_nonneg_of_pos
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν]
    (hm : ∀ c i j, 0 ≤ mats c i j)
    (hpos : ∀ i j, 0 < (expectationMatrix mats ν) i j) :
    lyapunovExponent mats ν ≤
      (Real.log (Matrix.perronRoot (expectationMatrix mats ν)) : EReal) := by
  obtain ⟨_, c₂, _, hc₂, hbounds⟩ := expected_matrixMaxNorm_theta_of_pos hm hpos
  exact lyapunovExponent_le_erealLog_of_integral_matrixMaxNorm_le mats ν
    (perronRoot_expectationMatrix_pos_of_pos mats ν hpos) hc₂ (fun n ↦ (hbounds n).2)

/-- **Almost-sure nonnegative Lyapunov exponent upper bound**:
for entrywise nonnegative factor matrices `mats : κ → Matrix ι ι ℝ` on a nonempty finite index type
`ι` whose expectation matrix `M = expectationMatrix mats ν` has strictly positive entries, and any
compatible vector-space norm on `Matrix ι ι ℝ`, `erealLog ‖randMatProd mats n ω‖ / n` converges
`prodLaw ν`-almost surely to a limit `≤ (Real.log (Matrix.perronRoot M) : EReal)`. -/
theorem ae_tendsto_erealLog_norm_le_log_of_nonneg_of_pos
    [instN : NormedAddCommGroup (Matrix ι ι ℝ)] [instS : NormedSpace ℝ (Matrix ι ι ℝ)]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν]
    (hm : ∀ c i j, 0 ≤ mats c i j)
    (hpos : ∀ i j, 0 < (expectationMatrix mats ν) i j)
    (hAdd : ∀ A B : Matrix ι ι ℝ, instN.add A B = Matrix.of fun i j ↦ A i j + B i j := by
      intros; ext; rfl)
    (hSMul : ∀ (r : ℝ) (A : Matrix ι ι ℝ), instS.smul r A = Matrix.of fun i j ↦ r * A i j := by
      intros; ext; rfl) :
    ∀ᵐ ω ∂(prodLaw ν),
      Tendsto (fun n : ℕ ↦ MeasureTheory.erealLog ‖randMatProd mats n ω‖ / (n : EReal))
        atTop (𝓝 (lyapunovExponent mats ν)) ∧
      lyapunovExponent mats ν ≤
        (Real.log (Matrix.perronRoot (expectationMatrix mats ν)) : EReal) := by
  have hle := lyapunovExponent_le_erealLog_of_nonneg_of_pos mats ν hm hpos
  filter_upwards [ae_tendsto_erealLog_norm_div_lyapunovExponent mats ν hAdd hSMul] with ω ht
  exact ⟨ht, hle⟩

end GeneralAlphabet

section BinaryLyapunovBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Binary Lyapunov exponent upper bound via absolute expectation Perron root**: for arbitrary
real matrices `A, B : Matrix ι ι ℝ` on a nonempty finite index
type `ι` and `p ∈ [0, 1]`, `binaryLyapunovExponent A B p hp0 hp1` is bounded above by
`MeasureTheory.erealLog (Matrix.perronRoot (binaryAbsExpectation p A B))`. -/
theorem binaryLyapunovExponent_le_erealLog_perronRoot_abs
    (A B : Matrix ι ι ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryLyapunovExponent A B p hp0 hp1 ≤
      MeasureTheory.erealLog (Matrix.perronRoot (binaryAbsExpectation p A B)) := by
  rw [binaryLyapunovExponent_def, ← absExpectationMatrix_boolMatChoice_binaryLaw A B hp0 hp1]
  exact lyapunovExponent_le_erealLog_perronRoot_abs (boolMatChoice A B) (binaryLaw p hp0 hp1)

/-- **Binary Lyapunov exponent upper bound for arbitrary real matrices**: for
arbitrary real matrices `A, B : Matrix ι ι ℝ` on a nonempty finite index type `ι` and `p ∈ [0, 1]`,
if `μ` is the largest positive eigenvalue of
`binaryAbsExpectation p A B = p • absMatrix A + (1 - p) • absMatrix B`, then
`binaryLyapunovExponent A B p hp0 hp1 ≤ (Real.log μ : EReal)`. -/
theorem binaryLyapunovExponent_le_erealLog
    (A B : Matrix ι ι ℝ) {p μ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ : IsLargestPosEigenvalue (binaryAbsExpectation p A B) μ) :
    binaryLyapunovExponent A B p hp0 hp1 ≤ (Real.log μ : EReal) := by
  rw [binaryLyapunovExponent_def]
  rw [← absExpectationMatrix_boolMatChoice_binaryLaw A B hp0 hp1] at hμ
  exact lyapunovExponent_le_erealLog (boolMatChoice A B) (binaryLaw p hp0 hp1) hμ

/-- **Nonnegative binary Lyapunov exponent upper bound**: for entrywise
nonnegative matrices `A, B : Matrix ι ι ℝ` on a nonempty finite index type `ι` and `p ∈ [0, 1]`, if
`μ` is the largest positive eigenvalue of `binaryExpectation p A B = p • A + (1 - p) • B`, then
`binaryLyapunovExponent A B p hp0 hp1 ≤ (Real.log μ : EReal)`. -/
theorem binaryLyapunovExponent_le_erealLog_of_nonneg
    {A B : Matrix ι ι ℝ} {p μ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hμ : IsLargestPosEigenvalue (binaryExpectation p A B) μ) :
    binaryLyapunovExponent A B p hp0 hp1 ≤ (Real.log μ : EReal) := by
  rw [← binaryAbsExpectation_eq_of_nonneg hA hB] at hμ
  exact binaryLyapunovExponent_le_erealLog A B hp0 hp1 hμ

/-- **Nonnegative binary Lyapunov exponent upper bound for strictly positive expectation**: for
entrywise nonnegative matrices `A, B : Matrix ι ι ℝ` on a nonempty finite
index type `ι` and `p ∈ [0, 1]`, if `binaryExpectation p A B = p • A + (1 - p) • B` has strictly
positive entries (without assuming distinct eigenvalues), then
`binaryLyapunovExponent A B p hp0 hp1 ≤ (Real.log (Matrix.perronRoot M) : EReal)` where
`M = binaryExpectation p A B`. -/
theorem binaryLyapunovExponent_le_erealLog_of_nonneg_of_pos
    {A B : Matrix ι ι ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hpos : ∀ i j, 0 < (binaryExpectation p A B) i j) :
    binaryLyapunovExponent A B p hp0 hp1 ≤
      (Real.log (Matrix.perronRoot (binaryExpectation p A B)) : EReal) := by
  rw [binaryLyapunovExponent_def, ← expectationMatrix_boolMatChoice_binaryLaw A B hp0 hp1]
  refine lyapunovExponent_le_erealLog_of_nonneg_of_pos (boolMatChoice A B) (binaryLaw p hp0 hp1)
    (fun b i j ↦ by cases b <;> simp [hA i j, hB i j]) ?_
  simpa only [expectationMatrix_boolMatChoice_binaryLaw] using hpos

end BinaryLyapunovBound

section NonVacuityWitnesses

/-- Joint non-vacuity witness on the signed invertible `2 × 2` matrices `A = [[-2, 1], [3, 1]]` and
`B = [[1, 0], [1, 1]]` at `p = 1 / 2` with dominant eigenvalue `μ = (5 + √17) / 4`. -/
theorem exists_signed_binaryLyapunovExponent_le_log_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (p μ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      A ≠ B ∧ A.det ≠ 0 ∧ B.det ≠ 0 ∧
      (∃ i j, A i j < 0) ∧
      p = 1 / 2 ∧ μ = (5 + Real.sqrt 17) / 4 ∧
      IsLargestPosEigenvalue (binaryAbsExpectation p A B) μ ∧
      binaryLyapunovExponent A B p hp0 hp1 ≤ (Real.log μ : EReal) := by
  obtain ⟨A, B, p, μ, hp0, hp1, hAB_ne, hAdet, hBdet, hA_neg, hp_eq, hμ_eq, hM_simple, -⟩ :=
    exists_signed_binary_expected_matrixMaxNorm_O_witness
  have hM_largest : IsLargestPosEigenvalue (binaryAbsExpectation p A B) μ :=
    hM_simple.isLargestPosEigenvalue
  exact ⟨A, B, p, μ, hp0, hp1, hAB_ne, hAdet, hBdet, hA_neg, hp_eq, hμ_eq, hM_largest,
    binaryLyapunovExponent_le_erealLog A B hp0 hp1 hM_largest⟩

/-- Joint non-vacuity witness on Pollicott's concrete invertible positive `2 × 2` matrices
`A = [[2, 1], [1, 1]]` and `B = [[3, 1], [2, 1]]` at `p = 1 / 2` with `μ = (7 + √33) / 4`. -/
theorem exists_binaryLyapunovExponent_le_log_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (p μ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      A ≠ B ∧ A.det ≠ 0 ∧ B.det ≠ 0 ∧
      (∀ i j, 0 < A i j) ∧ (∀ i j, 0 < B i j) ∧
      p = 1 / 2 ∧ μ = (7 + Real.sqrt 33) / 4 ∧
      HasDistinctRealEigenvalues (binaryExpectation p A B) ∧
      IsLargestPosEigenvalue (binaryExpectation p A B) μ ∧
      binaryLyapunovExponent A B p hp0 hp1 ≤ (Real.log μ : EReal) := by
  obtain ⟨A, B, p, μ, hp0, hp1, hAB_ne, hAdet, hBdet, hA_pos, hB_pos, hp_eq, hμ_eq,
    hM_dist, hM_largest, ⟨_, c₂, _, hc₂, hbounds⟩⟩ :=
    exists_binary_expected_matrixMaxNorm_theta_witness
  refine ⟨A, B, p, μ, hp0, hp1, hAB_ne, hAdet, hBdet, hA_pos, hB_pos, hp_eq, hμ_eq,
    hM_dist, hM_largest, ?_⟩
  exact binaryLyapunovExponent_le_erealLog_of_integral_matrixMaxNorm_le A B hp0 hp1
    (isLargestPosEigenvalue_iff.mp hM_largest).1 hc₂ (fun n ↦ (hbounds n).2)

end NonVacuityWitnesses

end LyapunovMainBound

end Papers.arxiv_2509_18944
