module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Solal Martin, Emilie Chouzenoux,
Víctor Elvira, "A novel sequential method for building upper and lower bounds of moments
of distributions", arXiv:2512.01761 (v2), https://arxiv.org/abs/2512.01761. Original paper
copyright (c) 2025-2026 Solal Martin, Emilie Chouzenoux, Víctor Elvira, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Papers.arxiv_2512_01761.TangentBounds

import Papers.arxiv_2512_01761.GaussianMoments

/-!
# Piecewise Gaussian Envelopes, Divide-and-Conquer Merge, and Dyadic Pool Selection

Formalization of Sections 3 and 4.3 of Solal Martin, Emilie Chouzenoux, and Víctor Elvira,
*A novel sequential method for building upper and lower bounds of moments of distributions*
(`arXiv:2512.01761v2`), under standard Lean axioms.

## Main declarations

- **Piecewise envelopes**: `piecewiseMinorant`, `piecewiseMajorant`, `envelopeGap`,
  `piecewiseMinorant_le_unnormLogDensity`, `unnormLogDensity_le_piecewiseMajorant`,
  `envelopeGap_nonneg`, `piecewiseMinorant_mem_eq`, `piecewiseMajorant_mem_eq`,
  `envelopeGap_mem_eq_zero`, `continuous_piecewiseMinorant`, `continuous_piecewiseMajorant`,
  `continuous_envelopeGap`.
- **Unnormalized Gaussian intersections & piecewise representation**:
  `unnormGauss_eq_iff_log_quad_eq`, `unnormGauss_eq_or_intersections_card_le_two`,
  `unnormGauss_lt_or_gt_on_isPreconnected`, `piecewiseMinorant_union`,
  `piecewiseMajorant_union`, `extendedPiece`, `exists_piecewiseMinorant_pieces`,
  `exists_piecewiseMajorant_pieces`.
- **Compound integral bounds & subinterval selection**:
  `compoundLowerBound`, `compoundUpperBound`, `compoundGap`,
  `compoundLowerBound_le_momentIntegral_le_compoundUpperBound`,
  `compoundGap_eq_integral_abs_mul_envelopeGap`, `compoundLowerBound_const_one_pos`,
  `tangencySubinterval`, `subintervalLowerBound`, `subintervalUpperBound`, `subintervalGap`,
  `sum_subintervalLowerBound`, `sum_subintervalUpperBound`, `sum_subintervalGap`,
  `exists_subintervalGap_maximizer`, `compoundBounds_sound_of_compoundGap_le`.
- **Quantile compact, dyadic candidate pool, and pool insertion**:
  `quantileIntervalLower`, `quantileIntervalUpper`,
  `setIntegral_compl_Icc_gaussMajorant_quantile`, `dyadicDepth`, `dyadicCandidatePool`,
  `card_dyadicCandidatePool`, `dyadicCandidatePool_mono`,
  `exists_dyadicCandidatePool_card_lt`, `intCast_mem_dyadicCandidatePool`,
  `card_dyadicCandidatePool_benchmark_p`, `card_dyadicCandidatePool_benchmark_q`,
  `poolTargetLocation`, `exists_poolNearestCandidate`, `exists_algoTwo_step`.

## Source correspondence

- Section 3.2 (`03a_piecewisebound_compound.tex`): `\eqref{eq:compound_min}`,
  `\eqref{eq:compound_maj}`, `\eqref{eq:enveloppepi}`, tangency interpolation,
  `\eqref{eq:compound_min_solution}`, `\eqref{eq_upper_env_1}`,
  `\eqref{eq_upper_env_2}`.
- Section 3.3–3.4 (`03b_algo_compound.tex`): `\eqref{eq:compoundbnd}`, `\eqref{eq:ub_I}`,
  `\eqref{eq:lb_I}`, `\eqref{eq:iota}`.
- Section 4.1 (`04_convergence_proofs.tex`): `\eqref{eq:h_n}`, `\eqref{eq:G_n}`.
- Section 4.3 (`04_convergence_proofs.tex`): `\eqref{eq_ab}`, `\label{algo:two}`.
- Section 6.2 (`06b_description_experiments.tex`, line 98): dyadic candidate counts `6145` and
  `5633` at `\ell = 10000`.

## Formalization notes

- Algorithm 2 (`03b_algo_compound.tex:33`) permits `M_1 \ge 1` initial
  tangency points, whereas Algorithm 4 (`04_convergence_proofs.tex:780-781`)
  divides by `M_n - 1` (`1 / (M : ℝ)` in `poolTargetLocation` for `t : Fin (M + 1) → ℝ`), which
  requires `M_n \ge 2`; accordingly, `poolTargetLocation_boundary_mem_tangencySubinterval` and
  `exists_algoTwo_step` carry `(hM : 0 < M)`.
- `dyadicCandidatePool` guards `⌊a⌋ ≤ ⌈b⌉` (matching Algorithm 3's `while x \le \lceil b \rceil`
  loop at `04_convergence_proofs.tex:748`), and `dyadicCandidatePool_nonempty` and
  `card_dyadicCandidatePool` carry `{a b : ℝ} (hab : a ≤ b)`.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_01761
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators NNReal ENNReal Polynomial

/-! ### 1. Piecewise Minorant and Majorant Envelopes -/
section PiecewiseEnvelopes

/-- Piecewise Gaussian minorant `\underline{C}(x; T) = \max_{t \in T} \underline{b}(x; t)`. -/
def piecewiseMinorant (φ β : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) (x : ℝ) : ℝ :=
  T.sup' hT (fun t ↦ gaussMinorant φ β t x)
theorem piecewiseMinorant_def (φ β : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) :
    piecewiseMinorant φ β T hT = fun x ↦ T.sup' hT (fun t ↦ gaussMinorant φ β t x) := by rfl
@[grind =] theorem piecewiseMinorant_apply (φ β : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty)
    (x : ℝ) : piecewiseMinorant φ β T hT x = T.sup' hT (fun t ↦ gaussMinorant φ β t x) := by
  rfl
/-- Piecewise Gaussian majorant `\overline{C}(x; T) = \min_{t \in T} \overline{b}(x; t)`. -/
def piecewiseMajorant (φ ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) (x : ℝ) : ℝ :=
  T.inf' hT (fun t ↦ gaussMajorant φ ν t x)
theorem piecewiseMajorant_def (φ ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) :
    piecewiseMajorant φ ν T hT = fun x ↦ T.inf' hT (fun t ↦ gaussMajorant φ ν t x) := by rfl
@[grind =] theorem piecewiseMajorant_apply (φ ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty)
    (x : ℝ) : piecewiseMajorant φ ν T hT x = T.inf' hT (fun t ↦ gaussMajorant φ ν t x) := by
  rfl
/-- Pointwise gap `h(x; T) = \overline{C}(x; T) - \underline{C}(x; T)`. -/
def envelopeGap (φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) (x : ℝ) : ℝ :=
  piecewiseMajorant φ ν T hT x - piecewiseMinorant φ β T hT x
theorem envelopeGap_def (φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) :
    envelopeGap φ β ν T hT =
      fun x ↦ piecewiseMajorant φ ν T hT x - piecewiseMinorant φ β T hT x := by rfl
@[grind =] theorem envelopeGap_apply (φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty)
    (x : ℝ) : envelopeGap φ β ν T hT x =
      piecewiseMajorant φ ν T hT x - piecewiseMinorant φ β T hT x := by rfl
/-- On `{t}`, `piecewiseMinorant` reduces to `gaussMinorant`. -/
@[grind =] theorem piecewiseMinorant_singleton (φ β : ℝ → ℝ) (t : ℝ)
    (hT : ({t} : Finset ℝ).Nonempty := Finset.singleton_nonempty t) (x : ℝ) :
    piecewiseMinorant φ β {t} hT x = gaussMinorant φ β t x := by simp [piecewiseMinorant_apply]
/-- On `{t}`, `piecewiseMajorant` reduces to `gaussMajorant`. -/
@[grind =] theorem piecewiseMajorant_singleton (φ ν : ℝ → ℝ) (t : ℝ)
    (hT : ({t} : Finset ℝ).Nonempty := Finset.singleton_nonempty t) (x : ℝ) :
    piecewiseMajorant φ ν {t} hT x = gaussMajorant φ ν t x := by simp [piecewiseMajorant_apply]
/-- On `{t}`, `envelopeGap` reduces to `gaussMajorant φ ν t x - gaussMinorant φ β t x`. -/
@[grind =] theorem envelopeGap_singleton (φ β ν : ℝ → ℝ) (t : ℝ)
    (hT : ({t} : Finset ℝ).Nonempty := Finset.singleton_nonempty t) (x : ℝ) :
    envelopeGap φ β ν {t} hT x = gaussMajorant φ ν t x - gaussMinorant φ β t x := by
  simp [envelopeGap_apply, piecewiseMinorant_singleton, piecewiseMajorant_singleton]
/-- Each active `gaussMinorant φ β t` (`t ∈ T`) is bounded above by `piecewiseMinorant`. -/
theorem gaussMinorant_le_piecewiseMinorant (φ β : ℝ → ℝ) {T : Finset ℝ} (hT : T.Nonempty)
    {t : ℝ} (ht : t ∈ T) (x : ℝ) : gaussMinorant φ β t x ≤ piecewiseMinorant φ β T hT x :=
  Finset.le_sup' (fun s ↦ gaussMinorant φ β s x) ht
/-- `piecewiseMajorant` is bounded above by each active `gaussMajorant φ ν t` (`t ∈ T`). -/
theorem piecewiseMajorant_le_gaussMajorant (φ ν : ℝ → ℝ) {T : Finset ℝ} (hT : T.Nonempty)
    {t : ℝ} (ht : t ∈ T) (x : ℝ) : piecewiseMajorant φ ν T hT x ≤ gaussMajorant φ ν t x :=
  Finset.inf'_le (fun s ↦ gaussMajorant φ ν s x) ht
/-- Nonnegativity of `piecewiseMinorant` everywhere. -/
theorem piecewiseMinorant_nonneg (φ β : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) (x : ℝ) :
    0 ≤ piecewiseMinorant φ β T hT x := by
  have ⟨t, ht⟩ := hT
  exact (gaussMinorant_nonneg φ β t x).trans (gaussMinorant_le_piecewiseMinorant φ β hT ht x)
/-- Nonnegativity of `piecewiseMajorant` everywhere. -/
theorem piecewiseMajorant_nonneg (φ ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) (x : ℝ) :
    0 ≤ piecewiseMajorant φ ν T hT x := Finset.le_inf' hT _ fun t _ ↦ gaussMajorant_nonneg φ ν t x
/-- Strict positivity of `piecewiseMinorant` when `0 < β t` for all `t ∈ T`. -/
theorem piecewiseMinorant_pos (φ : ℝ → ℝ) {β : ℝ → ℝ} {T : Finset ℝ} (hT : T.Nonempty)
    (hβ : ∀ t ∈ T, 0 < β t) (x : ℝ) : 0 < piecewiseMinorant φ β T hT x := by
  have ⟨t, ht⟩ := hT
  exact (gaussMinorant_pos φ (hβ t ht) x).trans_le
    (gaussMinorant_le_piecewiseMinorant φ β hT ht x)
/-- Strict positivity of `piecewiseMajorant` when `0 < ν t` for all `t ∈ T`. -/
theorem piecewiseMajorant_pos (φ : ℝ → ℝ) {ν : ℝ → ℝ} {T : Finset ℝ} (hT : T.Nonempty)
    (hν : ∀ t ∈ T, 0 < ν t) (x : ℝ) : 0 < piecewiseMajorant φ ν T hT x := by
  rw [piecewiseMajorant_apply, Finset.lt_inf'_iff]; exact fun t ht ↦ gaussMajorant_pos φ (hν t ht) x
/-- Pointwise lower envelope bound `\underline{C}(x; T) \le \pi(x)`. -/
theorem piecewiseMinorant_le_unnormLogDensity {φ β : ℝ → ℝ} (hβ : HasMajorantCurvature φ β)
    (T : Finset ℝ) (hT : T.Nonempty) (x : ℝ) :
    piecewiseMinorant φ β T hT x ≤ unnormLogDensity φ x :=
  Finset.sup'_le hT _ fun t _ ↦ gaussMinorant_le_unnormLogDensity hβ t x
/-- Pointwise upper envelope bound `\pi(x) \le \overline{C}(x; T)`. -/
theorem unnormLogDensity_le_piecewiseMajorant {φ ν : ℝ → ℝ} (hν : HasMinorantCurvature φ ν)
    (T : Finset ℝ) (hT : T.Nonempty) (x : ℝ) :
    unnormLogDensity φ x ≤ piecewiseMajorant φ ν T hT x :=
  Finset.le_inf' hT _ fun t _ ↦ unnormLogDensity_le_gaussMajorant hν t x
/-- Combined envelope sandwich `\underline{C}(x; T) \le \pi(x) \le \overline{C}(x; T)`. -/
theorem piecewiseMinorant_le_unnormLogDensity_le_piecewiseMajorant {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (T : Finset ℝ) (hT : T.Nonempty) (x : ℝ) :
    piecewiseMinorant φ β T hT x ≤ unnormLogDensity φ x ∧
      unnormLogDensity φ x ≤ piecewiseMajorant φ ν T hT x :=
  ⟨piecewiseMinorant_le_unnormLogDensity hβ T hT x,
    unnormLogDensity_le_piecewiseMajorant hν T hT x⟩
/-- Nonnegativity of `envelopeGap φ β ν T hT x` under curvature assumptions. -/
theorem envelopeGap_nonneg {φ β ν : ℝ → ℝ} (hβ : HasMajorantCurvature φ β)
    (hν : HasMinorantCurvature φ ν) (T : Finset ℝ) (hT : T.Nonempty) (x : ℝ) :
    0 ≤ envelopeGap φ β ν T hT x :=
  sub_nonneg.mpr ((piecewiseMinorant_le_unnormLogDensity hβ T hT x).trans
    (unnormLogDensity_le_piecewiseMajorant hν T hT x))
/-- Exact tangency interpolation `\underline{C}(t; T) = \pi(t)` for every `t ∈ T`. -/
theorem piecewiseMinorant_mem_eq {φ β : ℝ → ℝ} (hβ : HasMajorantCurvature φ β)
    {T : Finset ℝ} (hT : T.Nonempty) {t : ℝ} (ht : t ∈ T) :
    piecewiseMinorant φ β T hT t = unnormLogDensity φ t :=
  le_antisymm (piecewiseMinorant_le_unnormLogDensity hβ T hT t)
    ((gaussMinorant_self φ (hβ.2.1 t)).symm.trans_le
      (gaussMinorant_le_piecewiseMinorant φ β hT ht t))
/-- Exact tangency interpolation `\overline{C}(t; T) = \pi(t)` for every `t ∈ T`. -/
theorem piecewiseMajorant_mem_eq {φ ν : ℝ → ℝ} (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {t : ℝ} (ht : t ∈ T) :
    piecewiseMajorant φ ν T hT t = unnormLogDensity φ t :=
  le_antisymm ((piecewiseMajorant_le_gaussMajorant φ ν hT ht t).trans_eq
    (gaussMajorant_self φ (hν.2.1 t))) (unnormLogDensity_le_piecewiseMajorant hν T hT t)
/-- Exact vanishing `envelopeGap φ β ν T hT t = 0` at every active tangency point `t ∈ T`. -/
theorem envelopeGap_mem_eq_zero {φ β ν : ℝ → ℝ} (hβ : HasMajorantCurvature φ β)
    (hν : HasMinorantCurvature φ ν) {T : Finset ℝ} (hT : T.Nonempty) {t : ℝ} (ht : t ∈ T) :
    envelopeGap φ β ν T hT t = 0 := by
  rw [envelopeGap_apply, piecewiseMajorant_mem_eq hν hT ht, piecewiseMinorant_mem_eq hβ hT ht,
    sub_self]
/-- Enlarging `T₁ ⊆ T₂` increases `piecewiseMinorant` pointwise. -/
theorem piecewiseMinorant_mono (φ β : ℝ → ℝ) {T₁ T₂ : Finset ℝ}
    (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty) (hsub : T₁ ⊆ T₂) (x : ℝ) :
    piecewiseMinorant φ β T₁ hT₁ x ≤ piecewiseMinorant φ β T₂ hT₂ x :=
  Finset.sup'_mono (fun t ↦ gaussMinorant φ β t x) hsub hT₁
/-- Enlarging `T₁ ⊆ T₂` decreases `piecewiseMajorant` pointwise. -/
theorem piecewiseMajorant_anti (φ ν : ℝ → ℝ) {T₁ T₂ : Finset ℝ}
    (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty) (hsub : T₁ ⊆ T₂) (x : ℝ) :
    piecewiseMajorant φ ν T₂ hT₂ x ≤ piecewiseMajorant φ ν T₁ hT₁ x :=
  Finset.inf'_mono (fun t ↦ gaussMajorant φ ν t x) hsub hT₁
/-- Enlarging `T₁ ⊆ T₂` decreases `envelopeGap` pointwise. -/
theorem envelopeGap_anti (φ β ν : ℝ → ℝ) {T₁ T₂ : Finset ℝ}
    (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty) (hsub : T₁ ⊆ T₂) (x : ℝ) :
    envelopeGap φ β ν T₂ hT₂ x ≤ envelopeGap φ β ν T₁ hT₁ x :=
  sub_le_sub (piecewiseMajorant_anti φ ν hT₁ hT₂ hsub x)
    (piecewiseMinorant_mono φ β hT₁ hT₂ hsub x)
/-- Global continuity of `piecewiseMinorant φ β T hT` on `ℝ`. -/
@[continuity, fun_prop] theorem continuous_piecewiseMinorant (φ β : ℝ → ℝ) (T : Finset ℝ)
    (hT : T.Nonempty) : Continuous (piecewiseMinorant φ β T hT) :=
  Continuous.finset_sup'_apply hT fun t _ ↦ continuous_gaussMinorant φ β t
/-- Global continuity of `piecewiseMajorant φ ν T hT` on `ℝ`. -/
@[continuity, fun_prop] theorem continuous_piecewiseMajorant (φ ν : ℝ → ℝ) (T : Finset ℝ)
    (hT : T.Nonempty) : Continuous (piecewiseMajorant φ ν T hT) :=
  Continuous.finset_inf'_apply hT fun t _ ↦ continuous_gaussMajorant φ ν t
/-- Global continuity of `envelopeGap φ β ν T hT` on `ℝ`. -/
@[continuity, fun_prop] theorem continuous_envelopeGap (φ β ν : ℝ → ℝ) (T : Finset ℝ)
    (hT : T.Nonempty) : Continuous (envelopeGap φ β ν T hT) :=
  (continuous_piecewiseMajorant φ ν T hT).sub (continuous_piecewiseMinorant φ β T hT)

end PiecewiseEnvelopes

/-! ### 2. Divide-and-Conquer Merge and Piecewise Envelope Representation -/
section DivideAndConquer

/-- Equality of two positive-scale, positive-bandwidth unnormalized Gaussian densities is
equivalent to equality of their quadratic log-densities. -/
theorem unnormGauss_eq_iff_log_quad_eq {C₁ C₂ μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (x : ℝ) :
    C₁ * gaussDensity μ₁ σ₁ x = C₂ * gaussDensity μ₂ σ₂ x ↔
      Real.log (C₁ / Real.sqrt (2 * Real.pi * σ₁ ^ 2)) - (x - μ₁) ^ 2 / (2 * σ₁ ^ 2) =
        Real.log (C₂ / Real.sqrt (2 * Real.pi * σ₂ ^ 2)) - (x - μ₂) ^ 2 / (2 * σ₂ ^ 2) := by
  have hpi := Real.pi_pos
  have hexp : ∀ {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (μ : ℝ), C * gaussDensity μ σ x =
      Real.exp (Real.log (C / Real.sqrt (2 * Real.pi * σ ^ 2)) - (x - μ) ^ 2 / (2 * σ ^ 2)) := by
    intro C σ hC hσ μ; have hs : 0 < Real.sqrt (2 * Real.pi * σ ^ 2) := by positivity
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos hC hs), gaussDensity_apply,
      ← mul_assoc, ← div_eq_mul_inv]; congr 2; ring
  rw [hexp hC₁ hσ₁ μ₁, hexp hC₂ hσ₂ μ₂, Real.exp_eq_exp]

/-- Two positive-scale, positive-bandwidth unnormalized Gaussian densities either agree everywhere
on `ℝ` or intersect in at most `2` points. -/
theorem unnormGauss_eq_or_intersections_card_le_two {C₁ C₂ : ℝ} (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    (∀ x : ℝ, C₁ * gaussDensity μ₁ σ₁ x = C₂ * gaussDensity μ₂ σ₂ x) ∨
      ∃ S : Finset ℝ, S.card ≤ 2 ∧
        {x : ℝ | C₁ * gaussDensity μ₁ σ₁ x = C₂ * gaussDensity μ₂ σ₂ x} ⊆ (S : Set ℝ) := by
  classical
  let a := (2 * σ₂ ^ 2)⁻¹ - (2 * σ₁ ^ 2)⁻¹; let b := μ₁ / σ₁ ^ 2 - μ₂ / σ₂ ^ 2
  let c := (Real.log (C₁ / Real.sqrt (2 * Real.pi * σ₁ ^ 2)) - μ₁ ^ 2 / (2 * σ₁ ^ 2)) -
    (Real.log (C₂ / Real.sqrt (2 * Real.pi * σ₂ ^ 2)) - μ₂ ^ 2 / (2 * σ₂ ^ 2))
  let P : ℝ[X] := Polynomial.C a * Polynomial.X ^ 2 +
    Polynomial.C b * Polynomial.X + Polynomial.C c
  have hiff : ∀ x : ℝ, C₁ * gaussDensity μ₁ σ₁ x = C₂ * gaussDensity μ₂ σ₂ x ↔ P.eval x = 0 := by
    intro x; rw [unnormGauss_eq_iff_log_quad_eq hC₁ hC₂ hσ₁ hσ₂ x]
    have halg : (Real.log (C₁ / Real.sqrt (2 * Real.pi * σ₁ ^ 2)) - (x - μ₁) ^ 2 / (2 * σ₁ ^ 2)) -
        (Real.log (C₂ / Real.sqrt (2 * Real.pi * σ₂ ^ 2)) - (x - μ₂) ^ 2 / (2 * σ₂ ^ 2)) =
        P.eval x := by
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, a, b, c]
      have h1 : σ₁ ^ 2 ≠ 0 := (pow_pos hσ₁ 2).ne'; have h2 : σ₂ ^ 2 ≠ 0 := (pow_pos hσ₂ 2).ne'
      field_simp; ring
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  by_cases hP : P = 0
  · exact Or.inl fun x ↦ (hiff x).mpr (by simp [hP])
  · refine Or.inr ⟨P.roots.toFinset, ?_, fun x hx ↦ ?_⟩
    · have hdeg : P.natDegree ≤ 2 := by dsimp only [P]; compute_degree!
      exact (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hdeg)
    · simpa only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP,
        Polynomial.IsRoot.def] using (hiff x).mp hx

private lemma continuous_lt_or_gt_on_isPreconnected {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) {I : Set ℝ} (hI : IsPreconnected I)
    (hdisj : ∀ x ∈ I, ψ₁ x ≠ ψ₂ x) :
    (∀ x ∈ I, ψ₁ x < ψ₂ x) ∨ (∀ x ∈ I, ψ₂ x < ψ₁ x) := by
  by_contra! h; obtain ⟨⟨x₁, hx₁I, hx₁⟩, ⟨x₂, hx₂I, hx₂⟩⟩ := h
  obtain ⟨z, hzI, hz0⟩ := hI.intermediate_value hx₂I hx₁I (hψ₁.sub hψ₂).continuousOn
    ⟨sub_nonpos.mpr (lt_of_le_of_ne hx₂ (hdisj x₂ hx₂I)).le,
      sub_nonneg.mpr (lt_of_le_of_ne hx₁ (hdisj x₁ hx₁I).symm).le⟩
  exact hdisj z hzI (sub_eq_zero.mp hz0)
/-- On any preconnected interval `I ⊆ ℝ` where two unnormalized Gaussians never agree, one strictly
dominates the other on all of `I`. -/
theorem unnormGauss_lt_or_gt_on_isPreconnected (C₁ C₂ μ₁ μ₂ σ₁ σ₂ : ℝ)
    {I : Set ℝ} (hI : IsPreconnected I)
    (hdisj : ∀ x ∈ I, C₁ * gaussDensity μ₁ σ₁ x ≠ C₂ * gaussDensity μ₂ σ₂ x) :
    (∀ x ∈ I, C₁ * gaussDensity μ₁ σ₁ x < C₂ * gaussDensity μ₂ σ₂ x) ∨
      (∀ x ∈ I, C₂ * gaussDensity μ₂ σ₂ x < C₁ * gaussDensity μ₁ σ₁ x) :=
  continuous_lt_or_gt_on_isPreconnected (continuous_const.mul (continuous_gaussDensity μ₁ σ₁))
    (continuous_const.mul (continuous_gaussDensity μ₂ σ₂)) hI hdisj
/-- Divide-and-conquer merge identity for `piecewiseMinorant` on `T₁ ∪ T₂`. -/
theorem piecewiseMinorant_union (φ β : ℝ → ℝ) {T₁ T₂ : Finset ℝ}
    (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty)
    (hU : (T₁ ∪ T₂).Nonempty := hT₁.mono Finset.subset_union_left) (x : ℝ) :
    piecewiseMinorant φ β (T₁ ∪ T₂) hU x =
      max (piecewiseMinorant φ β T₁ hT₁ x) (piecewiseMinorant φ β T₂ hT₂ x) :=
  Finset.sup'_union hT₁ hT₂ (fun t ↦ gaussMinorant φ β t x)
/-- Divide-and-conquer merge identity for `piecewiseMajorant` on `T₁ ∪ T₂`. -/
theorem piecewiseMajorant_union (φ ν : ℝ → ℝ) {T₁ T₂ : Finset ℝ}
    (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty)
    (hU : (T₁ ∪ T₂).Nonempty := hT₁.mono Finset.subset_union_left) (x : ℝ) :
    piecewiseMajorant φ ν (T₁ ∪ T₂) hU x =
      min (piecewiseMajorant φ ν T₁ hT₁ x) (piecewiseMajorant φ ν T₂ hT₂ x) :=
  Finset.inf'_union hT₁ hT₂ (fun t ↦ gaussMajorant φ ν t x)
/-- The `i`-th open piece `(v_i, v_{i+1})` determined by `K` breakpoints `v : Fin K → ℝ`:
`Set.univ` when `K = 0`, `(-∞, v 0)` for `i = 0`, `(v (i - 1), v i)` for `0 < i < K`, and
`(v (K - 1), +∞)` for `i = K`. -/
def extendedPiece {K : ℕ} (v : Fin K → ℝ) (i : Fin (K + 1)) : Set ℝ :=
  if hK : K = 0 then Set.univ
  else if _ : i.val = 0 then Set.Iio (v ⟨0, Nat.pos_of_ne_zero hK⟩)
  else if hiK : i.val < K then Set.Ioo (v ⟨i.val - 1, by omega⟩) (v ⟨i.val, hiK⟩)
  else Set.Ioi (v ⟨K - 1, by omega⟩)
theorem extendedPiece_def {K : ℕ} (v : Fin K → ℝ) (i : Fin (K + 1)) :
    extendedPiece v i =
      if hK : K = 0 then Set.univ
      else if _ : i.val = 0 then Set.Iio (v ⟨0, Nat.pos_of_ne_zero hK⟩)
      else if hiK : i.val < K then Set.Ioo (v ⟨i.val - 1, by omega⟩) (v ⟨i.val, hiK⟩)
      else Set.Ioi (v ⟨K - 1, by omega⟩) := by rfl
/-- When `K = 0`, `extendedPiece v i` is all of `ℝ`. -/
@[simp, grind =] theorem extendedPiece_zero_length (v : Fin 0 → ℝ) (i : Fin 1) :
    extendedPiece v i = Set.univ := by simp [extendedPiece_def]
/-- Every `extendedPiece v i` is an open subset of `ℝ`. -/
theorem isOpen_extendedPiece {K : ℕ} (v : Fin K → ℝ) (i : Fin (K + 1)) :
    IsOpen (extendedPiece v i) := by
  rw [extendedPiece_def]; split_ifs; exacts [isOpen_univ, isOpen_Iio, isOpen_Ioo, isOpen_Ioi]
/-- Every `extendedPiece v i` is preconnected. -/
theorem isPreconnected_extendedPiece {K : ℕ} (v : Fin K → ℝ) (i : Fin (K + 1)) :
    IsPreconnected (extendedPiece v i) := by
  rw [extendedPiece_def]; split_ifs
  exacts [isPreconnected_univ, isPreconnected_Iio, isPreconnected_Ioo, isPreconnected_Ioi]
/-- Under `StrictMono v`, every `extendedPiece v i` is nonempty. -/
theorem nonempty_extendedPiece {K : ℕ} {v : Fin K → ℝ} (hv : StrictMono v) (i : Fin (K + 1)) :
    (extendedPiece v i).Nonempty := by
  rw [extendedPiece_def]; split_ifs with hK hi0 hiK
  · exact Set.univ_nonempty
  · exact ⟨v ⟨0, Nat.pos_of_ne_zero hK⟩ - 1, mem_Iio.mpr (by linarith)⟩
  · exact nonempty_Ioo.mpr (hv (Fin.mk_lt_mk.mpr (by omega)))
  · exact ⟨v ⟨K - 1, by omega⟩ + 1, mem_Ioi.mpr (by linarith)⟩

private lemma exists_sep_of_mem_extendedPiece_lt {K : ℕ} {v : Fin K → ℝ} (hv : StrictMono v)
    {i i' : Fin (K + 1)} (hlt : i < i') {x y : ℝ}
    (hx : x ∈ extendedPiece v i) (hy : y ∈ extendedPiece v i') :
    ∃ r : Fin K, x < v r ∧ v r < y := by
  have hK : K ≠ 0 := by omega
  refine ⟨⟨i.val, by omega⟩, ?_, ?_⟩
  · rw [extendedPiece_def] at hx; split_ifs at hx with _ hi0 hiK
    · exact absurd ‹K = 0› hK
    · simpa only [Fin.mk_zero, hi0] using mem_Iio.mp hx
    · exact (mem_Ioo.mp hx).2
    · omega
  · rw [extendedPiece_def] at hy; split_ifs at hy with _ hi'0 hi'K
    · exact absurd ‹K = 0› hK
    · omega
    · exact (hv.monotone (Fin.mk_le_mk.mpr (by omega))).trans_lt (mem_Ioo.mp hy).1
    · exact (hv.monotone (Fin.mk_le_mk.mpr (by omega))).trans_lt (mem_Ioi.mp hy)
/-- Under `StrictMono v`, the open pieces `extendedPiece v i` are pairwise disjoint. -/
theorem pairwiseDisjoint_extendedPiece {K : ℕ} {v : Fin K → ℝ} (hv : StrictMono v) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin (K + 1))) (extendedPiece v) := by
  have hdisj : ∀ {i j : Fin (K + 1)}, i < j → Disjoint (extendedPiece v i) (extendedPiece v j) :=
    fun hlt ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
      obtain ⟨r, h1, h2⟩ := exists_sep_of_mem_extendedPiece_lt hv hlt hxi hxj; linarith
  intro i _ j _ hij; rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hdisj hlt
  · exact (hdisj hgt).symm
/-- Every real `x` belongs either to `Set.range v` or to `extendedPiece v i` for some `i`. -/
theorem mem_range_or_exists_mem_extendedPiece {K : ℕ} {v : Fin K → ℝ} (hv : StrictMono v)
    (x : ℝ) : x ∈ Set.range v ∨ ∃ i : Fin (K + 1), x ∈ extendedPiece v i := by
  by_cases hmem : x ∈ Set.range v
  · exact Or.inl hmem
  · right; rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · exact ⟨0, by simp⟩
    have hne : ∀ j : Fin K, x ≠ v j := fun j hj ↦ hmem ⟨j, hj.symm⟩
    by_cases hx0 : x < v ⟨0, hKpos⟩
    · exact ⟨⟨0, by omega⟩, by simp [extendedPiece_def, hKpos.ne', hx0]⟩
    · classical
      let S : Finset (Fin K) := Finset.univ.filter (fun j : Fin K ↦ v j < x)
      have hS : S.Nonempty := ⟨⟨0, hKpos⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hx0) (hne _).symm⟩⟩
      let m : Fin K := S.max' hS
      have hm_lt : v m < x := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      have hm_isLt : m.val < K := m.isLt
      by_cases hmK : m.val + 1 < K
      · refine ⟨⟨m.val + 1, by omega⟩, ?_⟩
        have hmid : extendedPiece v ⟨m.val + 1, by omega⟩ =
            Set.Ioo (v ⟨m.val + 1 - 1, by omega⟩) (v ⟨m.val + 1, hmK⟩) := by
          simp [extendedPiece_def, hKpos.ne', hmK]
        rw [hmid, mem_Ioo]; refine ⟨?_, ?_⟩
        · rwa [show (⟨m.val + 1 - 1, by omega⟩ : Fin K) = m from
            Fin.ext (Nat.add_sub_cancel m.val 1)]
        · by_contra! hge
          have hle_max : (⟨m.val + 1, hmK⟩ : Fin K) ≤ m := Finset.le_max' S _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hge (hne _).symm⟩)
          have hval_le : m.val + 1 ≤ m.val := Fin.le_def.mp hle_max; omega
      · have hm_eq : m.val = K - 1 := by omega
        refine ⟨⟨K, by omega⟩, ?_⟩
        have hlast : extendedPiece v ⟨K, by omega⟩ = Set.Ioi (v ⟨K - 1, by omega⟩) := by
          simp [extendedPiece_def, hKpos.ne']
        rw [hlast, mem_Ioi, show (⟨K - 1, by omega⟩ : Fin K) = m from Fin.ext hm_eq.symm]
        exact hm_lt
/-- Under `StrictMono v`, the closures of `extendedPiece v i` cover all of `ℝ`. -/
theorem iUnion_closure_extendedPiece {K : ℕ} {v : Fin K → ℝ} (hv : StrictMono v) :
    (⋃ i : Fin (K + 1), closure (extendedPiece v i)) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
  rcases mem_range_or_exists_mem_extendedPiece hv x with ⟨j, rfl⟩ | ⟨i, hxi⟩
  · have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · refine ⟨⟨0, by omega⟩, ?_⟩
      have hz : extendedPiece v ⟨0, by omega⟩ = Set.Iio (v ⟨0, hK⟩) := by
        simp [extendedPiece_def, hK.ne']
      rw [hz, closure_Iio, show (⟨0, hK⟩ : Fin K) = j from Fin.ext hj0.symm]
      exact mem_Iic.mpr le_rfl
    · refine ⟨⟨j.val, by omega⟩, ?_⟩
      have hm : extendedPiece v ⟨j.val, by omega⟩ =
          Set.Ioo (v ⟨j.val - 1, by omega⟩) (v ⟨j.val, j.isLt⟩) := by
        simp [extendedPiece_def, hK.ne', hjpos.ne', j.isLt]
      rw [hm, Fin.eta, closure_Ioo (hv (Fin.mk_lt_mk.mpr (by omega))).ne]
      exact ⟨(hv.monotone (Fin.mk_le_mk.mpr (by omega))), le_rfl⟩
  · exact ⟨i, subset_closure hxi⟩

private lemma not_mem_range_of_mem_extendedPiece {K : ℕ} {v : Fin K → ℝ} (hv : StrictMono v)
    {j : Fin (K + 1)} {x : ℝ} (hx : x ∈ extendedPiece v j) : x ∉ Set.range v := by
  rintro ⟨m, rfl⟩; rw [extendedPiece_def] at hx; split_ifs at hx with hK hj0 hjK
  · exact absurd m.isLt (by simp [hK])
  · exact lt_irrefl _
      ((mem_Iio.mp hx).trans_le (hv.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))))
  · simp only [mem_Ioo] at hx
    rcases le_or_gt m.val (j.val - 1) with hm | hm
    · exact lt_irrefl _ ((hv.monotone (Fin.mk_le_mk.mpr hm)).trans_lt hx.1)
    · exact lt_irrefl _ (hx.2.trans_le (hv.monotone (Fin.mk_le_mk.mpr (by omega))))
  · exact lt_irrefl _ ((hv.monotone (Fin.mk_le_mk.mpr (by omega))).trans_lt (mem_Ioi.mp hx))

private lemma exists_sup_pieces_of_pairwise_roots {T : Finset ℝ} (hT : T.Nonempty) (g : ℝ → ℝ → ℝ)
    (hcont : ∀ t ∈ T, Continuous (g t))
    (hroots : ∀ t₁ ∈ T, ∀ t₂ ∈ T, (∀ x : ℝ, g t₁ x = g t₂ x) ∨
      ∃ S : Finset ℝ, S.card ≤ 2 ∧ {x : ℝ | g t₁ x = g t₂ x} ⊆ (S : Set ℝ)) :
    ∃ (K : ℕ) (v : Fin K → ℝ) (u : Fin (K + 1) → ℝ), StrictMono v ∧
      (∀ i : Fin (K + 1), u i ∈ T) ∧
      ∀ i : Fin (K + 1), ∀ x ∈ extendedPiece v i, T.sup' hT (fun t ↦ g t x) = g (u i) x := by
  classical
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨0, Fin.elim0, fun _ ↦ a, fun i ↦ Fin.elim0 i, fun _ ↦ Finset.mem_singleton_self a,
      fun _ _ _ ↦ by simp⟩
  | cons a s ha hs ih =>
    have ha_mem : a ∈ Finset.cons a s ha := Finset.mem_cons_self a s
    have hs_sub : s ⊆ Finset.cons a s ha := Finset.subset_cons ha
    obtain ⟨K₀, v₀, u₀, hv₀, hu₀, hpiece₀⟩ := ih (fun t ht ↦ hcont t (hs_sub ht))
      (fun t₁ ht₁ t₂ ht₂ ↦ hroots t₁ (hs_sub ht₁) t₂ (hs_sub ht₂))
    have hex_S : ∀ i : Fin (K₀ + 1), ∃ Si : Finset ℝ,
        (∀ x : ℝ, g a x = g (u₀ i) x) ∨ {x : ℝ | g a x = g (u₀ i) x} ⊆ (Si : Set ℝ) := fun i ↦ by
      rcases hroots a ha_mem (u₀ i) (hs_sub (hu₀ i)) with hall | ⟨Si, _, hSi⟩
      · exact ⟨∅, Or.inl hall⟩
      · exact ⟨Si, Or.inr hSi⟩
    choose rootSet hrootSet using hex_S
    let B : Finset ℝ := (Finset.univ.image v₀) ∪ Finset.univ.biUnion rootSet
    let K : ℕ := B.card; let v : Fin K → ℝ := B.orderEmbOfFin rfl
    have hv : StrictMono v := (B.orderEmbOfFin rfl).strictMono
    have hrange_v : Set.range v = (B : Set ℝ) := by simp [v]
    have hv₀_sub : Set.range v₀ ⊆ Set.range v := by
      rw [hrange_v]; rintro _ ⟨j, rfl⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hord : ∀ j : Fin (K + 1), OrdConnected (extendedPiece v j) := fun j ↦ by
      rw [extendedPiece_def]; split_ifs
      exacts [ordConnected_univ, ordConnected_Iio, ordConnected_Ioo, ordConnected_Ioi]
    have hsub_piece : ∀ j : Fin (K + 1), ∃ i : Fin (K₀ + 1),
        extendedPiece v j ⊆ extendedPiece v₀ i := fun j ↦ by
      obtain ⟨x₀, hx₀⟩ := nonempty_extendedPiece hv j
      rcases mem_range_or_exists_mem_extendedPiece hv₀ x₀ with hx₀_v₀ | ⟨i, hx₀_i⟩
      · exact absurd (hv₀_sub hx₀_v₀) (not_mem_range_of_mem_extendedPiece hv hx₀)
      · refine ⟨i, fun y hy ↦ ?_⟩; by_contra hy_not
        have hdisj_v₀ : ∀ z ∈ extendedPiece v j, z ∉ Set.range v₀ :=
          fun _ hz hz_v₀ ↦ not_mem_range_of_mem_extendedPiece hv hz (hv₀_sub hz_v₀)
        rcases mem_range_or_exists_mem_extendedPiece hv₀ y with hy_v₀ | ⟨i', hy_i'⟩
        · exact hdisj_v₀ y hy hy_v₀
        · rcases lt_or_gt_of_ne (fun heq : i = i' ↦ hy_not (heq ▸ hy_i')) with hlt | hgt
          · obtain ⟨r, h1, h2⟩ := exists_sep_of_mem_extendedPiece_lt hv₀ hlt hx₀_i hy_i'
            exact hdisj_v₀ (v₀ r) ((hord j).out hx₀ hy ⟨h1.le, h2.le⟩) ⟨r, rfl⟩
          · obtain ⟨r, h1, h2⟩ := exists_sep_of_mem_extendedPiece_lt hv₀ hgt hy_i' hx₀_i
            exact hdisj_v₀ (v₀ r) ((hord j).out hy hx₀ ⟨h1.le, h2.le⟩) ⟨r, rfl⟩
    have hex_u : ∀ j : Fin (K + 1), ∃ t ∈ Finset.cons a s ha,
        ∀ x ∈ extendedPiece v j, (Finset.cons a s ha).sup'
          (Finset.cons_nonempty ha) (fun r ↦ g r x) = g t x := fun j ↦ by
      obtain ⟨i, hij⟩ := hsub_piece j; rcases hrootSet i with hall | hSi
      · exact ⟨a, ha_mem, fun x hx ↦ by
          rw [Finset.sup'_cons hs, hpiece₀ i x (hij hx), ← hall x, max_self]⟩
      · have hdisj_root : ∀ x ∈ extendedPiece v j, g a x ≠ g (u₀ i) x := fun x hx heq ↦ by
          have hx_B : x ∈ B := Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hSi heq⟩)
          exact not_mem_range_of_mem_extendedPiece hv hx (hrange_v.symm ▸ hx_B)
        rcases continuous_lt_or_gt_on_isPreconnected (hcont a ha_mem)
            (hcont (u₀ i) (hs_sub (hu₀ i))) (isPreconnected_extendedPiece v j) hdisj_root with
          hlt | hgt
        · exact ⟨u₀ i, hs_sub (hu₀ i), fun x hx ↦ by
            rw [Finset.sup'_cons hs, hpiece₀ i x (hij hx), max_eq_right (hlt x hx).le]⟩
        · exact ⟨a, ha_mem, fun x hx ↦ by
            rw [Finset.sup'_cons hs, hpiece₀ i x (hij hx), max_eq_left (hgt x hx).le]⟩
    choose u hu_mem hu_eq using hex_u; exact ⟨K, v, u, hv, hu_mem, hu_eq⟩

/-- Piecewise unnormalized-Gaussian representation of `piecewiseMinorant`: for any nonempty finite
set `T` with `∀ t ∈ T, 0 < β t`, there exist `K`, strictly increasing breakpoints `v : Fin K → ℝ`,
and active tangency points `u : Fin (K + 1) → ℝ` in `T` such that `piecewiseMinorant` equals
`gaussMinorant φ β (u i)` on `extendedPiece v i`. -/
theorem exists_piecewiseMinorant_pieces (φ : ℝ → ℝ) {β : ℝ → ℝ} {T : Finset ℝ}
    (hT : T.Nonempty) (hβ : ∀ t ∈ T, 0 < β t) :
    ∃ (K : ℕ) (v : Fin K → ℝ) (u : Fin (K + 1) → ℝ), StrictMono v ∧
      (∀ i : Fin (K + 1), u i ∈ T) ∧
      ∀ i : Fin (K + 1), ∀ x ∈ extendedPiece v i,
        piecewiseMinorant φ β T hT x = gaussMinorant φ β (u i) x := by
  refine exists_sup_pieces_of_pairwise_roots hT (gaussMinorant φ β)
    (fun t _ ↦ continuous_gaussMinorant φ β t) (fun t₁ ht₁ t₂ ht₂ ↦ ?_)
  simp only [gaussMinorant_apply]
  exact unnormGauss_eq_or_intersections_card_le_two (minorantMean φ β t₁) (minorantMean φ β t₂)
    (minorantScale_pos φ (hβ t₁ ht₁)) (minorantScale_pos φ (hβ t₂ ht₂))
    (minorantSigma_pos (hβ t₁ ht₁)) (minorantSigma_pos (hβ t₂ ht₂))
/-- Piecewise unnormalized-Gaussian representation of `piecewiseMajorant`: for any nonempty finite
set `T` with `∀ t ∈ T, 0 < ν t`, there exist `K`, strictly increasing breakpoints `v : Fin K → ℝ`,
and active tangency points `u : Fin (K + 1) → ℝ` in `T` such that `piecewiseMajorant` equals
`gaussMajorant φ ν (u i)` on `extendedPiece v i`. -/
theorem exists_piecewiseMajorant_pieces (φ : ℝ → ℝ) {ν : ℝ → ℝ} {T : Finset ℝ}
    (hT : T.Nonempty) (hν : ∀ t ∈ T, 0 < ν t) :
    ∃ (K : ℕ) (v : Fin K → ℝ) (u : Fin (K + 1) → ℝ), StrictMono v ∧
      (∀ i : Fin (K + 1), u i ∈ T) ∧
      ∀ i : Fin (K + 1), ∀ x ∈ extendedPiece v i,
        piecewiseMajorant φ ν T hT x = gaussMajorant φ ν (u i) x := by
  obtain ⟨K, v, u, hv, hu, hpiece⟩ := exists_sup_pieces_of_pairwise_roots hT
    (fun t x ↦ -gaussMajorant φ ν t x) (fun t _ ↦ (continuous_gaussMajorant φ ν t).neg)
    (fun t₁ ht₁ t₂ ht₂ ↦ by
      have h := unnormGauss_eq_or_intersections_card_le_two
        (majorantMean φ ν t₁) (majorantMean φ ν t₂)
        (majorantScale_pos φ (hν t₁ ht₁)) (majorantScale_pos φ (hν t₂ ht₂))
        (majorantSigma_pos (hν t₁ ht₁)) (majorantSigma_pos (hν t₂ ht₂))
      simp only [← gaussMajorant_apply] at h
      rcases h with hall | ⟨S, hScard, hS⟩
      · exact Or.inl fun x ↦ neg_inj.mpr (hall x)
      · exact Or.inr ⟨S, hScard, fun x hx ↦ hS (neg_inj.mp hx)⟩)
  refine ⟨K, v, u, hv, hu, fun i x hx ↦ ?_⟩
  have hneg : T.sup' hT (fun t ↦ -gaussMajorant φ ν t x) = -piecewiseMajorant φ ν T hT x := by
    rw [piecewiseMajorant_apply]; refine eq_of_forall_ge_iff fun c ↦ ?_
    simp only [Finset.sup'_le_iff]; constructor
    · intro h; rw [neg_le, Finset.le_inf'_iff]; exact fun t ht ↦ by linarith [h t ht]
    · intro h t ht; rw [neg_le, Finset.le_inf'_iff] at h; linarith [h t ht]
  linarith [hpiece i x hx]

end DivideAndConquer

/-! ### 3. Compound Integral Bounds and Adaptive Subinterval Selection -/
section CompoundBounds

private lemma aestronglyMeasurable_funPosPart' {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (funPosPart f) volume := by
  rw [funPosPart_def]
  exact ((continuous_id : Continuous (fun x : ℝ ↦ x)).max
    continuous_const).comp_aestronglyMeasurable hf
private lemma aestronglyMeasurable_funNegPart' {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (funNegPart f) volume := by
  rw [funNegPart_def]; exact (continuous_neg.max continuous_const).comp_aestronglyMeasurable hf
private lemma posPart_abs_le' {f : ℝ → ℝ} {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) (x : ℝ) :
    |funPosPart f x| ≤ C * (1 + |x| ^ k) := by
  rw [abs_of_nonneg (funPosPart_nonneg f x), funPosPart_apply]
  exact (max_le (le_abs_self (f x)) (abs_nonneg (f x))).trans (hbound x)
private lemma negPart_abs_le' {f : ℝ → ℝ} {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) (x : ℝ) :
    |funNegPart f x| ≤ C * (1 + |x| ^ k) := by
  rw [abs_of_nonneg (funNegPart_nonneg f x), funNegPart_apply]
  exact (max_le (neg_le_abs (f x)) (abs_nonneg (f x))).trans (hbound x)
private lemma integrable_nonneg_mul_le_gaussMajorant {φ ν : ℝ → ℝ} {t₀ : ℝ} (hν : 0 < ν t₀)
    {g w : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g volume) (hg_nn : ∀ x, 0 ≤ g x)
    {C : ℝ} {k : ℕ} (hg_bd : ∀ x, |g x| ≤ C * (1 + |x| ^ k))
    (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_le : ∀ x, w x ≤ gaussMajorant φ ν t₀ x) : Integrable (fun x : ℝ ↦ g x * w x) := by
  have hpos_g : funPosPart g = g := funext fun x ↦ max_eq_left (hg_nn x)
  have hdom := integrable_funPosPart_mul_gaussMajorant φ hν hg_meas hg_bd; rw [hpos_g] at hdom
  refine hdom.mono' (hg_meas.mul hw_cont.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn x), abs_of_nonneg (hw_nn x)]
  exact mul_le_mul_of_nonneg_left (hw_le x) (hg_nn x)

/-- Lebesgue integrability of `funPosPart f * piecewiseMinorant φ β T hT` under curvature
assumptions. -/
theorem integrable_funPosPart_mul_piecewiseMinorant {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    Integrable (fun x : ℝ ↦ funPosPart f x * piecewiseMinorant φ β T hT x) := by
  have ⟨t₀, _⟩ := hT
  exact integrable_nonneg_mul_le_gaussMajorant (hν.2.1 t₀) (aestronglyMeasurable_funPosPart' hf)
    (funPosPart_nonneg f) (posPart_abs_le' hbound) (continuous_piecewiseMinorant φ β T hT)
    (piecewiseMinorant_nonneg φ β T hT) fun x ↦
      (piecewiseMinorant_le_unnormLogDensity hβ T hT x).trans
        (unnormLogDensity_le_gaussMajorant hν t₀ x)
/-- Lebesgue integrability of `funPosPart f * piecewiseMajorant φ ν T hT` when `0 < ν` on `T`. -/
theorem integrable_funPosPart_mul_piecewiseMajorant (φ : ℝ → ℝ) {ν : ℝ → ℝ}
    {T : Finset ℝ} (hT : T.Nonempty) (hν : ∀ t ∈ T, 0 < ν t)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    Integrable (fun x : ℝ ↦ funPosPart f x * piecewiseMajorant φ ν T hT x) := by
  have ⟨t₀, ht₀⟩ := hT
  exact integrable_nonneg_mul_le_gaussMajorant (hν t₀ ht₀) (aestronglyMeasurable_funPosPart' hf)
    (funPosPart_nonneg f) (posPart_abs_le' hbound) (continuous_piecewiseMajorant φ ν T hT)
    (piecewiseMajorant_nonneg φ ν T hT) (piecewiseMajorant_le_gaussMajorant φ ν hT ht₀)
/-- Lebesgue integrability of `funNegPart f * piecewiseMinorant φ β T hT` under curvature
assumptions. -/
theorem integrable_funNegPart_mul_piecewiseMinorant {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    Integrable (fun x : ℝ ↦ funNegPart f x * piecewiseMinorant φ β T hT x) := by
  have ⟨t₀, _⟩ := hT
  exact integrable_nonneg_mul_le_gaussMajorant (hν.2.1 t₀) (aestronglyMeasurable_funNegPart' hf)
    (funNegPart_nonneg f) (negPart_abs_le' hbound) (continuous_piecewiseMinorant φ β T hT)
    (piecewiseMinorant_nonneg φ β T hT) fun x ↦
      (piecewiseMinorant_le_unnormLogDensity hβ T hT x).trans
        (unnormLogDensity_le_gaussMajorant hν t₀ x)
/-- Lebesgue integrability of `funNegPart f * piecewiseMajorant φ ν T hT` when `0 < ν` on `T`. -/
theorem integrable_funNegPart_mul_piecewiseMajorant (φ : ℝ → ℝ) {ν : ℝ → ℝ}
    {T : Finset ℝ} (hT : T.Nonempty) (hν : ∀ t ∈ T, 0 < ν t)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    Integrable (fun x : ℝ ↦ funNegPart f x * piecewiseMajorant φ ν T hT x) := by
  have ⟨t₀, ht₀⟩ := hT
  exact integrable_nonneg_mul_le_gaussMajorant (hν t₀ ht₀) (aestronglyMeasurable_funNegPart' hf)
    (funNegPart_nonneg f) (negPart_abs_le' hbound) (continuous_piecewiseMajorant φ ν T hT)
    (piecewiseMajorant_nonneg φ ν T hT) (piecewiseMajorant_le_gaussMajorant φ ν hT ht₀)
/-- Lebesgue integrability of `|f x| * envelopeGap φ β ν T hT x` under curvature assumptions. -/
theorem integrable_abs_mul_envelopeGap {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    Integrable (fun x : ℝ ↦ |f x| * envelopeGap φ β ν T hT x) := by
  refine (((integrable_funPosPart_mul_piecewiseMajorant φ hT (fun t _ ↦ hν.2.1 t) hf hbound).add
    (integrable_funNegPart_mul_piecewiseMajorant φ hT (fun t _ ↦ hν.2.1 t) hf hbound)).sub
    ((integrable_funPosPart_mul_piecewiseMinorant hβ hν hT hf hbound).add
      (integrable_funNegPart_mul_piecewiseMinorant hβ hν hT hf hbound))).congr
    (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.sub_apply, Pi.add_apply, envelopeGap_apply, ← funPosPart_add_funNegPart]; ring

/-- Compound lower bound `\underline{\mathcal{I}}(T)` associated to a nonempty finite set `T`. -/
def compoundLowerBound (f φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) : ℝ :=
  (∫ x : ℝ, funPosPart f x * piecewiseMinorant φ β T hT x) -
    ∫ x : ℝ, funNegPart f x * piecewiseMajorant φ ν T hT x
theorem compoundLowerBound_def (f φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) :
    compoundLowerBound f φ β ν T hT =
      (∫ x : ℝ, funPosPart f x * piecewiseMinorant φ β T hT x) -
        ∫ x : ℝ, funNegPart f x * piecewiseMajorant φ ν T hT x := by rfl
/-- Compound upper bound `\overline{\mathcal{I}}(T)` associated to a nonempty finite set `T`. -/
def compoundUpperBound (f φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) : ℝ :=
  (∫ x : ℝ, funPosPart f x * piecewiseMajorant φ ν T hT x) -
    ∫ x : ℝ, funNegPart f x * piecewiseMinorant φ β T hT x
theorem compoundUpperBound_def (f φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) :
    compoundUpperBound f φ β ν T hT =
      (∫ x : ℝ, funPosPart f x * piecewiseMajorant φ ν T hT x) -
        ∫ x : ℝ, funNegPart f x * piecewiseMinorant φ β T hT x := by rfl
/-- Total enclosure gap `G(T) = \overline{\mathcal{I}}(T) - \underline{\mathcal{I}}(T)`. -/
def compoundGap (f φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) : ℝ :=
  compoundUpperBound f φ β ν T hT - compoundLowerBound f φ β ν T hT
theorem compoundGap_def (f φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) :
    compoundGap f φ β ν T hT =
      compoundUpperBound f φ β ν T hT - compoundLowerBound f φ β ν T hT := by rfl
/-- On `{t}`, `compoundLowerBound` coincides with `singleLowerBound`. -/
@[simp, grind =] theorem compoundLowerBound_singleton (f φ β ν : ℝ → ℝ) (t : ℝ)
    (hT : ({t} : Finset ℝ).Nonempty := Finset.singleton_nonempty t) :
    compoundLowerBound f φ β ν {t} hT = singleLowerBound f φ β ν t := by
  simp [compoundLowerBound_def, singleLowerBound_apply,
    piecewiseMinorant_singleton, piecewiseMajorant_singleton]
/-- On `{t}`, `compoundUpperBound` coincides with `singleUpperBound`. -/
@[simp, grind =] theorem compoundUpperBound_singleton (f φ β ν : ℝ → ℝ) (t : ℝ)
    (hT : ({t} : Finset ℝ).Nonempty := Finset.singleton_nonempty t) :
    compoundUpperBound f φ β ν {t} hT = singleUpperBound f φ β ν t := by
  simp [compoundUpperBound_def, singleUpperBound_apply,
    piecewiseMinorant_singleton, piecewiseMajorant_singleton]
/-- On `{t}`, `compoundGap` coincides with `singleUpperBound - singleLowerBound`. -/
@[simp, grind =] theorem compoundGap_singleton (f φ β ν : ℝ → ℝ) (t : ℝ)
    (hT : ({t} : Finset ℝ).Nonempty := Finset.singleton_nonempty t) :
    compoundGap f φ β ν {t} hT = singleUpperBound f φ β ν t - singleLowerBound f φ β ν t := by
  simp [compoundGap_def]

/-- Compound integral sandwich `\underline{\mathcal{I}}(T) \le \mathcal{I} \le
\overline{\mathcal{I}}(T)` under curvature assumptions. -/
theorem compoundLowerBound_le_momentIntegral_le_compoundUpperBound {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    compoundLowerBound f φ β ν T hT ≤ momentIntegral f φ ∧
      momentIntegral f φ ≤ compoundUpperBound f φ β ν T hT := by
  have hp_pi := integrable_mul_unnormLogDensity hν (aestronglyMeasurable_funPosPart' hf)
    (posPart_abs_le' hbound)
  have hn_pi := integrable_mul_unnormLogDensity hν (aestronglyMeasurable_funNegPart' hf)
    (negPart_abs_le' hbound)
  have hm_eq : momentIntegral f φ = (∫ x : ℝ, funPosPart f x * unnormLogDensity φ x) -
      ∫ x : ℝ, funNegPart f x * unnormLogDensity φ x := by
    rw [momentIntegral_def, ← integral_sub hp_pi hn_pi]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [← sub_mul, funPosPart_sub_funNegPart])
  rw [compoundLowerBound_def, compoundUpperBound_def, hm_eq]
  exact ⟨sub_le_sub
    (integral_mono (integrable_funPosPart_mul_piecewiseMinorant hβ hν hT hf hbound) hp_pi
      fun x ↦ mul_le_mul_of_nonneg_left (piecewiseMinorant_le_unnormLogDensity hβ T hT x)
        (funPosPart_nonneg f x))
    (integral_mono hn_pi (integrable_funNegPart_mul_piecewiseMajorant φ hT (fun t _ ↦ hν.2.1 t)
      hf hbound) fun x ↦ mul_le_mul_of_nonneg_left
        (unnormLogDensity_le_piecewiseMajorant hν T hT x) (funNegPart_nonneg f x)),
    sub_le_sub
    (integral_mono hp_pi (integrable_funPosPart_mul_piecewiseMajorant φ hT (fun t _ ↦ hν.2.1 t)
      hf hbound) fun x ↦ mul_le_mul_of_nonneg_left
        (unnormLogDensity_le_piecewiseMajorant hν T hT x) (funPosPart_nonneg f x))
    (integral_mono (integrable_funNegPart_mul_piecewiseMinorant hβ hν hT hf hbound) hn_pi
      fun x ↦ mul_le_mul_of_nonneg_left (piecewiseMinorant_le_unnormLogDensity hβ T hT x)
        (funNegPart_nonneg f x))⟩

/-- Specialization of the compound integral sandwich to `monomialFun k`. -/
theorem compoundLowerBound_monomialFun_le_momentIntegral {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) (k : ℕ) :
    compoundLowerBound (monomialFun k) φ β ν T hT ≤ momentIntegral (monomialFun k) φ ∧
      momentIntegral (monomialFun k) φ ≤ compoundUpperBound (monomialFun k) φ β ν T hT :=
  compoundLowerBound_le_momentIntegral_le_compoundUpperBound hβ hν hT
    (by rw [monomialFun_def]; exact (continuous_pow k).aestronglyMeasurable)
    (abs_monomialFun_le k)
/-- Specialization of the compound integral sandwich to `P : Polynomial ℝ`. -/
theorem compoundLowerBound_polynomial_le_momentIntegral {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) (P : ℝ[X]) :
    compoundLowerBound (fun x ↦ P.eval x) φ β ν T hT ≤ momentIntegral (fun x ↦ P.eval x) φ ∧
      momentIntegral (fun x ↦ P.eval x) φ ≤ compoundUpperBound (fun x ↦ P.eval x) φ β ν T hT := by
  obtain ⟨C, hC⟩ := exists_abs_polynomial_eval_le P
  exact compoundLowerBound_le_momentIntegral_le_compoundUpperBound hβ hν hT
    P.continuous.aestronglyMeasurable hC

private lemma integral_gap_on_set {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k))
    {s : Set ℝ} (hs : MeasurableSet s) :
    ((∫ x in s, funPosPart f x * piecewiseMajorant φ ν T hT x) -
      ∫ x in s, funNegPart f x * piecewiseMinorant φ β T hT x) -
    ((∫ x in s, funPosPart f x * piecewiseMinorant φ β T hT x) -
      ∫ x in s, funNegPart f x * piecewiseMajorant φ ν T hT x) =
      ∫ x in s, |f x| * envelopeGap φ β ν T hT x := by
  have hp_min := (integrable_funPosPart_mul_piecewiseMinorant hβ hν hT hf hbound).integrableOn
    (s := s)
  have hp_maj := (integrable_funPosPart_mul_piecewiseMajorant φ hT
    (fun r _ ↦ hν.2.1 r) hf hbound).integrableOn (s := s)
  have hn_min := (integrable_funNegPart_mul_piecewiseMinorant hβ hν hT hf hbound).integrableOn
    (s := s)
  have hn_maj := (integrable_funNegPart_mul_piecewiseMajorant φ hT
    (fun r _ ↦ hν.2.1 r) hf hbound).integrableOn (s := s)
  have hadd := integral_add (Integrable.sub hp_maj hp_min) (Integrable.sub hn_maj hn_min)
  simp only [Pi.sub_apply] at hadd
  have hcongr : (∫ x in s, |f x| * envelopeGap φ β ν T hT x) =
      ∫ x in s, (funPosPart f x * piecewiseMajorant φ ν T hT x -
        funPosPart f x * piecewiseMinorant φ β T hT x +
        (funNegPart f x * piecewiseMajorant φ ν T hT x -
        funNegPart f x * piecewiseMinorant φ β T hT x)) :=
    setIntegral_congr_fun hs fun x _ ↦ by
      rw [← mul_sub, ← mul_sub, ← add_mul, funPosPart_add_funNegPart, envelopeGap_apply]
  rw [hcongr, hadd, integral_sub hp_maj hp_min, integral_sub hn_maj hn_min]; ring

/-- Exact integral identity `G(T) = \int_{\mathbb{R}} |f(x)| \, h(x; T) \, dx` for `compoundGap`. -/
theorem compoundGap_eq_integral_abs_mul_envelopeGap {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    compoundGap f φ β ν T hT = ∫ x : ℝ, |f x| * envelopeGap φ β ν T hT x := by
  simpa only [setIntegral_univ, ← compoundUpperBound_def, ← compoundLowerBound_def,
    ← compoundGap_def] using integral_gap_on_set hβ hν hT hf hbound MeasurableSet.univ
/-- Nonnegativity `0 ≤ compoundGap f φ β ν T hT` under curvature assumptions. -/
theorem compoundGap_nonneg {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    0 ≤ compoundGap f φ β ν T hT := by
  rw [compoundGap_eq_integral_abs_mul_envelopeGap hβ hν hT hf hbound]
  exact integral_nonneg fun x ↦ mul_nonneg (abs_nonneg (f x)) (envelopeGap_nonneg hβ hν T hT x)
/-- Refinement monotonicity for `compoundLowerBound`, `compoundUpperBound`, and `compoundGap`. -/
theorem compoundBounds_mono_of_subset {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T₁ T₂ : Finset ℝ} (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty) (hsub : T₁ ⊆ T₂)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    compoundLowerBound f φ β ν T₁ hT₁ ≤ compoundLowerBound f φ β ν T₂ hT₂ ∧
      compoundUpperBound f φ β ν T₂ hT₂ ≤ compoundUpperBound f φ β ν T₁ hT₁ ∧
      compoundGap f φ β ν T₂ hT₂ ≤ compoundGap f φ β ν T₁ hT₁ := by
  have hlow : compoundLowerBound f φ β ν T₁ hT₁ ≤ compoundLowerBound f φ β ν T₂ hT₂ :=
    sub_le_sub (integral_mono
        (integrable_funPosPart_mul_piecewiseMinorant hβ hν hT₁ hf hbound)
        (integrable_funPosPart_mul_piecewiseMinorant hβ hν hT₂ hf hbound) fun x ↦
          mul_le_mul_of_nonneg_left (piecewiseMinorant_mono φ β hT₁ hT₂ hsub x)
            (funPosPart_nonneg f x))
      (integral_mono
        (integrable_funNegPart_mul_piecewiseMajorant φ hT₂ (fun t _ ↦ hν.2.1 t) hf hbound)
        (integrable_funNegPart_mul_piecewiseMajorant φ hT₁ (fun t _ ↦ hν.2.1 t) hf hbound) fun x ↦
          mul_le_mul_of_nonneg_left (piecewiseMajorant_anti φ ν hT₁ hT₂ hsub x)
            (funNegPart_nonneg f x))
  have hupp : compoundUpperBound f φ β ν T₂ hT₂ ≤ compoundUpperBound f φ β ν T₁ hT₁ :=
    sub_le_sub (integral_mono
        (integrable_funPosPart_mul_piecewiseMajorant φ hT₂ (fun t _ ↦ hν.2.1 t) hf hbound)
        (integrable_funPosPart_mul_piecewiseMajorant φ hT₁ (fun t _ ↦ hν.2.1 t) hf hbound) fun x ↦
          mul_le_mul_of_nonneg_left (piecewiseMajorant_anti φ ν hT₁ hT₂ hsub x)
            (funPosPart_nonneg f x))
      (integral_mono
        (integrable_funNegPart_mul_piecewiseMinorant hβ hν hT₁ hf hbound)
        (integrable_funNegPart_mul_piecewiseMinorant hβ hν hT₂ hf hbound) fun x ↦
          mul_le_mul_of_nonneg_left (piecewiseMinorant_mono φ β hT₁ hT₂ hsub x)
            (funNegPart_nonneg f x))
  exact ⟨hlow, hupp, sub_le_sub hupp hlow⟩

/-- For any everywhere-nonnegative test function `f`, `0 ≤ compoundLowerBound f φ β ν T hT`. -/
theorem compoundLowerBound_nonneg_of_nonneg {f : ℝ → ℝ} (hf : ∀ x : ℝ, 0 ≤ f x)
    (φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty) : 0 ≤ compoundLowerBound f φ β ν T hT := by
  have hneg0 : ∀ x : ℝ, funNegPart f x = 0 := fun x ↦ max_eq_right (neg_nonpos.mpr (hf x))
  rw [compoundLowerBound_def]; simp only [hneg0, zero_mul, integral_zero, sub_zero]
  exact integral_nonneg fun x ↦ mul_nonneg (funPosPart_nonneg f x)
    (piecewiseMinorant_nonneg φ β T hT x)
/-- Lower bound on `compoundLowerBound (fun _ ↦ 1)` by `minorantScale φ β t₀` for `t₀ ∈ T`. -/
theorem minorantScale_le_compoundLowerBound_const_one {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    minorantScale φ β t₀ ≤ compoundLowerBound (fun _ ↦ 1) φ β ν T hT := by
  have h1 : compoundLowerBound (fun _ ↦ 1) φ β ν T hT =
      ∫ x : ℝ, piecewiseMinorant φ β T hT x := by rw [compoundLowerBound_def]; simp
  have hpos1 : funPosPart (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 1 := by ext x; simp
  have hint_g : Integrable (gaussMinorant φ β t₀) := by
    simpa only [hpos1, one_mul] using integrable_funPosPart_mul_gaussMinorant φ (hβ.2.1 t₀)
      (continuous_const (y := (1 : ℝ))).aestronglyMeasurable (C := 1) (k := 0) (fun _ ↦ by norm_num)
  have hint_p : Integrable (piecewiseMinorant φ β T hT) := by
    simpa only [hpos1, one_mul] using integrable_funPosPart_mul_piecewiseMinorant hβ hν hT
      (continuous_const (y := (1 : ℝ))).aestronglyMeasurable (C := 1) (k := 0) (fun _ ↦ by norm_num)
  have hint_eq : ∫ x : ℝ, gaussMinorant φ β t₀ x = minorantScale φ β t₀ := by
    simp only [gaussMinorant_apply]
    rw [integral_const_mul, integral_gaussDensity_eq_one (minorantSigma_pos (hβ.2.1 t₀)), mul_one]
  rw [h1, ← hint_eq]
  exact integral_mono hint_g hint_p fun x ↦ gaussMinorant_le_piecewiseMinorant φ β hT ht₀ x
/-- Strict positivity `0 < compoundLowerBound (fun _ ↦ 1) φ β ν T hT`. -/
theorem compoundLowerBound_const_one_pos {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) : 0 < compoundLowerBound (fun _ ↦ 1) φ β ν T hT := by
  have ⟨t₀, ht₀⟩ := hT
  exact (minorantScale_pos φ (hβ.2.1 t₀)).trans_le
    (minorantScale_le_compoundLowerBound_const_one hβ hν hT ht₀)

/-- Closed subinterval `S_i` associated to `M + 1` sorted tangency points `t : Fin (M + 1) → ℝ`:
`(-∞, t 0]` for `i = 0`, `[t (i - 1), t i]` for `0 < i < M + 1`, and `[t M, +∞)` for `i = M + 1`. -/
def tangencySubinterval {M : ℕ} (t : Fin (M + 1) → ℝ) (i : Fin (M + 2)) : Set ℝ :=
  if _ : i.val = 0 then Set.Iic (t 0)
  else if hi : i.val < M + 1 then Set.Icc (t ⟨i.val - 1, by omega⟩) (t ⟨i.val, hi⟩)
  else Set.Ici (t (Fin.last M))
theorem tangencySubinterval_def {M : ℕ} (t : Fin (M + 1) → ℝ) (i : Fin (M + 2)) :
    tangencySubinterval t i =
      if _ : i.val = 0 then Set.Iic (t 0)
      else if hi : i.val < M + 1 then Set.Icc (t ⟨i.val - 1, by omega⟩) (t ⟨i.val, hi⟩)
      else Set.Ici (t (Fin.last M)) := by rfl
/-- Left boundary subinterval `tangencySubinterval t 0 = (-∞, t 0]`. -/
@[simp, grind =] theorem tangencySubinterval_zero {M : ℕ} (t : Fin (M + 1) → ℝ) :
    tangencySubinterval t 0 = Set.Iic (t 0) := by simp [tangencySubinterval_def]
/-- Right boundary subinterval `tangencySubinterval t (Fin.last (M + 1)) = [t (Fin.last M), +∞)`. -/
@[simp, grind =] theorem tangencySubinterval_last {M : ℕ} (t : Fin (M + 1) → ℝ) :
    tangencySubinterval t (Fin.last (M + 1)) = Set.Ici (t (Fin.last M)) := by
  simp [tangencySubinterval_def, Fin.val_last]
/-- Interior subinterval `tangencySubinterval t ⟨m.val + 1, _⟩ = [t m.castSucc, t m.succ]`. -/
theorem tangencySubinterval_interior {M : ℕ} (t : Fin (M + 1) → ℝ) (m : Fin M) :
    tangencySubinterval t ⟨m.val + 1, by omega⟩ = Set.Icc (t m.castSucc) (t m.succ) := by
  have hlt : m.val + 1 < M + 1 := by omega
  rw [tangencySubinterval_def]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hlt, Nat.add_sub_cancel]
  rfl
/-- Every `tangencySubinterval t i` is a measurable subset of `ℝ`. -/
theorem measurableSet_tangencySubinterval {M : ℕ} (t : Fin (M + 1) → ℝ) (i : Fin (M + 2)) :
    MeasurableSet (tangencySubinterval t i) := by
  rw [tangencySubinterval_def]; split_ifs
  exacts [measurableSet_Iic, measurableSet_Icc, measurableSet_Ici]

private def tangencyHalfOpen {M : ℕ} (t : Fin (M + 1) → ℝ) (i : Fin (M + 2)) : Set ℝ :=
  if _ : i.val = 0 then Set.Iic (t 0)
  else if hi : i.val < M + 1 then Set.Ioc (t ⟨i.val - 1, by omega⟩) (t ⟨i.val, hi⟩)
  else Set.Ioi (t (Fin.last M))
private lemma pairwiseDisjoint_tangencyHalfOpen {M : ℕ} {t : Fin (M + 1) → ℝ} (ht : Monotone t) :
    Pairwise (Function.onFun Disjoint (tangencyHalfOpen t)) := by
  have hlt_case : ∀ (i j : Fin (M + 2)), i < j →
      Disjoint (tangencyHalfOpen t i) (tangencyHalfOpen t j) := by
    intro i j hlt; rw [Set.disjoint_left]; intro x hxi hxj
    dsimp only [tangencyHalfOpen] at hxi hxj; split_ifs at hxi with hi0 hiM
    · split_ifs at hxj with hj0 hjM
      · omega
      · simp only [mem_Iic, mem_Ioc] at hxi hxj
        linarith [ht (show (0 : Fin (M + 1)) ≤ ⟨j.val - 1, by omega⟩ from Fin.zero_le _)]
      · simp only [mem_Iic, mem_Ioi] at hxi hxj
        linarith [ht (show (0 : Fin (M + 1)) ≤ Fin.last M from Fin.zero_le _)]
    · split_ifs at hxj with hj0 hjM
      · omega
      · simp only [mem_Ioc] at hxi hxj
        linarith [ht (show (⟨i.val, hiM⟩ : Fin (M + 1)) ≤ ⟨j.val - 1, by omega⟩ from
          Fin.mk_le_mk.mpr (by omega))]
      · simp only [mem_Ioc, mem_Ioi] at hxi hxj
        linarith [ht (show (⟨i.val, hiM⟩ : Fin (M + 1)) ≤ Fin.last M from Fin.le_last _)]
    · omega
  intro i j hij; rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt_case i j hlt
  · exact (hlt_case j i hgt).symm

/-- Under `Monotone t`, the integral of any integrable `g : ℝ → ℝ` over `ℝ` equals the sum of its
set integrals over `tangencySubinterval t i` for `i : Fin (M + 2)`. -/
theorem sum_setIntegral_tangencySubinterval {M : ℕ} {t : Fin (M + 1) → ℝ} (ht : Monotone t)
    {g : ℝ → ℝ} (hg : Integrable g) :
    (∑ i : Fin (M + 2), ∫ x in tangencySubinterval t i, g x) = ∫ x : ℝ, g x := by
  have hae : ∀ i : Fin (M + 2), tangencyHalfOpen t i =ᵐ[volume] tangencySubinterval t i :=
    fun _ ↦ by
      dsimp only [tangencyHalfOpen, tangencySubinterval]; split_ifs
      exacts [EventuallyEqSet.rfl, Ioc_ae_eq_Icc, Ioi_ae_eq_Ici]
  have hmeas : ∀ i : Fin (M + 2), MeasurableSet (tangencyHalfOpen t i) := fun i ↦ by
    dsimp only [tangencyHalfOpen]; split_ifs
    exacts [measurableSet_Iic, measurableSet_Ioc, measurableSet_Ioi]
  have hiU : (⋃ i : Fin (M + 2), tangencyHalfOpen t i) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
    by_cases hx0 : x ≤ t 0
    · exact ⟨0, by simp [tangencyHalfOpen, hx0]⟩
    · by_cases hxM : t (Fin.last M) < x
      · exact ⟨Fin.last (M + 1), by simp [tangencyHalfOpen, Fin.val_last, hxM]⟩
      · push Not at hx0 hxM; classical
        let S : Finset (Fin (M + 1)) := Finset.univ.filter (fun m : Fin (M + 1) ↦ t m < x)
        have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩
        let m : Fin (M + 1) := S.max' hS
        have hm_lt : t m < x := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
        have hm_ne_last : m ≠ Fin.last M := fun heq ↦ by linarith [heq ▸ hm_lt]
        have hm_val_lt : m.val < M := lt_of_le_of_ne (Fin.le_last m)
          (fun hv ↦ hm_ne_last (Fin.ext hv))
        have hlt1 : m.val + 1 < M + 1 := by omega
        refine ⟨⟨m.val + 1, by omega⟩, ?_⟩
        have hmid : tangencyHalfOpen t ⟨m.val + 1, by omega⟩ =
            Set.Ioc (t ⟨m.val + 1 - 1, by omega⟩) (t ⟨m.val + 1, hlt1⟩) := by
          simp [tangencyHalfOpen, hlt1]
        rw [hmid, mem_Ioc]; refine ⟨?_, ?_⟩
        · rwa [show (⟨m.val + 1 - 1, by omega⟩ : Fin (M + 1)) = m from
            Fin.ext (Nat.add_sub_cancel m.val 1)]
        · by_contra! hgt
          have hle_max : (⟨m.val + 1, hlt1⟩ : Fin (M + 1)) ≤ m :=
            Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
          have hval_le : m.val + 1 ≤ m.val := Fin.le_def.mp hle_max; omega
  have hcongr : ∀ i : Fin (M + 2),
      ∫ x in tangencySubinterval t i, g x = ∫ x in tangencyHalfOpen t i, g x :=
    fun i ↦ setIntegral_congr_set (hae i).symm
  simp_rw [hcongr]
  rw [← integral_iUnion_fintype hmeas (pairwiseDisjoint_tangencyHalfOpen ht)
    (fun _ ↦ hg.integrableOn), hiU, setIntegral_univ]

/-- Subinterval lower bound `\underline{\mathcal{I}}_i` on `tangencySubinterval t i`. -/
def subintervalLowerBound {M : ℕ} (f φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty)
    (t : Fin (M + 1) → ℝ) (i : Fin (M + 2)) : ℝ :=
  (∫ x in tangencySubinterval t i, funPosPart f x * piecewiseMinorant φ β T hT x) -
    ∫ x in tangencySubinterval t i, funNegPart f x * piecewiseMajorant φ ν T hT x
theorem subintervalLowerBound_def {M : ℕ} (f φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty)
    (t : Fin (M + 1) → ℝ) (i : Fin (M + 2)) :
    subintervalLowerBound f φ β ν T hT t i =
      (∫ x in tangencySubinterval t i, funPosPart f x * piecewiseMinorant φ β T hT x) -
        ∫ x in tangencySubinterval t i, funNegPart f x * piecewiseMajorant φ ν T hT x := by rfl
/-- Subinterval upper bound `\overline{\mathcal{I}}_i` on `tangencySubinterval t i`. -/
def subintervalUpperBound {M : ℕ} (f φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty)
    (t : Fin (M + 1) → ℝ) (i : Fin (M + 2)) : ℝ :=
  (∫ x in tangencySubinterval t i, funPosPart f x * piecewiseMajorant φ ν T hT x) -
    ∫ x in tangencySubinterval t i, funNegPart f x * piecewiseMinorant φ β T hT x
theorem subintervalUpperBound_def {M : ℕ} (f φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty)
    (t : Fin (M + 1) → ℝ) (i : Fin (M + 2)) :
    subintervalUpperBound f φ β ν T hT t i =
      (∫ x in tangencySubinterval t i, funPosPart f x * piecewiseMajorant φ ν T hT x) -
        ∫ x in tangencySubinterval t i, funNegPart f x * piecewiseMinorant φ β T hT x := by rfl
/-- Subinterval gap `G_i = \overline{\mathcal{I}}_i - \underline{\mathcal{I}}_i` on
`tangencySubinterval t i`. -/
def subintervalGap {M : ℕ} (f φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty)
    (t : Fin (M + 1) → ℝ) (i : Fin (M + 2)) : ℝ :=
  subintervalUpperBound f φ β ν T hT t i - subintervalLowerBound f φ β ν T hT t i
theorem subintervalGap_def {M : ℕ} (f φ β ν : ℝ → ℝ) (T : Finset ℝ) (hT : T.Nonempty)
    (t : Fin (M + 1) → ℝ) (i : Fin (M + 2)) :
    subintervalGap f φ β ν T hT t i =
      subintervalUpperBound f φ β ν T hT t i - subintervalLowerBound f φ β ν T hT t i := by rfl
/-- Exact integral representation `G_i = \int_{S_i} |f(x)| \, h(x; T) \, dx` of `subintervalGap`. -/
theorem subintervalGap_eq_setIntegral {M : ℕ} {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k))
    (t : Fin (M + 1) → ℝ) (i : Fin (M + 2)) :
    subintervalGap f φ β ν T hT t i =
      ∫ x in tangencySubinterval t i, |f x| * envelopeGap φ β ν T hT x :=
  integral_gap_on_set hβ hν hT hf hbound (measurableSet_tangencySubinterval t i)
/-- Nonnegativity `0 ≤ subintervalGap f φ β ν T hT t i` on every subinterval. -/
theorem subintervalGap_nonneg {M : ℕ} {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k))
    (t : Fin (M + 1) → ℝ) (i : Fin (M + 2)) : 0 ≤ subintervalGap f φ β ν T hT t i := by
  rw [subintervalGap_eq_setIntegral hβ hν hT hf hbound t i]
  exact setIntegral_nonneg (measurableSet_tangencySubinterval t i)
    fun x _ ↦ mul_nonneg (abs_nonneg (f x)) (envelopeGap_nonneg hβ hν T hT x)
/-- Additive decomposition `\sum_i \underline{\mathcal{I}}_i = \underline{\mathcal{I}}(T)`. -/
theorem sum_subintervalLowerBound {M : ℕ} {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {t : Fin (M + 1) → ℝ} (ht : Monotone t)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    (∑ i : Fin (M + 2), subintervalLowerBound f φ β ν T hT t i) =
      compoundLowerBound f φ β ν T hT := by
  simp only [subintervalLowerBound_def, Finset.sum_sub_distrib, compoundLowerBound_def]
  rw [sum_setIntegral_tangencySubinterval ht
      (integrable_funPosPart_mul_piecewiseMinorant hβ hν hT hf hbound),
    sum_setIntegral_tangencySubinterval ht
      (integrable_funNegPart_mul_piecewiseMajorant φ hT (fun r _ ↦ hν.2.1 r) hf hbound)]
/-- Additive decomposition `\sum_i \overline{\mathcal{I}}_i = \overline{\mathcal{I}}(T)`. -/
theorem sum_subintervalUpperBound {M : ℕ} {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {t : Fin (M + 1) → ℝ} (ht : Monotone t)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    (∑ i : Fin (M + 2), subintervalUpperBound f φ β ν T hT t i) =
      compoundUpperBound f φ β ν T hT := by
  simp only [subintervalUpperBound_def, Finset.sum_sub_distrib, compoundUpperBound_def]
  rw [sum_setIntegral_tangencySubinterval ht
      (integrable_funPosPart_mul_piecewiseMajorant φ hT (fun r _ ↦ hν.2.1 r) hf hbound),
    sum_setIntegral_tangencySubinterval ht
      (integrable_funNegPart_mul_piecewiseMinorant hβ hν hT hf hbound)]
/-- Additive decomposition `\sum_i G_i = G(T)` of the subinterval gaps. -/
theorem sum_subintervalGap {M : ℕ} {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {t : Fin (M + 1) → ℝ} (ht : Monotone t)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    (∑ i : Fin (M + 2), subintervalGap f φ β ν T hT t i) = compoundGap f φ β ν T hT := by
  simp only [subintervalGap_def, Finset.sum_sub_distrib, compoundGap_def]
  rw [sum_subintervalUpperBound hβ hν hT ht hf hbound,
    sum_subintervalLowerBound hβ hν hT ht hf hbound]
/-- Existence of a maximizing subinterval index `\hat{\iota} \in \mathrm{argmax}_i G_i` achieving
at least the average subinterval gap `compoundGap / (M + 2)`. -/
theorem exists_subintervalGap_maximizer {M : ℕ} {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {t : Fin (M + 1) → ℝ} (ht : Monotone t)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    ∃ i_max : Fin (M + 2),
      subintervalGap f φ β ν T hT t i_max =
        (Finset.univ : Finset (Fin (M + 2))).sup' Finset.univ_nonempty
          (subintervalGap f φ β ν T hT t) ∧
      (∀ i : Fin (M + 2),
        subintervalGap f φ β ν T hT t i ≤ subintervalGap f φ β ν T hT t i_max) ∧
      compoundGap f φ β ν T hT / ((M : ℝ) + 2) ≤ subintervalGap f φ β ν T hT t i_max := by
  obtain ⟨i_max, _, hi_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (subintervalGap f φ β ν T hT t)
  have hmax : ∀ i : Fin (M + 2),
      subintervalGap f φ β ν T hT t i ≤ subintervalGap f φ β ν T hT t i_max := fun i ↦
    hi_eq ▸ Finset.le_sup' (subintervalGap f φ β ν T hT t) (Finset.mem_univ i)
  refine ⟨i_max, hi_eq.symm, hmax, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [← sum_subintervalGap hβ hν hT ht hf hbound]
  calc (∑ i : Fin (M + 2), subintervalGap f φ β ν T hT t i)
      ≤ ∑ _ : Fin (M + 2), subintervalGap f φ β ν T hT t i_max :=
        Finset.sum_le_sum fun i _ ↦ hmax i
    _ = subintervalGap f φ β ν T hT t i_max * ((M : ℝ) + 2) := by
        simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add]; ring
/-- Stopping soundness: whenever `compoundGap ≤ ε`, the returned bounds enclose `momentIntegral f φ`
within additive precision `ε`. -/
theorem compoundBounds_sound_of_compoundGap_le {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) {ε : ℝ}
    (hstop : compoundGap f φ β ν T hT ≤ ε) :
    compoundLowerBound f φ β ν T hT ≤ momentIntegral f φ ∧
      momentIntegral f φ ≤ compoundUpperBound f φ β ν T hT ∧
      compoundUpperBound f φ β ν T hT - compoundLowerBound f φ β ν T hT ≤ ε := by
  obtain ⟨hlow, hupp⟩ := compoundLowerBound_le_momentIntegral_le_compoundUpperBound
    hβ hν hT hf hbound
  exact ⟨hlow, hupp, by rwa [← compoundGap_def]⟩

end CompoundBounds

/-! ### 4. Gaussian Quantile Compact, Dyadic Pool Construction, and Nearest-Candidate Insertion -/
section DyadicPoolSelection

/-- Lower endpoint `a = \mu + \sigma \Phi^{-1}(\varepsilon / 2)` of the Gaussian `(1 - \varepsilon)`
quantile truncation interval. -/
def quantileIntervalLower (ε μ σ : ℝ) : ℝ := μ + σ * stdNormalQuantile (ε / 2)
theorem quantileIntervalLower_def (ε μ σ : ℝ) :
    quantileIntervalLower ε μ σ = μ + σ * stdNormalQuantile (ε / 2) := by rfl
@[grind =] theorem quantileIntervalLower_apply (ε μ σ : ℝ) :
    quantileIntervalLower ε μ σ = μ + σ * stdNormalQuantile (ε / 2) := by rfl
/-- Upper endpoint `b = \mu + \sigma \Phi^{-1}(1 - \varepsilon / 2)` of the Gaussian
`(1 - \varepsilon)` quantile truncation interval. -/
def quantileIntervalUpper (ε μ σ : ℝ) : ℝ := μ + σ * stdNormalQuantile (1 - ε / 2)
theorem quantileIntervalUpper_def (ε μ σ : ℝ) :
    quantileIntervalUpper ε μ σ = μ + σ * stdNormalQuantile (1 - ε / 2) := by rfl
@[grind =] theorem quantileIntervalUpper_apply (ε μ σ : ℝ) :
    quantileIntervalUpper ε μ σ = μ + σ * stdNormalQuantile (1 - ε / 2) := by rfl
/-- For `ε ∈ (0, 1)` and `0 ≤ σ`, `quantileIntervalLower ε μ σ ≤ quantileIntervalUpper ε μ σ`. -/
theorem quantileIntervalLower_le_quantileIntervalUpper {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    quantileIntervalLower ε μ σ ≤ quantileIntervalUpper ε μ σ := by
  rw [quantileIntervalLower_apply, quantileIntervalUpper_apply]
  have hle := strictMonoOn_stdNormalQuantile.monotoneOn ⟨by linarith [hε.1], by linarith [hε.2]⟩
    ⟨by linarith [hε.2], by linarith [hε.1]⟩ (by linarith [hε.2] : ε / 2 ≤ 1 - ε / 2)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hle hσ) μ
/-- For `ε ∈ (0, 1)` and `0 < σ`, `quantileIntervalLower ε μ σ < quantileIntervalUpper ε μ σ`. -/
theorem quantileIntervalLower_lt_quantileIntervalUpper {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    quantileIntervalLower ε μ σ < quantileIntervalUpper ε μ σ := by
  rw [quantileIntervalLower_apply, quantileIntervalUpper_apply]
  have hlt := strictMonoOn_stdNormalQuantile ⟨by linarith [hε.1], by linarith [hε.2]⟩
    ⟨by linarith [hε.2], by linarith [hε.1]⟩ (by linarith [hε.2] : ε / 2 < 1 - ε / 2)
  exact add_lt_add_right (mul_lt_mul_of_pos_left hlt hσ) μ

/-- Exact outside-compact tail integral `\int_{\mathbb{R} \setminus [a, b]} g(x; \mu, \sigma) \, dx
= \varepsilon` for `a = quantileIntervalLower ε μ σ` and `b = quantileIntervalUpper ε μ σ`. -/
theorem setIntegral_compl_Icc_gaussDensity_quantile {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in (Set.Icc (quantileIntervalLower ε μ σ) (quantileIntervalUpper ε μ σ))ᶜ,
      gaussDensity μ σ x = ε := by
  set a := quantileIntervalLower ε μ σ; set b := quantileIntervalUpper ε μ σ
  have hab : a ≤ b := quantileIntervalLower_le_quantileIntervalUpper hε μ hσ.le
  have hadd := integral_add_compl (s := Set.Icc a b) measurableSet_Icc
    (integrable_gaussDensity hσ μ)
  have htot := integral_gaussDensity_eq_one hσ μ
  have hicc : ∫ x in Set.Icc a b, gaussDensity μ σ x = 1 - ε := by
    rw [setIntegral_Icc_gaussianPDFReal_eq_stdNormalCDF_sub hσ hab]
    have ha_div : (a - μ) / σ = stdNormalQuantile (ε / 2) := by
      dsimp only [a]; rw [quantileIntervalLower_apply, add_sub_cancel_left]
      exact mul_div_cancel_left₀ _ hσ.ne'
    have hb_div : (b - μ) / σ = stdNormalQuantile (1 - ε / 2) := by
      dsimp only [b]; rw [quantileIntervalUpper_apply, add_sub_cancel_left]
      exact mul_div_cancel_left₀ _ hσ.ne'
    rw [ha_div, hb_div, stdNormalCDF_def, stdNormalCDF_def,
      cdf_gaussianReal_stdNormalQuantile (by linarith [hε.2]) (by linarith [hε.1]),
      cdf_gaussianReal_stdNormalQuantile (by linarith [hε.1]) (by linarith [hε.2])]; ring
  linarith
/-- Exact outside-compact tail mass `\int_{\mathbb{R} \setminus [a, b]} \overline{b}(x; t_1) \, dx
= \overline{C}(t_1) \varepsilon` (and hence `\le \overline{C}(t_1) \varepsilon`). -/
theorem setIntegral_compl_Icc_gaussMajorant_quantile (φ : ℝ → ℝ) {ν : ℝ → ℝ} {t₁ : ℝ}
    (hν : 0 < ν t₁) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    let a := quantileIntervalLower ε (majorantMean φ ν t₁) (majorantSigma ν t₁)
    let b := quantileIntervalUpper ε (majorantMean φ ν t₁) (majorantSigma ν t₁)
    a ≤ b ∧
      (∫ x in (Set.Icc a b)ᶜ, gaussMajorant φ ν t₁ x) = majorantScale φ ν t₁ * ε ∧
      (∫ x in (Set.Icc a b)ᶜ, gaussMajorant φ ν t₁ x) ≤ majorantScale φ ν t₁ * ε := by
  have hσ := majorantSigma_pos hν
  have heq : ∫ x in (Set.Icc (quantileIntervalLower ε (majorantMean φ ν t₁) (majorantSigma ν t₁))
      (quantileIntervalUpper ε (majorantMean φ ν t₁) (majorantSigma ν t₁)))ᶜ,
      gaussMajorant φ ν t₁ x = majorantScale φ ν t₁ * ε := by
    simp only [gaussMajorant_apply]
    rw [integral_const_mul, setIntegral_compl_Icc_gaussDensity_quantile hε _ hσ]
  exact ⟨quantileIntervalLower_le_quantileIntervalUpper hε _ hσ.le, heq, heq.le⟩

/-- Repaired dyadic subdivision depth keeping `ℓ` distinct from `⌈b⌉ - ⌊a⌋`. -/
def dyadicDepth (ℓ : ℕ) (a b : ℝ) : ℕ := Nat.log 2 (max 1 (ℓ / max 1 (⌈b⌉ - ⌊a⌋).toNat))
theorem dyadicDepth_def (ℓ : ℕ) (a b : ℝ) :
    dyadicDepth ℓ a b = Nat.log 2 (max 1 (ℓ / max 1 (⌈b⌉ - ⌊a⌋).toNat)) := by rfl
/-- Monotonicity of `dyadicDepth ℓ a b` in the density parameter `ℓ`. -/
theorem dyadicDepth_mono {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) (a b : ℝ) :
    dyadicDepth ℓ₁ a b ≤ dyadicDepth ℓ₂ a b :=
  Nat.log_mono_right (max_le_max_left 1 (Nat.div_le_div_right hℓ))
/-- Repaired dyadic candidate pool `\mathcal{U} = \{\lfloor a \rfloor + k \cdot 2^{-d_2} :
0 \le k \le (\lceil b \rceil - \lfloor a \rfloor) \cdot 2^{d_2}\}` when `\lfloor a \rfloor \le
\lceil b \rceil`, and `\emptyset` otherwise (matching Algorithm 3's `while x \le \lceil b \rceil`
loop). -/
def dyadicCandidatePool (ℓ : ℕ) (a b : ℝ) : Finset ℝ :=
  if ⌊a⌋ ≤ ⌈b⌉ then
    (Finset.range ((⌈b⌉ - ⌊a⌋).toNat * 2 ^ dyadicDepth ℓ a b + 1)).image
      (fun k : ℕ ↦ (⌊a⌋ : ℝ) + (k : ℝ) / (2 : ℝ) ^ dyadicDepth ℓ a b)
  else ∅
theorem dyadicCandidatePool_def (ℓ : ℕ) (a b : ℝ) :
    dyadicCandidatePool ℓ a b =
      if ⌊a⌋ ≤ ⌈b⌉ then
        (Finset.range ((⌈b⌉ - ⌊a⌋).toNat * 2 ^ dyadicDepth ℓ a b + 1)).image
          (fun k : ℕ ↦ (⌊a⌋ : ℝ) + (k : ℝ) / (2 : ℝ) ^ dyadicDepth ℓ a b)
      else ∅ := by rfl
/-- Whenever `a ≤ b`, `dyadicCandidatePool ℓ a b` is nonempty. -/
theorem dyadicCandidatePool_nonempty (ℓ : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (dyadicCandidatePool ℓ a b).Nonempty := by
  have hle : ⌊a⌋ ≤ ⌈b⌉ := by exact_mod_cast (Int.floor_le a).trans (hab.trans (Int.le_ceil b))
  rw [dyadicCandidatePool_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot]
  exact Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ _
/-- Exact cardinality formula for `dyadicCandidatePool ℓ a b` when `a ≤ b`. -/
@[simp, grind =] theorem card_dyadicCandidatePool (ℓ : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (dyadicCandidatePool ℓ a b).card = (⌈b⌉ - ⌊a⌋).toNat * 2 ^ dyadicDepth ℓ a b + 1 := by
  have hle : ⌊a⌋ ≤ ⌈b⌉ := by exact_mod_cast (Int.floor_le a).trans (hab.trans (Int.le_ceil b))
  rw [dyadicCandidatePool_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot]
  have hinj : Function.Injective
      (fun k : ℕ ↦ (⌊a⌋ : ℝ) + (k : ℝ) / (2 : ℝ) ^ dyadicDepth ℓ a b) := fun k₁ k₂ h ↦ by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ dyadicDepth ℓ a b := by positivity
    exact Nat.cast_injective ((div_left_inj₀ hpow.ne').mp (add_left_cancel h))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
/-- Increasing `ℓ₁ ≤ ℓ₂` refines `dyadicCandidatePool` by set inclusion. -/
theorem dyadicCandidatePool_mono {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) (a b : ℝ) :
    dyadicCandidatePool ℓ₁ a b ⊆ dyadicCandidatePool ℓ₂ a b := by
  intro x hx; rw [dyadicCandidatePool_def] at hx ⊢
  split_ifs at hx ⊢ with h
  · rw [Finset.mem_image] at hx ⊢
    obtain ⟨k, hk_range, rfl⟩ := hx
    have hd : dyadicDepth ℓ₁ a b ≤ dyadicDepth ℓ₂ a b := dyadicDepth_mono hℓ a b
    set δ : ℕ := dyadicDepth ℓ₂ a b - dyadicDepth ℓ₁ a b
    have hd_add : dyadicDepth ℓ₁ a b + δ = dyadicDepth ℓ₂ a b := Nat.add_sub_of_le hd
    refine ⟨k * 2 ^ δ, Finset.mem_range.mpr ?_, ?_⟩
    · have hmul := Nat.mul_le_mul_right (2 ^ δ) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range))
      rw [Nat.mul_assoc, ← pow_add, hd_add] at hmul; exact Nat.lt_succ_of_le hmul
    · rw [← hd_add, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2 : (2 : ℝ) ^ δ ≠ 0 := by positivity
      field_simp [h2]
  · simp at hx
/-- Increasing `ℓ₁ ≤ ℓ₂` monotonically increases `(dyadicCandidatePool ℓ a b).card`. -/
theorem card_dyadicCandidatePool_mono {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) (a b : ℝ) :
    (dyadicCandidatePool ℓ₁ a b).card ≤ (dyadicCandidatePool ℓ₂ a b).card :=
  Finset.card_le_card (dyadicCandidatePool_mono hℓ a b)
/-- When `a < b`, choosing a large enough `ℓ₂` strictly increases `dyadicCandidatePool.card`. -/
theorem exists_dyadicCandidatePool_card_lt (ℓ₁ : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ ℓ₂ : ℕ, ℓ₁ < ℓ₂ ∧
      (dyadicCandidatePool ℓ₁ a b).card < (dyadicCandidatePool ℓ₂ a b).card := by
  have hlt : (⌊a⌋ : ℝ) < (⌈b⌉ : ℝ) := (Int.floor_le a).trans_lt (hab.trans_le (Int.le_ceil b))
  have hlt_z : ⌊a⌋ < ⌈b⌉ := by exact_mod_cast hlt
  have hspan_pos : 0 < (⌈b⌉ - ⌊a⌋).toNat := by omega
  let d₁ := dyadicDepth ℓ₁ a b
  let ℓ₂ := max (ℓ₁ + 1) ((⌈b⌉ - ⌊a⌋).toNat * 2 ^ (d₁ + 1))
  refine ⟨ℓ₂, lt_of_lt_of_le (Nat.lt_succ_self ℓ₁) (le_max_left _ _), ?_⟩
  rw [card_dyadicCandidatePool _ hab.le, card_dyadicCandidatePool _ hab.le]
  have hd₂ : d₁ + 1 ≤ dyadicDepth ℓ₂ a b := by
    rw [dyadicDepth_def]
    have hmax_sp : max 1 (⌈b⌉ - ⌊a⌋).toNat = (⌈b⌉ - ⌊a⌋).toNat := max_eq_right hspan_pos
    rw [hmax_sp]
    have hdiv : 2 ^ (d₁ + 1) ≤ ℓ₂ / (⌈b⌉ - ⌊a⌋).toNat :=
      (Nat.le_div_iff_mul_le hspan_pos).mpr (by rw [mul_comm]; exact le_max_right _ _)
    have hlog := Nat.log_mono_right (b := 2) (hdiv.trans (le_max_right 1 _))
    rwa [Nat.log_pow (by norm_num)] at hlog
  exact Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num) hd₂) hspan_pos) 1

/-- Every integer `z : ℤ` satisfying `⌊a⌋ ≤ z ≤ ⌈b⌉` belongs to `dyadicCandidatePool ℓ a b`. -/
theorem intCast_mem_dyadicCandidatePool (ℓ : ℕ) {a b : ℝ} {z : ℤ}
    (hza : ⌊a⌋ ≤ z) (hzb : z ≤ ⌈b⌉) : (z : ℝ) ∈ dyadicCandidatePool ℓ a b := by
  rw [dyadicCandidatePool_def,
    ite_eq_left_iff.mpr fun hnot ↦ absurd (hza.trans hzb) hnot, Finset.mem_image]
  set m : ℕ := (z - ⌊a⌋).toNat
  have hm_nonneg : 0 ≤ z - ⌊a⌋ := by omega
  have hm_le : m ≤ (⌈b⌉ - ⌊a⌋).toNat := Int.toNat_le_toNat (by omega)
  refine ⟨m * 2 ^ dyadicDepth ℓ a b,
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hm_le)), ?_⟩
  have hpow : (2 : ℝ) ^ dyadicDepth ℓ a b ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hpow]
  have hm_real : (m : ℝ) = (z : ℝ) - (⌊a⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_nonneg
  linarith
/-- Benchmark candidate-pool count `M_p = 6145` (`[a_p, b_p] = [-5.8655, 5.8744]`, `ℓ = 10000`). -/
theorem card_dyadicCandidatePool_benchmark_p :
    (dyadicCandidatePool 10000 (-58655 / 10000 : ℝ) (58744 / 10000 : ℝ)).card = 6145 := by
  have hfloor : ⌊(-58655 / 10000 : ℝ)⌋ = -6 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hceil : ⌈(58744 / 10000 : ℝ)⌉ = 6 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hdepth : dyadicDepth 10000 (-58655 / 10000 : ℝ) (58744 / 10000 : ℝ) = 9 := by
    rw [dyadicDepth_def, hfloor, hceil]
    have hdiv : max 1 (10000 / max 1 ((6 : ℤ) - -6).toNat) = 833 := by decide
    rw [hdiv]
    exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩
  rw [card_dyadicCandidatePool _ (by norm_num), hfloor, hceil, hdepth]; norm_num
/-- Benchmark candidate-pool count `M_q = 5633` (`[a_q, b_q] = [-5.9681, 4.0988]`, `ℓ = 10000`). -/
theorem card_dyadicCandidatePool_benchmark_q :
    (dyadicCandidatePool 10000 (-59681 / 10000 : ℝ) (40988 / 10000 : ℝ)).card = 5633 := by
  have hfloor : ⌊(-59681 / 10000 : ℝ)⌋ = -6 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hceil : ⌈(40988 / 10000 : ℝ)⌉ = 5 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hdepth : dyadicDepth 10000 (-59681 / 10000 : ℝ) (40988 / 10000 : ℝ) = 9 := by
    rw [dyadicDepth_def, hfloor, hceil]
    have hdiv : max 1 (10000 / max 1 ((5 : ℤ) - -6).toNat) = 909 := by decide
    rw [hdiv]
    exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩
  rw [card_dyadicCandidatePool _ (by norm_num), hfloor, hceil, hdepth]; norm_num
private lemma sum_sub_consecutive_eq {M : ℕ} (t : Fin (M + 1) → ℝ) :
    (∑ m : Fin M, (t m.succ - t m.castSucc)) = t (Fin.last M) - t 0 := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep := ih (fun k : Fin (n + 1) ↦ t k.castSucc)
    simp only [Fin.castSucc_zero] at hstep
    have hcongr : (∑ i : Fin n, (t i.castSucc.succ - t i.castSucc.castSucc)) =
        ∑ m : Fin n, (t m.succ.castSucc - t m.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    linarith [hcongr, hstep, congrArg t (Fin.succ_last n)]

/-- Target location `\hat{t}^\star` for pool-based insertion on the `i`-th subinterval induced by
`M + 1` sorted tangency points `t : Fin (M + 1) → ℝ`. -/
def poolTargetLocation {M : ℕ} (t : Fin (M + 1) → ℝ) (i : Fin (M + 2)) : ℝ :=
  if _ : i.val = 0 then
    t 0 - (1 / (M : ℝ)) * ∑ m : Fin M, (t m.succ - t m.castSucc)
  else if hi : i.val < M + 1 then
    (t ⟨i.val - 1, by omega⟩ + t ⟨i.val, hi⟩) / 2
  else
    t (Fin.last M) + (1 / (M : ℝ)) * ∑ m : Fin M, (t m.succ - t m.castSucc)
theorem poolTargetLocation_def {M : ℕ} (t : Fin (M + 1) → ℝ) (i : Fin (M + 2)) :
    poolTargetLocation t i =
      if _ : i.val = 0 then
        t 0 - (1 / (M : ℝ)) * ∑ m : Fin M, (t m.succ - t m.castSucc)
      else if hi : i.val < M + 1 then
        (t ⟨i.val - 1, by omega⟩ + t ⟨i.val, hi⟩) / 2
      else
        t (Fin.last M) + (1 / (M : ℝ)) * ∑ m : Fin M, (t m.succ - t m.castSucc) := by rfl
/-- Left boundary evaluation of `poolTargetLocation` at `i = 0`. -/
@[simp, grind =] theorem poolTargetLocation_zero {M : ℕ} (t : Fin (M + 1) → ℝ) :
    poolTargetLocation t 0 =
      t 0 - (1 / (M : ℝ)) * ∑ m : Fin M, (t m.succ - t m.castSucc) := by
  simp [poolTargetLocation_def]
/-- Right boundary evaluation of `poolTargetLocation` at `i = Fin.last (M + 1)`. -/
@[simp, grind =] theorem poolTargetLocation_last {M : ℕ} (t : Fin (M + 1) → ℝ) :
    poolTargetLocation t (Fin.last (M + 1)) =
      t (Fin.last M) + (1 / (M : ℝ)) * ∑ m : Fin M, (t m.succ - t m.castSucc) := by
  simp [poolTargetLocation_def, Fin.val_last]
/-- Interior midpoint evaluation of `poolTargetLocation` at `⟨m.val + 1, _⟩`. -/
theorem poolTargetLocation_interior {M : ℕ} (t : Fin (M + 1) → ℝ) (m : Fin M) :
    poolTargetLocation t ⟨m.val + 1, by omega⟩ = (t m.castSucc + t m.succ) / 2 := by
  have hlt : m.val + 1 < M + 1 := by omega
  rw [poolTargetLocation_def]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hlt, Nat.add_sub_cancel]
  rfl
/-- Under `Monotone t`, every interior `poolTargetLocation` belongs to its `tangencySubinterval`. -/
theorem poolTargetLocation_interior_mem_tangencySubinterval {M : ℕ} {t : Fin (M + 1) → ℝ}
    (ht : Monotone t) (m : Fin M) :
    poolTargetLocation t ⟨m.val + 1, by omega⟩ ∈
      tangencySubinterval t ⟨m.val + 1, by omega⟩ := by
  rw [poolTargetLocation_interior, tangencySubinterval_interior, mem_Icc]
  have hle : t m.castSucc ≤ t m.succ := ht (Fin.castSucc_le_succ m)
  constructor <;> linarith
/-- Under `0 < M` and `Monotone t`, both boundary `poolTargetLocation` values belong to their
unbounded `tangencySubinterval`s (`i = 0` and `i = Fin.last (M + 1)`). -/
theorem poolTargetLocation_boundary_mem_tangencySubinterval {M : ℕ} (hM : 0 < M)
    {t : Fin (M + 1) → ℝ} (ht : Monotone t) :
    poolTargetLocation t 0 ∈ tangencySubinterval t 0 ∧
      poolTargetLocation t (Fin.last (M + 1)) ∈ tangencySubinterval t (Fin.last (M + 1)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hstep : 0 ≤ (1 / (M : ℝ)) * ∑ m : Fin M, (t m.succ - t m.castSucc) := by
    rw [sum_sub_consecutive_eq]
    exact mul_nonneg (one_div_pos.mpr hMpos).le (sub_nonneg.mpr (ht (Fin.zero_le _)))
  rw [poolTargetLocation_zero, tangencySubinterval_zero, mem_Iic,
    poolTargetLocation_last, tangencySubinterval_last, mem_Ici]
  exact ⟨by linarith, by linarith⟩
/-- Without-replacement nearest-candidate selection from a finite candidate pool `U : Finset ℝ`
within a subinterval `S : Set ℝ` whenever `U` meets `S`. -/
theorem exists_poolNearestCandidate (U T : Finset ℝ) (S : Set ℝ) (target : ℝ)
    (hUS : ∃ u ∈ U, u ∈ S) :
    ∃ t_hat ∈ U, t_hat ∈ S ∧
      (∀ u ∈ U, u ∈ S → |t_hat - target| ≤ |u - target|) ∧
      (U.erase t_hat).card + 1 = U.card ∧
      T ⊆ insert t_hat T := by
  classical
  obtain ⟨u₀, hu₀U, hu₀S⟩ := hUS
  obtain ⟨t_hat, ht_mem, ht_min⟩ := Finset.exists_min_image (U.filter (· ∈ S))
    (fun u : ℝ ↦ |u - target|) ⟨u₀, Finset.mem_filter.mpr ⟨hu₀U, hu₀S⟩⟩
  obtain ⟨htU, htS⟩ := Finset.mem_filter.mp ht_mem
  exact ⟨t_hat, htU, htS, fun u huU huS ↦ ht_min u (Finset.mem_filter.mpr ⟨huU, huS⟩),
    Finset.card_erase_add_one htU, Finset.subset_insert t_hat T⟩

private lemma monotone_insertNth_of_mem_tangencySubinterval {M : ℕ} {t : Fin (M + 1) → ℝ}
    (ht : Monotone t) (i : Fin (M + 2)) {x : ℝ} (hx : x ∈ tangencySubinterval t i) :
    Monotone (i.insertNth x t) := by
  have hle_left : ∀ j : Fin (M + 1), i.succAbove j < i → t j ≤ x := by
    intro j hj
    have hj_lt : j.val < i.val := Fin.lt_def.mp ((Fin.succAbove_lt_iff i j).mp hj)
    have hi_pos : 0 < i.val := lt_of_le_of_lt (Nat.zero_le _) hj_lt
    rw [tangencySubinterval_def] at hx
    split_ifs at hx with hi0 hiM
    · omega
    · exact (ht (Fin.mk_le_mk.mpr (by omega))).trans (mem_Icc.mp hx).1
    · exact (ht (Fin.le_last j)).trans (mem_Ici.mp hx)
  have hle_right : ∀ j : Fin (M + 1), i < i.succAbove j → x ≤ t j := by
    intro j hj
    have hi_le : i.val ≤ j.val := by
      by_contra! hlt
      exact absurd (hj.trans ((Fin.succAbove_lt_iff i j).mpr (Fin.lt_def.mpr hlt))) (lt_irrefl _)
    have hi_lt : i.val < M + 1 := lt_of_le_of_lt hi_le j.isLt
    rw [tangencySubinterval_def] at hx
    split_ifs at hx with hi0
    · exact (mem_Iic.mp hx).trans (ht (Fin.zero_le j))
    · exact (mem_Icc.mp hx).2.trans (ht (Fin.mk_le_mk.mpr hi_le))
  intro a b hab
  rcases eq_or_ne a i with rfl | ha
  · rcases eq_or_ne b a with rfl | hb
    · exact le_rfl
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact hle_right j (lt_of_le_of_ne hab hb.symm)
  · obtain ⟨ja, rfl⟩ := Fin.exists_succAbove_eq ha
    rcases eq_or_ne b i with rfl | hb
    · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      exact hle_left ja (lt_of_le_of_ne hab ha)
    · obtain ⟨jb, rfl⟩ := Fin.exists_succAbove_eq hb
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact ht ((Fin.strictMono_succAbove i).le_iff_le.mp hab)

private lemma poolTargetLocation_mem_tangencySubinterval {M : ℕ} (hM : 0 < M)
    {t : Fin (M + 1) → ℝ} (ht : Monotone t) (i : Fin (M + 2)) :
    poolTargetLocation t i ∈ tangencySubinterval t i := by
  by_cases hi0 : i.val = 0
  · exact (Fin.ext hi0 : i = 0) ▸ (poolTargetLocation_boundary_mem_tangencySubinterval hM ht).1
  · by_cases hiM : i.val < M + 1
    · exact (Fin.ext (by dsimp; omega) : i = ⟨(⟨i.val - 1, by omega⟩ : Fin M).val + 1, by omega⟩) ▸
        poolTargetLocation_interior_mem_tangencySubinterval ht ⟨i.val - 1, by omega⟩
    · exact (Fin.ext (by rw [Fin.val_last]; omega) : i = Fin.last (M + 1)) ▸
        (poolTargetLocation_boundary_mem_tangencySubinterval hM ht).2

/-- Two-step dyadic nearest-candidate selection without replacement: given a nonempty pool `U`,
`0 < M`, sorted tangency points `t : Fin (M + 1) → ℝ` with `T = Finset.univ.image t`, if `U`
meets `tangencySubinterval t i₀` we keep `i_sel = i₀`, and otherwise we choose `i_sel` maximizing
`G` over all subintervals meeting `U`; the target `poolTargetLocation t i_sel` lies in
`tangencySubinterval t i_sel`, and we select a candidate `t_hat ∈ U` inside
`tangencySubinterval t i_sel` minimizing distance to it and insert `t_hat` in sorted order as
`t_next : Fin (M + 2) → ℝ`. -/
theorem exists_algoTwo_step (U T : Finset ℝ) (hU : U.Nonempty) {M : ℕ} (hM : 0 < M)
    (t : Fin (M + 1) → ℝ) (ht : Monotone t) (hT : T = Finset.univ.image t)
    (G : Fin (M + 2) → ℝ) (i₀ : Fin (M + 2)) :
    ∃ (i_sel : Fin (M + 2)) (t_hat : ℝ) (t_next : Fin (M + 2) → ℝ),
      ((∃ u ∈ U, u ∈ tangencySubinterval t i₀) → i_sel = i₀) ∧
      (¬ (∃ u ∈ U, u ∈ tangencySubinterval t i₀) →
        (∀ i : Fin (M + 2), (∃ u ∈ U, u ∈ tangencySubinterval t i) → G i ≤ G i_sel)) ∧
      t_hat ∈ U ∧ t_hat ∈ tangencySubinterval t i_sel ∧
      poolTargetLocation t i_sel ∈ tangencySubinterval t i_sel ∧
      (∀ u ∈ U, u ∈ tangencySubinterval t i_sel →
        |t_hat - poolTargetLocation t i_sel| ≤ |u - poolTargetLocation t i_sel|) ∧
      (U.erase t_hat).card + 1 = U.card ∧
      Monotone t_next ∧
      t_next i_sel = t_hat ∧
      (∀ j : Fin (M + 1), t_next (i_sel.succAbove j) = t j) ∧
      Finset.univ.image t_next = insert t_hat T := by
  classical
  have hcover : ∀ x : ℝ, ∃ i : Fin (M + 2), x ∈ tangencySubinterval t i := by
    intro x
    by_cases hx0 : x ≤ t 0
    · exact ⟨0, by simp [hx0]⟩
    · by_cases hxM : t (Fin.last M) ≤ x
      · exact ⟨Fin.last (M + 1), by simp [hxM]⟩
      · push Not at hx0 hxM
        let S : Finset (Fin (M + 1)) := Finset.univ.filter (fun m : Fin (M + 1) ↦ t m < x)
        have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩
        let m : Fin (M + 1) := S.max' hS
        have hm_lt : t m < x := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
        have hm_ne : m ≠ Fin.last M := fun heq ↦ by linarith [heq ▸ hm_lt]
        let m' : Fin M := ⟨m.val, lt_of_le_of_ne (Fin.le_last m) fun hv ↦ hm_ne (Fin.ext hv)⟩
        refine ⟨⟨m'.val + 1, by omega⟩, ?_⟩
        rw [tangencySubinterval_interior, mem_Icc]
        refine ⟨(show m'.castSucc = m from Fin.ext rfl) ▸ hm_lt.le, ?_⟩
        by_contra! hgt
        exact Nat.not_succ_le_self m.val (Fin.le_def.mp (Finset.le_max' S m'.succ
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)))
  have hex_step : ∀ i_sel : Fin (M + 2), (∃ u ∈ U, u ∈ tangencySubinterval t i_sel) →
      ∃ (t_hat : ℝ) (t_next : Fin (M + 2) → ℝ),
        t_hat ∈ U ∧ t_hat ∈ tangencySubinterval t i_sel ∧
        poolTargetLocation t i_sel ∈ tangencySubinterval t i_sel ∧
        (∀ u ∈ U, u ∈ tangencySubinterval t i_sel →
          |t_hat - poolTargetLocation t i_sel| ≤ |u - poolTargetLocation t i_sel|) ∧
        (U.erase t_hat).card + 1 = U.card ∧ Monotone t_next ∧ t_next i_sel = t_hat ∧
        (∀ j : Fin (M + 1), t_next (i_sel.succAbove j) = t j) ∧
        Finset.univ.image t_next = insert t_hat T := by
    intro i_sel hU_isel
    obtain ⟨t_hat, htU, htS, hmin, hcard, _⟩ := exists_poolNearestCandidate
      U T (tangencySubinterval t i_sel) (poolTargetLocation t i_sel) hU_isel
    refine ⟨t_hat, i_sel.insertNth t_hat t, htU, htS,
      poolTargetLocation_mem_tangencySubinterval hM ht i_sel, hmin, hcard,
      monotone_insertNth_of_mem_tangencySubinterval ht i_sel htS,
      Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i_sel t_hat t,
      fun j ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i_sel t_hat t j,
      Finset.coe_injective ?_⟩
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.coe_insert, hT]
    exact Fin.range_insertNth i_sel t_hat t
  by_cases h0 : ∃ u ∈ U, u ∈ tangencySubinterval t i₀
  · obtain ⟨t_hat, t_next, hs⟩ := hex_step i₀ h0
    exact ⟨i₀, t_hat, t_next, fun _ ↦ rfl, fun hnot ↦ absurd h0 hnot, hs⟩
  · obtain ⟨u₀, hu₀U⟩ := hU; obtain ⟨i_u₀, hi_u₀⟩ := hcover u₀
    let A := Finset.univ.filter (fun i : Fin (M + 2) ↦ ∃ u ∈ U, u ∈ tangencySubinterval t i)
    obtain ⟨i_sel, hi_sel_mem, hi_sel_max⟩ := Finset.exists_max_image A G
      ⟨i_u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hu₀U, hi_u₀⟩⟩
    obtain ⟨t_hat, t_next, hs⟩ := hex_step i_sel (Finset.mem_filter.mp hi_sel_mem).2
    exact ⟨i_sel, t_hat, t_next, fun h ↦ absurd h h0,
      fun _ i hi ↦ hi_sel_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩), hs⟩

end DyadicPoolSelection

end Papers.arxiv_2512_01761
