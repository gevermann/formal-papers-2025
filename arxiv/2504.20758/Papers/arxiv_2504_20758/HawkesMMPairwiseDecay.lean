module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naratip Santitissadeekorn, Martin Short,
   David J. B. Lloyd, "Influence network reconstruction from discrete time-series of count data
   modelled by multidimensional Hawkes processes", arXiv:2504.20758,
   https://arxiv.org/abs/2504.20758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2504_20758.HawkesModelAndSurrogate
public import Papers.arxiv_2504_20758.KnownDecayMM

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise-Decay MM Algorithm and Beta-Regularized Update for Discrete-Time Hawkes Processes

This module formalizes the second half of Section 3 of Santitissadeekorn, Short, and Lloyd
(`arXiv:2504.20758`, `main_revised1_PhysD.tex`) for discrete-time multivariate Hawkes models with
unknown pairwise decay rates `γ j`, under standard Lean axioms.

## Main declarations

- **AM-GM majorizer (`H^j`, `eq:MMupper2`)**: `amgmDecayMajorizer`, `amgmDecayMajorizer_def`,
  `mul_one_add_le_amgmDecayMajorizer`, `amgmDecayMajorizer_self`.
- **Pairwise-decay second-order truncated surrogate**: `mmPairwiseTruncN`, `mmPairwiseTruncNLL`,
  `mmPairwiseTruncNLL_le_nodeNegLogLik`, `mmPairwiseSurrogate`, `mmPairwiseSurrogate_majorizes`,
  `mmPairwiseSurrogate_self`, `jensenStepPairwiseConst`, `jensenStepSurrogate_pairwise_decomp`,
  `mmPairwiseSurrogate_decomp`.
- **Scalar quadratic-log minimization & closed-form MM updates
  (`eq:MMupdate_all`, `eq:MMupdate3`)**:
  `quad_linear_sub_mul_log_root_pos`, `quad_linear_sub_mul_log_root_eq`,
  `quad_linear_sub_mul_log_min`, `quad_linear_sub_mul_log_eq_iff`,
  `mmPairwiseMuNum`, `mmPairwiseMuUpdate`, `mmPairwiseA`, `mmPairwiseB`, `mmPairwiseC`,
  `mmPairwiseD`, `mmPairwiseE`, `mmPairwiseAlphaUpdate`, `mmPairwiseGammaUpdate`,
  `mmPairwiseAlphaUpdate_isMinOn`, `mmPairwiseGammaUpdate_isMinOn`,
  `mmPairwiseJointUpdate_isMinOn`, `mmPairwiseJointUpdate_unique`,
  `mmPairwise_descent_trunc`, `mmPairwise_strict_descent_trunc`.
- **Beta-regularized `γ j` update (repaired `eq:order4`)**: `betaRegGammaObj`, `betaRegCubic`,
  `hasDerivAt_betaRegGammaObj`, `deriv_betaRegGammaObj`, `deriv_betaRegGammaObj_eq_zero_iff`,
  `betaRegGammaObj_strictConvexOn`, `isMinOn_betaRegGammaObj_iff_cubic_eq_zero`,
  `exists_unique_isMinOn_betaRegGammaObj`, `mmPairwiseBetaRegSurrogate`,
  `mmPairwiseBetaRegUpdate_isMinOn`.
- **Non-vacuity witness**: `witnessGammaCur`, `witness_amgm_le`,
  `witness_mmPairwiseAlphaUpdate_isMinOn`, `witness_mmPairwiseGammaUpdate_isMinOn`,
  `witness_mmPairwise_strict_descent`, `witness_betaRegGammaObj_exists_unique`.

## Source correspondence

- Corresponds to Section 3 (equations `eq:MMupper2` through `eq:order4`) of
  `main_revised1_PhysD.tex`.
- In the source text, the second coefficient of `H^j` has a factor `2` in the numerator instead of
  the denominator; `amgmDecayMajorizer` uses `(1 + γCur) / (2 * αCur)` so that AM-GM majorizes
  `(1 + γ) * α`.
- In `eq:MMupper2`, the source writes `-\sum_{k=0}^K Q_k \Delta N_k + K \mu + \sum H^j N^j`;
  `mmPairwiseSurrogate` uses the corrected `+` sign on `∑ k ∈ Icc 1 K`, together with the retained
  `(K - 1)`-step excitation terms `α j * ΔN (K - 1) j` matching `B^j` in `eq:MMupdate3`.
- In `eq:MMupdate_all`, the source omits outer parentheses around `-B^j + √(...)` and
  `-D^j + √(...)`; `mmPairwiseAlphaUpdate` and `mmPairwiseGammaUpdate` include the `/(2 * A^j)` and
  `/(2 * D^j)` division over the full numerator, and `mmPairwiseC` sums to `K` (matching
  `eq:MMupdate1` and `E^j`).
- In `eq:order4`, differentiating the Beta(`c, d`)-regularized objective with respect to `γ j`
  yields the cubic `betaRegCubic D E c d x = 0` on `(0, 1)` rather than the quartic printed with
  Gamma parameter `a`.
-/

namespace Papers.arxiv_2504_20758

@[expose] public section

/-! ### 1. AM-GM majorizer for `(1 + γ) * α` -/

/-- Corrected quadratic AM-GM majorizer `H^j` for the bilinear product `(1 + γ) * α` anchored
at `(αCur, γCur)`. -/
noncomputable def amgmDecayMajorizer (α γ αCur γCur : ℝ) : ℝ :=
  (αCur / (2 * (1 + γCur))) * (1 + γ) ^ 2 + ((1 + γCur) / (2 * αCur)) * α ^ 2

/-- Defining equation for `amgmDecayMajorizer`. -/
theorem amgmDecayMajorizer_def (α γ αCur γCur : ℝ) :
    amgmDecayMajorizer α γ αCur γCur =
      (αCur / (2 * (1 + γCur))) * (1 + γ) ^ 2 + ((1 + γCur) / (2 * αCur)) * α ^ 2 :=
  rfl

/-- AM-GM majorization inequality: `(1 + γ) * α ≤ amgmDecayMajorizer α γ αCur γCur` whenever
`0 < αCur` and `0 < 1 + γCur`. -/
theorem mul_one_add_le_amgmDecayMajorizer {α γ αCur γCur : ℝ}
    (hαCur : 0 < αCur) (hγCur : 0 < 1 + γCur) :
    (1 + γ) * α ≤ amgmDecayMajorizer α γ αCur γCur := by
  rw [amgmDecayMajorizer_def]
  have hsq : 0 ≤ (αCur * (1 + γ) - (1 + γCur) * α) ^ 2 := sq_nonneg _
  have hden : 0 < 2 * αCur * (1 + γCur) := by positivity
  have hid :
      ((αCur / (2 * (1 + γCur))) * (1 + γ) ^ 2 + ((1 + γCur) / (2 * αCur)) * α ^ 2) -
        (1 + γ) * α =
      (αCur * (1 + γ) - (1 + γCur) * α) ^ 2 / (2 * αCur * (1 + γCur)) := by
    field_simp [hαCur.ne', hγCur.ne']
    ring
  linarith [div_nonneg hsq hden.le]

/-- Tightness of `amgmDecayMajorizer` at the anchor point `(αCur, γCur)`. -/
@[simp]
theorem amgmDecayMajorizer_self {αCur γCur : ℝ} (hαCur : αCur ≠ 0) (hγCur : 1 + γCur ≠ 0) :
    amgmDecayMajorizer αCur γCur αCur γCur = (1 + γCur) * αCur := by
  rw [amgmDecayMajorizer_def]
  field_simp [hαCur, hγCur]
  ring

/-! ### 2. Pairwise-decay second-order truncated surrogate & majorization -/

/-- Truncated historical count sum `\mathcal{N}^j = ∑ l ∈ Icc 1 (K - 2), ΔN l j`. -/
def mmPairwiseTruncN {m : ℕ} (K : ℕ) (ΔN : ℕ → Fin m → ℕ) (j : Fin m) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (K - 2), (ΔN l j : ℝ)

/-- Defining equation for `mmPairwiseTruncN`. -/
theorem mmPairwiseTruncN_def {m : ℕ} (K : ℕ) (ΔN : ℕ → Fin m → ℕ) (j : Fin m) :
    mmPairwiseTruncN K ΔN j = ∑ l ∈ Finset.Icc 1 (K - 2), (ΔN l j : ℝ) :=
  rfl

/-- Nonnegativity of `mmPairwiseTruncN`. -/
theorem mmPairwiseTruncN_nonneg {m : ℕ} (K : ℕ) (ΔN : ℕ → Fin m → ℕ) (j : Fin m) :
    0 ≤ mmPairwiseTruncN K ΔN j :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Positivity of `mmPairwiseTruncN` whenever some `l ∈ Icc 1 (K - 2)` has `0 < ΔN l j`. -/
theorem mmPairwiseTruncN_pos_of_exists {m : ℕ} {K : ℕ} {ΔN : ℕ → Fin m → ℕ} {j : Fin m}
    (hex : ∃ l ∈ Finset.Icc 1 (K - 2), 0 < ΔN l j) :
    0 < mmPairwiseTruncN K ΔN j := by
  obtain ⟨l₀, hl₀, hpos⟩ := hex
  exact lt_of_lt_of_le (Nat.cast_pos.2 hpos)
    (Finset.single_le_sum (fun l _ ↦ Nat.cast_nonneg (ΔN l j)) hl₀)

/-- Second-order truncated node negative log-likelihood (`dt = 1`) with pairwise decay rates
`γ : Fin m → ℝ`. -/
noncomputable def mmPairwiseTruncNLL {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μ : ℝ) (α γ : Fin m → ℝ) : ℝ :=
  -∑ k ∈ Finset.Icc 1 K, (ΔN_self k : ℝ) * Real.log (hawkesIntensityPairwise μ α γ ΔN k) +
    ((K : ℝ) * μ + ∑ j : Fin m, α j *
      ((1 + γ j) * mmPairwiseTruncN K ΔN j + (ΔN (K - 1) j : ℝ)))

/-- Defining equation for `mmPairwiseTruncNLL`. -/
theorem mmPairwiseTruncNLL_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μ : ℝ) (α γ : Fin m → ℝ) :
    mmPairwiseTruncNLL K ΔN_self ΔN μ α γ =
      -∑ k ∈ Finset.Icc 1 K, (ΔN_self k : ℝ) * Real.log (hawkesIntensityPairwise μ α γ ΔN k) +
        ((K : ℝ) * μ + ∑ j : Fin m, α j *
          ((1 + γ j) * mmPairwiseTruncN K ΔN j + (ΔN (K - 1) j : ℝ))) :=
  rfl

private lemma sum_hawkesIntensityPairwise_eq {m : ℕ} (K : ℕ) (μ : ℝ) (α γ : Fin m → ℝ)
    (ΔN : ℕ → Fin m → ℕ) :
    ∑ k ∈ Finset.Icc 1 K, hawkesIntensityPairwise μ α γ ΔN k =
      (K : ℝ) * μ + ∑ j : Fin m, α j *
        ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K - l), (γ j) ^ r := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [icc_one_succ, Finset.sum_insert (by simp), ih, hawkesIntensityPairwise_def]
    have hsplit :
        ∑ l ∈ Finset.range (K + 1), ∑ j : Fin m, hawkesPhi α γ ΔN (K + 1) l j =
          ∑ j : Fin m, ∑ l ∈ Finset.range (K + 1), α j * (ΔN l j : ℝ) * (γ j) ^ (K - l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
      have hl_lt : l < K + 1 := Finset.mem_range.1 hl
      have hexp : K + 1 - l - 1 = K - l := by omega
      rw [hawkesPhi_def, hexp]
      ring
    rw [hsplit]
    have hstep :
        ∑ j : Fin m, α j *
            ∑ l ∈ Finset.range (K + 1), (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K + 1 - l), (γ j) ^ r =
          (∑ j : Fin m, α j *
            ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K - l), (γ j) ^ r) +
          ∑ j : Fin m, ∑ l ∈ Finset.range (K + 1), α j * (ΔN l j : ℝ) * (γ j) ^ (K - l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, Finset.sum_range_one, pow_zero, mul_one]
      have hpre :
          ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K + 1 - l), (γ j) ^ r =
            (∑ l ∈ Finset.range K, (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K - l), (γ j) ^ r) +
              ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * (γ j) ^ (K - l) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_lt : l < K := Finset.mem_range.1 hl
        have hexp : K + 1 - l = K - l + 1 := by omega
        rw [hexp, Finset.sum_range_succ, mul_add]
      rw [hpre, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add, mul_add,
        Finset.mul_sum]
      have htail :
          ∑ l ∈ Finset.range K, α j * (ΔN l j : ℝ) * (γ j) ^ (K - l) =
            α j * ∑ l ∈ Finset.range K, (ΔN l j : ℝ) * (γ j) ^ (K - l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [htail]; ring
    rw [hstep, Nat.cast_add, Nat.cast_one]; ring

/-- The second-order truncated NLL is bounded above by the exact `nodeNegLogLik` (`dt = 1`)
whenever `2 ≤ K`, `∀ j, ΔN 0 j = 0`, `∀ j, 0 ≤ α j`, and `∀ j, 0 ≤ γ j`. -/
theorem mmPairwiseTruncNLL_le_nodeNegLogLik {m : ℕ} {K : ℕ} (hK : 2 ≤ K)
    (ΔN_self : ℕ → ℕ) {ΔN : ℕ → Fin m → ℕ} (h0 : ∀ j, ΔN 0 j = 0)
    (μ : ℝ) {α γ : Fin m → ℝ} (hα : ∀ j, 0 ≤ α j) (hγ : ∀ j, 0 ≤ γ j) :
    mmPairwiseTruncNLL K ΔN_self ΔN μ α γ ≤ nodeNegLogLik K ΔN_self ΔN 1 μ α γ := by
  rw [mmPairwiseTruncNLL_def, nodeNegLogLik_def, one_mul, sum_hawkesIntensityPairwise_eq]
  refine add_le_add le_rfl (add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_))
  refine mul_le_mul_of_nonneg_left ?_ (hα j)
  have hsplit : Finset.range K = insert 0 (insert (K - 1) (Finset.Icc 1 (K - 2))) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
  have h0term : (ΔN 0 j : ℝ) * ∑ r ∈ Finset.range (K - 0), (γ j) ^ r = 0 := by simp [h0 j]
  have hK1term : (ΔN (K - 1) j : ℝ) * ∑ r ∈ Finset.range (K - (K - 1)), (γ j) ^ r =
      (ΔN (K - 1) j : ℝ) := by
    rw [show K - (K - 1) = 1 by omega, Finset.sum_range_one, pow_zero, mul_one]
  have hmid :
      (1 + γ j) * mmPairwiseTruncN K ΔN j ≤
        ∑ l ∈ Finset.Icc 1 (K - 2), (ΔN l j : ℝ) * ∑ r ∈ Finset.range (K - l), (γ j) ^ r := by
    rw [mmPairwiseTruncN_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hl_le : l ≤ K - 2 := (Finset.mem_Icc.1 hl).2
    rw [mul_comm (1 + γ j)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (ΔN l j) : (0 : ℝ) ≤ _)
    have h2 : 1 + γ j = ∑ r ∈ Finset.range 2, (γ j) ^ r := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    rw [h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun r _ _ ↦ pow_nonneg (hγ j) r)
  linarith [h0term, hK1term, hmid]

/-- Pairwise-decay second-order truncated MM surrogate (`eq:MMupper2`, with corrected `+` sign
on the Jensen sum and retained `α j * ΔN (K - 1) j` term). -/
noncomputable def mmPairwiseSurrogate {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μ μCur : ℝ) (α γ αCur γCur : Fin m → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, (ΔN_self k : ℝ) * jensenStepSurrogate ΔN k μ μCur α γ αCur γCur +
    ((K : ℝ) * μ + ∑ j : Fin m,
      (amgmDecayMajorizer (α j) (γ j) (αCur j) (γCur j) * mmPairwiseTruncN K ΔN j +
        α j * (ΔN (K - 1) j : ℝ)))

/-- Defining equation for `mmPairwiseSurrogate`. -/
theorem mmPairwiseSurrogate_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μ μCur : ℝ) (α γ αCur γCur : Fin m → ℝ) :
    mmPairwiseSurrogate K ΔN_self ΔN μ μCur α γ αCur γCur =
      ∑ k ∈ Finset.Icc 1 K, (ΔN_self k : ℝ) * jensenStepSurrogate ΔN k μ μCur α γ αCur γCur +
        ((K : ℝ) * μ + ∑ j : Fin m,
          (amgmDecayMajorizer (α j) (γ j) (αCur j) (γCur j) * mmPairwiseTruncN K ΔN j +
            α j * (ΔN (K - 1) j : ℝ))) :=
  rfl

/-- Majorization property: `mmPairwiseTruncNLL ≤ mmPairwiseSurrogate`. -/
theorem mmPairwiseSurrogate_majorizes {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) {μ μCur : ℝ} {α γ αCur γCur : Fin m → ℝ}
    (hμ : 0 < μ) (hμCur : 0 < μCur)
    (hα : ∀ j, 0 < α j) (hγ : ∀ j, 0 < γ j)
    (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j) :
    mmPairwiseTruncNLL K ΔN_self ΔN μ α γ ≤
      mmPairwiseSurrogate K ΔN_self ΔN μ μCur α γ αCur γCur := by
  rw [mmPairwiseTruncNLL_def, mmPairwiseSurrogate_def]
  refine add_le_add ?_ (add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_))
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hstep := neg_log_le_jensenStepSurrogate hμ hμCur hα hγ hαCur hγCur ΔN k
    have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (ΔN_self k))
    linarith
  · have hamgm := mul_one_add_le_amgmDecayMajorizer (α := α j) (γ := γ j)
      (hαCur j) (by linarith [hγCur j] : 0 < 1 + γCur j)
    have hmul := mul_le_mul_of_nonneg_right hamgm (mmPairwiseTruncN_nonneg K ΔN j)
    linarith

/-- Tightness of `mmPairwiseSurrogate` at the anchor point `(μCur, αCur, γCur)`. -/
theorem mmPairwiseSurrogate_self {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    {μCur : ℝ} {αCur γCur : Fin m → ℝ}
    (hμCur : 0 < μCur) (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 ≤ γCur j) :
    mmPairwiseSurrogate K ΔN_self ΔN μCur μCur αCur γCur αCur γCur =
      mmPairwiseTruncNLL K ΔN_self ΔN μCur αCur γCur := by
  rw [mmPairwiseSurrogate_def, mmPairwiseTruncNLL_def]
  congr 1
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [jensenStepSurrogate_self hμCur (fun j ↦ (hαCur j).le) hγCur ΔN k]
    ring
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1γ : 1 + γCur j ≠ 0 := by linarith [hγCur j]
    rw [amgmDecayMajorizer_self (hαCur j).ne' h1γ]
    ring

/-- Constant (in `(μ, α, γ)`) part of `jensenStepSurrogate`. -/
noncomputable def jensenStepPairwiseConst {m : ℕ} (ΔN : ℕ → Fin m → ℕ) (k : ℕ)
    (μCur : ℝ) (αCur γCur : Fin m → ℝ) : ℝ :=
  let lamCur := hawkesIntensityPairwise μCur αCur γCur ΔN k
  (-(μCur / lamCur) * Real.log (lamCur / μCur)) -
    ∑ l ∈ Finset.range k, ∑ j : Fin m,
      if ΔN l j = 0 then 0
      else (hawkesPhi αCur γCur ΔN k l j / lamCur) *
        Real.log ((lamCur / hawkesPhi αCur γCur ΔN k l j) * (ΔN l j : ℝ))

/-- Defining equation for `jensenStepPairwiseConst`. -/
theorem jensenStepPairwiseConst_def {m : ℕ} (ΔN : ℕ → Fin m → ℕ) (k : ℕ)
    (μCur : ℝ) (αCur γCur : Fin m → ℝ) :
    jensenStepPairwiseConst ΔN k μCur αCur γCur =
      -(μCur / hawkesIntensityPairwise μCur αCur γCur ΔN k) *
          Real.log (hawkesIntensityPairwise μCur αCur γCur ΔN k / μCur) -
        ∑ l ∈ Finset.range k, ∑ j : Fin m,
          if ΔN l j = 0 then 0
          else (hawkesPhi αCur γCur ΔN k l j /
            hawkesIntensityPairwise μCur αCur γCur ΔN k) *
            Real.log ((hawkesIntensityPairwise μCur αCur γCur ΔN k /
              hawkesPhi αCur γCur ΔN k l j) * (ΔN l j : ℝ)) :=
  rfl

/-- Full separation of `jensenStepSurrogate` into a `(μ, α, γ)`-independent constant and decoupled
logarithmic terms in `μ`, `α j`, and `γ j`. -/
theorem jensenStepSurrogate_pairwise_decomp {m : ℕ} {μ μCur : ℝ} {α γ αCur γCur : Fin m → ℝ}
    (hμ : 0 < μ) (hμCur : 0 < μCur)
    (hα : ∀ j, 0 < α j) (hγ : ∀ j, 0 < γ j)
    (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j)
    (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    let lamCur := hawkesIntensityPairwise μCur αCur γCur ΔN k
    jensenStepSurrogate ΔN k μ μCur α γ αCur γCur =
      jensenStepPairwiseConst ΔN k μCur αCur γCur -
        (μCur / lamCur) * Real.log μ -
        ∑ j : Fin m, (∑ l ∈ Finset.range k, hawkesPhi αCur γCur ΔN k l j / lamCur) *
          Real.log (α j) -
        ∑ j : Fin m, (∑ l ∈ Finset.range k,
          ((k - l - 1 : ℕ) : ℝ) * (hawkesPhi αCur γCur ΔN k l j / lamCur)) *
          Real.log (γ j) := by
  intro lamCur
  have hlamCur : 0 < lamCur :=
    hawkesIntensityPairwise_pos hμCur (fun j ↦ (hαCur j).le) (fun j ↦ (hγCur j).le) ΔN k
  rw [jensenStepSurrogate_def, jensenStepPairwiseConst_def,
    Real.log_mul (div_pos hlamCur hμCur).ne' hμ.ne']
  have hswap1 :
      ∑ j : Fin m, (∑ l ∈ Finset.range k, hawkesPhi αCur γCur ΔN k l j / lamCur) *
          Real.log (α j) =
        ∑ l ∈ Finset.range k, ∑ j : Fin m,
          (hawkesPhi αCur γCur ΔN k l j / lamCur) * Real.log (α j) := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  have hswap2 :
      ∑ j : Fin m, (∑ l ∈ Finset.range k,
            ((k - l - 1 : ℕ) : ℝ) * (hawkesPhi αCur γCur ΔN k l j / lamCur)) *
          Real.log (γ j) =
        ∑ l ∈ Finset.range k, ∑ j : Fin m,
          ((k - l - 1 : ℕ) : ℝ) * (hawkesPhi αCur γCur ΔN k l j / lamCur) * Real.log (γ j) := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  have hsum :
      ∑ l ∈ Finset.range k, ∑ j : Fin m,
        (if ΔN l j = 0 then 0
        else (hawkesPhi αCur γCur ΔN k l j / lamCur) *
          Real.log ((lamCur / hawkesPhi αCur γCur ΔN k l j) * hawkesPhi α γ ΔN k l j)) =
      (∑ l ∈ Finset.range k, ∑ j : Fin m,
        if ΔN l j = 0 then 0
        else (hawkesPhi αCur γCur ΔN k l j / lamCur) *
          Real.log ((lamCur / hawkesPhi αCur γCur ΔN k l j) * (ΔN l j : ℝ))) +
      (∑ l ∈ Finset.range k, ∑ j : Fin m,
        (hawkesPhi αCur γCur ΔN k l j / lamCur) * Real.log (α j)) +
      ∑ l ∈ Finset.range k, ∑ j : Fin m,
        ((k - l - 1 : ℕ) : ℝ) * (hawkesPhi αCur γCur ΔN k l j / lamCur) * Real.log (γ j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hN
    · simp [hawkesPhi_def, hN]
    · have hφCur : 0 < hawkesPhi αCur γCur ΔN k l j := hawkesPhi_pos hαCur hγCur hN k
      have hcast : (0 : ℝ) < (ΔN l j : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
      have hrem : 0 < (lamCur / hawkesPhi αCur γCur ΔN k l j) * (ΔN l j : ℝ) :=
        mul_pos (div_pos hlamCur hφCur) hcast
      have hmul :
          (lamCur / hawkesPhi αCur γCur ΔN k l j) * hawkesPhi α γ ΔN k l j =
          ((lamCur / hawkesPhi αCur γCur ΔN k l j) * (ΔN l j : ℝ)) *
            (α j * γ j ^ (k - l - 1)) := by
        simp_rw [hawkesPhi_def]
        ring
      rw [hmul, Real.log_mul hrem.ne' (mul_pos (hα j) (pow_pos (hγ j) _)).ne',
        Real.log_mul (hα j).ne' (pow_pos (hγ j) _).ne', Real.log_pow]
      ring
  rw [hswap1, hswap2, hsum]
  ring

/-! ### 3. Scalar quadratic-log minimization & closed-form MM updates (`eq:MMupdate_all`) -/

/-- Positivity of the quadratic-equation positive root `(-B + √(B^2 + 4AC)) / (2A)` for
`0 < A`, `0 ≤ B`, and `0 < C`. -/
theorem quad_linear_sub_mul_log_root_pos {A B C : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) :
    0 < (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := by
  have hsq : B < Real.sqrt (B ^ 2 + 4 * A * C) := by
    rw [Real.lt_sqrt hB]
    nlinarith
  exact div_pos (by linarith) (by positivity)

/-- The positive root `xStar = (-B + √(B^2 + 4AC)) / (2A)` satisfies
`A * xStar ^ 2 + B * xStar - C = 0`. -/
theorem quad_linear_sub_mul_log_root_eq {A B C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) :
    let xStar := (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)
    A * xStar ^ 2 + B * xStar - C = 0 := by
  intro xStar
  have hdisc : 0 ≤ B ^ 2 + 4 * A * C := by positivity
  have hsq : Real.sqrt (B ^ 2 + 4 * A * C) ^ 2 = B ^ 2 + 4 * A * C := Real.sq_sqrt hdisc
  have hexp :
      A * xStar ^ 2 + B * xStar - C =
        (Real.sqrt (B ^ 2 + 4 * A * C) ^ 2 - (B ^ 2 + 4 * A * C)) / (4 * A) := by
    dsimp [xStar]
    field_simp [hA.ne']
    ring
  rw [hexp, hsq, sub_self, zero_div]

private lemma quad_linear_sub_mul_log_sq_le {A B C x : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hC : 0 < C) (hx : 0 < x) :
    let xStar := (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)
    (1 / 2) * A * (x - xStar) ^ 2 ≤
      ((1 / 2) * A * x ^ 2 + B * x - C * Real.log x) -
        ((1 / 2) * A * xStar ^ 2 + B * xStar - C * Real.log xStar) := by
  intro xStar
  have hxStar : 0 < xStar := quad_linear_sub_mul_log_root_pos hA hB hC
  have hroot : A * xStar ^ 2 + B * xStar - C = 0 := quad_linear_sub_mul_log_root_eq hA hC.le
  have hlog : Real.log x - Real.log xStar ≤ x / xStar - 1 := by
    rw [← Real.log_div hx.ne' hxStar.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx hxStar)
  have hClog := mul_le_mul_of_nonneg_left hlog hC.le
  have hCeq : C = A * xStar ^ 2 + B * xStar := by linarith
  have hlin : C * (x / xStar - 1) = (A * xStar + B) * (x - xStar) := by
    nth_rw 1 [hCeq]; field_simp [hxStar.ne']
  have hquad :
      ((1 / 2) * A * x ^ 2 + B * x - ((1 / 2) * A * xStar ^ 2 + B * xStar)) -
        (A * xStar + B) * (x - xStar) = (1 / 2) * A * (x - xStar) ^ 2 := by ring
  linarith

/-- Global minimization of `(1/2) * A * x^2 + B * x - C * log x` on `(0, ∞)` at the positive
root `xStar = (-B + √(B^2 + 4AC)) / (2A)`. -/
theorem quad_linear_sub_mul_log_min {A B C x : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C)
    (hx : 0 < x) :
    let xStar := (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)
    (1 / 2) * A * xStar ^ 2 + B * xStar - C * Real.log xStar ≤
      (1 / 2) * A * x ^ 2 + B * x - C * Real.log x := by
  intro xStar
  have hsq_le := quad_linear_sub_mul_log_sq_le hA hB hC hx
  dsimp only at hsq_le
  have hsq : 0 ≤ (1 / 2) * A * (x - xStar) ^ 2 := by positivity
  linarith

/-- Uniqueness of the global minimizer of `(1/2) * A * x^2 + B * x - C * log x` on `(0, ∞)`. -/
theorem quad_linear_sub_mul_log_eq_iff {A B C x : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C)
    (hx : 0 < x) :
    let xStar := (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)
    (1 / 2) * A * x ^ 2 + B * x - C * Real.log x =
      (1 / 2) * A * xStar ^ 2 + B * xStar - C * Real.log xStar ↔ x = xStar := by
  intro xStar
  constructor
  · intro heq
    have hsq_le := quad_linear_sub_mul_log_sq_le hA hB hC hx
    dsimp only at hsq_le
    have hsq0 : (x - xStar) ^ 2 ≤ 0 := by nlinarith
    linarith [sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))]
  · rintro rfl; rfl

/-- Baseline numerator for the pairwise-decay MM update (`eq:MMupdate_all`). -/
noncomputable def mmPairwiseMuNum {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μCur : ℝ) (αCur γCur : Fin m → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    (μCur / hawkesIntensityPairwise μCur αCur γCur ΔN k) * (ΔN_self k : ℝ)

/-- Defining equation for `mmPairwiseMuNum`. -/
theorem mmPairwiseMuNum_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μCur : ℝ) (αCur γCur : Fin m → ℝ) :
    mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur =
      ∑ k ∈ Finset.Icc 1 K,
        (μCur / hawkesIntensityPairwise μCur αCur γCur ΔN k) * (ΔN_self k : ℝ) :=
  rfl

/-- Positivity of `mmPairwiseMuNum` when at least one `k ∈ Icc 1 K` has `0 < ΔN_self k`. -/
theorem mmPairwiseMuNum_pos_of_exists {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur γCur : Fin m → ℝ}
    (hμCur : 0 < μCur) (hαCur : ∀ j, 0 ≤ αCur j) (hγCur : ∀ j, 0 ≤ γCur j)
    (hSelf : ∃ k ∈ Finset.Icc 1 K, 0 < ΔN_self k) :
    0 < mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur := by
  obtain ⟨k₀, hk₀, hpos⟩ := hSelf
  have hnn : ∀ k ∈ Finset.Icc 1 K,
      0 ≤ (μCur / hawkesIntensityPairwise μCur αCur γCur ΔN k) * (ΔN_self k : ℝ) :=
    fun k _ ↦ mul_nonneg (div_nonneg hμCur.le
      (hawkesIntensityPairwise_pos hμCur hαCur hγCur ΔN k).le) (Nat.cast_nonneg _)
  have hterm :
      0 < (μCur / hawkesIntensityPairwise μCur αCur γCur ΔN k₀) * (ΔN_self k₀ : ℝ) :=
    mul_pos (div_pos hμCur (hawkesIntensityPairwise_pos hμCur hαCur hγCur ΔN k₀))
      (Nat.cast_pos.2 hpos)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum hnn hk₀)

/-- Pairwise-decay baseline MM update `μNext` (`eq:MMupdate_all`). -/
noncomputable def mmPairwiseMuUpdate {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μCur : ℝ) (αCur γCur : Fin m → ℝ) : ℝ :=
  (1 / (K : ℝ)) * mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur

/-- Defining equation for `mmPairwiseMuUpdate`. -/
theorem mmPairwiseMuUpdate_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μCur : ℝ) (αCur γCur : Fin m → ℝ) :
    mmPairwiseMuUpdate K ΔN_self ΔN μCur αCur γCur =
      (1 / (K : ℝ)) * mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur :=
  rfl

/-- Quadratic coefficient `A^j` in `eq:MMupdate3`. -/
noncomputable def mmPairwiseA {m : ℕ} (K : ℕ) (ΔN : ℕ → Fin m → ℕ)
    (αCur γCur : Fin m → ℝ) (j : Fin m) : ℝ :=
  mmPairwiseTruncN K ΔN j * ((1 + γCur j) / αCur j)

/-- Defining equation for `mmPairwiseA`. -/
theorem mmPairwiseA_def {m : ℕ} (K : ℕ) (ΔN : ℕ → Fin m → ℕ)
    (αCur γCur : Fin m → ℝ) (j : Fin m) :
    mmPairwiseA K ΔN αCur γCur j = mmPairwiseTruncN K ΔN j * ((1 + γCur j) / αCur j) :=
  rfl

/-- Linear coefficient `B^j` in `eq:MMupdate3`. -/
def mmPairwiseB {m : ℕ} (K : ℕ) (ΔN : ℕ → Fin m → ℕ) (j : Fin m) : ℝ :=
  (ΔN (K - 1) j : ℝ)

/-- Defining equation for `mmPairwiseB`. -/
theorem mmPairwiseB_def {m : ℕ} (K : ℕ) (ΔN : ℕ → Fin m → ℕ) (j : Fin m) :
    mmPairwiseB K ΔN j = (ΔN (K - 1) j : ℝ) :=
  rfl

/-- Logarithmic coefficient `C^j` in `eq:MMupdate3` (with upper limit `K`). -/
noncomputable def mmPairwiseC {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur γCur : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.range k,
    (hawkesPhi αCur γCur ΔN k l j / hawkesIntensityPairwise μCur αCur γCur ΔN k) *
      (ΔN_self k : ℝ)

/-- Defining equation for `mmPairwiseC`. -/
theorem mmPairwiseC_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur γCur : Fin m → ℝ) (j : Fin m) :
    mmPairwiseC K ΔN_self ΔN μCur αCur γCur j =
      ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.range k,
        (hawkesPhi αCur γCur ΔN k l j / hawkesIntensityPairwise μCur αCur γCur ΔN k) *
          (ΔN_self k : ℝ) :=
  rfl

/-- Quadratic coefficient `D^j` in `eq:MMupdate3`. -/
noncomputable def mmPairwiseD {m : ℕ} (K : ℕ) (ΔN : ℕ → Fin m → ℕ)
    (αCur γCur : Fin m → ℝ) (j : Fin m) : ℝ :=
  mmPairwiseTruncN K ΔN j * (αCur j / (1 + γCur j))

/-- Defining equation for `mmPairwiseD`. -/
theorem mmPairwiseD_def {m : ℕ} (K : ℕ) (ΔN : ℕ → Fin m → ℕ)
    (αCur γCur : Fin m → ℝ) (j : Fin m) :
    mmPairwiseD K ΔN αCur γCur j = mmPairwiseTruncN K ΔN j * (αCur j / (1 + γCur j)) :=
  rfl

/-- Logarithmic coefficient `E^j` in `eq:MMupdate3`. -/
noncomputable def mmPairwiseE {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur γCur : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.range k,
    ((k - l - 1 : ℕ) : ℝ) *
      (hawkesPhi αCur γCur ΔN k l j / hawkesIntensityPairwise μCur αCur γCur ΔN k) *
      (ΔN_self k : ℝ)

/-- Defining equation for `mmPairwiseE`. -/
theorem mmPairwiseE_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ) (ΔN : ℕ → Fin m → ℕ)
    (μCur : ℝ) (αCur γCur : Fin m → ℝ) (j : Fin m) :
    mmPairwiseE K ΔN_self ΔN μCur αCur γCur j =
      ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.range k,
        ((k - l - 1 : ℕ) : ℝ) *
          (hawkesPhi αCur γCur ΔN k l j / hawkesIntensityPairwise μCur αCur γCur ΔN k) *
          (ΔN_self k : ℝ) :=
  rfl

/-- Positivity of `mmPairwiseA` and `mmPairwiseD` from `0 < mmPairwiseTruncN`, `0 < αCur j`,
and `0 < 1 + γCur j`. -/
theorem mmPairwiseA_pos {m : ℕ} {K : ℕ} {ΔN : ℕ → Fin m → ℕ} {αCur γCur : Fin m → ℝ} {j : Fin m}
    (hT : 0 < mmPairwiseTruncN K ΔN j) (hα : 0 < αCur j) (hγ : 0 < 1 + γCur j) :
    0 < mmPairwiseA K ΔN αCur γCur j :=
  mul_pos hT (div_pos hγ hα)

/-- Positivity of `mmPairwiseD`. -/
theorem mmPairwiseD_pos {m : ℕ} {K : ℕ} {ΔN : ℕ → Fin m → ℕ} {αCur γCur : Fin m → ℝ} {j : Fin m}
    (hT : 0 < mmPairwiseTruncN K ΔN j) (hα : 0 < αCur j) (hγ : 0 < 1 + γCur j) :
    0 < mmPairwiseD K ΔN αCur γCur j :=
  mul_pos hT (div_pos hα hγ)

/-- Nonnegativity of `mmPairwiseB`. -/
theorem mmPairwiseB_nonneg {m : ℕ} (K : ℕ) (ΔN : ℕ → Fin m → ℕ) (j : Fin m) :
    0 ≤ mmPairwiseB K ΔN j :=
  Nat.cast_nonneg _

private lemma sum_weighted_phi_pos {m K : ℕ} {ΔN_self : ℕ → ℕ} {ΔN : ℕ → Fin m → ℕ}
    {μCur : ℝ} {αCur γCur : Fin m → ℝ} {j : Fin m} {w : ℕ → ℕ → ℝ}
    (hμCur : 0 < μCur) (hαCur : ∀ i, 0 < αCur i) (hγCur : ∀ i, 0 < γCur i)
    (hw_nn : ∀ k l, 0 ≤ w k l)
    {k₀ l₀ : ℕ} (hk₀ : k₀ ∈ Finset.Icc 1 K) (hl₀ : l₀ ∈ Finset.range k₀)
    (hw₀ : 0 < w k₀ l₀) (hSk : 0 < ΔN_self k₀) (hNl : 0 < ΔN l₀ j) :
    0 < ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.range k,
      w k l * (hawkesPhi αCur γCur ΔN k l j /
        hawkesIntensityPairwise μCur αCur γCur ΔN k) * (ΔN_self k : ℝ) := by
  have hnn : ∀ k ∈ Finset.Icc 1 K, ∀ l ∈ Finset.range k, 0 ≤ w k l *
      (hawkesPhi αCur γCur ΔN k l j / hawkesIntensityPairwise μCur αCur γCur ΔN k) *
      (ΔN_self k : ℝ) := fun k _ l _ ↦
    mul_nonneg (mul_nonneg (hw_nn k l) (div_nonneg
      (hawkesPhi_nonneg (fun i ↦ (hαCur i).le) (fun i ↦ (hγCur i).le) ΔN k l j)
      (hawkesIntensityPairwise_pos hμCur (fun i ↦ (hαCur i).le) (fun i ↦ (hγCur i).le)
        ΔN k).le)) (Nat.cast_nonneg _)
  have hterm : 0 < w k₀ l₀ * (hawkesPhi αCur γCur ΔN k₀ l₀ j /
      hawkesIntensityPairwise μCur αCur γCur ΔN k₀) * (ΔN_self k₀ : ℝ) :=
    mul_pos (mul_pos hw₀ (div_pos (hawkesPhi_pos hαCur hγCur hNl.ne' k₀)
      (hawkesIntensityPairwise_pos hμCur (fun i ↦ (hαCur i).le) (fun i ↦ (hγCur i).le)
        ΔN k₀))) (Nat.cast_pos.2 hSk)
  exact lt_of_lt_of_le (lt_of_lt_of_le hterm (Finset.single_le_sum (hnn k₀ hk₀) hl₀))
    (Finset.single_le_sum (fun k hk ↦ Finset.sum_nonneg (hnn k hk)) hk₀)

/-- Positivity of `mmPairwiseC` when some `k ∈ Icc 1 K` and `l < k` satisfy `0 < ΔN_self k` and
`0 < ΔN l j`. -/
theorem mmPairwiseC_pos_of_exists {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ} {ΔN : ℕ → Fin m → ℕ}
    {μCur : ℝ} {αCur γCur : Fin m → ℝ} {j : Fin m}
    (hμCur : 0 < μCur) (hαCur : ∀ i, 0 < αCur i) (hγCur : ∀ i, 0 < γCur i)
    (hCross : ∃ k ∈ Finset.Icc 1 K, ∃ l ∈ Finset.range k, 0 < ΔN_self k ∧ 0 < ΔN l j) :
    0 < mmPairwiseC K ΔN_self ΔN μCur αCur γCur j := by
  obtain ⟨k₀, hk₀, l₀, hl₀, hSk, hNl⟩ := hCross
  simpa only [mmPairwiseC_def, one_mul] using
    sum_weighted_phi_pos (w := fun _ _ ↦ 1) hμCur hαCur hγCur (fun _ _ ↦ zero_le_one)
      hk₀ hl₀ zero_lt_one hSk hNl

/-- Positivity of `mmPairwiseE` when some `k ∈ Icc 1 K` and `l < k` satisfy `l + 1 < k`,
`0 < ΔN_self k`, and `0 < ΔN l j`. -/
theorem mmPairwiseE_pos_of_exists {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ} {ΔN : ℕ → Fin m → ℕ}
    {μCur : ℝ} {αCur γCur : Fin m → ℝ} {j : Fin m}
    (hμCur : 0 < μCur) (hαCur : ∀ i, 0 < αCur i) (hγCur : ∀ i, 0 < γCur i)
    (hCross : ∃ k ∈ Finset.Icc 1 K, ∃ l ∈ Finset.range k,
      l + 1 < k ∧ 0 < ΔN_self k ∧ 0 < ΔN l j) :
    0 < mmPairwiseE K ΔN_self ΔN μCur αCur γCur j := by
  obtain ⟨k₀, hk₀, l₀, hl₀, hgap, hSk, hNl⟩ := hCross
  rw [mmPairwiseE_def]
  exact sum_weighted_phi_pos hμCur hαCur hγCur (fun _ _ ↦ Nat.cast_nonneg _)
    hk₀ hl₀ (Nat.cast_pos.2 (by omega)) hSk hNl

/-- Pairwise-decay excitation weight MM update `(α j)Next` (`eq:MMupdate_all`, with corrected
parentheses around `-B + √(...)`). -/
noncomputable def mmPairwiseAlphaUpdate {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μCur : ℝ) (αCur γCur : Fin m → ℝ) (j : Fin m) : ℝ :=
  let A := mmPairwiseA K ΔN αCur γCur j
  let B := mmPairwiseB K ΔN j
  let C := mmPairwiseC K ΔN_self ΔN μCur αCur γCur j
  (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)

/-- Defining equation for `mmPairwiseAlphaUpdate`. -/
theorem mmPairwiseAlphaUpdate_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μCur : ℝ) (αCur γCur : Fin m → ℝ) (j : Fin m) :
    mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur j =
      (-mmPairwiseB K ΔN j + Real.sqrt (mmPairwiseB K ΔN j ^ 2 +
        4 * mmPairwiseA K ΔN αCur γCur j *
          mmPairwiseC K ΔN_self ΔN μCur αCur γCur j)) /
        (2 * mmPairwiseA K ΔN αCur γCur j) :=
  rfl

/-- Pairwise-decay rate MM update `(γ j)Next` (`eq:MMupdate_all`, with corrected parentheses
around `-D + √(...)`). -/
noncomputable def mmPairwiseGammaUpdate {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μCur : ℝ) (αCur γCur : Fin m → ℝ) (j : Fin m) : ℝ :=
  let D := mmPairwiseD K ΔN αCur γCur j
  let E := mmPairwiseE K ΔN_self ΔN μCur αCur γCur j
  (-D + Real.sqrt (D ^ 2 + 4 * D * E)) / (2 * D)

/-- Defining equation for `mmPairwiseGammaUpdate`. -/
theorem mmPairwiseGammaUpdate_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μCur : ℝ) (αCur γCur : Fin m → ℝ) (j : Fin m) :
    mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur j =
      (-mmPairwiseD K ΔN αCur γCur j + Real.sqrt (mmPairwiseD K ΔN αCur γCur j ^ 2 +
        4 * mmPairwiseD K ΔN αCur γCur j *
          mmPairwiseE K ΔN_self ΔN μCur αCur γCur j)) /
        (2 * mmPairwiseD K ΔN αCur γCur j) :=
  rfl

/-- Constant (in `(μ, α, γ)`) part of `mmPairwiseSurrogate`. -/
noncomputable def mmPairwiseSurrogateConst {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μCur : ℝ) (αCur γCur : Fin m → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, (ΔN_self k : ℝ) * jensenStepPairwiseConst ΔN k μCur αCur γCur

/-- Defining equation for `mmPairwiseSurrogateConst`. -/
theorem mmPairwiseSurrogateConst_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μCur : ℝ) (αCur γCur : Fin m → ℝ) :
    mmPairwiseSurrogateConst K ΔN_self ΔN μCur αCur γCur =
      ∑ k ∈ Finset.Icc 1 K, (ΔN_self k : ℝ) * jensenStepPairwiseConst ΔN k μCur αCur γCur :=
  rfl

/-- Full decoupled decomposition of `mmPairwiseSurrogate` into a constant plus independent scalar
objectives for `μ`, each `α j`, and each `γ j`. -/
theorem mmPairwiseSurrogate_decomp {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) {μ μCur : ℝ} {α γ αCur γCur : Fin m → ℝ}
    (hμ : 0 < μ) (hμCur : 0 < μCur)
    (hα : ∀ j, 0 < α j) (hγ : ∀ j, 0 < γ j)
    (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j) :
    mmPairwiseSurrogate K ΔN_self ΔN μ μCur α γ αCur γCur =
      mmPairwiseSurrogateConst K ΔN_self ΔN μCur αCur γCur +
        ((K : ℝ) * μ - mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur * Real.log μ) +
        ∑ j : Fin m, ((1 / 2) * mmPairwiseA K ΔN αCur γCur j * (α j) ^ 2 +
          mmPairwiseB K ΔN j * α j -
          mmPairwiseC K ΔN_self ΔN μCur αCur γCur j * Real.log (α j)) +
        ∑ j : Fin m, ((1 / 2) * mmPairwiseD K ΔN αCur γCur j * (1 + γ j) ^ 2 -
          mmPairwiseE K ΔN_self ΔN μCur αCur γCur j * Real.log (γ j)) := by
  have hstep : ∀ k ∈ Finset.Icc 1 K,
      (ΔN_self k : ℝ) * jensenStepSurrogate ΔN k μ μCur α γ αCur γCur =
      (ΔN_self k : ℝ) * jensenStepPairwiseConst ΔN k μCur αCur γCur -
        (μCur / hawkesIntensityPairwise μCur αCur γCur ΔN k) * (ΔN_self k : ℝ) * Real.log μ -
        ∑ j : Fin m, (∑ l ∈ Finset.range k,
          (hawkesPhi αCur γCur ΔN k l j / hawkesIntensityPairwise μCur αCur γCur ΔN k) *
            (ΔN_self k : ℝ)) * Real.log (α j) -
        ∑ j : Fin m, (∑ l ∈ Finset.range k, ((k - l - 1 : ℕ) : ℝ) *
          (hawkesPhi αCur γCur ΔN k l j / hawkesIntensityPairwise μCur αCur γCur ΔN k) *
            (ΔN_self k : ℝ)) * Real.log (γ j) := by
    intro k _
    rw [jensenStepSurrogate_pairwise_decomp hμ hμCur hα hγ hαCur hγCur ΔN k,
      mul_sub, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      · congr 1; ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc]; simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hsum1 :
      ∑ k ∈ Finset.Icc 1 K, (ΔN_self k : ℝ) * jensenStepSurrogate ΔN k μ μCur α γ αCur γCur =
        mmPairwiseSurrogateConst K ΔN_self ΔN μCur αCur γCur -
          mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur * Real.log μ -
          ∑ j : Fin m, mmPairwiseC K ΔN_self ΔN μCur αCur γCur j * Real.log (α j) -
          ∑ j : Fin m, mmPairwiseE K ΔN_self ΔN μCur αCur γCur j * Real.log (γ j) := by
    rw [Finset.sum_congr rfl hstep]
    simp_rw [Finset.sum_sub_distrib]
    rw [mmPairwiseSurrogateConst_def, mmPairwiseMuNum_def, Finset.sum_mul]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mmPairwiseC_def, Finset.sum_mul]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mmPairwiseE_def, Finset.sum_mul]
  have hsum2 :
      ∑ j : Fin m, (amgmDecayMajorizer (α j) (γ j) (αCur j) (γCur j) *
          mmPairwiseTruncN K ΔN j + α j * (ΔN (K - 1) j : ℝ)) =
        ∑ j : Fin m, ((1 / 2) * mmPairwiseA K ΔN αCur γCur j * (α j) ^ 2 +
            mmPairwiseB K ΔN j * α j) +
          ∑ j : Fin m, (1 / 2) * mmPairwiseD K ΔN αCur γCur j * (1 + γ j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [amgmDecayMajorizer_def, mmPairwiseA_def, mmPairwiseB_def, mmPairwiseD_def]
    field_simp [(hαCur j).ne', (by linarith [hγCur j] : 1 + γCur j ≠ 0)]
    ring
  rw [mmPairwiseSurrogate_def, hsum1, hsum2]
  simp only [Finset.sum_sub_distrib]
  ring

/-- Global optimality of `mmPairwiseAlphaUpdate` with respect to `α` over `{α | ∀ j, 0 < α j}`
for fixed positive `μ` and `γ`. -/
theorem mmPairwiseAlphaUpdate_isMinOn {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μ μCur : ℝ} {γ αCur γCur : Fin m → ℝ}
    (hμ : 0 < μ) (hμCur : 0 < μCur)
    (hγ : ∀ j, 0 < γ j) (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j)
    (hT : ∀ j, 0 < mmPairwiseTruncN K ΔN j)
    (hC : ∀ j, 0 < mmPairwiseC K ΔN_self ΔN μCur αCur γCur j) :
    IsMinOn
      (fun α : Fin m → ℝ ↦ mmPairwiseSurrogate K ΔN_self ΔN μ μCur α γ αCur γCur)
      {α : Fin m → ℝ | ∀ j, 0 < α j}
      (mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur) := by
  rw [isMinOn_iff]
  intro α hα
  have hA : ∀ j, 0 < mmPairwiseA K ΔN αCur γCur j :=
    fun j ↦ mmPairwiseA_pos (hT j) (hαCur j) (by linarith [hγCur j])
  have hαNext : ∀ j, 0 < mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur j :=
    fun j ↦ quad_linear_sub_mul_log_root_pos (hA j) (mmPairwiseB_nonneg K ΔN j) (hC j)
  change mmPairwiseSurrogate K ΔN_self ΔN μ μCur
      (mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur) γ αCur γCur ≤
    mmPairwiseSurrogate K ΔN_self ΔN μ μCur α γ αCur γCur
  rw [mmPairwiseSurrogate_decomp K ΔN_self ΔN hμ hμCur hαNext hγ hαCur hγCur,
    mmPairwiseSurrogate_decomp K ΔN_self ΔN hμ hμCur hα hγ hαCur hγCur]
  refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)) le_rfl
  exact quad_linear_sub_mul_log_min (hA j) (mmPairwiseB_nonneg K ΔN j) (hC j) (hα j)

private lemma mmPairwiseAlphaUpdate_term_le {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur γCur : Fin m → ℝ}
    (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j)
    (hT : ∀ j, 0 < mmPairwiseTruncN K ΔN j)
    (hC : ∀ j, 0 < mmPairwiseC K ΔN_self ΔN μCur αCur γCur j)
    {α : Fin m → ℝ} (hα : ∀ j, 0 < α j) (j : Fin m) :
    (1 / 2) * mmPairwiseA K ΔN αCur γCur j *
        (mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur j) ^ 2 +
        mmPairwiseB K ΔN j * mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur j -
        mmPairwiseC K ΔN_self ΔN μCur αCur γCur j *
          Real.log (mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur j) ≤
      (1 / 2) * mmPairwiseA K ΔN αCur γCur j * (α j) ^ 2 +
        mmPairwiseB K ΔN j * α j -
        mmPairwiseC K ΔN_self ΔN μCur αCur γCur j * Real.log (α j) := by
  have hA : 0 < mmPairwiseA K ΔN αCur γCur j :=
    mmPairwiseA_pos (hT j) (hαCur j) (by linarith [hγCur j])
  have hmin := quad_linear_sub_mul_log_min hA (mmPairwiseB_nonneg K ΔN j) (hC j) (hα j)
  dsimp only at hmin
  rwa [mmPairwiseAlphaUpdate_def]

private lemma mmPairwiseGammaUpdate_term_le {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur γCur : Fin m → ℝ}
    (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j)
    (hT : ∀ j, 0 < mmPairwiseTruncN K ΔN j)
    (hE : ∀ j, 0 < mmPairwiseE K ΔN_self ΔN μCur αCur γCur j)
    {γ : Fin m → ℝ} (hγ : ∀ j, 0 < γ j) (j : Fin m) :
    (1 / 2) * mmPairwiseD K ΔN αCur γCur j *
        (1 + mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur j) ^ 2 -
        mmPairwiseE K ΔN_self ΔN μCur αCur γCur j *
          Real.log (mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur j) ≤
      (1 / 2) * mmPairwiseD K ΔN αCur γCur j * (1 + γ j) ^ 2 -
        mmPairwiseE K ΔN_self ΔN μCur αCur γCur j * Real.log (γ j) := by
  have hD : 0 < mmPairwiseD K ΔN αCur γCur j :=
    mmPairwiseD_pos (hT j) (hαCur j) (by linarith [hγCur j])
  have hmin := quad_linear_sub_mul_log_min hD hD.le (hE j) (hγ j)
  dsimp only at hmin
  rw [mmPairwiseGammaUpdate_def]
  linarith

/-- Global optimality of `mmPairwiseGammaUpdate` with respect to `γ` over `{γ | ∀ j, 0 < γ j}`
for fixed positive `μ` and `α`. -/
theorem mmPairwiseGammaUpdate_isMinOn {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μ μCur : ℝ} {α αCur γCur : Fin m → ℝ}
    (hμ : 0 < μ) (hμCur : 0 < μCur)
    (hα : ∀ j, 0 < α j) (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j)
    (hT : ∀ j, 0 < mmPairwiseTruncN K ΔN j)
    (hE : ∀ j, 0 < mmPairwiseE K ΔN_self ΔN μCur αCur γCur j) :
    IsMinOn
      (fun γ : Fin m → ℝ ↦ mmPairwiseSurrogate K ΔN_self ΔN μ μCur α γ αCur γCur)
      {γ : Fin m → ℝ | ∀ j, 0 < γ j}
      (mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur) := by
  rw [isMinOn_iff]
  intro γ hγ
  have hD : ∀ j, 0 < mmPairwiseD K ΔN αCur γCur j :=
    fun j ↦ mmPairwiseD_pos (hT j) (hαCur j) (by linarith [hγCur j])
  have hγNext : ∀ j, 0 < mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur j :=
    fun j ↦ quad_linear_sub_mul_log_root_pos (hD j) (hD j).le (hE j)
  change mmPairwiseSurrogate K ΔN_self ΔN μ μCur α
      (mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur) αCur γCur ≤
    mmPairwiseSurrogate K ΔN_self ΔN μ μCur α γ αCur γCur
  rw [mmPairwiseSurrogate_decomp K ΔN_self ΔN hμ hμCur hα hγNext hαCur hγCur,
    mmPairwiseSurrogate_decomp K ΔN_self ΔN hμ hμCur hα hγ hαCur hγCur]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦
    mmPairwiseGammaUpdate_term_le hαCur hγCur hT hE hγ j)

/-- Positive parameter domain `{ (μ, α, γ) | 0 < μ ∧ (∀ j, 0 < α j) ∧ (∀ j, 0 < γ j) }`. -/
def posPairwiseParams (m : ℕ) : Set (ℝ × (Fin m → ℝ) × (Fin m → ℝ)) :=
  {p | 0 < p.1 ∧ (∀ j, 0 < p.2.1 j) ∧ (∀ j, 0 < p.2.2 j)}

/-- Defining equation for `posPairwiseParams`. -/
theorem posPairwiseParams_def (m : ℕ) :
    posPairwiseParams m =
      {p : ℝ × (Fin m → ℝ) × (Fin m → ℝ) |
        0 < p.1 ∧ (∀ j, 0 < p.2.1 j) ∧ (∀ j, 0 < p.2.2 j)} :=
  rfl

/-- Membership characterization for `posPairwiseParams`. -/
theorem mem_posPairwiseParams_iff {m : ℕ} (p : ℝ × (Fin m → ℝ) × (Fin m → ℝ)) :
    p ∈ posPairwiseParams m ↔ 0 < p.1 ∧ (∀ j, 0 < p.2.1 j) ∧ (∀ j, 0 < p.2.2 j) :=
  Iff.rfl

private lemma mmPairwise_joint_pos {m K : ℕ} {ΔN_self : ℕ → ℕ} {ΔN : ℕ → Fin m → ℕ}
    {μCur : ℝ} {αCur γCur : Fin m → ℝ}
    (hK : 0 < K) (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j)
    (hMuNum : 0 < mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur)
    (hT : ∀ j, 0 < mmPairwiseTruncN K ΔN j)
    (hC : ∀ j, 0 < mmPairwiseC K ΔN_self ΔN μCur αCur γCur j)
    (hE : ∀ j, 0 < mmPairwiseE K ΔN_self ΔN μCur αCur γCur j) :
    (0 : ℝ) < (K : ℝ) ∧
      (∀ j, 0 < mmPairwiseA K ΔN αCur γCur j) ∧
      (∀ j, 0 < mmPairwiseD K ΔN αCur γCur j) ∧
      (mmPairwiseMuUpdate K ΔN_self ΔN μCur αCur γCur =
        mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur / (K : ℝ)) ∧
      0 < mmPairwiseMuUpdate K ΔN_self ΔN μCur αCur γCur ∧
      (∀ j, 0 < mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur j) ∧
      (∀ j, 0 < mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur j) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have hA : ∀ j, 0 < mmPairwiseA K ΔN αCur γCur j :=
    fun j ↦ mmPairwiseA_pos (hT j) (hαCur j) (by linarith [hγCur j])
  have hD : ∀ j, 0 < mmPairwiseD K ΔN αCur γCur j :=
    fun j ↦ mmPairwiseD_pos (hT j) (hαCur j) (by linarith [hγCur j])
  have hμeq : mmPairwiseMuUpdate K ΔN_self ΔN μCur αCur γCur =
      mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur / (K : ℝ) := by
    rw [mmPairwiseMuUpdate_def]; ring
  exact ⟨hKpos, hA, hD, hμeq, hμeq ▸ div_pos hMuNum hKpos,
    fun j ↦ quad_linear_sub_mul_log_root_pos (hA j) (mmPairwiseB_nonneg K ΔN j) (hC j),
    fun j ↦ quad_linear_sub_mul_log_root_pos (hD j) (hD j).le (hE j)⟩

private lemma eq_of_sum_eq_of_le {m : ℕ} {f g : Fin m → ℝ}
    (hle : ∀ i, g i ≤ f i) (hsum : ∑ i : Fin m, f i = ∑ i : Fin m, g i) (j : Fin m) :
    f j = g j := by
  have hdiff0 : ∑ i : Fin m, (f i - g i) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  exact sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.2 (hle i)).1
    hdiff0 j (Finset.mem_univ j))

/-- Joint global optimality of `(mmPairwiseMuUpdate, mmPairwiseAlphaUpdate, mmPairwiseGammaUpdate)`
over `posPairwiseParams m`. -/
theorem mmPairwiseJointUpdate_isMinOn {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur γCur : Fin m → ℝ}
    (hK : 0 < K) (hμCur : 0 < μCur) (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j)
    (hMuNum : 0 < mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur)
    (hT : ∀ j, 0 < mmPairwiseTruncN K ΔN j)
    (hC : ∀ j, 0 < mmPairwiseC K ΔN_self ΔN μCur αCur γCur j)
    (hE : ∀ j, 0 < mmPairwiseE K ΔN_self ΔN μCur αCur γCur j) :
    IsMinOn
      (fun p : ℝ × (Fin m → ℝ) × (Fin m → ℝ) ↦
        mmPairwiseSurrogate K ΔN_self ΔN p.1 μCur p.2.1 p.2.2 αCur γCur)
      (posPairwiseParams m)
      (mmPairwiseMuUpdate K ΔN_self ΔN μCur αCur γCur,
        mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur,
        mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur) := by
  rw [isMinOn_iff]
  rintro p ⟨hμ, hα, hγ⟩
  obtain ⟨hKpos, _, _, hμNext_eq, hμNext, hαNext, hγNext⟩ :=
    mmPairwise_joint_pos hK hαCur hγCur hMuNum hT hC hE
  change mmPairwiseSurrogate K ΔN_self ΔN
      (mmPairwiseMuUpdate K ΔN_self ΔN μCur αCur γCur) μCur
      (mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur)
      (mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur) αCur γCur ≤
    mmPairwiseSurrogate K ΔN_self ΔN p.1 μCur p.2.1 p.2.2 αCur γCur
  rw [mmPairwiseSurrogate_decomp K ΔN_self ΔN hμNext hμCur hαNext hγNext hαCur hγCur,
    mmPairwiseSurrogate_decomp K ΔN_self ΔN hμ hμCur hα hγ hαCur hγCur, hμNext_eq]
  have h1 := linear_sub_mul_log_min hKpos hMuNum hμ
  have h2 := Finset.sum_le_sum fun (j : Fin m) (_ : j ∈ Finset.univ) ↦
    mmPairwiseAlphaUpdate_term_le hαCur hγCur hT hC hα j
  have h3 := Finset.sum_le_sum fun (j : Fin m) (_ : j ∈ Finset.univ) ↦
    mmPairwiseGammaUpdate_term_le hαCur hγCur hT hE hγ j
  linarith

/-- Uniqueness of the joint minimizer of `mmPairwiseSurrogate` over `posPairwiseParams m`. -/
theorem mmPairwiseJointUpdate_unique {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur γCur : Fin m → ℝ}
    (hK : 0 < K) (hμCur : 0 < μCur) (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j)
    (hMuNum : 0 < mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur)
    (hT : ∀ j, 0 < mmPairwiseTruncN K ΔN j)
    (hC : ∀ j, 0 < mmPairwiseC K ΔN_self ΔN μCur αCur γCur j)
    (hE : ∀ j, 0 < mmPairwiseE K ΔN_self ΔN μCur αCur γCur j)
    {p : ℝ × (Fin m → ℝ) × (Fin m → ℝ)} (hp : p ∈ posPairwiseParams m)
    (hle :
      mmPairwiseSurrogate K ΔN_self ΔN p.1 μCur p.2.1 p.2.2 αCur γCur ≤
      mmPairwiseSurrogate K ΔN_self ΔN
        (mmPairwiseMuUpdate K ΔN_self ΔN μCur αCur γCur) μCur
        (mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur)
        (mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur) αCur γCur) :
    p = (mmPairwiseMuUpdate K ΔN_self ΔN μCur αCur γCur,
      mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur,
      mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur) := by
  rcases hp with ⟨hμ, hα, hγ⟩
  obtain ⟨hKpos, hA, hD, hμNext_eq, hμNext, hαNext, hγNext⟩ :=
    mmPairwise_joint_pos hK hαCur hγCur hMuNum hT hC hE
  rw [mmPairwiseSurrogate_decomp K ΔN_self ΔN hμ hμCur hα hγ hαCur hγCur,
    mmPairwiseSurrogate_decomp K ΔN_self ΔN hμNext hμCur hαNext hγNext hαCur hγCur,
    hμNext_eq] at hle
  have h1 := linear_sub_mul_log_min hKpos hMuNum hμ
  have h2_each := fun j ↦ mmPairwiseAlphaUpdate_term_le hαCur hγCur hT hC hα j
  have h3_each := fun j ↦ mmPairwiseGammaUpdate_term_le hαCur hγCur hT hE hγ j
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h2_each j
  have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h3_each j
  have hp1 : p.1 = mmPairwiseMuUpdate K ΔN_self ΔN μCur αCur γCur := by
    rw [hμNext_eq]; exact (linear_sub_mul_log_eq_iff hKpos hMuNum hμ).1 (by linarith)
  have hp21 : p.2.1 = mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur := by
    ext j
    have hj := eq_of_sum_eq_of_le h2_each (by linarith) j
    rw [mmPairwiseAlphaUpdate_def] at hj
    exact (quad_linear_sub_mul_log_eq_iff (hA j) (mmPairwiseB_nonneg K ΔN j) (hC j) (hα j)).1 hj
  have hp22 : p.2.2 = mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur := by
    ext j
    have hj := eq_of_sum_eq_of_le h3_each (by linarith) j
    set D := mmPairwiseD K ΔN αCur γCur j
    set E := mmPairwiseE K ΔN_self ΔN μCur αCur γCur j
    set xStar := (-D + Real.sqrt (D ^ 2 + 4 * D * E)) / (2 * D)
    have hγeq : mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur j = xStar :=
      mmPairwiseGammaUpdate_def K ΔN_self ΔN μCur αCur γCur j
    rw [hγeq] at hj
    have hqeq : (1 / 2) * D * (p.2.2 j) ^ 2 + D * p.2.2 j - E * Real.log (p.2.2 j) =
        (1 / 2) * D * xStar ^ 2 + D * xStar - E * Real.log xStar := by linarith
    have hres := (quad_linear_sub_mul_log_eq_iff (hD j) (hD j).le (hE j) (hγ j)).1 hqeq
    rwa [mmPairwiseGammaUpdate_def]
  exact Prod.ext hp1 (Prod.ext hp21 hp22)

private lemma mmPairwise_surrogate_chain {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur γCur : Fin m → ℝ}
    (hK : 0 < K) (hμCur : 0 < μCur) (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j)
    (hMuNum : 0 < mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur)
    (hT : ∀ j, 0 < mmPairwiseTruncN K ΔN j)
    (hC : ∀ j, 0 < mmPairwiseC K ΔN_self ΔN μCur αCur γCur j)
    (hE : ∀ j, 0 < mmPairwiseE K ΔN_self ΔN μCur αCur γCur j) :
    let μNext := mmPairwiseMuUpdate K ΔN_self ΔN μCur αCur γCur
    let αNext := mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur
    let γNext := mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur
    mmPairwiseTruncNLL K ΔN_self ΔN μNext αNext γNext ≤
      mmPairwiseSurrogate K ΔN_self ΔN μNext μCur αNext γNext αCur γCur ∧
    mmPairwiseSurrogate K ΔN_self ΔN μNext μCur αNext γNext αCur γCur ≤
      mmPairwiseSurrogate K ΔN_self ΔN μCur μCur αCur γCur αCur γCur ∧
    mmPairwiseSurrogate K ΔN_self ΔN μCur μCur αCur γCur αCur γCur =
      mmPairwiseTruncNLL K ΔN_self ΔN μCur αCur γCur := by
  obtain ⟨_, _, _, _, hμNext, hαNext, hγNext⟩ :=
    mmPairwise_joint_pos hK hαCur hγCur hMuNum hT hC hE
  exact ⟨mmPairwiseSurrogate_majorizes K ΔN_self ΔN hμNext hμCur hαNext hγNext hαCur hγCur,
    mmPairwiseJointUpdate_isMinOn hK hμCur hαCur hγCur hMuNum hT hC hE
      (show (μCur, αCur, γCur) ∈ posPairwiseParams m from ⟨hμCur, hαCur, hγCur⟩),
    mmPairwiseSurrogate_self K ΔN_self ΔN hμCur hαCur (fun j ↦ (hγCur j).le)⟩

/-- Joint monotone MM descent of the truncated negative log-likelihood `mmPairwiseTruncNLL`
under `(mmPairwiseMuUpdate, mmPairwiseAlphaUpdate, mmPairwiseGammaUpdate)`. -/
theorem mmPairwise_descent_trunc {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur γCur : Fin m → ℝ}
    (hK : 0 < K) (hμCur : 0 < μCur) (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j)
    (hMuNum : 0 < mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur)
    (hT : ∀ j, 0 < mmPairwiseTruncN K ΔN j)
    (hC : ∀ j, 0 < mmPairwiseC K ΔN_self ΔN μCur αCur γCur j)
    (hE : ∀ j, 0 < mmPairwiseE K ΔN_self ΔN μCur αCur γCur j) :
    mmPairwiseTruncNLL K ΔN_self ΔN
        (mmPairwiseMuUpdate K ΔN_self ΔN μCur αCur γCur)
        (mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur)
        (mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur) ≤
      mmPairwiseTruncNLL K ΔN_self ΔN μCur αCur γCur := by
  obtain ⟨h1, h2, h3⟩ := mmPairwise_surrogate_chain hK hμCur hαCur hγCur hMuNum hT hC hE
  exact le_trans h1 (le_trans h2 h3.le)

/-- Strict MM descent of `mmPairwiseTruncNLL` whenever the pairwise-decay update moves the
parameter triple `(μCur, αCur, γCur)`. -/
theorem mmPairwise_strict_descent_trunc {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μCur : ℝ} {αCur γCur : Fin m → ℝ}
    (hK : 0 < K) (hμCur : 0 < μCur) (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j)
    (hMuNum : 0 < mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur)
    (hT : ∀ j, 0 < mmPairwiseTruncN K ΔN j)
    (hC : ∀ j, 0 < mmPairwiseC K ΔN_self ΔN μCur αCur γCur j)
    (hE : ∀ j, 0 < mmPairwiseE K ΔN_self ΔN μCur αCur γCur j)
    (hne : (μCur, αCur, γCur) ≠
      (mmPairwiseMuUpdate K ΔN_self ΔN μCur αCur γCur,
        mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur,
        mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur)) :
    mmPairwiseTruncNLL K ΔN_self ΔN
        (mmPairwiseMuUpdate K ΔN_self ΔN μCur αCur γCur)
        (mmPairwiseAlphaUpdate K ΔN_self ΔN μCur αCur γCur)
        (mmPairwiseGammaUpdate K ΔN_self ΔN μCur αCur γCur) <
      mmPairwiseTruncNLL K ΔN_self ΔN μCur αCur γCur := by
  obtain ⟨h1, h2, h3⟩ := mmPairwise_surrogate_chain hK hμCur hαCur hγCur hMuNum hT hC hE
  have h2lt := lt_of_le_of_ne h2 fun heq ↦
    hne (mmPairwiseJointUpdate_unique hK hμCur hαCur hγCur hMuNum hT hC hE
      ⟨hμCur, hαCur, hγCur⟩ heq.symm.le)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_eq h2lt h3)

/-! ### 4. Beta(`c, d`)-regularized `γ^j` update (repaired `eq:order4`) -/

/-- Beta(`c, d`)-regularized 1D surrogate objective for a decay parameter `x ∈ (0, 1)`. -/
noncomputable def betaRegGammaObj (D E c d x : ℝ) : ℝ :=
  (1 / 2) * D * (1 + x) ^ 2 - E * Real.log x - (c - 1) * Real.log x -
    (d - 1) * Real.log (1 - x)

/-- Defining equation for `betaRegGammaObj`. -/
theorem betaRegGammaObj_def (D E c d x : ℝ) :
    betaRegGammaObj D E c d x =
      (1 / 2) * D * (1 + x) ^ 2 - E * Real.log x - (c - 1) * Real.log x -
        (d - 1) * Real.log (1 - x) :=
  rfl

/-- Repaired first-order optimality cubic polynomial for `betaRegGammaObj`:
`-D * x^3 + (D + E + c + d - 2) * x - (E + c - 1)`. -/
def betaRegCubic (D E c d x : ℝ) : ℝ :=
  -D * x ^ 3 + (D + E + c + d - 2) * x - (E + c - 1)

/-- Defining equation for `betaRegCubic`. -/
theorem betaRegCubic_def (D E c d x : ℝ) :
    betaRegCubic D E c d x = -D * x ^ 3 + (D + E + c + d - 2) * x - (E + c - 1) :=
  rfl

/-- `HasDerivAt` formula for `betaRegGammaObj` on `Set.Ioo 0 1`. -/
theorem hasDerivAt_betaRegGammaObj {D E c d x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (betaRegGammaObj D E c d) (betaRegCubic D E c d x / (x * (1 - x))) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.2 hx.2.ne'
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2) * D * (1 + y) ^ 2) (D * (1 + x)) x := by
    convert (((hasDerivAt_id' x).const_add 1).pow 2).const_mul ((1 / 2) * D) using 1; ring
  have h2 : HasDerivAt (fun y : ℝ ↦ E * Real.log y) (E / x) x := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx0).const_mul E
  have h3 : HasDerivAt (fun y : ℝ ↦ (c - 1) * Real.log y) ((c - 1) / x) x := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx0).const_mul (c - 1)
  have h4 : HasDerivAt (fun y : ℝ ↦ (d - 1) * Real.log (1 - y)) (-(d - 1) / (1 - x)) x := by
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((1 - x)⁻¹ * -1) x :=
      (Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id' x).const_sub 1)
    convert hlog.const_mul (d - 1) using 1
    rw [div_eq_mul_inv]; ring
  have hcomb := ((h1.sub h2).sub h3).sub h4
  change HasDerivAt (betaRegGammaObj D E c d) _ x at hcomb
  convert hcomb using 1
  rw [betaRegCubic_def]; field_simp [hx0, hx1]; ring

/-- Derivative formula `deriv (betaRegGammaObj D E c d) x = betaRegCubic D E c d x / (x * (1 - x))`
for `x ∈ Set.Ioo 0 1`. -/
theorem deriv_betaRegGammaObj {D E c d x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    deriv (betaRegGammaObj D E c d) x = betaRegCubic D E c d x / (x * (1 - x)) :=
  (hasDerivAt_betaRegGammaObj hx).deriv

/-- Equivalence `deriv (betaRegGammaObj D E c d) x = 0 ↔ betaRegCubic D E c d x = 0` on
`Set.Ioo 0 1`. -/
theorem deriv_betaRegGammaObj_eq_zero_iff {D E c d x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    deriv (betaRegGammaObj D E c d) x = 0 ↔ betaRegCubic D E c d x = 0 := by
  rw [deriv_betaRegGammaObj hx]
  have hden : x * (1 - x) ≠ 0 := mul_ne_zero hx.1.ne' (sub_ne_zero.2 hx.2.ne')
  exact div_eq_zero_iff.trans (or_iff_left hden)

/-- Strict convexity of `betaRegGammaObj D E c d` on `Set.Ioo 0 1` when `0 < D`, `0 ≤ E`,
`1 < c`, and `1 < d`. -/
theorem betaRegGammaObj_strictConvexOn {D E c d : ℝ}
    (hD : 0 < D) (hE : 0 ≤ E) (hc : 1 < c) (hd : 1 < d) :
    StrictConvexOn ℝ (Set.Ioo 0 1) (betaRegGammaObj D E c d) := by
  have hlog : ContinuousOn Real.log (Set.Ioo 0 1) :=
    Real.continuousOn_log.mono fun x (hx : x ∈ Set.Ioo 0 1) ↦ hx.1.ne'
  have hlog1 : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Set.Ioo 0 1) :=
    Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
      fun x (hx : x ∈ Set.Ioo 0 1) ↦ sub_ne_zero.2 hx.2.ne'
  have hcont : ContinuousOn (betaRegGammaObj D E c d) (Set.Ioo 0 1) :=
    (((((continuous_const.add continuous_id).pow 2).const_mul ((1 / 2) * D)).continuousOn
      |>.sub (continuousOn_const.mul hlog))
      |>.sub (continuousOn_const.mul hlog))
      |>.sub (continuousOn_const.mul hlog1)
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1) hcont ?_
  rw [isOpen_Ioo.interior_eq]
  intro x hx y hy hxy
  rw [deriv_betaRegGammaObj hx, deriv_betaRegGammaObj hy]
  have hrew : ∀ z ∈ Set.Ioo 0 1, betaRegCubic D E c d z / (z * (1 - z)) =
      D * (1 + z) - (E + c - 1) / z + (d - 1) / (1 - z) := fun z hz ↦ by
    rw [betaRegCubic_def]; field_simp [hz.1.ne', sub_ne_zero.2 hz.2.ne']; ring
  rw [hrew x hx, hrew y hy]
  have h1 : D * (1 + x) < D * (1 + y) := mul_lt_mul_of_pos_left (by linarith) hD
  have h2 : (E + c - 1) / y < (E + c - 1) / x :=
    div_lt_div_of_pos_left (by linarith) hx.1 hxy
  have h3 : (d - 1) / (1 - x) < (d - 1) / (1 - y) :=
    div_lt_div_of_pos_left (by linarith) (sub_pos.2 hy.2) (by linarith)
  linarith

private lemma betaRegCubic_exists_mem_Ioo {D E c d : ℝ}
    (hE : 0 ≤ E) (hc : 1 < c) (hd : 1 < d) :
    ∃ xStar ∈ Set.Ioo (0 : ℝ) 1, betaRegCubic D E c d xStar = 0 := by
  have hcont : ContinuousOn (betaRegCubic D E c d) (Set.Icc 0 1) := by
    have hfun : betaRegCubic D E c d =
        fun x ↦ (-D) * x ^ 3 + (D + E + c + d - 2) * x - (E + c - 1) := by
      ext x; rw [betaRegCubic_def]
    rw [hfun]
    exact (((continuous_const.mul (continuous_pow 3)).add
      (continuous_const.mul continuous_id)).sub continuous_const).continuousOn
  have h0 : betaRegCubic D E c d 0 = -(E + c - 1) := by rw [betaRegCubic_def]; ring
  have h1 : betaRegCubic D E c d 1 = d - 1 := by rw [betaRegCubic_def]; ring
  refine intermediate_value_Ioo zero_le_one hcont ?_
  rw [h0, h1]
  exact ⟨by linarith, by linarith⟩

/-- On `Set.Ioo 0 1`, `x` is a global minimizer of `betaRegGammaObj D E c d` if and only if
`betaRegCubic D E c d x = 0` (when `0 < D`, `0 ≤ E`, `1 < c`, and `1 < d`). -/
theorem isMinOn_betaRegGammaObj_iff_cubic_eq_zero {D E c d x : ℝ}
    (hD : 0 < D) (hE : 0 ≤ E) (hc : 1 < c) (hd : 1 < d) (hx : x ∈ Set.Ioo 0 1) :
    IsMinOn (betaRegGammaObj D E c d) (Set.Ioo 0 1) x ↔ betaRegCubic D E c d x = 0 := by
  have hmin_of_root : ∀ xStar ∈ Set.Ioo 0 1, betaRegCubic D E c d xStar = 0 →
      IsMinOn (betaRegGammaObj D E c d) (Set.Ioo 0 1) xStar := by
    intro xStar hxStar hroot
    rw [isMinOn_iff]
    intro y hy
    have hxStar0 : 0 < xStar := hxStar.1
    have hxStar1 : 0 < 1 - xStar := sub_pos.2 hxStar.2
    have hmul1 : (E + c - 1) * (Real.log y - Real.log xStar) ≤
        (E + c - 1) * (y / xStar - 1) := mul_le_mul_of_nonneg_left (by
      rw [← Real.log_div hy.1.ne' hxStar0.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hy.1 hxStar0)) (by linarith)
    have hmul2 : (d - 1) * (Real.log (1 - y) - Real.log (1 - xStar)) ≤
        (d - 1) * ((1 - y) / (1 - xStar) - 1) := mul_le_mul_of_nonneg_left (by
      rw [← Real.log_div (sub_pos.2 hy.2).ne' hxStar1.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (sub_pos.2 hy.2) hxStar1)) (by linarith)
    have hbal : D * (1 + xStar) - (E + c - 1) / xStar + (d - 1) / (1 - xStar) = 0 := by
      have hid : D * (1 + xStar) - (E + c - 1) / xStar + (d - 1) / (1 - xStar) =
          betaRegCubic D E c d xStar / (xStar * (1 - xStar)) := by
        rw [betaRegCubic_def]; field_simp [hxStar0.ne', hxStar1.ne']; ring
      rw [hid, hroot, zero_div]
    have hid1 : (E + c - 1) * (y / xStar - 1) = ((E + c - 1) / xStar) * (y - xStar) := by
      field_simp [hxStar0.ne']
    have hid2 : (d - 1) * ((1 - y) / (1 - xStar) - 1) = -((d - 1) / (1 - xStar)) * (y - xStar) := by
      field_simp [hxStar1.ne']; ring
    have hdiff :
        betaRegGammaObj D E c d y - betaRegGammaObj D E c d xStar =
          (1 / 2) * D * (y - xStar) ^ 2 + D * (1 + xStar) * (y - xStar) -
            (E + c - 1) * (Real.log y - Real.log xStar) -
            (d - 1) * (Real.log (1 - y) - Real.log (1 - xStar)) := by
      rw [betaRegGammaObj_def, betaRegGammaObj_def]; ring
    have hcomb :
        (1 / 2) * D * (y - xStar) ^ 2 +
          (D * (1 + xStar) - (E + c - 1) / xStar + (d - 1) / (1 - xStar)) * (y - xStar) ≤
        betaRegGammaObj D E c d y - betaRegGammaObj D E c d xStar := by linarith
    rw [hbal, zero_mul, add_zero] at hcomb
    have hsq : 0 ≤ (1 / 2) * D * (y - xStar) ^ 2 := by positivity
    linarith
  constructor
  · intro hmin
    obtain ⟨xStar, hxStar, hroot⟩ := betaRegCubic_exists_mem_Ioo (D := D) hE hc hd
    have hminStar := hmin_of_root xStar hxStar hroot
    have heq : x = xStar :=
      (betaRegGammaObj_strictConvexOn hD hE hc hd).eq_of_isMinOn hmin hminStar hx hxStar
    rwa [heq]
  · exact hmin_of_root x hx

/-- Existence and uniqueness of the Beta-regularized `γ` minimizer `xStar ∈ (0, 1)` satisfying
`betaRegCubic D E c d xStar = 0`. -/
theorem exists_unique_isMinOn_betaRegGammaObj {D E c d : ℝ}
    (hD : 0 < D) (hE : 0 ≤ E) (hc : 1 < c) (hd : 1 < d) :
    ∃! xStar, xStar ∈ Set.Ioo 0 1 ∧
      IsMinOn (betaRegGammaObj D E c d) (Set.Ioo 0 1) xStar ∧
      betaRegCubic D E c d xStar = 0 := by
  obtain ⟨xStar, hxStar, hroot⟩ := betaRegCubic_exists_mem_Ioo (D := D) hE hc hd
  have hmin := (isMinOn_betaRegGammaObj_iff_cubic_eq_zero hD hE hc hd hxStar).2 hroot
  refine ⟨xStar, ⟨hxStar, hmin, hroot⟩, ?_⟩
  rintro y ⟨hy, hmin_y, _⟩
  exact (betaRegGammaObj_strictConvexOn hD hE hc hd).eq_of_isMinOn hmin_y hmin hy hxStar

/-- Gamma(`a, b`)- and Beta(`c, d`)-regularized pairwise-decay MM surrogate (`dt = 1`). -/
noncomputable def mmPairwiseBetaRegSurrogate {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μ μCur : ℝ) (α γ αCur γCur : Fin m → ℝ)
    (a b c d : ℝ) : ℝ :=
  mmPairwiseSurrogate K ΔN_self ΔN μ μCur α γ αCur γCur -
    (a - 1) * Real.log μ + b * μ -
    ∑ j : Fin m, ((c - 1) * Real.log (γ j) + (d - 1) * Real.log (1 - γ j))

/-- Defining equation for `mmPairwiseBetaRegSurrogate`. -/
theorem mmPairwiseBetaRegSurrogate_def {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) (μ μCur : ℝ) (α γ αCur γCur : Fin m → ℝ)
    (a b c d : ℝ) :
    mmPairwiseBetaRegSurrogate K ΔN_self ΔN μ μCur α γ αCur γCur a b c d =
      mmPairwiseSurrogate K ΔN_self ΔN μ μCur α γ αCur γCur -
        (a - 1) * Real.log μ + b * μ -
        ∑ j : Fin m, ((c - 1) * Real.log (γ j) + (d - 1) * Real.log (1 - γ j)) :=
  rfl

/-- Separation of the `γ`-dependent part of `mmPairwiseBetaRegSurrogate` into
`∑ j, betaRegGammaObj (D j) (E j) c d (γ j)`. -/
theorem mmPairwiseBetaRegSurrogate_decomp {m : ℕ} (K : ℕ) (ΔN_self : ℕ → ℕ)
    (ΔN : ℕ → Fin m → ℕ) {μ μCur : ℝ} {α γ αCur γCur : Fin m → ℝ} {a b c d : ℝ}
    (hμ : 0 < μ) (hμCur : 0 < μCur)
    (hα : ∀ j, 0 < α j) (hγ : ∀ j, γ j ∈ Set.Ioo 0 1)
    (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j) :
    mmPairwiseBetaRegSurrogate K ΔN_self ΔN μ μCur α γ αCur γCur a b c d =
      mmPairwiseSurrogateConst K ΔN_self ΔN μCur αCur γCur +
        (((K : ℝ) + b) * μ - (mmPairwiseMuNum K ΔN_self ΔN μCur αCur γCur + a - 1) * Real.log μ) +
        ∑ j : Fin m, ((1 / 2) * mmPairwiseA K ΔN αCur γCur j * (α j) ^ 2 +
          mmPairwiseB K ΔN j * α j -
          mmPairwiseC K ΔN_self ΔN μCur αCur γCur j * Real.log (α j)) +
        ∑ j : Fin m, betaRegGammaObj
          (mmPairwiseD K ΔN αCur γCur j)
          (mmPairwiseE K ΔN_self ΔN μCur αCur γCur j) c d (γ j) := by
  rw [mmPairwiseBetaRegSurrogate_def,
    mmPairwiseSurrogate_decomp K ΔN_self ΔN hμ hμCur hα (fun j ↦ (hγ j).1) hαCur hγCur]
  have hbeta :
      (∑ j : Fin m, ((1 / 2) * mmPairwiseD K ΔN αCur γCur j * (1 + γ j) ^ 2 -
          mmPairwiseE K ΔN_self ΔN μCur αCur γCur j * Real.log (γ j))) -
        ∑ j : Fin m, ((c - 1) * Real.log (γ j) + (d - 1) * Real.log (1 - γ j)) =
      ∑ j : Fin m, betaRegGammaObj
        (mmPairwiseD K ΔN αCur γCur j)
        (mmPairwiseE K ΔN_self ΔN μCur αCur γCur j) c d (γ j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [betaRegGammaObj_def]; ring
  linarith [hbeta]

/-- Existence and uniqueness of the coordinate-wise optimal Beta(`c, d`)-regularized `γ` update
for `mmPairwiseBetaRegSurrogate` on `{γ | ∀ j, γ j ∈ Set.Ioo 0 1}`. -/
theorem mmPairwiseBetaRegUpdate_isMinOn {m : ℕ} {K : ℕ} {ΔN_self : ℕ → ℕ}
    {ΔN : ℕ → Fin m → ℕ} {μ μCur : ℝ} {α αCur γCur : Fin m → ℝ} {a b c d : ℝ}
    (hμ : 0 < μ) (hμCur : 0 < μCur)
    (hα : ∀ j, 0 < α j) (hαCur : ∀ j, 0 < αCur j) (hγCur : ∀ j, 0 < γCur j)
    (hT : ∀ j, 0 < mmPairwiseTruncN K ΔN j)
    (hc : 1 < c) (hd : 1 < d) :
    ∃ γNext : Fin m → ℝ,
      (∀ j, γNext j ∈ Set.Ioo 0 1 ∧
        betaRegCubic (mmPairwiseD K ΔN αCur γCur j)
          (mmPairwiseE K ΔN_self ΔN μCur αCur γCur j) c d (γNext j) = 0) ∧
      IsMinOn
        (fun γ : Fin m → ℝ ↦
          mmPairwiseBetaRegSurrogate K ΔN_self ΔN μ μCur α γ αCur γCur a b c d)
        {γ : Fin m → ℝ | ∀ j, γ j ∈ Set.Ioo 0 1}
        γNext := by
  have hD : ∀ j, 0 < mmPairwiseD K ΔN αCur γCur j :=
    fun j ↦ mmPairwiseD_pos (hT j) (hαCur j) (by linarith [hγCur j])
  have hE : ∀ j, 0 ≤ mmPairwiseE K ΔN_self ΔN μCur αCur γCur j := fun j ↦
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg
        (hawkesPhi_nonneg (fun i ↦ (hαCur i).le) (fun i ↦ (hγCur i).le) ΔN k l j)
        (hawkesIntensityPairwise_pos hμCur (fun i ↦ (hαCur i).le)
          (fun i ↦ (hγCur i).le) ΔN k).le)) (Nat.cast_nonneg _)
  have hex : ∀ j : Fin m, ∃ xStar, xStar ∈ Set.Ioo 0 1 ∧
      IsMinOn (betaRegGammaObj (mmPairwiseD K ΔN αCur γCur j)
        (mmPairwiseE K ΔN_self ΔN μCur αCur γCur j) c d) (Set.Ioo 0 1) xStar ∧
      betaRegCubic (mmPairwiseD K ΔN αCur γCur j)
        (mmPairwiseE K ΔN_self ΔN μCur αCur γCur j) c d xStar = 0 := fun j ↦
    let ⟨xStar, hxStar, _⟩ := exists_unique_isMinOn_betaRegGammaObj (hD j) (hE j) hc hd
    ⟨xStar, hxStar⟩
  classical
  choose γNext hγNext using hex
  refine ⟨γNext, fun j ↦ ⟨(hγNext j).1, (hγNext j).2.2⟩, ?_⟩
  rw [isMinOn_iff]
  intro γ hγ
  change mmPairwiseBetaRegSurrogate K ΔN_self ΔN μ μCur α γNext αCur γCur a b c d ≤
    mmPairwiseBetaRegSurrogate K ΔN_self ΔN μ μCur α γ αCur γCur a b c d
  rw [mmPairwiseBetaRegSurrogate_decomp K ΔN_self ΔN hμ hμCur hα (fun j ↦ (hγNext j).1)
      hαCur hγCur,
    mmPairwiseBetaRegSurrogate_decomp K ΔN_self ΔN hμ hμCur hα hγ hαCur hγCur]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ (hγNext j).2.1 (hγ j))

/-! ### 5. Concrete `m = 2, K = 3` non-vacuity witness -/

/-- Heterogeneous anchor pairwise decay rates `(1/2, 1/3)` for the `m = 2, K = 3` witness. -/
noncomputable def witnessGammaCur : Fin 2 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 3

/-- Evaluation of `witnessGammaCur` at `0`. -/
theorem witnessGammaCur_zero : witnessGammaCur 0 = 1 / 2 := rfl

/-- Evaluation of `witnessGammaCur` at `1`. -/
theorem witnessGammaCur_one : witnessGammaCur 1 = 1 / 3 := rfl

/-- Vector form of `witnessGammaCur`. -/
theorem witnessGammaCur_def : witnessGammaCur = ![1 / 2, 1 / 3] := by
  ext j; fin_cases j <;> rfl

private lemma witness_alphaCur_pos : ∀ j : Fin 2, 0 < witnessAlphaCur j := by
  intro j; fin_cases j <;> norm_num [witnessAlphaCur_zero, witnessAlphaCur_one]

private lemma witness_gammaCur_pos : ∀ j : Fin 2, 0 < witnessGammaCur j := by
  intro j; fin_cases j <;> norm_num [witnessGammaCur_zero, witnessGammaCur_one]

private lemma witness_counts1_pos : ∀ j : Fin 2, 0 < witnessCounts 1 j := by
  intro j; fin_cases j <;> simp [witnessCounts_one_zero, witnessCounts_one_one]

private lemma witness_truncN_pos : ∀ j : Fin 2, 0 < mmPairwiseTruncN 3 witnessCounts j :=
  fun j ↦ mmPairwiseTruncN_pos_of_exists ⟨1, by simp, witness_counts1_pos j⟩

private lemma witness_muNum_pos :
    0 < mmPairwiseMuNum 3 witnessSelf witnessCounts 1 witnessAlphaCur witnessGammaCur :=
  mmPairwiseMuNum_pos_of_exists one_pos (fun j ↦ (witness_alphaCur_pos j).le)
    (fun j ↦ (witness_gammaCur_pos j).le) ⟨1, by simp, by simp [witnessSelf_one]⟩

private lemma witness_C_pos :
    ∀ j : Fin 2,
      0 < mmPairwiseC 3 witnessSelf witnessCounts 1 witnessAlphaCur witnessGammaCur j :=
  fun j ↦ mmPairwiseC_pos_of_exists one_pos witness_alphaCur_pos witness_gammaCur_pos
    ⟨3, by simp, 1, by simp, by simp [witnessSelf_three], witness_counts1_pos j⟩

private lemma witness_E_pos :
    ∀ j : Fin 2,
      0 < mmPairwiseE 3 witnessSelf witnessCounts 1 witnessAlphaCur witnessGammaCur j :=
  fun j ↦ mmPairwiseE_pos_of_exists one_pos witness_alphaCur_pos witness_gammaCur_pos
    ⟨3, by simp, 1, by simp, by omega, by simp [witnessSelf_three], witness_counts1_pos j⟩

/-- Non-vacuity witness for `mul_one_add_le_amgmDecayMajorizer` at `(α, γ) = (3/5, 2/5)` and
anchor `(αCur, γCur) = (1/2, 1/3)`. -/
theorem witness_amgm_le :
    (1 + (2 / 5 : ℝ)) * (3 / 5) ≤ amgmDecayMajorizer (3 / 5) (2 / 5) (1 / 2) (1 / 3) :=
  mul_one_add_le_amgmDecayMajorizer (by norm_num) (by norm_num)

/-- Non-vacuity witness for `mmPairwiseAlphaUpdate_isMinOn` on the `m = 2, K = 3` trajectory. -/
theorem witness_mmPairwiseAlphaUpdate_isMinOn :
    IsMinOn
      (fun α : Fin 2 → ℝ ↦
        mmPairwiseSurrogate 3 witnessSelf witnessCounts 1 1 α witnessGammaCur
          witnessAlphaCur witnessGammaCur)
      {α : Fin 2 → ℝ | ∀ j, 0 < α j}
      (mmPairwiseAlphaUpdate 3 witnessSelf witnessCounts 1 witnessAlphaCur witnessGammaCur) :=
  mmPairwiseAlphaUpdate_isMinOn one_pos one_pos witness_gammaCur_pos
    witness_alphaCur_pos witness_gammaCur_pos witness_truncN_pos witness_C_pos

/-- Non-vacuity witness for `mmPairwiseGammaUpdate_isMinOn` on the `m = 2, K = 3` trajectory. -/
theorem witness_mmPairwiseGammaUpdate_isMinOn :
    IsMinOn
      (fun γ : Fin 2 → ℝ ↦
        mmPairwiseSurrogate 3 witnessSelf witnessCounts 1 1 witnessAlphaCur γ
          witnessAlphaCur witnessGammaCur)
      {γ : Fin 2 → ℝ | ∀ j, 0 < γ j}
      (mmPairwiseGammaUpdate 3 witnessSelf witnessCounts 1 witnessAlphaCur witnessGammaCur) :=
  mmPairwiseGammaUpdate_isMinOn one_pos one_pos witness_alphaCur_pos
    witness_alphaCur_pos witness_gammaCur_pos witness_truncN_pos witness_E_pos

/-- Non-vacuity witness establishing strict descent of `mmPairwiseTruncNLL` under the joint
pairwise-decay MM update on the `m = 2, K = 3` trajectory. -/
theorem witness_mmPairwise_strict_descent :
    mmPairwiseTruncNLL 3 witnessSelf witnessCounts
        (mmPairwiseMuUpdate 3 witnessSelf witnessCounts 1 witnessAlphaCur witnessGammaCur)
        (mmPairwiseAlphaUpdate 3 witnessSelf witnessCounts 1 witnessAlphaCur witnessGammaCur)
        (mmPairwiseGammaUpdate 3 witnessSelf witnessCounts 1 witnessAlphaCur witnessGammaCur) <
      mmPairwiseTruncNLL 3 witnessSelf witnessCounts 1 witnessAlphaCur witnessGammaCur := by
  have hlam :
      hawkesIntensityPairwise 1 witnessAlphaCur witnessGammaCur witnessCounts 1 = 1 ∧
      hawkesIntensityPairwise 1 witnessAlphaCur witnessGammaCur witnessCounts 2 = 2 ∧
      hawkesIntensityPairwise 1 witnessAlphaCur witnessGammaCur witnessCounts 3 = 23 / 12 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [hawkesIntensityPairwise_def, Finset.sum_range_succ, Fin.sum_univ_two,
        hawkesPhi_def, witnessCounts_zero, witnessCounts_one_zero, witnessCounts_one_one,
        witnessCounts_two_zero, witnessCounts_two_one, witnessAlphaCur_zero, witnessAlphaCur_one,
        witnessGammaCur_zero, witnessGammaCur_one] <;>
      norm_num
  have hmu :
      mmPairwiseMuUpdate 3 witnessSelf witnessCounts 1 witnessAlphaCur witnessGammaCur =
        39 / 46 := by
    have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [mmPairwiseMuUpdate_def, mmPairwiseMuNum_def, hIcc3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [hlam.1, hlam.2.1, hlam.2.2, witnessSelf_one, witnessSelf_two, witnessSelf_three]
    norm_num
  have hne : ((1 : ℝ), witnessAlphaCur, witnessGammaCur) ≠
      (mmPairwiseMuUpdate 3 witnessSelf witnessCounts 1 witnessAlphaCur witnessGammaCur,
        mmPairwiseAlphaUpdate 3 witnessSelf witnessCounts 1 witnessAlphaCur witnessGammaCur,
        mmPairwiseGammaUpdate 3 witnessSelf witnessCounts 1 witnessAlphaCur witnessGammaCur) := by
    intro h; have h1 := congrArg Prod.fst h; rw [hmu] at h1; norm_num at h1
  exact mmPairwise_strict_descent_trunc (by omega) one_pos witness_alphaCur_pos
    witness_gammaCur_pos witness_muNum_pos witness_truncN_pos witness_C_pos witness_E_pos hne

/-- Non-vacuity witness for `exists_unique_isMinOn_betaRegGammaObj` at `D = 1, E = 1, c = 2,
d = 2` (cubic `-x^3 + 4x - 2 = 0` on `(0, 1)`). -/
theorem witness_betaRegGammaObj_exists_unique :
    ∃! xStar, xStar ∈ Set.Ioo 0 1 ∧
      IsMinOn (betaRegGammaObj 1 1 2 2) (Set.Ioo 0 1) xStar ∧
      betaRegCubic 1 1 2 2 xStar = 0 :=
  exists_unique_isMinOn_betaRegGammaObj one_pos zero_le_one (by norm_num) (by norm_num)

end

end Papers.arxiv_2504_20758
