module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko, Angelia Nedić, "Fast
   Distributed Nash Equilibrium Seeking in Monotone Games", arXiv:2507.11703,
   https://arxiv.org/abs/2507.11703. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11703.Algorithm
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FinCases

/-!
# Restricted Strongly Monotone Convergence of the Accelerated Direct Method

This module formalizes Section 4.2 and Appendix B of Tatiana Tatarenko and Angelia Nedić,
*"Fast Distributed Nash Equilibrium Seeking in Monotone Games"* (`arXiv:2507.11703`,
`automatica.tex`), establishing geometric convergence of Algorithm 1 in games with globally
Lipschitz and restricted strongly monotone pseudo-gradients, under standard Lean axioms.

## Main declarations

- **Restricted strongly monotone three-point inequality**: `lem_3point_str_mon`.
- **Constant step-size and extrapolation parameters**: `rsmG1`, `rsmG2`, `rsmG3`, `rsmG4`,
  `rsmAlpha`, `rsmEta`, `rsmEps`, `rsmLam`, together with `_def` equalities and Appendix B
  algebraic estimates (`rsmAlpha_pos`, `rsmAlpha_lt_rsmG2`, `rsmAlpha_lt_rsmG3`,
  `four_mul_sq_mul_rsmAlpha_sq_lt_one`, `rsmEta_pos`, `rsmEta_lt_half`,
  `rsmEta_mul_one_sub_rsmEta`, `rsmEta_lt_bound`, `rsmEps_pos`, `rsm_a1_div_b1_eq`,
  `rsm_a1_div_b1_le_a2_div_b2`, `rsm_b2_le_b1`, `rsm_eighth_le_a2`, `rsm_tail_le_sixteenth`).
- **Geometric convergence and explicit rate bounds**: `th_main_str` and `cor_results_str_mon`.
- **Spectral and domain counterexamples**: `erratum1_th_main_str_false` and
  `erratum3_th_main_str_false`.

## Source correspondence

Anchored to `automatica.tex` (lines 817–971 and 1030–1098):

- `\label{lem:3point_str_mon}` and `\label{eq:3point_str_mon}`: `lem_3point_str_mon`.
- `\label{th:main_str}`, `\label{eq:g}`, and `\label{app2}`: `rsmG1`, `rsmG2`, `rsmG3`, `rsmG4`,
  `rsmAlpha`, `rsmEta`, `rsmEps`, `rsmLam`, and `th_main_str`.
- `\label{cor:results_str_mon}`: `cor_results_str_mon`.

## Mathematical remarks

Theorem 2 (`th_main_str`) and Corollary 2 (`cor_results_str_mon`) require both a strict spectral
contraction `σ < 1` and global coordinatewise Lipschitz continuity (`IsGlobalLipschitzGame`), and
take `hxStar : IsNashEquilibrium Ω J xStar` directly without requiring `IsBoundedGame Ω`
(matching the remark after Theorem 2). Under Assumption 4 alone without `σ < 1`, the anti-diagonal
mixing matrix on `K₂` has `σ = 1`, forcing `rsmG1 = 0`, `rsmAlpha = 0`, `rsmEps = 0`, and
non-convergent period-2 iterates (`erratum1_th_main_str_false`). Likewise, replacing
`IsGlobalLipschitzGame` with the local condition `IsLipschitzGame Ω` allows mixed iterates `W * X^k`
to evaluate `partialDeriv J` outside `Ω`, violating the bound of Theorem 2 already at `k = 1`
(`erratum3_th_main_str_false`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_11703

/-! ### 1. Three-Point Descent Lemma for Restricted Strongly Monotone Games -/

section RestrictedThreePoint

private lemma inner_augPseudoGradient_nonneg_of_mem {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} (hconv : IsConvexGame Ω J)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsNashEquilibrium Ω J xStar)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z ∈ augActionSet Ω) :
    0 ≤ inner ℝ (augPseudoGradient J (consensusLift xStar)) (Z - consensusLift xStar) := by
  have hvi := (isNashEquilibrium_iff_isVariationalInequalitySol hconv xStar).mp hxStar
  rw [inner_augPseudoGradient_consensusLift_sub_eq]
  refine hvi.inner_nonneg fun i ↦ ?_
  simpa only [mem_jointSet_iff, diagVec_apply] using hZ i

private lemma inner_augPseudoGradient_star_strongly_monotone_bound {n : ℕ} (hn : 0 < n)
    {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ} {μ : ℝ}
    (hconv : IsConvexGame Ω J) (hlip : IsGlobalLipschitzGame J L_own L_other) (hμ : 0 < μ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsNashEquilibrium Ω J xStar)
    (hstar : GameTheory.IsStarStronglyMonotoneAt Set.univ μ 1 xStar (pseudoGradient J))
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z ∈ augActionSet Ω) :
    (μ / (2 * n)) * ‖consensusMat Z - consensusLift xStar‖ ^ 2 -
        (lipConst L_own L_other + 2 * n * lipConst L_own L_other ^ 2 / μ) *
          ‖disagreementMat Z‖ ^ 2 ≤
      inner ℝ (augPseudoGradient J Z) (Z - consensusLift xStar) := by
  have hpos_ne := inner_augPseudoGradient_nonneg_of_mem hconv hxStar hZ
  have hsplit_main :
      inner ℝ (augPseudoGradient J Z) (Z - consensusLift xStar) =
        inner ℝ (augPseudoGradient J Z - augPseudoGradient J (consensusLift xStar))
            (Z - consensusLift xStar) +
          inner ℝ (augPseudoGradient J (consensusLift xStar)) (Z - consensusLift xStar) := by
    rw [inner_sub_left]; ring
  have hZ_split : Z - consensusLift xStar =
      (consensusMat Z - consensusLift xStar) + disagreementMat Z := by
    rw [disagreementMat_def]; abel
  have hsplit_diff :
      inner ℝ (augPseudoGradient J Z - augPseudoGradient J (consensusLift xStar))
          (Z - consensusLift xStar) =
        inner ℝ (augPseudoGradient J Z - augPseudoGradient J (consensusMat Z))
            (Z - consensusLift xStar) +
          inner ℝ (augPseudoGradient J (consensusMat Z) -
              augPseudoGradient J (consensusLift xStar))
            (consensusMat Z - consensusLift xStar) +
          inner ℝ (augPseudoGradient J (consensusMat Z) -
              augPseudoGradient J (consensusLift xStar))
            (disagreementMat Z) := by
    have hF : augPseudoGradient J Z - augPseudoGradient J (consensusLift xStar) =
        (augPseudoGradient J Z - augPseudoGradient J (consensusMat Z)) +
          (augPseudoGradient J (consensusMat Z) -
            augPseudoGradient J (consensusLift xStar)) := by abel
    rw [hF, inner_add_left]
    conv_lhs => arg 2; rw [hZ_split, inner_add_right]
    ring
  have hZ_Zpar : Z - consensusMat Z = disagreementMat Z := by rw [disagreementMat_def]
  have hterm1 : -(lipConst L_own L_other * ‖disagreementMat Z‖ *
      (‖consensusMat Z - consensusLift xStar‖ + ‖disagreementMat Z‖)) ≤
      inner ℝ (augPseudoGradient J Z - augPseudoGradient J (consensusMat Z))
        (Z - consensusLift xStar) := by
    have hcs := abs_real_inner_le_norm
      (augPseudoGradient J Z - augPseudoGradient J (consensusMat Z)) (Z - consensusLift xStar)
    have hF_lip : ‖augPseudoGradient J Z - augPseudoGradient J (consensusMat Z)‖ ≤
        lipConst L_own L_other * ‖disagreementMat Z‖ := by
      rw [← hZ_Zpar]; exact norm_augPseudoGradient_sub_le_univ hlip Z (consensusMat Z)
    have hX_tri : ‖Z - consensusLift xStar‖ ≤
        ‖consensusMat Z - consensusLift xStar‖ + ‖disagreementMat Z‖ := by
      rw [hZ_split]; exact norm_add_le _ _
    have hmul := mul_le_mul hF_lip hX_tri (norm_nonneg _)
      (mul_nonneg (lipConst_nonneg _ _) (norm_nonneg _))
    linarith [neg_le_of_abs_le (hcs.trans hmul)]
  have hterm2 : (μ / n) * ‖consensusMat Z - consensusLift xStar‖ ^ 2 ≤
      inner ℝ (augPseudoGradient J (consensusMat Z) - augPseudoGradient J (consensusLift xStar))
        (consensusMat Z - consensusLift xStar) := by
    rw [consensusMat_eq_consensusLift Z, inner_augPseudoGradient_sub_consensusLift_eq,
      diagVec_consensusLift]
    have hst := GameTheory.isStarStronglyMonotoneAt_one_iff.mp hstar (consensusRowVec Z)
      (Set.mem_univ _)
    have hnorm := norm_consensusMat_sub_consensusLift_sq Z xStar
    rw [consensusMat_eq_consensusLift Z] at hnorm
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc (μ / n) * ‖consensusLift (consensusRowVec Z) - consensusLift xStar‖ ^ 2
        = (μ / n) * ((n : ℝ) * ‖consensusRowVec Z - xStar‖ ^ 2) := by rw [hnorm]
      _ = μ * ‖consensusRowVec Z - xStar‖ ^ 2 := by field_simp [hnpos.ne']
      _ ≤ inner ℝ (pseudoGradient J (consensusRowVec Z) - pseudoGradient J xStar)
            (consensusRowVec Z - xStar) := hst
  have hterm3 : -(lipConst L_own L_other * ‖consensusMat Z - consensusLift xStar‖ *
      ‖disagreementMat Z‖) ≤
      inner ℝ (augPseudoGradient J (consensusMat Z) - augPseudoGradient J (consensusLift xStar))
        (disagreementMat Z) := by
    have hcs := abs_real_inner_le_norm
      (augPseudoGradient J (consensusMat Z) - augPseudoGradient J (consensusLift xStar))
      (disagreementMat Z)
    have hF_lip := mul_le_mul_of_nonneg_right
      (norm_augPseudoGradient_sub_le_univ hlip (consensusMat Z) (consensusLift xStar))
      (norm_nonneg (disagreementMat Z))
    linarith [neg_le_of_abs_le (hcs.trans hF_lip)]
  have hyoung : 2 * lipConst L_own L_other * ‖disagreementMat Z‖ *
      ‖consensusMat Z - consensusLift xStar‖ ≤
      (μ / (2 * n)) * ‖consensusMat Z - consensusLift xStar‖ ^ 2 +
        (2 * n * lipConst L_own L_other ^ 2 / μ) * ‖disagreementMat Z‖ ^ 2 := by
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← sub_nonneg]
    refine nonneg_of_mul_nonneg_right ?_ (show 0 < 2 * (n : ℝ) * μ by positivity)
    have hid : (2 * (n : ℝ) * μ) * ((μ / (2 * n)) * ‖consensusMat Z - consensusLift xStar‖ ^ 2 +
        (2 * n * lipConst L_own L_other ^ 2 / μ) * ‖disagreementMat Z‖ ^ 2 -
        2 * lipConst L_own L_other * ‖disagreementMat Z‖ *
          ‖consensusMat Z - consensusLift xStar‖) =
        (μ * ‖consensusMat Z - consensusLift xStar‖ -
          2 * n * lipConst L_own L_other * ‖disagreementMat Z‖) ^ 2 := by
      field_simp [hnpos.ne', hμ.ne']; ring
    rw [hid]; exact sq_nonneg _
  have h13 : -(lipConst L_own L_other * ‖disagreementMat Z‖ ^ 2 +
      2 * lipConst L_own L_other * ‖disagreementMat Z‖ * ‖consensusMat Z - consensusLift xStar‖) ≤
      inner ℝ (augPseudoGradient J Z - augPseudoGradient J (consensusMat Z))
        (Z - consensusLift xStar) +
      inner ℝ (augPseudoGradient J (consensusMat Z) - augPseudoGradient J (consensusLift xStar))
        (disagreementMat Z) := by
    linarith [show lipConst L_own L_other * ‖disagreementMat Z‖ *
        (‖consensusMat Z - consensusLift xStar‖ + ‖disagreementMat Z‖) +
        lipConst L_own L_other * ‖consensusMat Z - consensusLift xStar‖ * ‖disagreementMat Z‖ =
        lipConst L_own L_other * ‖disagreementMat Z‖ ^ 2 +
        2 * lipConst L_own L_other * ‖disagreementMat Z‖ *
          ‖consensusMat Z - consensusLift xStar‖ by ring]
  linarith [show μ / (n : ℝ) * ‖consensusMat Z - consensusLift xStar‖ ^ 2 =
      2 * (μ / (2 * n) * ‖consensusMat Z - consensusLift xStar‖ ^ 2) by ring,
    show (lipConst L_own L_other + 2 * n * lipConst L_own L_other ^ 2 / μ) *
        ‖disagreementMat Z‖ ^ 2 =
      lipConst L_own L_other * ‖disagreementMat Z‖ ^ 2 +
        (2 * n * lipConst L_own L_other ^ 2 / μ) * ‖disagreementMat Z‖ ^ 2 by ring]

/-- Three-point descent inequality for the Accelerated Direct Method when the pseudo-gradient is
globally Lipschitz and `1`-star strongly monotone at a Nash equilibrium `xStar` with `μ > 0`. -/
theorem lem_3point_str_mon {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ}
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} {σ μ : ℝ}
    {α lam θ η : ℕ → ℝ} (X₀ : Matrix (Fin n) (Fin n) ℝ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hconv : IsConvexGame Ω J)
    (hlip : IsGlobalLipschitzGame J L_own L_other) (hW : IsConnectedMixingMatrix G W)
    (hσ : IsSpectralContraction W σ) (hμ : 0 < μ) (hxStar : IsNashEquilibrium Ω J xStar)
    (hstar : GameTheory.IsStarStronglyMonotoneAt Set.univ μ 1 xStar (pseudoGradient J))
    (hα : ∀ t, 0 < α t) (hθ : ∀ t, 0 < θ t) (hη₀ : ∀ t, 0 < η t) (hη₁ : ∀ t, η t < 1)
    (hquad : ∀ t ≥ 1, θ t * lipConst L_own L_other ^ 2 * α t ^ 2 * lam t ^ 2 ≤
      θ (t - 1) * η t * (1 - η (t - 1)))
    (htele : ∀ t ≥ 1, θ (t + 1) * α (t + 1) * lam (t + 1) = θ t * α t)
    {k : ℕ} (hk : 1 ≤ k) :
    let X := admSeq Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam X₀
    let L := lipConst L_own L_other
    let Xstar := consensusLift xStar
    let a₁ := fun t ↦ (1 - η t) / 2 + μ / (2 * n) * α t
    let a₂ := fun t ↦ (1 - η t) / 2 - (L + 2 * n * L ^ 2 / μ) * α t
    let b₁ := fun t ↦ (1 + η t * ‖1 - W‖ ^ 2) / 2
    let b₂ := fun t ↦ ((1 - η t) * σ ^ 2 + η t * (1 + ‖1 - W‖ ^ 2)) / 2
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * a₁ t * ‖consensusMat (X (t + 1)) - Xstar‖ ^ 2 +
        θ t * a₂ t * ‖disagreementMat (X (t + 1))‖ ^ 2) -
      θ k * L ^ 2 * α k ^ 2 / (2 * (1 - η k)) * ‖X (k + 1) - Xstar‖ ^ 2 ≤
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * b₁ t * ‖consensusMat (X t) - Xstar‖ ^ 2 +
        θ t * b₂ t * ‖disagreementMat (X t)‖ ^ 2) := by
  obtain ⟨i₀⟩ := hW.connected.nonempty
  have hn : 0 < n := Nat.zero_lt_of_lt i₀.isLt
  have hxStar_mem : xStar ∈ jointSet Ω := by
    rw [mem_jointSet_iff]; exact (isNashEquilibrium_iff.mp hxStar).1
  have hprop := prop_3points hconv.nonempty hconv.isClosed hconv.convex hlip hW hσ X₀ hxStar_mem
    hθ hη₀ hη₁ hquad htele hk
  dsimp only at hprop ⊢
  let X := admSeq Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam X₀
  have hsum_le :
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * ((1 - η t) / 2 + μ / (2 * n) * α t) * ‖consensusMat (X (t + 1)) -
            consensusLift xStar‖ ^ 2 +
          θ t * ((1 - η t) / 2 - (lipConst L_own L_other +
              2 * n * lipConst L_own L_other ^ 2 / μ) * α t) *
            ‖disagreementMat (X (t + 1))‖ ^ 2) ≤
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * α t * inner ℝ (augPseudoGradient J (X (t + 1)))
            (X (t + 1) - consensusLift xStar) +
          (θ t * (1 - η t) / 2) * ‖X (t + 1) - consensusLift xStar‖ ^ 2) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hmem := admSeq_mem_augActionSet_of_two_le Ω hconv.nonempty hconv.isClosed hconv.convex
      J W α lam X₀ (by omega : 2 ≤ t + 1)
    have hmul := mul_le_mul_of_nonneg_left
      (inner_augPseudoGradient_star_strongly_monotone_bound hn hconv hlip hμ hxStar hstar hmem)
      (mul_pos (hθ t) (hα t)).le
    have hnorm := norm_sub_consensusLift_sq_eq (X (t + 1)) xStar
    have hid : θ t * α t * ((μ / (2 * n)) * ‖consensusMat (X (t + 1)) - consensusLift xStar‖ ^ 2 -
        (lipConst L_own L_other + 2 * n * lipConst L_own L_other ^ 2 / μ) *
          ‖disagreementMat (X (t + 1))‖ ^ 2) +
        (θ t * (1 - η t) / 2) * (‖consensusMat (X (t + 1)) - consensusLift xStar‖ ^ 2 +
          ‖disagreementMat (X (t + 1))‖ ^ 2) =
      θ t * ((1 - η t) / 2 + μ / (2 * n) * α t) *
          ‖consensusMat (X (t + 1)) - consensusLift xStar‖ ^ 2 +
        θ t * ((1 - η t) / 2 - (lipConst L_own L_other +
          2 * n * lipConst L_own L_other ^ 2 / μ) * α t) *
          ‖disagreementMat (X (t + 1))‖ ^ 2 := by ring
    rw [hnorm]; linarith
  have htail_eq :
      θ k * lipConst L_own L_other ^ 2 * α k ^ 2 / (2 * (1 - η k)) *
        ‖X (k + 1) - consensusLift xStar‖ ^ 2 =
      lipConst L_own L_other ^ 2 * θ k * α k ^ 2 / (2 * (1 - η k)) *
        ‖X (k + 1) - consensusLift xStar‖ ^ 2 := by ring
  rw [htail_eq]
  exact (sub_le_sub_right hsum_le _).trans hprop

end RestrictedThreePoint

/-! ### 2. Step-Size Parameters and Appendix B Estimates -/

section ParameterBounds

/-- First step-size threshold `g₁(n, μ, L, σ, dW)`. -/
noncomputable def rsmG1 (n : ℕ) (μ L σ dW : ℝ) : ℝ :=
  (n : ℝ) * μ * (1 - σ ^ 2) / (4 * (μ + 2 * n * L) ^ 2 * (1 + dW))

/-- Definitional equality for `rsmG1`. -/
theorem rsmG1_def (n : ℕ) (μ L σ dW : ℝ) :
    rsmG1 n μ L σ dW = (n : ℝ) * μ * (1 - σ ^ 2) / (4 * (μ + 2 * n * L) ^ 2 * (1 + dW)) := rfl

/-- Second step-size threshold `g₂(n, μ, dW)`. -/
noncomputable def rsmG2 (n : ℕ) (μ dW : ℝ) : ℝ := (n : ℝ) * (1 + dW) / (2 * μ)

/-- Definitional equality for `rsmG2`. -/
theorem rsmG2_def (n : ℕ) (μ dW : ℝ) : rsmG2 n μ dW = (n : ℝ) * (1 + dW) / (2 * μ) := rfl

/-- Third step-size threshold `g₃(n, μ, L, dW)`. -/
noncomputable def rsmG3 (n : ℕ) (μ L dW : ℝ) : ℝ :=
  μ * n * (1 + dW) / (μ ^ 2 + L ^ 2 * (1 + dW) ^ 2 * (n : ℝ) ^ 2)

/-- Definitional equality for `rsmG3`. -/
theorem rsmG3_def (n : ℕ) (μ L dW : ℝ) :
    rsmG3 n μ L dW = μ * n * (1 + dW) / (μ ^ 2 + L ^ 2 * (1 + dW) ^ 2 * (n : ℝ) ^ 2) := rfl

/-- Fourth step-size threshold `g₄(n, μ, L)`. -/
noncomputable def rsmG4 (n : ℕ) (μ L : ℝ) : ℝ :=
  μ / Real.sqrt (4 * L ^ 2 * μ ^ 2 + 16 * (L * μ + 2 * n * L ^ 2) ^ 2)

/-- Definitional equality for `rsmG4`. -/
theorem rsmG4_def (n : ℕ) (μ L : ℝ) :
    rsmG4 n μ L = μ / Real.sqrt (4 * L ^ 2 * μ ^ 2 + 16 * (L * μ + 2 * n * L ^ 2) ^ 2) := rfl

/-- Constant step size `α = min{g₁, g₂, g₃, g₄}`. -/
noncomputable def rsmAlpha (n : ℕ) (μ L σ dW : ℝ) : ℝ :=
  min (rsmG1 n μ L σ dW) (min (rsmG2 n μ dW) (min (rsmG3 n μ L dW) (rsmG4 n μ L)))

/-- Definitional equality for `rsmAlpha`. -/
theorem rsmAlpha_def (n : ℕ) (μ L σ dW : ℝ) : rsmAlpha n μ L σ dW =
    min (rsmG1 n μ L σ dW) (min (rsmG2 n μ dW) (min (rsmG3 n μ L dW) (rsmG4 n μ L))) := rfl

/-- Auxiliary parameter `η = (1 - √(1 - 4L²α²)) / 2`. -/
noncomputable def rsmEta (L α : ℝ) : ℝ := (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) / 2

/-- Definitional equality for `rsmEta`. -/
theorem rsmEta_def (L α : ℝ) : rsmEta L α = (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) / 2 := rfl

/-- Geometric excess rate `ε(α)` solving `a₁ / b₁ = 1 + ε(α)`. -/
noncomputable def rsmEps (n : ℕ) (μ L dW α : ℝ) : ℝ :=
  (2 * μ * α / n - (1 + dW) * (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2))) /
    (2 + dW * (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)))

/-- Definitional equality for `rsmEps`. -/
theorem rsmEps_def (n : ℕ) (μ L dW α : ℝ) :
    rsmEps n μ L dW α =
      (2 * μ * α / n - (1 + dW) * (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2))) /
        (2 + dW * (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2))) := rfl

/-- Constant extrapolation weight `λ = 1 / (1 + ε(α))`. -/
noncomputable def rsmLam (n : ℕ) (μ L dW α : ℝ) : ℝ := 1 / (1 + rsmEps n μ L dW α)

/-- Definitional equality for `rsmLam`. -/
theorem rsmLam_def (n : ℕ) (μ L dW α : ℝ) :
    rsmLam n μ L dW α = 1 / (1 + rsmEps n μ L dW α) := rfl

theorem rsmG1_pos {n : ℕ} {μ L σ dW : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hL : 0 < L)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hdW : 0 ≤ dW) : 0 < rsmG1 n μ L σ dW := by
  rw [rsmG1_def]; have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_sq : 0 < 1 - σ ^ 2 := sub_pos.mpr (by nlinarith); positivity

theorem rsmG2_pos {n : ℕ} {μ dW : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hdW : 0 ≤ dW) :
    0 < rsmG2 n μ dW := by
  rw [rsmG2_def]; have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity

theorem rsmG3_pos {n : ℕ} {μ L dW : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hdW : 0 ≤ dW) :
    0 < rsmG3 n μ L dW := by
  rw [rsmG3_def]; have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity

theorem rsmG4_pos {n : ℕ} {μ L : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hL : 0 < L) :
    0 < rsmG4 n μ L := by
  rw [rsmG4_def]; have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact div_pos hμ (Real.sqrt_pos.mpr (by positivity))

theorem rsmAlpha_pos {n : ℕ} {μ L σ dW : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hL : 0 < L)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hdW : 0 ≤ dW) : 0 < rsmAlpha n μ L σ dW := by
  rw [rsmAlpha_def]
  exact lt_min (rsmG1_pos hn hμ hL hσ₀ hσ₁ hdW)
    (lt_min (rsmG2_pos hn hμ hdW) (lt_min (rsmG3_pos hn hμ hdW) (rsmG4_pos hn hμ hL)))

theorem rsmAlpha_le_rsmG1 (n : ℕ) (μ L σ dW : ℝ) : rsmAlpha n μ L σ dW ≤ rsmG1 n μ L σ dW := by
  rw [rsmAlpha_def]; exact min_le_left _ _

theorem rsmAlpha_le_rsmG4 (n : ℕ) (μ L σ dW : ℝ) : rsmAlpha n μ L σ dW ≤ rsmG4 n μ L := by
  rw [rsmAlpha_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem rsmG1_lt_rsmG2 {n : ℕ} {μ L σ dW : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hL : 0 < L)
    (hdW : 0 ≤ dW) : rsmG1 n μ L σ dW < rsmG2 n μ dW := by
  rw [rsmG1_def, rsmG2_def]; have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hσ_sq : 1 - σ ^ 2 ≤ 1 := by nlinarith [sq_nonneg σ]
  have hdW_sq : 1 ≤ (1 + dW) ^ 2 := by nlinarith
  have hμ_lt : μ ^ 2 < (μ + 2 * n * L) ^ 2 := by
    have : 0 < 2 * (n : ℝ) * L := by positivity
    nlinarith
  calc (n : ℝ) * μ * (1 - σ ^ 2) * (2 * μ) = 2 * n * μ ^ 2 * (1 - σ ^ 2) := by ring
    _ ≤ 2 * n * μ ^ 2 * 1 := mul_le_mul_of_nonneg_left hσ_sq (by positivity)
    _ < 2 * n * (μ + 2 * n * L) ^ 2 := by nlinarith
    _ ≤ 4 * n * (μ + 2 * n * L) ^ 2 * 1 := by
        linarith [show 0 ≤ (n : ℝ) * (μ + 2 * n * L) ^ 2 by positivity]
    _ ≤ 4 * n * (μ + 2 * n * L) ^ 2 * (1 + dW) ^ 2 :=
        mul_le_mul_of_nonneg_left hdW_sq (by positivity)
    _ = (n : ℝ) * (1 + dW) * (4 * (μ + 2 * n * L) ^ 2 * (1 + dW)) := by ring

theorem rsmG1_lt_rsmG3 {n : ℕ} {μ L σ dW : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hL : 0 < L)
    (hdW : 0 ≤ dW) : rsmG1 n μ L σ dW < rsmG3 n μ L dW := by
  rw [rsmG1_def, rsmG3_def]; have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hσ_le : 1 - σ ^ 2 ≤ 1 := by nlinarith [sq_nonneg σ]
  have hdW_sq : 1 ≤ (1 + dW) ^ 2 := by nlinarith
  have hσ_mul : (n : ℝ) * μ * (1 - σ ^ 2) ≤ n * μ := by
    have := mul_le_mul_of_nonneg_left hσ_le (show 0 ≤ (n : ℝ) * μ by positivity); linarith
  have hleft := mul_le_mul_of_nonneg_right hσ_mul
    (show 0 ≤ μ ^ 2 + L ^ 2 * (1 + dW) ^ 2 * (n : ℝ) ^ 2 by positivity)
  have hmid : (n : ℝ) * μ * (μ ^ 2 + L ^ 2 * (1 + dW) ^ 2 * (n : ℝ) ^ 2) <
      (n : ℝ) * μ * (4 * (μ + 2 * n * L) ^ 2 * (1 + dW) ^ 2) := by
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have ha : μ ^ 2 < 4 * μ ^ 2 * (1 + dW) ^ 2 := by nlinarith
    have hc : 4 * (μ + 2 * n * L) ^ 2 * (1 + dW) ^ 2 = 4 * μ ^ 2 * (1 + dW) ^ 2 +
        16 * μ * n * L * (1 + dW) ^ 2 + 16 * (L ^ 2 * (1 + dW) ^ 2 * (n : ℝ) ^ 2) := by ring
    linarith [show 0 ≤ L ^ 2 * (1 + dW) ^ 2 * (n : ℝ) ^ 2 by positivity,
      show 0 ≤ 16 * μ * n * L * (1 + dW) ^ 2 by positivity]
  linarith [show (n : ℝ) * μ * (4 * (μ + 2 * n * L) ^ 2 * (1 + dW) ^ 2) =
    μ * n * (1 + dW) * (4 * (μ + 2 * n * L) ^ 2 * (1 + dW)) by ring]

theorem rsmAlpha_lt_rsmG2 {n : ℕ} {μ L σ dW : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hL : 0 < L)
    (hdW : 0 ≤ dW) : rsmAlpha n μ L σ dW < rsmG2 n μ dW :=
  (rsmAlpha_le_rsmG1 n μ L σ dW).trans_lt (rsmG1_lt_rsmG2 hn hμ hL hdW)

theorem rsmAlpha_lt_rsmG3 {n : ℕ} {μ L σ dW : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hL : 0 < L)
    (hdW : 0 ≤ dW) : rsmAlpha n μ L σ dW < rsmG3 n μ L dW :=
  (rsmAlpha_le_rsmG1 n μ L σ dW).trans_lt (rsmG1_lt_rsmG3 hn hμ hL hdW)

theorem rsmG4_lt_div_four {n : ℕ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    rsmG4 n μ L < μ / (4 * (L * μ + 2 * n * L ^ 2)) := by
  rw [rsmG4_def]; refine div_lt_div_of_pos_left hμ (by positivity) (Real.lt_sqrt_of_sq_lt ?_)
  linarith [show 0 < 4 * L ^ 2 * μ ^ 2 by positivity,
    show (4 * (L * μ + 2 * n * L ^ 2)) ^ 2 = 16 * (L * μ + 2 * n * L ^ 2) ^ 2 by ring]

theorem rsmG4_lt_sqrt_seven_div {n : ℕ} {μ L : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hL : 0 < L) :
    rsmG4 n μ L < Real.sqrt 7 / (8 * L) := by
  rw [rsmG4_def]; have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrad_nonneg : 0 ≤ 4 * L ^ 2 * μ ^ 2 + 16 * (L * μ + 2 * (n : ℝ) * L ^ 2) ^ 2 := by
    positivity
  rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity)]
  have hsq : (μ * (8 * L)) ^ 2 <
      (Real.sqrt 7 * Real.sqrt (4 * L ^ 2 * μ ^ 2 + 16 * (L * μ + 2 * n * L ^ 2) ^ 2)) ^ 2 := by
    conv_lhs => rw [mul_pow]
    conv_rhs => rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sq_sqrt hrad_nonneg]
    have h1 : L * μ < L * μ + 2 * (n : ℝ) * L ^ 2 := by
      linarith [show 0 < 2 * (n : ℝ) * L ^ 2 by positivity]
    have h2 : L ^ 2 * μ ^ 2 < (L * μ + 2 * (n : ℝ) * L ^ 2) ^ 2 := by
      nlinarith [show 0 < L * μ by positivity]
    nlinarith [show 0 ≤ L ^ 2 * μ ^ 2 by positivity]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

theorem rsmG4_lt_sqrt_three_div {n : ℕ} {μ L : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hL : 0 < L) :
    rsmG4 n μ L < Real.sqrt 3 / (4 * L) := by
  refine (rsmG4_lt_sqrt_seven_div hn hμ hL).trans ?_
  have hsq : Real.sqrt 7 < 2 * Real.sqrt 3 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

theorem four_mul_sq_mul_rsmAlpha_sq_lt_one {n : ℕ} {μ L σ dW : ℝ} (hn : 0 < n) (hμ : 0 < μ)
    (hL : 0 < L) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hdW : 0 ≤ dW) :
    4 * L ^ 2 * rsmAlpha n μ L σ dW ^ 2 < 1 := by
  have hα0 := rsmAlpha_pos hn hμ hL hσ₀ hσ₁ hdW
  have hα_lt := (rsmAlpha_le_rsmG4 n μ L σ dW).trans_lt (rsmG4_lt_sqrt_seven_div hn hμ hL)
  have hsq : rsmAlpha n μ L σ dW ^ 2 < 7 / (64 * L ^ 2) := by
    have h1 := pow_lt_pow_left₀ hα_lt hα0.le two_ne_zero
    rw [div_pow, Real.sq_sqrt (by norm_num), mul_pow] at h1; linarith
  have hmul := mul_lt_mul_of_pos_left hsq (show 0 < 4 * L ^ 2 by positivity)
  have hsimp : 4 * L ^ 2 * (7 / (64 * L ^ 2)) = 7 / 16 := by field_simp [hL.ne']; norm_num
  linarith

theorem rsmEta_pos {L α : ℝ} (hL : 0 < L) (hα : 0 < α) : 0 < rsmEta L α := by
  rw [rsmEta_def]
  have hsq : Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; nlinarith [show 0 < 4 * L ^ 2 * α ^ 2 by positivity]
  linarith

theorem rsmEta_lt_half {L α : ℝ} (h4 : 4 * L ^ 2 * α ^ 2 < 1) : rsmEta L α < 1 / 2 := by
  rw [rsmEta_def]
  have hrad : 0 < Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr h4)
  linarith

theorem rsmEta_mul_one_sub_rsmEta {L α : ℝ} (h4 : 4 * L ^ 2 * α ^ 2 ≤ 1) :
    rsmEta L α * (1 - rsmEta L α) = L ^ 2 * α ^ 2 := by
  rw [rsmEta_def]; have hsq := Real.sq_sqrt (sub_nonneg.mpr h4); nlinarith

theorem rsmEta_lt_bound {n : ℕ} {μ L dW α : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hdW : 0 ≤ dW)
    (hα₀ : 0 < α) (hg2 : α < rsmG2 n μ dW) (hg3 : α < rsmG3 n μ L dW) :
    rsmEta L α < μ * α / (n * (1 + dW)) := by
  rw [rsmEta_def]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : 0 < (n : ℝ) * (1 + dW) := by positivity
  have hg2' : 2 * μ * α / (n * (1 + dW)) < 1 := by
    rw [rsmG2_def, lt_div_iff₀ (by positivity)] at hg2; rw [div_lt_one hden]; linarith
  have hrad_gt : 1 - 2 * μ * α / (n * (1 + dW)) < Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [rsmG3_def, lt_div_iff₀ (by positivity)] at hg3
    have hdiff : (1 - 4 * L ^ 2 * α ^ 2) - (1 - 2 * μ * α / (n * (1 + dW))) ^ 2 =
        4 * α * (μ * n * (1 + dW) - α * (μ ^ 2 + L ^ 2 * (1 + dW) ^ 2 * (n : ℝ) ^ 2)) /
          ((n : ℝ) ^ 2 * (1 + dW) ^ 2) := by
      field_simp [hnpos.ne', hden.ne']; ring
    have hpos_num : 0 < μ * n * (1 + dW) -
        α * (μ ^ 2 + L ^ 2 * (1 + dW) ^ 2 * (n : ℝ) ^ 2) := sub_pos.mpr hg3
    have hdiv : 0 < 4 * α * (μ * n * (1 + dW) -
        α * (μ ^ 2 + L ^ 2 * (1 + dW) ^ 2 * (n : ℝ) ^ 2)) /
        ((n : ℝ) ^ 2 * (1 + dW) ^ 2) := by positivity
    linarith
  have h2 : 2 * (μ * α / ((n : ℝ) * (1 + dW))) = 2 * μ * α / (n * (1 + dW)) := by ring
  linarith

theorem rsmEps_pos {n : ℕ} {μ L dW α : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hdW : 0 ≤ dW)
    (hα₀ : 0 < α) (hg2 : α < rsmG2 n μ dW) (hg3 : α < rsmG3 n μ L dW) :
    0 < rsmEps n μ L dW α := by
  have hη := rsmEta_lt_bound hn hμ hdW hα₀ hg2 hg3
  rw [rsmEta_def, lt_div_iff₀ (by positivity)] at hη
  rw [rsmEps_def]
  have hrad_le : Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [show 0 ≤ 4 * L ^ 2 * α ^ 2 by positivity]
  have hden : 0 < 2 + dW * (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) := by
    linarith [mul_nonneg hdW (sub_nonneg.mpr hrad_le)]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum : 0 < 2 * μ * α / n - (1 + dW) * (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) :=
    sub_pos.mpr ((lt_div_iff₀ hnpos).mpr (by linarith))
  exact div_pos hnum hden

theorem rsm_a1_div_b1_eq {n : ℕ} {μ L dW α : ℝ} (hn : 0 < n) (hdW : 0 ≤ dW) :
    let η := rsmEta L α
    ((1 - η) / 2 + μ / (2 * n) * α) / ((1 + η * dW) / 2) = 1 + rsmEps n μ L dW α := by
  intro η
  have hrad_le : Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [show 0 ≤ 4 * L ^ 2 * α ^ 2 by positivity]
  have hden : 0 < 2 + dW * (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) := by
    linarith [mul_nonneg hdW (sub_nonneg.mpr hrad_le)]
  have hη0 : 0 ≤ η := by dsimp only [η]; rw [rsmEta_def]; linarith
  have hb1 : 0 < (1 + η * dW) / 2 := by positivity
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only [η]; rw [rsmEta_def, rsmEps_def]
  field_simp [hnpos.ne', hden.ne', hb1.ne']; ring

theorem rsm_a1_div_b1_le_a2_div_b2 {n : ℕ} {μ L σ dW α : ℝ} (hn : 0 < n) (hμ : 0 < μ)
    (hL : 0 < L) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hdW : 0 ≤ dW) (hα₀ : 0 < α)
    (h4 : 4 * L ^ 2 * α ^ 2 < 1) (hg1 : α ≤ rsmG1 n μ L σ dW) :
    let η := rsmEta L α
    ((1 - η) / 2 + μ / (2 * n) * α) / ((1 + η * dW) / 2) ≤
      ((1 - η) / 2 - (L + 2 * n * L ^ 2 / μ) * α) / (((1 - η) * σ ^ 2 + η * (1 + dW)) / 2) := by
  intro η
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hη0 : 0 < η := rsmEta_pos hL hα₀
  have hη1 : η < 1 / 2 := rsmEta_lt_half h4
  have h1mη_pos : 0 < 1 - η := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff_id : 4 * (((1 - η) / 2 - (L + 2 * n * L ^ 2 / μ) * α) * ((1 + η * dW) / 2) -
      ((1 - η) / 2 + μ / (2 * n) * α) * (((1 - η) * σ ^ 2 + η * (1 + dW)) / 2)) =
      (1 - η) ^ 2 * (1 - σ ^ 2) -
        α * ((μ / n + 2 * L + 4 * n * L ^ 2 / μ) * (1 + η * dW) -
          (μ / n) * (1 - η) * (1 - σ ^ 2)) := by
    field_simp [hnpos.ne', hμ.ne']; ring
  have hcoef_le : μ / n + 2 * L + 4 * n * L ^ 2 / μ ≤ (μ + 2 * n * L) ^ 2 / (n * μ) := by
    have heq : (μ + 2 * n * L) ^ 2 / (n * μ) - (μ / n + 2 * L + 4 * n * L ^ 2 / μ) = 2 * L := by
      field_simp [hnpos.ne', hμ.ne']; ring
    linarith
  have hdW_le : 1 + η * dW ≤ 1 + dW := by nlinarith
  have hσ_pos : 0 ≤ 1 - σ ^ 2 := sub_nonneg.mpr (by nlinarith)
  have hsub_nonneg : 0 ≤ (μ / n) * (1 - η) * (1 - σ ^ 2) := by positivity
  have hprod_le : (μ / n + 2 * L + 4 * n * L ^ 2 / μ) * (1 + η * dW) -
      (μ / n) * (1 - η) * (1 - σ ^ 2) ≤ (μ + 2 * n * L) ^ 2 / (n * μ) * (1 + dW) := by
    have h1 := mul_le_mul hcoef_le hdW_le (by positivity) (by positivity); linarith
  have hα_prod : α * ((μ / n + 2 * L + 4 * n * L ^ 2 / μ) * (1 + η * dW) -
      (μ / n) * (1 - η) * (1 - σ ^ 2)) ≤ (1 - σ ^ 2) / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hprod_le hα₀.le
    rw [rsmG1_def] at hg1
    have h2 := mul_le_mul_of_nonneg_right hg1
      (show 0 ≤ (μ + 2 * n * L) ^ 2 / (n * μ) * (1 + dW) by positivity)
    have hsimp : (n : ℝ) * μ * (1 - σ ^ 2) / (4 * (μ + 2 * n * L) ^ 2 * (1 + dW)) *
        ((μ + 2 * n * L) ^ 2 / (n * μ) * (1 + dW)) = (1 - σ ^ 2) / 4 := by
      have hne : μ + 2 * (n : ℝ) * L ≠ 0 := by positivity
      have hdW_ne : 1 + dW ≠ 0 := by positivity
      field_simp [hnpos.ne', hμ.ne', hne, hdW_ne]
    linarith
  have hrhs_ge : (1 - σ ^ 2) / 4 ≤ (1 - η) ^ 2 * (1 - σ ^ 2) := by
    have h1mη : 1 / 4 ≤ (1 - η) ^ 2 := by nlinarith
    nlinarith
  linarith

theorem rsm_b2_le_b1 {L σ dW α : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    let η := rsmEta L α
    ((1 - η) * σ ^ 2 + η * (1 + dW)) / 2 ≤ (1 + η * dW) / 2 := by
  intro η
  have h1mη : 0 ≤ 1 - η := by
    dsimp only [η]; rw [rsmEta_def]; linarith [Real.sqrt_nonneg (1 - 4 * L ^ 2 * α ^ 2)]
  have hσ_sq : σ ^ 2 ≤ 1 := by nlinarith
  nlinarith

theorem rsm_eighth_le_a2 {n : ℕ} {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hα₀ : 0 ≤ α)
    (hα_le1 : α ≤ μ / (4 * (L * μ + 2 * n * L ^ 2))) (hα_le2 : α ≤ Real.sqrt 3 / (4 * L)) :
    (1 / 8 : ℝ) ≤ (1 - rsmEta L α) / 2 - (L + 2 * n * L ^ 2 / μ) * α := by
  have hlin : (L + 2 * n * L ^ 2 / μ) * α ≤ 1 / 4 := by
    have heq : L + 2 * (n : ℝ) * L ^ 2 / μ = (L * μ + 2 * n * L ^ 2) / μ := by field_simp [hμ.ne']
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hα_le1 (show 0 ≤ (L * μ + 2 * n * L ^ 2) / μ by
      positivity)
    have hsimp : (L * μ + 2 * n * L ^ 2) / μ * (μ / (4 * (L * μ + 2 * n * L ^ 2))) = 1 / 4 := by
      have hne : L * μ + 2 * (n : ℝ) * L ^ 2 ≠ 0 := by positivity
      field_simp [hμ.ne', hne]
    linarith
  have hrad : 1 / 2 ≤ Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : α ^ 2 ≤ 3 / (16 * L ^ 2) := by
      have h1 := pow_le_pow_left₀ hα₀ hα_le2 2
      rw [div_pow, Real.sq_sqrt (by norm_num), mul_pow] at h1; linarith
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * L ^ 2 by positivity)
    have hsimp : 4 * L ^ 2 * (3 / (16 * L ^ 2)) = 3 / 4 := by field_simp [hL.ne']; norm_num
    linarith
  rw [rsmEta_def]; linarith

theorem rsm_tail_le_sixteenth {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α)
    (hα_le : α ≤ Real.sqrt 7 / (8 * L)) :
    L ^ 2 * α ^ 2 / (2 * (1 - rsmEta L α)) ≤ 1 / 16 := by
  have hsq : α ^ 2 ≤ 7 / (64 * L ^ 2) := by
    have h1 := pow_le_pow_left₀ hα₀ hα_le 2
    rw [div_pow, Real.sq_sqrt (by norm_num), mul_pow] at h1; linarith
  have hLα : L ^ 2 * α ^ 2 ≤ 7 / 64 := by
    have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg L)
    have hsimp : L ^ 2 * (7 / (64 * L ^ 2)) = 7 / 64 := by field_simp [hL.ne']
    linarith
  have hrad : 3 / 4 ≤ Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h1mη : 7 / 8 ≤ 1 - rsmEta L α := by rw [rsmEta_def]; linarith
  rw [div_le_iff₀ (by linarith)]; linarith

end ParameterBounds

/-! ### 3. Main Theorem and Explicit Rate Corollary -/

section MainTheorems

/-- Geometric convergence of the Accelerated Direct Method for restricted strongly monotone,
globally Lipschitz convex games with a strict spectral contraction `σ < 1`. -/
theorem th_main_str {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ}
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} {σ μ : ℝ}
    (X₀ : Matrix (Fin n) (Fin n) ℝ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hconv : IsConvexGame Ω J)
    (hlip : IsGlobalLipschitzGame J L_own L_other) (hW : IsConnectedMixingMatrix G W)
    (hσ : IsSpectralContraction W σ) (hσ₁ : σ < 1) (hμ : 0 < μ)
    (hxStar : IsNashEquilibrium Ω J xStar)
    (hstar : GameTheory.IsStarStronglyMonotoneAt Set.univ μ 1 xStar (pseudoGradient J)) :
    let L := lipConst L_own L_other
    let dW := ‖1 - W‖ ^ 2
    let α := rsmAlpha n μ L σ dW
    let lam := rsmLam n μ L dW α
    0 < rsmEps n μ L dW α ∧
      ∀ k ≥ 1,
        ‖admSeq Ω hconv.nonempty hconv.isClosed hconv.convex
            J W (fun _ ↦ α) (fun _ ↦ lam) X₀ (k + 1) - consensusLift xStar‖ ^ 2 ≤
          (8 + 4 * dW - 4 * dW * Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) /
            (1 + rsmEps n μ L dW α) ^ (k - 1) *
            ‖admSeq Ω hconv.nonempty hconv.isClosed hconv.convex
              J W (fun _ ↦ α) (fun _ ↦ lam) X₀ 1 - consensusLift xStar‖ ^ 2 := by
  intro L dW α lam
  obtain ⟨i₀⟩ := hW.connected.nonempty
  have hn : 0 < n := Nat.zero_lt_of_lt i₀.isLt
  have hL : 0 < L := lipConst_pos_of_isStarStronglyMonotoneAt hn hμ hstar hlip
  have hσ₀ : 0 ≤ σ := hσ.1
  have hdW : 0 ≤ dW := sq_nonneg _
  have hα₀ : 0 < α := rsmAlpha_pos hn hμ hL hσ₀ hσ₁ hdW
  have hg1 : α ≤ rsmG1 n μ L σ dW := rsmAlpha_le_rsmG1 n μ L σ dW
  have hg2 : α < rsmG2 n μ dW := rsmAlpha_lt_rsmG2 hn hμ hL hdW
  have hg3 : α < rsmG3 n μ L dW := rsmAlpha_lt_rsmG3 hn hμ hL hdW
  have hg4 : α ≤ rsmG4 n μ L := rsmAlpha_le_rsmG4 n μ L σ dW
  have h4 : 4 * L ^ 2 * α ^ 2 < 1 := four_mul_sq_mul_rsmAlpha_sq_lt_one hn hμ hL hσ₀ hσ₁ hdW
  have hε₀ : 0 < rsmEps n μ L dW α := rsmEps_pos hn hμ hdW hα₀ hg2 hg3
  refine ⟨hε₀, fun k hk ↦ ?_⟩
  let η : ℝ := rsmEta L α
  have hη₀ : 0 < η := rsmEta_pos hL hα₀
  have hη₁ : η < 1 := (rsmEta_lt_half h4).trans (by norm_num)
  have h1pε_pos : 0 < 1 + rsmEps n μ L dW α := by linarith
  let θ : ℕ → ℝ := fun t ↦ (1 + rsmEps n μ L dW α) ^ t
  have hθ : ∀ t, 0 < θ t := fun t ↦ pow_pos h1pε_pos t
  have hquad : ∀ t ≥ 1, θ t * L ^ 2 * α ^ 2 * lam ^ 2 ≤ θ (t - 1) * η * (1 - η) := by
    intro t ht
    have hη_eq : η * (1 - η) = L ^ 2 * α ^ 2 := rsmEta_mul_one_sub_rsmEta h4.le
    have hθ_step : θ t = θ (t - 1) * (1 + rsmEps n μ L dW α) := by
      dsimp only [θ]; conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ]
    rw [hθ_step, mul_assoc (θ (t - 1)) η (1 - η), hη_eq]
    dsimp only [lam]; rw [rsmLam_def]
    have hfrac : θ (t - 1) * (1 + rsmEps n μ L dW α) * L ^ 2 * α ^ 2 *
        (1 / (1 + rsmEps n μ L dW α)) ^ 2 =
        θ (t - 1) * L ^ 2 * α ^ 2 * (1 / (1 + rsmEps n μ L dW α)) := by
      field_simp [h1pε_pos.ne']
    rw [hfrac]
    have hle1 : 1 / (1 + rsmEps n μ L dW α) ≤ 1 := div_le_one_of_le₀ (by linarith) h1pε_pos.le
    exact (mul_le_mul_of_nonneg_left hle1
      (mul_nonneg (mul_nonneg (hθ (t - 1)).le (sq_nonneg L)) (sq_nonneg α))).trans_eq (by ring)
  have htele : ∀ t ≥ 1, θ (t + 1) * α * lam = θ t * α := by
    intro t _; dsimp only [θ, lam]; rw [rsmLam_def, pow_succ]; field_simp [h1pε_pos.ne']
  have h3p := lem_3point_str_mon X₀ hconv hlip hW hσ hμ hxStar hstar
    (fun _ ↦ hα₀) hθ (fun _ ↦ hη₀) (fun _ ↦ hη₁) hquad htele hk
  dsimp only at h3p
  let X := admSeq Ω hconv.nonempty hconv.isClosed hconv.convex J W (fun _ ↦ α) (fun _ ↦ lam) X₀
  let Xstar := consensusLift xStar
  let a₁ : ℝ := (1 - η) / 2 + μ / (2 * n) * α
  let a₂ : ℝ := (1 - η) / 2 - (L + 2 * n * L ^ 2 / μ) * α
  let b₁ : ℝ := (1 + η * dW) / 2
  let b₂ : ℝ := ((1 - η) * σ ^ 2 + η * (1 + dW)) / 2
  have hb1_pos : 0 < b₁ := by dsimp only [b₁]; positivity
  have hb2_pos : 0 < b₂ := by dsimp only [b₂]; positivity
  have ha1_div : a₁ / b₁ = 1 + rsmEps n μ L dW α := rsm_a1_div_b1_eq hn hdW
  have ha1_le_a2 : a₁ / b₁ ≤ a₂ / b₂ :=
    rsm_a1_div_b1_le_a2_div_b2 hn hμ hL hσ₀ hσ₁ hdW hα₀ h4 hg1
  have hb2_le_b1 : b₂ ≤ b₁ := rsm_b2_le_b1 hσ₀ hσ₁.le
  have ha2_le_a1 : a₂ ≤ a₁ := by
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [a₁, a₂]; linarith [show 0 ≤ μ / (2 * (n : ℝ)) * α by positivity,
      show 0 ≤ (L + 2 * (n : ℝ) * L ^ 2 / μ) * α by positivity]
  have ha2_ge : (1 / 8 : ℝ) ≤ a₂ :=
    rsm_eighth_le_a2 hμ hL hα₀.le (hg4.trans (rsmG4_lt_div_four hμ hL).le)
      (hg4.trans (rsmG4_lt_sqrt_three_div hn hμ hL).le)
  have htail_le : L ^ 2 * α ^ 2 / (2 * (1 - η)) ≤ 1 / 16 :=
    rsm_tail_le_sixteenth hL hα₀.le (hg4.trans (rsmG4_lt_sqrt_seven_div hn hμ hL).le)
  let u : ℕ → ℝ := fun t ↦ ‖consensusMat (X t) - Xstar‖ ^ 2
  let v : ℕ → ℝ := fun t ↦ ‖disagreementMat (X t)‖ ^ 2
  have huv_eq : ∀ t, u t + v t = ‖X t - Xstar‖ ^ 2 := fun t ↦
    (norm_sub_consensusLift_sq_eq (X t) xStar).symm
  have hlhs_split :
      ∑ t ∈ Finset.Icc 1 k, (θ t * a₁ * u (t + 1) + θ t * a₂ * v (t + 1)) =
        ∑ t ∈ Finset.Icc 1 (k - 1), (θ t * a₁ * u (t + 1) + θ t * a₂ * v (t + 1)) +
          (θ k * a₁ * u (k + 1) + θ k * a₂ * v (k + 1)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩),
      show (Finset.Icc 1 k).erase k = Finset.Icc 1 (k - 1) by ext t; simp; omega]
  have hrhs_split :
      ∑ t ∈ Finset.Icc 1 k, (θ t * b₁ * u t + θ t * b₂ * v t) =
        (θ 1 * b₁ * u 1 + θ 1 * b₂ * v 1) +
          ∑ s ∈ Finset.Icc 1 (k - 1),
            (θ (s + 1) * b₁ * u (s + 1) + θ (s + 1) * b₂ * v (s + 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)]
    congr 1; rw [show (Finset.Icc 1 k).erase 1 = Finset.Icc 2 k by ext t; simp; omega]
    refine Finset.sum_bij (fun t _ ↦ t - 1) (fun t ht ↦ ?_) (fun a ha b hb _ ↦ ?_)
      (fun s hs ↦ ?_) fun t ht ↦ ?_
    · rw [Finset.mem_Icc] at ht ⊢; omega
    · rw [Finset.mem_Icc] at ha hb; omega
    · rw [Finset.mem_Icc] at hs
      exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at ht; rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
  have hmid_le :
      ∑ s ∈ Finset.Icc 1 (k - 1), (θ (s + 1) * b₁ * u (s + 1) + θ (s + 1) * b₂ * v (s + 1)) ≤
        ∑ s ∈ Finset.Icc 1 (k - 1), (θ s * a₁ * u (s + 1) + θ s * a₂ * v (s + 1)) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hθ_s : θ (s + 1) = (1 + rsmEps n μ L dW α) * θ s := by dsimp only [θ]; rw [pow_succ']
    have h1 : θ (s + 1) * b₁ = θ s * a₁ := by rw [hθ_s, ← ha1_div]; field_simp [hb1_pos.ne']
    have h2 : θ (s + 1) * b₂ ≤ θ s * a₂ := by
      rw [hθ_s, ← ha1_div]
      have hmul := mul_le_mul_of_nonneg_right ha1_le_a2 (mul_nonneg (hθ s).le hb2_pos.le)
      have heq2 : a₂ / b₂ * (θ s * b₂) = θ s * a₂ := by field_simp [hb2_pos.ne']
      linarith [show a₁ / b₁ * (θ s * b₂) = a₁ / b₁ * θ s * b₂ by ring]
    exact add_le_add (by rw [h1]) (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  have h3p' :
      θ k * a₁ * u (k + 1) + θ k * a₂ * v (k + 1) -
          θ k * L ^ 2 * α ^ 2 / (2 * (1 - η)) * ‖X (k + 1) - Xstar‖ ^ 2 ≤
        θ 1 * b₁ * u 1 + θ 1 * b₂ * v 1 := by
    change ∑ t ∈ Finset.Icc 1 k, (θ t * a₁ * u (t + 1) + θ t * a₂ * v (t + 1)) -
        θ k * L ^ 2 * α ^ 2 / (2 * (1 - η)) * ‖X (k + 1) - Xstar‖ ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 k, (θ t * b₁ * u t + θ t * b₂ * v t) at h3p
    linarith
  have hlhs_bound : (θ k / 16) * ‖X (k + 1) - Xstar‖ ^ 2 ≤
      θ k * a₁ * u (k + 1) + θ k * a₂ * v (k + 1) -
        θ k * L ^ 2 * α ^ 2 / (2 * (1 - η)) * ‖X (k + 1) - Xstar‖ ^ 2 := by
    have hmin : θ k * a₂ * ‖X (k + 1) - Xstar‖ ^ 2 ≤
        θ k * a₁ * u (k + 1) + θ k * a₂ * v (k + 1) := by
      rw [← huv_eq (k + 1)]
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2_le_a1 (hθ k).le)
        (sq_nonneg ‖consensusMat (X (k + 1)) - Xstar‖)]
    have hsub := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (1 / 16 : ℝ) ≤ a₂ - L ^ 2 * α ^ 2 / (2 * (1 - η)) by linarith) (hθ k).le)
      (sq_nonneg ‖X (k + 1) - Xstar‖)
    linarith [show θ k * (a₂ - L ^ 2 * α ^ 2 / (2 * (1 - η))) * ‖X (k + 1) - Xstar‖ ^ 2 =
      θ k * a₂ * ‖X (k + 1) - Xstar‖ ^ 2 -
        θ k * L ^ 2 * α ^ 2 / (2 * (1 - η)) * ‖X (k + 1) - Xstar‖ ^ 2 by ring]
  have hrhs_bound : θ 1 * b₁ * u 1 + θ 1 * b₂ * v 1 ≤ θ 1 * b₁ * ‖X 1 - Xstar‖ ^ 2 := by
    rw [← huv_eq 1]; linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb2_le_b1 (hθ 1).le) (sq_nonneg ‖disagreementMat (X 1)‖)]
  have hfinal := hlhs_bound.trans (h3p'.trans hrhs_bound)
  have hθk_eq : θ k = θ 1 * (1 + rsmEps n μ L dW α) ^ (k - 1) := by
    dsimp only [θ]; rw [← pow_add, Nat.add_sub_cancel' hk]
  have hb1_16 : 16 * b₁ = 8 + 4 * dW - 4 * dW * Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) := by
    dsimp only [b₁, η]; rw [rsmEta_def]; ring
  have hden_pos : 0 < (1 + rsmEps n μ L dW α) ^ (k - 1) := pow_pos h1pε_pos _
  have hθ1_pos : 0 < θ 1 := hθ 1
  rw [hθk_eq] at hfinal
  have hdiv := mul_le_mul_of_nonneg_left hfinal
    (show 0 ≤ 16 / (θ 1 * (1 + rsmEps n μ L dW α) ^ (k - 1)) by positivity)
  have hL_eq : 16 / (θ 1 * (1 + rsmEps n μ L dW α) ^ (k - 1)) *
      (θ 1 * (1 + rsmEps n μ L dW α) ^ (k - 1) / 16 * ‖X (k + 1) - Xstar‖ ^ 2) =
      ‖X (k + 1) - Xstar‖ ^ 2 := by field_simp [hθ1_pos.ne', hden_pos.ne']
  have hR_eq : 16 / (θ 1 * (1 + rsmEps n μ L dW α) ^ (k - 1)) * (θ 1 * b₁ * ‖X 1 - Xstar‖ ^ 2) =
      (8 + 4 * dW - 4 * dW * Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) /
        (1 + rsmEps n μ L dW α) ^ (k - 1) * ‖X 1 - Xstar‖ ^ 2 := by
    rw [← hb1_16]; field_simp [hθ1_pos.ne', hden_pos.ne']
  linarith

private lemma rsmAlpha_complexity_bounds {n : ℕ} {μ L σ dW : ℝ} (hn : 0 < n) (hμ : 0 < μ)
    (hL : 0 < L) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hdW : 0 ≤ dW) (hμ_le : μ ≤ n * L) :
    ((1 - σ ^ 2) / (36 * (1 + dW))) * (μ / (L ^ 2 * n)) ≤ rsmAlpha n μ L σ dW ∧
      rsmAlpha n μ L σ dW ≤ ((1 - σ ^ 2) / (16 * (1 + dW))) * (μ / (L ^ 2 * n)) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_sq : 0 < 1 - σ ^ 2 := sub_pos.mpr (by nlinarith)
  have hdW_ne : 1 + dW ≠ 0 := by positivity
  have hg1 : ((1 - σ ^ 2) / (36 * (1 + dW))) * (μ / (L ^ 2 * n)) ≤ rsmG1 n μ L σ dW := by
    rw [rsmG1_def]
    have hmul : 4 * (μ + 2 * n * L) ^ 2 * (1 + dW) ≤ 36 * n ^ 2 * L ^ 2 * (1 + dW) := by
      have h2 : (μ + 2 * n * L) ^ 2 ≤ (3 * n * L) ^ 2 := by
        nlinarith [show μ + 2 * n * L ≤ 3 * n * L by linarith]
      nlinarith
    rw [show (1 - σ ^ 2) / (36 * (1 + dW)) * (μ / (L ^ 2 * n)) =
      (n : ℝ) * μ * (1 - σ ^ 2) / (36 * n ^ 2 * L ^ 2 * (1 + dW)) by field_simp [hL.ne', hnpos.ne']]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hmul
  have hg2 : ((1 - σ ^ 2) / (36 * (1 + dW))) * (μ / (L ^ 2 * n)) ≤ rsmG2 n μ dW := by
    rw [rsmG2_def]
    have h1 : (1 - σ ^ 2) / (36 * (1 + dW)) ≤ (1 + dW) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show 1 ≤ (1 + dW) ^ 2 by nlinarith]
    have h2 : μ / (L ^ 2 * n) ≤ n / μ := by
      rw [div_le_div_iff₀ (by positivity) hμ]; nlinarith [show μ ^ 2 ≤ (n * L) ^ 2 by nlinarith]
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [show ((1 + dW) / 2) * (n / μ) = (n : ℝ) * (1 + dW) / (2 * μ) by ring]
  have hg3 : ((1 - σ ^ 2) / (36 * (1 + dW))) * (μ / (L ^ 2 * n)) ≤ rsmG3 n μ L dW := by
    rw [rsmG3_def]
    have hden : μ ^ 2 + L ^ 2 * (1 + dW) ^ 2 * (n : ℝ) ^ 2 ≤
        2 * L ^ 2 * (1 + dW) ^ 2 * (n : ℝ) ^ 2 := by
      have hμ2 : μ ^ 2 ≤ (n : ℝ) ^ 2 * L ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (1 + dW) ^ 2 by nlinarith)
        (show 0 ≤ L ^ 2 * (n : ℝ) ^ 2 by positivity)]
    have hlow := div_le_div_of_nonneg_left (show 0 ≤ μ * n * (1 + dW) by positivity)
      (by positivity) hden
    have heq : μ * n * (1 + dW) / (2 * L ^ 2 * (1 + dW) ^ 2 * (n : ℝ) ^ 2) =
        1 / (2 * (1 + dW)) * (μ / (L ^ 2 * n)) := by field_simp [hL.ne', hnpos.ne', hdW_ne]
    have hc_le : (1 - σ ^ 2) / (36 * (1 + dW)) ≤ 1 / (2 * (1 + dW)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith [mul_le_mul_of_nonneg_right hc_le (show 0 ≤ μ / (L ^ 2 * n) by positivity)]
  have hg4 : ((1 - σ ^ 2) / (36 * (1 + dW))) * (μ / (L ^ 2 * n)) ≤ rsmG4 n μ L := by
    rw [rsmG4_def]
    have hrad : Real.sqrt (4 * L ^ 2 * μ ^ 2 + 16 * (L * μ + 2 * n * L ^ 2) ^ 2) ≤
        36 * n * L ^ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hμ2 : μ ^ 2 ≤ (n : ℝ) ^ 2 * L ^ 2 := by nlinarith
      have h1 : L * μ ≤ n * L ^ 2 := by nlinarith
      have h2 : (L * μ + 2 * n * L ^ 2) ^ 2 ≤ (3 * n * L ^ 2) ^ 2 := by nlinarith
      nlinarith [show 4 * L ^ 2 * μ ^ 2 ≤ 4 * (n : ℝ) ^ 2 * L ^ 4 by nlinarith]
    have hlow := div_le_div_of_nonneg_left hμ.le (Real.sqrt_pos.mpr (by positivity)) hrad
    have hc : (1 - σ ^ 2) / (36 * (1 + dW)) ≤ 1 / 36 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ μ / (L ^ 2 * n) by positivity),
      show (1 / 36 : ℝ) * (μ / (L ^ 2 * n)) = μ / (36 * n * L ^ 2) by ring]
  refine ⟨by rw [rsmAlpha_def]; exact le_min hg1 (le_min hg2 (le_min hg3 hg4)), ?_⟩
  refine (rsmAlpha_le_rsmG1 n μ L σ dW).trans ?_; rw [rsmG1_def]
  have hden : 16 * n ^ 2 * L ^ 2 * (1 + dW) ≤ 4 * (μ + 2 * n * L) ^ 2 * (1 + dW) := by
    nlinarith [show 4 * n ^ 2 * L ^ 2 ≤ (μ + 2 * n * L) ^ 2 by nlinarith]
  have heq : (n : ℝ) * μ * (1 - σ ^ 2) / (16 * n ^ 2 * L ^ 2 * (1 + dW)) =
      (1 - σ ^ 2) / (16 * (1 + dW)) * (μ / (L ^ 2 * n)) := by
    field_simp [hL.ne', hnpos.ne', hdW_ne]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq heq

private lemma rsmEps_complexity_bounds {n : ℕ} {μ L σ dW : ℝ} (hn : 0 < n) (hμ : 0 < μ)
    (hL : 0 < L) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hdW : 0 ≤ dW) (hμ_le : μ ≤ n * L) :
    let α := rsmAlpha n μ L σ dW
    let γ := L / μ
    let c₄ := (1 - σ ^ 2) / (16 * (1 + dW))
    let c₅ := 7 * (1 - σ ^ 2) / (576 * (1 + dW) ^ 2)
    2 * c₅ / (γ ^ 2 * n ^ 2) ≤ rsmEps n μ L dW α ∧
      rsmEps n μ L dW α ≤ c₄ / (γ ^ 2 * n ^ 2) ∧ rsmEps n μ L dW α ≤ 1 / 16 := by
  intro α γ c₄ c₅
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_sq : 0 < 1 - σ ^ 2 := sub_pos.mpr (by nlinarith)
  have hσ_le1 : 1 - σ ^ 2 ≤ 1 := by nlinarith
  have hdW_ne : 1 + dW ≠ 0 := by positivity
  obtain ⟨hα_lb, hα_ub⟩ := rsmAlpha_complexity_bounds hn hμ hL hσ₀ hσ₁ hdW hμ_le
  have hα₀ : 0 < α := rsmAlpha_pos hn hμ hL hσ₀ hσ₁ hdW
  have h4 : 4 * L ^ 2 * α ^ 2 < 1 := four_mul_sq_mul_rsmAlpha_sq_lt_one hn hμ hL hσ₀ hσ₁ hdW
  have hη₀ : 0 < rsmEta L α := rsmEta_pos hL hα₀
  have hη₁ : rsmEta L α < 1 / 2 := rsmEta_lt_half h4
  have hε_eq : rsmEps n μ L dW α =
      (μ * α / n - rsmEta L α * (1 + dW)) / (1 + rsmEta L α * dW) := by
    have heq := rsm_a1_div_b1_eq (n := n) (μ := μ) (L := L) (dW := dW) (α := α) hn hdW
    dsimp only at heq
    have hb1 : 0 < (1 + rsmEta L α * dW) / 2 := by positivity
    have h1 : rsmEps n μ L dW α = ((1 - rsmEta L α) / 2 + μ / (2 * n) * α) /
        ((1 + rsmEta L α * dW) / 2) - 1 := by linarith
    rw [h1]; field_simp [hb1.ne', hnpos.ne']; ring
  have hη_mul : rsmEta L α < 2 * L ^ 2 * α ^ 2 := by
    have h1 := rsmEta_mul_one_sub_rsmEta h4.le
    nlinarith [show (1 / 2 : ℝ) < 1 - rsmEta L α by linarith]
  have hη_dW : rsmEta L α * (1 + dW) ≤ μ * α / (8 * n) := by
    have h2α : 2 * L ^ 2 * α * (1 + dW) ≤ μ / (8 * n) := by
      have hα_s := hα_ub.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hσ_le1 (by positivity)) (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hα_s (show 0 ≤ 2 * L ^ 2 * (1 + dW) by positivity)
      have heq : 2 * L ^ 2 * (1 + dW) * (1 / (16 * (1 + dW)) * (μ / (L ^ 2 * n))) =
          μ / (8 * n) := by field_simp [hL.ne', hnpos.ne', hdW_ne]; norm_num
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2α hα₀.le
    have h4' := mul_le_mul_of_nonneg_right hη_mul.le (show 0 ≤ 1 + dW by positivity)
    linarith [show 2 * L ^ 2 * α * (1 + dW) * α = 2 * L ^ 2 * α ^ 2 * (1 + dW) by ring,
      show μ / (8 * n) * α = μ * α / (8 * n) by ring]
  have hγ_eq : μ ^ 2 / (L ^ 2 * n ^ 2) = 1 / (γ ^ 2 * n ^ 2) := by
    dsimp only [γ]; field_simp [hL.ne', hμ.ne', hnpos.ne']
  have hε_lb : 2 * c₅ / (γ ^ 2 * n ^ 2) ≤ rsmEps n μ L dW α := by
    rw [hε_eq]
    have hnum : 7 / 8 * (μ * α / n) ≤ μ * α / n - rsmEta L α * (1 + dW) := by
      linarith [show μ * α / (8 * (n : ℝ)) = 1 / 8 * (μ * α / n) by ring]
    have hdiv1 : (7 / 8 * (μ * α / n)) / (1 + dW) ≤
        (μ * α / n - rsmEta L α * (1 + dW)) / (1 + rsmEta L α * dW) :=
      div_le_div₀ (by linarith [show 0 ≤ 7 / 8 * (μ * α / n) by positivity]) hnum (by positivity)
        (by nlinarith)
    have hmul : (7 / 8 * (μ * (((1 - σ ^ 2) / (36 * (1 + dW))) * (μ / (L ^ 2 * n))) / n)) /
        (1 + dW) ≤ (7 / 8 * (μ * α / n)) / (1 + dW) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hα_lb hμ.le) hnpos.le) (by norm_num))
        (by positivity)
    have heq : (7 / 8 * (μ * (((1 - σ ^ 2) / (36 * (1 + dW))) * (μ / (L ^ 2 * n))) / n)) /
        (1 + dW) = 2 * c₅ * (μ ^ 2 / (L ^ 2 * n ^ 2)) := by
      dsimp only [c₅]; field_simp [hL.ne', hnpos.ne', hdW_ne]; ring
    rw [hγ_eq] at heq
    linarith [show 2 * c₅ * (1 / (γ ^ 2 * n ^ 2)) = 2 * c₅ / (γ ^ 2 * n ^ 2) by ring]
  have hε_ub : rsmEps n μ L dW α ≤ c₄ / (γ ^ 2 * n ^ 2) := by
    rw [hε_eq]
    have hnum : μ * α / n - rsmEta L α * (1 + dW) ≤ μ * α / n := by
      linarith [show 0 ≤ rsmEta L α * (1 + dW) by positivity]
    have hdiv1 : (μ * α / n - rsmEta L α * (1 + dW)) / (1 + rsmEta L α * dW) ≤ μ * α / n := by
      rw [div_le_iff₀ (by positivity)]
      exact hnum.trans (le_mul_of_one_le_right (by positivity)
        (by nlinarith : 1 ≤ 1 + rsmEta L α * dW))
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hα_ub hμ.le) hnpos.le
    have heq : μ * (c₄ * (μ / (L ^ 2 * n))) / n = c₄ * (μ ^ 2 / (L ^ 2 * n ^ 2)) := by
      dsimp only [c₄]; ring
    rw [hγ_eq] at heq
    linarith [show c₄ * (1 / (γ ^ 2 * n ^ 2)) = c₄ / (γ ^ 2 * n ^ 2) by ring]
  have hγn_ge1 : 1 ≤ γ ^ 2 * n ^ 2 := by
    dsimp only [γ]; rw [div_pow, div_mul_eq_mul_div, one_le_div (by positivity)]
    nlinarith [show μ ^ 2 ≤ (n : ℝ) ^ 2 * L ^ 2 by nlinarith]
  have hc4_le : c₄ ≤ 1 / 16 := by dsimp only [c₄]; rw [div_le_iff₀ (by positivity)]; nlinarith
  exact ⟨hε_lb, hε_ub,
    hε_ub.trans ((div_le_self (by dsimp only [c₄]; positivity) hγn_ge1).trans hc4_le)⟩

/-- Explicit complexity and exponential convergence rate corollary for restricted strongly monotone
games with constant parameters `α = Θ(μ / (L² n))` and `λ = 1 - Θ(1 / (γ² n²))`, where
`γ = L / μ` is the condition number. -/
theorem cor_results_str_mon {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ}
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} {σ μ : ℝ}
    (X₀ : Matrix (Fin n) (Fin n) ℝ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hconv : IsConvexGame Ω J)
    (hlip : IsGlobalLipschitzGame J L_own L_other) (hW : IsConnectedMixingMatrix G W)
    (hσ : IsSpectralContraction W σ) (hσ₁ : σ < 1) (hμ : 0 < μ)
    (hxStar : IsNashEquilibrium Ω J xStar)
    (hstar : GameTheory.IsStarStronglyMonotoneAt Set.univ μ 1 xStar (pseudoGradient J)) :
    let L := lipConst L_own L_other
    let dW := ‖1 - W‖ ^ 2
    let α := rsmAlpha n μ L σ dW
    let lam := rsmLam n μ L dW α
    let γ := L / μ
    let c₁ := (1 - σ ^ 2) / (36 * (1 + dW))
    let c₂ := (1 - σ ^ 2) / (16 * (1 + dW))
    let c₃ := 7 * (1 - σ ^ 2) / (576 * (1 + dW) ^ 2)
    let c₄ := (1 - σ ^ 2) / (16 * (1 + dW))
    let c₅ := 7 * (1 - σ ^ 2) / (576 * (1 + dW) ^ 2)
    let C₀ := (17 / 16 : ℝ) * (8 + 4 * dW)
    0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧ 0 < C₀ ∧
      c₁ * (μ / (L ^ 2 * n)) ≤ α ∧ α ≤ c₂ * (μ / (L ^ 2 * n)) ∧
      0 < lam ∧ lam < 1 ∧
      1 - c₄ / (γ ^ 2 * n ^ 2) ≤ lam ∧ lam ≤ 1 - c₅ / (γ ^ 2 * n ^ 2) ∧
      Filter.Tendsto
        (admSeq Ω hconv.nonempty hconv.isClosed hconv.convex J W (fun _ ↦ α) (fun _ ↦ lam) X₀)
        Filter.atTop (𝓝 (consensusLift xStar)) ∧
      Filter.Tendsto
        (fun k ↦ diagVec (admSeq Ω hconv.nonempty hconv.isClosed hconv.convex J W
          (fun _ ↦ α) (fun _ ↦ lam) X₀ k))
        Filter.atTop (𝓝 xStar) ∧
      ∀ k ≥ 1,
        ‖admSeq Ω hconv.nonempty hconv.isClosed hconv.convex J W
            (fun _ ↦ α) (fun _ ↦ lam) X₀ (k + 1) - consensusLift xStar‖ ^ 2 ≤
          C₀ * ‖admSeq Ω hconv.nonempty hconv.isClosed hconv.convex J W
            (fun _ ↦ α) (fun _ ↦ lam) X₀ 1 - consensusLift xStar‖ ^ 2 *
            Real.exp (-(c₃ * k / (γ ^ 2 * n ^ 2))) := by
  intro L dW α lam γ c₁ c₂ c₃ c₄ c₅ C₀
  obtain ⟨i₀⟩ := hW.connected.nonempty
  have hn : 0 < n := Nat.zero_lt_of_lt i₀.isLt
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hL : 0 < L := lipConst_pos_of_isStarStronglyMonotoneAt hn hμ hstar hlip
  have hσ₀ : 0 ≤ σ := hσ.1
  have hdW : 0 ≤ dW := sq_nonneg _
  have hσ_sq : 0 < 1 - σ ^ 2 := sub_pos.mpr (by nlinarith)
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; positivity
  have hc₅ : 0 < c₅ := by dsimp only [c₅]; positivity
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  have hμ_le_sqrt : μ ≤ Real.sqrt n * L :=
    (le_pseudoGradLipConst_of_isStarStronglyMonotoneAt hn hstar hlip).trans
      (pseudoGradLipConst_le_sqrt_mul_lipConst L_own L_other)
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨hnpos.le, by nlinarith⟩
  have hμ_le_nL : μ ≤ n * L := hμ_le_sqrt.trans (mul_le_mul_of_nonneg_right hsqrt_le hL.le)
  obtain ⟨hα_lb, hα_ub⟩ := rsmAlpha_complexity_bounds hn hμ hL hσ₀ hσ₁ hdW hμ_le_nL
  obtain ⟨hε_lb, hε_ub, hε_16⟩ := rsmEps_complexity_bounds hn hμ hL hσ₀ hσ₁ hdW hμ_le_nL
  change 2 * c₅ / (γ ^ 2 * n ^ 2) ≤ rsmEps n μ L dW α at hε_lb
  change rsmEps n μ L dW α ≤ c₄ / (γ ^ 2 * n ^ 2) at hε_ub
  change rsmEps n μ L dW α ≤ 1 / 16 at hε_16
  have hmain := th_main_str X₀ hconv hlip hW hσ hσ₁ hμ hxStar hstar
  dsimp only at hmain
  have hε₀ : 0 < rsmEps n μ L dW α := hmain.1
  have hrate := hmain.2
  have hlam₀ : 0 < lam := by dsimp only [lam]; rw [rsmLam_def]; positivity
  have hlam₁ : lam < 1 := by dsimp only [lam]; rw [rsmLam_def, div_lt_one (by linarith)]; linarith
  have hlam_lb : 1 - c₄ / (γ ^ 2 * n ^ 2) ≤ lam := by
    have h1 : 1 - rsmEps n μ L dW α ≤ lam := by
      dsimp only [lam]; rw [rsmLam_def, le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (rsmEps n μ L dW α)]
    linarith
  have hlam_ub : lam ≤ 1 - c₅ / (γ ^ 2 * n ^ 2) := by
    have h1 : lam = 1 - rsmEps n μ L dW α / (1 + rsmEps n μ L dW α) := by
      dsimp only [lam]; rw [rsmLam_def]
      field_simp [(by linarith : 1 + rsmEps n μ L dW α ≠ 0)]; ring
    have h2 : rsmEps n μ L dW α / 2 ≤ rsmEps n μ L dW α / (1 + rsmEps n μ L dW α) :=
      div_le_div_of_nonneg_left hε₀.le (by linarith) (by linarith)
    linarith [show (2 * c₅ / (γ ^ 2 * (n : ℝ) ^ 2)) / 2 = c₅ / (γ ^ 2 * n ^ 2) by ring]
  let X := admSeq Ω hconv.nonempty hconv.isClosed hconv.convex J W (fun _ ↦ α) (fun _ ↦ lam) X₀
  have hnum_le : 8 + 4 * dW - 4 * dW * Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) ≤ 8 + 4 * dW := by
    linarith [mul_nonneg (show 0 ≤ 4 * dW by positivity)
      (Real.sqrt_nonneg (1 - 4 * L ^ 2 * α ^ 2))]
  have hexp_bound : ∀ k ≥ 1,
      ‖X (k + 1) - consensusLift xStar‖ ^ 2 ≤
        C₀ * ‖X 1 - consensusLift xStar‖ ^ 2 * Real.exp (-(c₃ * k / (γ ^ 2 * n ^ 2))) := by
    intro k hk
    have h1m_le_exp : 1 - c₃ / (γ ^ 2 * n ^ 2) ≤ Real.exp (-(c₃ / (γ ^ 2 * n ^ 2))) := by
      linarith [Real.add_one_le_exp (-(c₃ / (γ ^ 2 * n ^ 2)))]
    have hlam_pow : lam ^ k ≤ Real.exp (-(c₃ * k / (γ ^ 2 * n ^ 2))) :=
      (pow_le_pow_left₀ hlam₀.le (hlam_ub.trans h1m_le_exp) k).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hinv_eq : 1 / (1 + rsmEps n μ L dW α) ^ (k - 1) = (1 + rsmEps n μ L dW α) * lam ^ k := by
      dsimp only [lam]; rw [rsmLam_def, one_div_pow]
      have hpow : (1 + rsmEps n μ L dW α) ^ k =
          (1 + rsmEps n μ L dW α) * (1 + rsmEps n μ L dW α) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      rw [hpow]; have hne1 : 1 + rsmEps n μ L dW α ≠ 0 := by linarith
      field_simp [hne1, pow_ne_zero (k - 1) hne1]
    have hcoef_le : (8 + 4 * dW - 4 * dW * Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) *
        (1 + rsmEps n μ L dW α) ≤ C₀ := by
      calc (8 + 4 * dW - 4 * dW * Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) * (1 + rsmEps n μ L dW α)
          ≤ (8 + 4 * dW) * (17 / 16) :=
            mul_le_mul hnum_le (by linarith) (by linarith) (by positivity)
        _ = C₀ := by dsimp only [C₀]; ring
    calc ‖X (k + 1) - consensusLift xStar‖ ^ 2
        ≤ (8 + 4 * dW - 4 * dW * Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) /
            (1 + rsmEps n μ L dW α) ^ (k - 1) * ‖X 1 - consensusLift xStar‖ ^ 2 := hrate k hk
      _ = (8 + 4 * dW - 4 * dW * Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) *
            (1 + rsmEps n μ L dW α) * ‖X 1 - consensusLift xStar‖ ^ 2 * lam ^ k := by
          rw [div_eq_mul_one_div, hinv_eq]; ring
      _ ≤ C₀ * ‖X 1 - consensusLift xStar‖ ^ 2 * lam ^ k := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)) (pow_nonneg hlam₀.le k)
      _ ≤ C₀ * ‖X 1 - consensusLift xStar‖ ^ 2 * Real.exp (-(c₃ * k / (γ ^ 2 * n ^ 2))) :=
          mul_le_mul_of_nonneg_left hlam_pow (mul_nonneg hC₀.le (sq_nonneg _))
  have htend_X : Filter.Tendsto X Filter.atTop (𝓝 (consensusLift xStar)) := by
    have hlam_tend : Filter.Tendsto (fun m : ℕ ↦ (8 + 4 * dW) * ‖X 1 - consensusLift xStar‖ ^ 2 *
        lam ^ m) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hlam₀.le hlam₁)
    have hsq_shift : Filter.Tendsto (fun m : ℕ ↦ ‖X (m + 2) - consensusLift xStar‖ ^ 2)
        Filter.atTop (𝓝 0) := by
      refine squeeze_zero (fun m ↦ sq_nonneg _) (fun m ↦ ?_) hlam_tend
      have hinv_eq : 1 / (1 + rsmEps n μ L dW α) ^ m = lam ^ m := by
        dsimp only [lam]; rw [rsmLam_def, one_div_pow]
      calc ‖X (m + 2) - consensusLift xStar‖ ^ 2
          ≤ (8 + 4 * dW - 4 * dW * Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) /
              (1 + rsmEps n μ L dW α) ^ (m + 1 - 1) *
              ‖X 1 - consensusLift xStar‖ ^ 2 := hrate (m + 1) (by omega)
        _ = (8 + 4 * dW - 4 * dW * Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) *
              ‖X 1 - consensusLift xStar‖ ^ 2 * lam ^ m := by
            rw [Nat.add_sub_cancel, div_eq_mul_one_div, hinv_eq]; ring
        _ ≤ (8 + 4 * dW) * ‖X 1 - consensusLift xStar‖ ^ 2 * lam ^ m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum_le (sq_nonneg _))
              (pow_nonneg hlam₀.le m)
    have hsq_tend : Filter.Tendsto (fun k : ℕ ↦ ‖X k - consensusLift xStar‖ ^ 2)
        Filter.atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 2).mp hsq_shift
    have hnorm_tend : Filter.Tendsto (fun k : ℕ ↦ ‖X k - consensusLift xStar‖)
        Filter.atTop (𝓝 0) := by
      have hrt := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hsq_tend
      rw [Real.sqrt_zero] at hrt; exact hrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend
  have htend_diag : Filter.Tendsto (fun k ↦ diagVec (X k)) Filter.atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp htend_X)
    rw [← diagVec_consensusLift xStar, ← diagVec_sub]
    exact norm_diagVec_le (X k - consensusLift xStar)
  exact ⟨hc₁, hc₂, hc₅, hc₂, hc₅, hC₀, hα_lb, hα_ub, hlam₀, hlam₁, hlam_lb, hlam_ub,
    htend_X, htend_diag, hexp_bound⟩

end MainTheorems

/-! ### 4. Errata 1 and 3 Counterexamples -/

section Errata

private lemma lipConst_two_one_zero : lipConst (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 0) = 1 := by
  rw [lipConst_eq_sup' (by decide : 0 < 2)]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp) ?_
  exact (by simp : (1 : ℝ) ≤ Real.sqrt ((1 : ℝ) ^ 2 + 0 ^ 2)).trans
    (Finset.le_sup' (fun i : Fin 2 ↦ Real.sqrt ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2)) (Finset.mem_univ 0))

private def erratum1Omega : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (-1) 1
private noncomputable def erratum1Cost : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i ^ 2 / 2
private def erratum1SwapMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
private def erratum1X0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![-1, -1]]

private lemma erratum1Cost_update (i : Fin 2) (x : Fin 2 → ℝ) :
    (fun y ↦ erratum1Cost i (Function.update x i y)) = fun y : ℝ ↦ y ^ 2 / 2 := by
  ext y; simp [erratum1Cost]

private lemma convexOn_half_sq : ConvexOn ℝ Set.univ (fun y : ℝ ↦ y ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have h1a : 0 ≤ 1 - a := by linarith
  linarith [show 0 ≤ a * (1 - a) * (x - y) ^ 2 / 2 by positivity,
    show a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
      a * (1 - a) * (x - y) ^ 2 / 2 by rw [hb_eq]; ring]

private lemma partialDeriv_erratum1Cost (i : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv erratum1Cost i x = x i := by
  rw [partialDeriv_apply, erratum1Cost_update]
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (x i) (x i) := by
    convert (hasDerivAt_pow 2 (x i)).div_const 2 using 1; ring
  exact hd.deriv

/-- **Erratum 1 counterexample**: when the connected symmetric mixing matrix `W` has spectral
contraction factor `σ = 1` (e.g., the swap matrix on `K₂`), all standing hypotheses except
`σ < 1` hold, yet `rsmAlpha = 0`, `rsmEps = 0` (`¬ 0 < rsmEps ...`), and the iterates oscillate at
squared distance `4` from the unique Nash equilibrium `0`. -/
theorem erratum1_th_main_str_false :
    ∃ (Ω : Fin 2 → Set ℝ) (J : Fin 2 → (Fin 2 → ℝ) → ℝ) (L_own L_other : Fin 2 → ℝ)
      (G : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ) (σ μ : ℝ)
      (X₀ : Matrix (Fin 2) (Fin 2) ℝ) (xStar : EuclideanSpace ℝ (Fin 2))
      (hconv : IsConvexGame Ω J),
      IsBoundedGame Ω ∧ IsGlobalLipschitzGame J L_own L_other ∧
        IsConnectedMixingMatrix G W ∧ IsSpectralContraction W σ ∧ σ = 1 ∧ 0 < μ ∧
        IsNashEquilibrium Ω J xStar ∧
        GameTheory.IsStarStronglyMonotoneAt Set.univ μ 1 xStar (pseudoGradient J) ∧
        X₀ ∈ augActionSet Ω ∧
        let L := lipConst L_own L_other
        let dW := ‖1 - W‖ ^ 2
        let α := rsmAlpha 2 μ L σ dW
        let lam := rsmLam 2 μ L dW α
        let X := admSeq Ω hconv.nonempty hconv.isClosed hconv.convex J W (fun _ ↦ α)
          (fun _ ↦ lam) X₀
        rsmEps 2 μ L dW α = 0 ∧ ¬ 0 < rsmEps 2 μ L dW α ∧
          (∀ k, X (k + 1) = W ^ (k + 1) * X₀) ∧
          (∀ k, ‖X (k + 1) - consensusLift xStar‖ ^ 2 = 4) ∧
          ¬ Filter.Tendsto X Filter.atTop (𝓝 (consensusLift xStar)) := by
  let L_own : Fin 2 → ℝ := fun _ ↦ 1
  let L_other : Fin 2 → ℝ := fun _ ↦ 0
  have hconv : IsConvexGame erratum1Omega erratum1Cost := ⟨fun _ ↦ ⟨0, by simp [erratum1Omega]⟩,
    fun _ ↦ isClosed_Icc, fun _ ↦ convex_Icc _ _, fun i x ↦ by
      rw [erratum1Cost_update]; exact ⟨convexOn_half_sq, (contDiff_id.pow 2).div_const 2⟩⟩
  have hbdd : IsBoundedGame erratum1Omega := fun _ ↦ Metric.isBounded_Icc (-1) 1
  have hlip : IsGlobalLipschitzGame erratum1Cost L_own L_other := by
    refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun i x y₁ y₂ _ _ ↦ ?_, fun i y _ x₁ x₂ ↦ ?_⟩
    · rw [partialDeriv_erratum1Cost, partialDeriv_erratum1Cost]
      simp only [Function.update_self, L_own, one_mul, le_refl]
    · rw [partialDeriv_erratum1Cost, partialDeriv_erratum1Cost]
      simp only [Function.update_self, sub_self, abs_zero, L_other, zero_mul, le_refl]
  have hW : IsConnectedMixingMatrix (⊤ : SimpleGraph (Fin 2)) erratum1SwapMat := by
    refine ⟨⟨fun u v ↦ ?_⟩, fun i j ↦ ?_, ?_, fun i ↦ ?_, fun i j _ ↦ ?_⟩
    · fin_cases u <;> fin_cases v
      exacts [.rfl, SimpleGraph.Adj.reachable (by decide),
        SimpleGraph.Adj.reachable (by decide), .rfl]
    · fin_cases i <;> fin_cases j <;> simp [erratum1SwapMat]
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> simp [erratum1SwapMat, Fin.sum_univ_two]
    · fin_cases i <;> fin_cases j <;> simp [erratum1SwapMat]
  have hσ : IsSpectralContraction erratum1SwapMat 1 := by
    refine ⟨zero_le_one, fun x ↦ ?_⟩
    have hvec : WithLp.toLp 2 (erratum1SwapMat *ᵥ WithLp.ofLp x) -
          WithLp.toLp 2 (Matrix.completeConsensus (Fin 2) *ᵥ WithLp.ofLp x) =
        -(x - WithLp.toLp 2 (Matrix.completeConsensus (Fin 2) *ᵥ WithLp.ofLp x)) := by
      ext i; fin_cases i <;>
      · simp only [PiLp.sub_apply, PiLp.neg_apply, Matrix.mulVec, dotProduct, erratum1SwapMat,
          Matrix.of_apply, Matrix.completeConsensus_apply, Fintype.card_fin, Fin.sum_univ_two]
        norm_num; ring
    rw [hvec, norm_neg, one_mul]
  have hne0 : IsNashEquilibrium erratum1Omega erratum1Cost 0 := by
    refine ⟨fun _ ↦ by simp [erratum1Omega], fun i y _ ↦ ?_⟩
    simp only [erratum1Cost, PiLp.zero_apply, Function.update_self, zero_pow two_ne_zero, zero_div]
    positivity
  have hstar : GameTheory.IsStarStronglyMonotoneAt Set.univ 1 1 0
      (pseudoGradient erratum1Cost) := by
    rw [GameTheory.isStarStronglyMonotoneAt_one_iff]; intro x _
    rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      one_mul]
    simp only [PiLp.sub_apply, PiLp.zero_apply, sub_zero, pseudoGradient_apply,
      partialDeriv_erratum1Cost, RCLike.inner_apply, conj_trivial, ← sq]
    exact le_rfl
  have hX₀ : erratum1X0 ∈ augActionSet erratum1Omega := fun i ↦ by
    fin_cases i <;> simp [erratum1X0, erratum1Omega]
  have hL_eq : lipConst L_own L_other = 1 := lipConst_two_one_zero
  let dW := ‖1 - erratum1SwapMat‖ ^ 2
  have hdW_eq : dW = 4 := by
    dsimp only [dW]; rw [frobenius_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [erratum1SwapMat]; norm_num
  have hα_eq : rsmAlpha 2 1 (lipConst L_own L_other) 1 dW = 0 := by
    rw [rsmAlpha_def, hL_eq, hdW_eq, show rsmG1 2 1 1 1 4 = 0 by rw [rsmG1_def]; norm_num]
    exact min_eq_left (le_min (rsmG2_pos (by decide : 0 < 2) one_pos (by norm_num)).le
      (le_min (rsmG3_pos (by decide : 0 < 2) one_pos (by norm_num)).le
        (rsmG4_pos (by decide : 0 < 2) one_pos one_pos).le))
  have hε_eq : rsmEps 2 1 (lipConst L_own L_other) dW
      (rsmAlpha 2 1 (lipConst L_own L_other) 1 dW) = 0 := by
    rw [hα_eq, hL_eq, hdW_eq, rsmEps_def]; norm_num
  let α := rsmAlpha 2 1 (lipConst L_own L_other) 1 dW
  let lam := rsmLam 2 1 (lipConst L_own L_other) dW α
  let X := admSeq erratum1Omega hconv.nonempty hconv.isClosed hconv.convex erratum1Cost
    erratum1SwapMat (fun _ ↦ α) (fun _ ↦ lam) erratum1X0
  have hWX0_eq : erratum1SwapMat * erratum1X0 = -erratum1X0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [erratum1SwapMat, erratum1X0, Matrix.mul_apply, Fin.sum_univ_two]
  have hpow_mem : ∀ m : ℕ, erratum1SwapMat ^ m * erratum1X0 ∈ augActionSet erratum1Omega := by
    intro m; induction m with
    | zero => simpa only [pow_zero, one_mul] using hX₀
    | succ m ih =>
      rw [show erratum1SwapMat ^ (m + 1) * erratum1X0 = -(erratum1SwapMat ^ m * erratum1X0) by
        rw [pow_succ, mul_assoc, hWX0_eq, Matrix.mul_neg]]
      intro i; have hi := ih i; simp only [Matrix.neg_apply, erratum1Omega, Set.mem_Icc] at hi ⊢
      exact ⟨by linarith, by linarith⟩
  have hX_eq : ∀ k : ℕ, X k = erratum1SwapMat ^ k * erratum1X0 := by
    intro k; induction k with
    | zero => rw [show X 0 = erratum1X0 from admSeq_zero _ _ _ _ _ _ _ _ _, pow_zero, one_mul]
    | succ k ih =>
      rcases k with rfl | k
      · rw [show X 1 = erratum1SwapMat * erratum1X0 from admSeq_one _ _ _ _ _ _ _ _ _, pow_one]
      · have hk1 : 1 ≤ k + 1 := by omega
        change X ((k + 1) + 1) = erratum1SwapMat ^ ((k + 1) + 1) * erratum1X0
        dsimp only [X]; rw [admSeq_succ _ _ _ _ _ _ _ _ _ hk1, admHat_def]
        have hstep : admSeq erratum1Omega hconv.nonempty hconv.isClosed hconv.convex erratum1Cost
            erratum1SwapMat (fun _ ↦ α) (fun _ ↦ lam) erratum1X0 (k + 1) = X (k + 1) := rfl
        rw [hstep, ih, show α = 0 from hα_eq, zero_smul, sub_zero, ← Matrix.mul_assoc, ← pow_succ']
        exact GameTheory.hilbertProjection_eq_self (nonempty_augActionSet hconv.nonempty)
          (isComplete_augActionSet hconv.isClosed)
          (convex_matrix_frobenius (convex_augActionSet hconv.convex)) (hpow_mem (k + 2))
  have hnorm_pow : ∀ m : ℕ, ‖erratum1SwapMat ^ m * erratum1X0‖ ^ 2 = 4 := by
    intro m; induction m with
    | zero =>
      rw [pow_zero, one_mul, frobenius_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]; simp [erratum1X0]; norm_num
    | succ m ih =>
      rw [show erratum1SwapMat ^ (m + 1) * erratum1X0 = -(erratum1SwapMat ^ m * erratum1X0) by
        rw [pow_succ, mul_assoc, hWX0_eq, Matrix.mul_neg], norm_neg, ih]
  have hnorm_X : ∀ k : ℕ, ‖X (k + 1) - consensusLift 0‖ ^ 2 = 4 := fun k ↦ by
    rw [hX_eq (k + 1), consensusLift_zero, sub_zero, hnorm_pow (k + 1)]
  have hnot_tend : ¬ Filter.Tendsto X Filter.atTop (𝓝 (consensusLift 0)) := by
    intro htend
    have hnorm_tend : Filter.Tendsto (fun k ↦ ‖X (k + 1) - consensusLift 0‖ ^ 2)
        Filter.atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero] using ((tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_iff_norm_sub_tendsto_zero.mp htend)).pow 2
    have h4_eq : (4 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds (hnorm_tend.congr hnorm_X)
    norm_num at h4_eq
  exact ⟨erratum1Omega, erratum1Cost, L_own, L_other, (⊤ : SimpleGraph (Fin 2)), erratum1SwapMat,
    1, 1, erratum1X0, 0, hconv, hbdd, hlip, hW, hσ, rfl, one_pos, hne0, hstar, hX₀,
    hε_eq, by rw [hε_eq]; exact lt_irrefl 0, fun k ↦ hX_eq (k + 1), hnorm_X, hnot_tend⟩

private def erratum3Omega : Fin 2 → Set ℝ := fun _ ↦ Set.Icc 0 1
private noncomputable def erratum3Phi (y : ℝ) : ℝ := y ^ 2 / 2 + 500 * (max (-y) 0) ^ 2
private noncomputable def erratum3Cost : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ erratum3Phi (x i)
private noncomputable def erratum3X0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -(1 / 100)], ![-(1 / 100), 0]]

private lemma erratum3Cost_update (i : Fin 2) (x : Fin 2 → ℝ) :
    (fun y ↦ erratum3Cost i (Function.update x i y)) = erratum3Phi := by ext y; simp [erratum3Cost]

private lemma convexOn_erratum3Phi : ConvexOn ℝ Set.univ erratum3Phi := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul, erratum3Phi]; have hb_eq : b = 1 - a := by linarith
  have hsq1 : (a * x + b * y) ^ 2 / 2 ≤ a * (x ^ 2 / 2) + b * (y ^ 2 / 2) := by
    linarith [show 0 ≤ a * b * (x - y) ^ 2 / 2 by positivity,
      show a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
        a * b * (x - y) ^ 2 / 2 by rw [hb_eq]; ring]
  have hmax_le : max (-(a * x + b * y)) 0 ≤ a * max (-x) 0 + b * max (-y) 0 := max_le
    (by calc -(a * x + b * y) = a * (-x) + b * (-y) := by ring
      _ ≤ a * max (-x) 0 + b * max (-y) 0 := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have hsq2 : (max (-(a * x + b * y)) 0) ^ 2 ≤ a * (max (-x) 0) ^ 2 + b * (max (-y) 0) ^ 2 := by
    have h1 := pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
    linarith [show 0 ≤ a * b * (max (-x) 0 - max (-y) 0) ^ 2 by positivity,
      show a * (max (-x) 0) ^ 2 + b * (max (-y) 0) ^ 2 - (a * max (-x) 0 + b * max (-y) 0) ^ 2 =
        a * b * (max (-x) 0 - max (-y) 0) ^ 2 by rw [hb_eq]; ring]
  linarith

private lemma hasDerivAt_erratum3Phi (y : ℝ) :
    HasDerivAt erratum3Phi (y - 1000 * max (-y) 0) y := by
  rcases lt_trichotomy y 0 with hy_lt | rfl | hy_gt
  · have hev : erratum3Phi =ᶠ[𝓝 y] fun z : ℝ ↦ (1001 / 2) * z ^ 2 := by
      filter_upwards [Iio_mem_nhds hy_lt] with z hz
      rw [erratum3Phi, max_eq_left (by linarith [Set.mem_Iio.mp hz] : 0 ≤ -z)]; ring
    have hd : HasDerivAt (fun z : ℝ ↦ (1001 / 2) * z ^ 2) (1001 * y) y := by
      convert (hasDerivAt_pow 2 y).const_mul (1001 / 2 : ℝ) using 1; ring
    exact (hd.congr_of_eventuallyEq hev).congr_deriv
      (by rw [max_eq_left (by linarith : 0 ≤ -y)]; ring)
  · rw [hasDerivAt_iff_tendsto_slope]
    have h0 : erratum3Phi 0 = 0 := by simp [erratum3Phi]
    have hbound : ∀ t : ℝ, ‖slope erratum3Phi 0 t‖ ≤ (1001 / 2) * ‖t‖ := by
      intro t; rcases eq_or_ne t 0 with rfl | ht
      · simp
      · rw [slope_def_field, sub_zero, h0, sub_zero]
        have hphi_nonneg : 0 ≤ erratum3Phi t := by dsimp only [erratum3Phi]; positivity
        have hmax_sq : (max (-t) 0) ^ 2 ≤ t ^ 2 := by
          rcases le_total t 0 with hle | hge
          · rw [max_eq_left (by linarith : 0 ≤ -t), neg_sq]
          · rw [max_eq_right (by linarith : -t ≤ 0), zero_pow two_ne_zero]; positivity
        have hphi_le : erratum3Phi t ≤ (1001 / 2) * t ^ 2 := by dsimp only [erratum3Phi]; linarith
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hphi_nonneg, Real.norm_eq_abs,
          div_le_iff₀ (abs_pos.mpr ht)]
        calc erratum3Phi t ≤ (1001 / 2) * t ^ 2 := hphi_le
          _ = (1001 / 2) * |t| * |t| := by rw [← sq_abs t]; ring
    have hlim : Tendsto (fun t : ℝ ↦ (1001 / 2) * ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1001 / 2 : ℝ))).mul
        (continuous_norm.continuousAt (x := (0 : ℝ)) |>.mono_left nhdsWithin_le_nhds)
    simpa only [neg_zero, max_self, mul_zero, sub_zero] using
      squeeze_zero_norm' (Eventually.of_forall hbound) hlim
  · have hev : erratum3Phi =ᶠ[𝓝 y] fun z : ℝ ↦ z ^ 2 / 2 := by
      filter_upwards [Ioi_mem_nhds hy_gt] with z hz
      rw [erratum3Phi, max_eq_right (by linarith [Set.mem_Ioi.mp hz] : -z ≤ 0)]; ring
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
    exact (hd.congr_of_eventuallyEq hev).congr_deriv
      (by rw [max_eq_right (by linarith : -y ≤ 0)]; ring)

private lemma contDiff_erratum3Phi : ContDiff ℝ 1 erratum3Phi := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_erratum3Phi y).differentiableAt, ?_⟩
  rw [show deriv erratum3Phi = fun y : ℝ ↦ y - 1000 * max (-y) 0 from
    funext fun y ↦ (hasDerivAt_erratum3Phi y).deriv]
  fun_prop

private lemma partialDeriv_erratum3Cost (i : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv erratum3Cost i x = x i - 1000 * max (-(x i)) 0 := by
  rw [partialDeriv_apply, erratum3Cost_update, (hasDerivAt_erratum3Phi (x i)).deriv]

private lemma isConnectedMixingMatrix_completeConsensus_two :
    IsConnectedMixingMatrix (⊤ : SimpleGraph (Fin 2)) (Matrix.completeConsensus (Fin 2)) := by
  refine ⟨⟨fun u v ↦ ?_⟩, fun i j ↦ ?_, Matrix.isSymm_completeConsensus (Fin 2),
    fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases u <;> fin_cases v
    exacts [.rfl, SimpleGraph.Adj.reachable (by decide),
      SimpleGraph.Adj.reachable (by decide), .rfl]
  · simp [Matrix.completeConsensus_apply]
  · simp [Matrix.completeConsensus_apply]
  · simp [Matrix.completeConsensus_apply, hij]

/-- **Erratum 3 counterexample**: under local Lipschitz continuity `IsLipschitzGame Ω` alone (even
for a globally `C¹` convex, bounded, `1`-strongly monotone game with `completeConsensus` mixing),
evaluating `augPseudoGradient` at out-of-domain mixed iterates breaks the geometric convergence
bound already at `k = 1`. -/
theorem erratum3_th_main_str_false :
    ∃ (Ω : Fin 2 → Set ℝ) (J : Fin 2 → (Fin 2 → ℝ) → ℝ) (L_own L_other : Fin 2 → ℝ)
      (G : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ) (σ μ : ℝ)
      (X₀ : Matrix (Fin 2) (Fin 2) ℝ) (xStar : EuclideanSpace ℝ (Fin 2))
      (hconv : IsConvexGame Ω J),
      IsBoundedGame Ω ∧ IsLipschitzGame Ω J L_own L_other ∧
        IsConnectedMixingMatrix G W ∧ IsSpectralContraction W σ ∧ σ < 1 ∧ 0 < μ ∧
        IsNashEquilibrium Ω J xStar ∧
        GameTheory.IsStarStronglyMonotoneAt Set.univ μ 1 xStar (pseudoGradient J) ∧
        X₀ ∈ augActionSet Ω ∧
        let L := lipConst L_own L_other
        let dW := ‖1 - W‖ ^ 2
        let α := rsmAlpha 2 μ L σ dW
        let lam := rsmLam 2 μ L dW α
        let X := admSeq Ω hconv.nonempty hconv.isClosed hconv.convex J W (fun _ ↦ α)
          (fun _ ↦ lam) X₀
        0 < rsmEps 2 μ L dW α ∧ X 1 ∉ augActionSet Ω ∧
          (8 + 4 * dW - 4 * dW * Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) /
              (1 + rsmEps 2 μ L dW α) ^ (1 - 1) * ‖X 1 - consensusLift xStar‖ ^ 2 <
            ‖X (1 + 1) - consensusLift xStar‖ ^ 2 := by
  let L_own : Fin 2 → ℝ := fun _ ↦ 1
  let L_other : Fin 2 → ℝ := fun _ ↦ 0
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.completeConsensus (Fin 2)
  have hconv : IsConvexGame erratum3Omega erratum3Cost := ⟨fun _ ↦ ⟨0, by simp [erratum3Omega]⟩,
    fun _ ↦ isClosed_Icc, fun _ ↦ convex_Icc _ _, fun i x ↦ by
      rw [erratum3Cost_update]; exact ⟨convexOn_erratum3Phi, contDiff_erratum3Phi⟩⟩
  have hbdd : IsBoundedGame erratum3Omega := fun _ ↦ Metric.isBounded_Icc 0 1
  have hlip : IsLipschitzGame erratum3Omega erratum3Cost L_own L_other := by
    refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun i x y₁ y₂ hy₁ hy₂ ↦ ?_, fun i y _ x₁ x₂ ↦ ?_⟩
    · rw [partialDeriv_erratum3Cost, partialDeriv_erratum3Cost]
      simp only [Function.update_self, max_eq_right (by linarith [hy₁.1] : -y₁ ≤ 0),
        max_eq_right (by linarith [hy₂.1] : -y₂ ≤ 0), mul_zero, sub_zero, L_own, one_mul, le_refl]
    · rw [partialDeriv_erratum3Cost, partialDeriv_erratum3Cost]
      simp only [Function.update_self, sub_self, abs_zero, L_other, zero_mul, le_refl]
  have hW := isConnectedMixingMatrix_completeConsensus_two
  have hσ := isSpectralContraction_completeConsensus 2
  have hne0 : IsNashEquilibrium erratum3Omega erratum3Cost 0 := by
    refine ⟨fun _ ↦ by simp [erratum3Omega], fun i y _ ↦ ?_⟩
    simp only [erratum3Cost, PiLp.zero_apply, Function.update_self, erratum3Phi,
      zero_pow two_ne_zero, zero_div, neg_zero, max_self, mul_zero, add_zero]; positivity
  have hstar : GameTheory.IsStarStronglyMonotoneAt Set.univ 1 1 0
      (pseudoGradient erratum3Cost) := by
    rw [GameTheory.isStarStronglyMonotoneAt_one_iff]; intro x _
    rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      one_mul]
    simp only [PiLp.sub_apply, PiLp.zero_apply, sub_zero, pseudoGradient_apply,
      partialDeriv_erratum3Cost, neg_zero, max_self, mul_zero, RCLike.inner_apply, conj_trivial]
    have h0 : ∀ a : ℝ, a ^ 2 ≤ a * (a - 1000 * max (-a) 0) := fun a ↦ by
      rcases le_total a 0 with ha | ha
      · rw [max_eq_left (by linarith : 0 ≤ -a)]; nlinarith
      · rw [max_eq_right (by linarith : -a ≤ 0), mul_zero, sub_zero, sq]
    exact add_le_add (h0 (x 0)) (h0 (x 1))
  have hX₀ : erratum3X0 ∈ augActionSet erratum3Omega := fun i ↦ by
    fin_cases i <;> simp [erratum3X0, erratum3Omega]
  have hL_eq : lipConst L_own L_other = 1 := lipConst_two_one_zero
  let dW := ‖1 - W‖ ^ 2
  have hdW_eq : dW = 1 := by
    dsimp only [dW]; rw [frobenius_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [W, Matrix.completeConsensus_apply, Matrix.sub_apply]; norm_num
  have hα_eq : rsmAlpha 2 1 (lipConst L_own L_other) 0 dW = 1 / 100 := by
    rw [rsmAlpha_def, hL_eq, hdW_eq, show rsmG1 2 1 1 0 1 = 1 / 100 by rw [rsmG1_def]; norm_num]
    have hg4 : (1 / 100 : ℝ) ≤ rsmG4 2 1 1 := by
      rw [rsmG4_def, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : Real.sqrt (4 * 1 ^ 2 * 1 ^ 2 + 16 * (1 * 1 + 2 * (2 : ℕ) * 1 ^ 2) ^ 2) ≤ 100 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      norm_num at hsq ⊢; linarith
    exact min_eq_left (le_min (by rw [rsmG2_def]; norm_num)
      (le_min (by rw [rsmG3_def]; norm_num) hg4))
  let α := rsmAlpha 2 1 (lipConst L_own L_other) 0 dW
  let lam := rsmLam 2 1 (lipConst L_own L_other) dW α
  have hε_pos : 0 < rsmEps 2 1 (lipConst L_own L_other) dW α := by
    dsimp only [α]; rw [hα_eq, hL_eq, hdW_eq, rsmEps_def]
    have hrad_gt : (999 / 1000 : ℝ) < Real.sqrt (1 - 4 * 1 ^ 2 * (1 / 100) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hrad_le : Real.sqrt (1 - 4 * 1 ^ 2 * (1 / 100) ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; norm_num
    exact div_pos (by linarith) (by linarith)
  let X := admSeq erratum3Omega hconv.nonempty hconv.isClosed hconv.convex erratum3Cost W
    (fun _ ↦ α) (fun _ ↦ lam) erratum3X0
  let H := admHat erratum3Omega hconv.nonempty hconv.isClosed hconv.convex erratum3Cost W
    (fun _ ↦ α) (fun _ ↦ lam) erratum3X0
  have hX1_eq : X 1 = Matrix.of ![![-(1 / 200 : ℝ), -(1 / 200)], ![-(1 / 200), -(1 / 200)]] := by
    ext i j; dsimp only [X]; rw [admSeq_one, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.completeConsensus_apply, erratum3X0] <;> norm_num
  have hX1_not_mem : X 1 ∉ augActionSet erratum3Omega := fun hmem ↦ by
    have h0 := (hmem 0).1; rw [hX1_eq] at h0; norm_num at h0
  have hH1_eq : H 1 = X 1 := by
    ext i j; change (W * X 1) i j = X 1 i j; rw [Matrix.mul_apply, Fin.sum_univ_two, hX1_eq]
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.completeConsensus_apply] <;> norm_num
  have hX2_diag : ∀ i : Fin 2, X 2 i i = 901 / 20000 := fun i ↦ by
    change admSeq erratum3Omega hconv.nonempty hconv.isClosed hconv.convex erratum3Cost W
      (fun _ ↦ α) (fun _ ↦ lam) erratum3X0 (1 + 1) i i = 901 / 20000
    rw [admSeq_diag_eq _ hconv.nonempty hconv.isClosed hconv.convex _ _ _ _ _ le_rfl i]
    change GameTheory.hilbertProjection (erratum3Omega i) (hconv.nonempty i)
        (hconv.isClosed i).isComplete (hconv.convex i)
        (H 1 i i - α * (partialDeriv erratum3Cost i (H 1 i) +
          lam * (partialDeriv erratum3Cost i (X 1 i) -
            partialDeriv erratum3Cost i (H 0 i)))) = 901 / 20000
    rw [show H 0 = X 1 from rfl, hH1_eq, sub_self, mul_zero, add_zero, partialDeriv_erratum3Cost]
    have hX1_ii : X 1 i i = -(1 / 200 : ℝ) := by rw [hX1_eq]; fin_cases i <;> simp
    rw [hX1_ii, max_eq_left (by norm_num : (0 : ℝ) ≤ -(-(1 / 200))),
      show -(1 / 200 : ℝ) - α * (-(1 / 200) - 1000 * -(-(1 / 200))) = 901 / 20000 by
        dsimp only [α]; rw [hα_eq]; norm_num]
    exact GameTheory.hilbertProjection_eq_self (hconv.nonempty i) (hconv.isClosed i).isComplete
      (hconv.convex i) (by simp [erratum3Omega]; norm_num)
  have hX2_off : ∀ {i j : Fin 2}, i ≠ j → X 2 i j = -(1 / 200 : ℝ) := fun {i j} hij ↦ by
    change admSeq erratum3Omega hconv.nonempty hconv.isClosed hconv.convex erratum3Cost W
      (fun _ ↦ α) (fun _ ↦ lam) erratum3X0 (1 + 1) i j = -(1 / 200)
    rw [admSeq_offdiag_eq _ hconv.nonempty hconv.isClosed hconv.convex _ _ _ _ _ le_rfl hij]
    change H 1 i j = -(1 / 200); rw [hH1_eq, hX1_eq]; fin_cases i <;> fin_cases j <;> simp_all
  have hX2_eq : X 2 = Matrix.of ![![901 / 20000, -(1 / 200)], ![-(1 / 200), 901 / 20000]] := by
    ext i j; fin_cases i <;> fin_cases j
    exacts [hX2_diag 0, hX2_off (by decide), hX2_off (by decide), hX2_diag 1]
  have hnorm_X1_sq : ‖X 1 - consensusLift 0‖ ^ 2 = 1 / 10000 := by
    rw [consensusLift_zero, sub_zero, frobenius_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hX1_eq]; norm_num
  have hnorm_X2_sq : ‖X 2 - consensusLift 0‖ ^ 2 = 821801 / 200000000 := by
    rw [consensusLift_zero, sub_zero, frobenius_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hX2_eq]; norm_num
  have hcontra :
      (8 + 4 * dW - 4 * dW * Real.sqrt (1 - 4 * lipConst L_own L_other ^ 2 * α ^ 2)) /
          (1 + rsmEps 2 1 (lipConst L_own L_other) dW α) ^ (1 - 1) *
          ‖X 1 - consensusLift 0‖ ^ 2 < ‖X (1 + 1) - consensusLift 0‖ ^ 2 := by
    rw [Nat.sub_self, pow_zero, div_one, hdW_eq, hnorm_X1_sq]
    change (8 + 4 * 1 - 4 * 1 * Real.sqrt (1 - 4 * lipConst L_own L_other ^ 2 * α ^ 2)) *
        (1 / 10000) < ‖X 2 - consensusLift 0‖ ^ 2
    rw [hnorm_X2_sq]; nlinarith [Real.sqrt_nonneg (1 - 4 * lipConst L_own L_other ^ 2 * α ^ 2)]
  exact ⟨erratum3Omega, erratum3Cost, L_own, L_other, (⊤ : SimpleGraph (Fin 2)), W, 0, 1,
    erratum3X0, 0, hconv, hbdd, hlip, hW, hσ, zero_lt_one, one_pos, hne0, hstar, hX₀,
    hε_pos, hX1_not_mem, hcontra⟩

end Errata

end Papers.arxiv_2507_11703
