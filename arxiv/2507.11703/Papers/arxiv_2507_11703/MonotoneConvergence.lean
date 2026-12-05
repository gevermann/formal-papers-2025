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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases

/-!
# Convergence of the Accelerated Direct Method in Merely Monotone Games

This module formalizes Section 4.1 and Appendix A of Tatiana Tatarenko and Angelia Nedić,
*"Fast Distributed Nash Equilibrium Seeking in Monotone Games"* (`arXiv:2507.11703`,
`automatica.tex`), under standard Lean axioms.

## Main declarations

- **Monotone three-point inequalities**: `lem_3point_mon` and `lem_3point_mon_with_mismatch`.
- **Weighted iterate average**: `admAvg`, `admAvg_def`, `admAvg_mem_jointSet`,
  `inner_pseudoGradient_admAvg_sub_eq`.
- **Main sublinear gap convergence and Nash limit points**: `th_main_of_eight_mul_sq_le_one`,
  `th_main`, and `th_main_cluster_point_nash`.
- **Erratum 4, Appendix A note, and repaired Corollary 1**: `erratum4_cor_results_mon_false`,
  `erratum5_app1_tele_false`, `cor_results_mon`, and `cor_results_mon_eps_nash`.

## Source correspondence

Anchored to `automatica.tex` (lines 714–815 and 1007–1027):

- `\label{lem:3point_mon}`, `\label{eq:3point_mon}`: `lem_3point_mon`,
  `lem_3point_mon_with_mismatch`.
- `\label{eq:av}`: `admAvg`, `admAvg_def`, `admAvg_mem_jointSet`,
  `inner_pseudoGradient_admAvg_sub_eq`.
- `\label{th:main}` and Appendix A: `th_main_of_eight_mul_sq_le_one`, `th_main`,
  `th_main_cluster_point_nash`, `erratum5_app1_tele_false`.
- `\label{cor:results_mon}`: `erratum4_cor_results_mon_false`, `cor_results_mon`,
  `cor_results_mon_eps_nash`.

## Mathematical remarks

In Corollary 1, the step-size and extrapolation choices `α_t = A / (t + 1)^(1/2 + ε/2)` and
`λ_t = (t / (t + 1))^(1/2 + ε)` correspond to `a = 1/2 + ε/2` and `b = ε/2` in Theorem 1, whereas
the stated averaging weight `θ_t = 1 / (t + 1)^ε` makes `∑_{t≥1} θ_t α_t` summable for
`ε ∈ (1/3, 1/2)` (for example `ε = 2/5`, with `p = 1/2 + 3ε/2 > 1`), so `admAvg` places positive
asymptotic mass on early iterates and the gap function can remain bounded away from zero; see
`erratum4_cor_results_mon_false`. Using the matching weight `θ_t = 1 / (t + 1)^(ε/2)` restores the
`O((k + 1)^{-(1/2 - ε)})` gap rate, cluster-point Nash convergence, and
`O((k + 1)^{-(1/4 - ε/2)})`-approximate Nash bounds (`cor_results_mon` and
`cor_results_mon_eps_nash`). Separately, Appendix A claims `θ_{t+1} α_{t+1} λ_{t+1} = θ_t α_t` for
`α_t = A / (t + 1)^a`, `θ_t = 1 / (t + 1)^b`, and `λ_t = (t / (t + 1))^(a + b)`, whereas
`θ_{t+1} α_{t+1} λ_{t+1} < θ_t α_t` holds strictly for all `a, b, A > 0` and `t`
(`erratum5_app1_tele_false`); Theorem 1 (`th_main`) remains valid because the resulting
`O((t + 1)^{-(2a + 2)})` mismatch slack is absorbed via `lem_3point_mon_with_mismatch`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_11703

/-! ### 1. Monotone Three-Point Descent Lemma (`\label{lem:3point_mon}`) -/

section MonotoneThreePoint

private lemma mon_inner_step {n : ℕ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} (hlip : IsGlobalLipschitzGame J L_own L_other)
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ (pseudoGradient J))
    (X : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    {ζ : ℝ} (hζ : 0 < ζ) :
    let L := lipConst L_own L_other
    inner ℝ (pseudoGradient J x) (diagVec X - x) -
        ζ * ‖consensusMat X - consensusLift x‖ ^ 2 -
        (L + L ^ 2 / ζ) * ‖disagreementMat X‖ ^ 2 ≤
      inner ℝ (augPseudoGradient J X) (X - consensusLift x) := by
  intro L
  let Xpar := consensusMat X
  let Xperp := disagreementMat X
  let xpar := consensusRowVec X
  let Xstar := consensusLift x
  have hsplit_X : X = Xpar + Xperp := (consensusMat_add_disagreementMat X).symm
  have hXpar_lift : Xpar = consensusLift xpar := consensusMat_eq_consensusLift X
  have hsub_star : X - Xstar = (Xpar - Xstar) + Xperp := by
    conv_lhs => rw [hsplit_X]
    abel
  have hsub_par : X - Xpar = Xperp := (disagreementMat_def X).symm
  have hdecomp :
      inner ℝ (augPseudoGradient J X) (X - Xstar) =
        inner ℝ (augPseudoGradient J X - augPseudoGradient J Xpar) (X - Xstar) +
          inner ℝ (augPseudoGradient J Xpar) (Xpar - Xstar) +
          inner ℝ (augPseudoGradient J Xpar) Xperp := by
    calc inner ℝ (augPseudoGradient J X) (X - Xstar)
        = inner ℝ ((augPseudoGradient J X - augPseudoGradient J Xpar) +
              augPseudoGradient J Xpar) (X - Xstar) := by congr 1; abel
      _ = inner ℝ (augPseudoGradient J X - augPseudoGradient J Xpar) (X - Xstar) +
            inner ℝ (augPseudoGradient J Xpar) ((Xpar - Xstar) + Xperp) := by
          rw [inner_add_left]; conv_lhs => arg 2; rw [hsub_star]
      _ = _ := by rw [inner_add_right]; ring
  have hmono_step :
      inner ℝ (pseudoGradient J x) (diagVec X - x) +
          inner ℝ (augPseudoGradient J Xpar - augPseudoGradient J Xstar) Xperp ≤
        inner ℝ (augPseudoGradient J Xpar) (Xpar - Xstar) +
          inner ℝ (augPseudoGradient J Xpar) Xperp := by
    have h_eq1 : inner ℝ (augPseudoGradient J Xpar) (Xpar - Xstar) =
        inner ℝ (pseudoGradient J xpar) (xpar - x) := by
      rw [hXpar_lift]
      simpa only [diagVec_consensusLift] using
        inner_augPseudoGradient_consensusLift_sub_eq J xpar (consensusLift xpar) x
    have h_mono_vec : inner ℝ (pseudoGradient J x) (xpar - x) ≤
        inner ℝ (pseudoGradient J xpar) (xpar - x) := by
      have hm := hmono xpar (Set.mem_univ _) x (Set.mem_univ _)
      rw [inner_sub_left] at hm; linarith
    have h_eq2 : inner ℝ (pseudoGradient J x) (xpar - x) =
        inner ℝ (pseudoGradient J x) (diagVec X - x) -
          inner ℝ (augPseudoGradient J Xstar) Xperp := by
      have hxp : xpar - x = (diagVec X - x) - diagVec Xperp := by
        have hdiag_split : diagVec X = xpar + diagVec Xperp := by
          conv_lhs => rw [hsplit_X, diagVec_add, diagVec_consensusMat]
        rw [hdiag_split]; abel
      rw [hxp, inner_sub_right, inner_augPseudoGradient_consensusLift_eq J x Xperp]
    have h_diff_perp :
        inner ℝ (augPseudoGradient J Xpar - augPseudoGradient J Xstar) Xperp =
          inner ℝ (augPseudoGradient J Xpar) Xperp -
            inner ℝ (augPseudoGradient J Xstar) Xperp := inner_sub_left _ _ _
    linarith
  have hLip1 : -(L * ‖Xperp‖ * ‖Xpar - Xstar‖ + L * ‖Xperp‖ ^ 2) ≤
      inner ℝ (augPseudoGradient J X - augPseudoGradient J Xpar) (X - Xstar) := by
    have hcs : -inner ℝ (augPseudoGradient J X - augPseudoGradient J Xpar) (X - Xstar) ≤
        ‖augPseudoGradient J X - augPseudoGradient J Xpar‖ * ‖X - Xstar‖ := by
      rw [← inner_neg_left]; simpa only [norm_neg] using
        real_inner_le_norm (-(augPseudoGradient J X - augPseudoGradient J Xpar)) (X - Xstar)
    have hL1 : ‖augPseudoGradient J X - augPseudoGradient J Xpar‖ ≤ L * ‖Xperp‖ := by
      simpa only [hsub_par] using norm_augPseudoGradient_sub_le_univ hlip X Xpar
    have htri : ‖X - Xstar‖ ≤ ‖Xpar - Xstar‖ + ‖Xperp‖ := by rw [hsub_star]; exact norm_add_le _ _
    have hmul1 := mul_le_mul hL1 htri (norm_nonneg _)
      (mul_nonneg (lipConst_nonneg _ _) (norm_nonneg _))
    linarith
  have hLip2 : -(L * ‖Xpar - Xstar‖ * ‖Xperp‖) ≤
      inner ℝ (augPseudoGradient J Xpar - augPseudoGradient J Xstar) Xperp := by
    have hcs : -inner ℝ (augPseudoGradient J Xpar - augPseudoGradient J Xstar) Xperp ≤
        ‖augPseudoGradient J Xpar - augPseudoGradient J Xstar‖ * ‖Xperp‖ := by
      rw [← inner_neg_left]; simpa only [norm_neg] using
        real_inner_le_norm (-(augPseudoGradient J Xpar - augPseudoGradient J Xstar)) Xperp
    linarith [mul_le_mul_of_nonneg_right (norm_augPseudoGradient_sub_le_univ hlip Xpar Xstar)
      (norm_nonneg Xperp)]
  have hyoung : 2 * L * ‖Xpar - Xstar‖ * ‖Xperp‖ ≤
      ζ * ‖Xpar - Xstar‖ ^ 2 + L ^ 2 / ζ * ‖Xperp‖ ^ 2 := by
    have hscaled : 0 ≤ ζ * (ζ * ‖Xpar - Xstar‖ ^ 2 + L ^ 2 / ζ * ‖Xperp‖ ^ 2 -
        2 * L * ‖Xpar - Xstar‖ * ‖Xperp‖) := by
      rw [show ζ * (ζ * ‖Xpar - Xstar‖ ^ 2 + L ^ 2 / ζ * ‖Xperp‖ ^ 2 -
          2 * L * ‖Xpar - Xstar‖ * ‖Xperp‖) = (ζ * ‖Xpar - Xstar‖ - L * ‖Xperp‖) ^ 2 by
        field_simp [hζ.ne']; ring]
      exact sq_nonneg _
    linarith [nonneg_of_mul_nonneg_right hscaled hζ]
  change inner ℝ (pseudoGradient J x) (diagVec X - x) - ζ * ‖Xpar - Xstar‖ ^ 2 -
      (L + L ^ 2 / ζ) * ‖Xperp‖ ^ 2 ≤ inner ℝ (augPseudoGradient J X) (X - Xstar)
  linarith

/-- Monotone three-point descent inequality (exact telescoping case): monotone refinement of
`prop_3points` for any `x ∈ jointSet Ω` when `pseudoGradient J` is monotone on `Set.univ`. -/
theorem lem_3point_mon {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ}
    (hlip : IsGlobalLipschitzGame J L_own L_other)
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ (pseudoGradient J))
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix G W) {σ : ℝ} (hσ : IsSpectralContraction W σ)
    {α lam θ η ζ : ℕ → ℝ} (X₀ : Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ jointSet Ω)
    (hα : ∀ t, 0 < α t) (hθ : ∀ t, 0 < θ t) (hη₀ : ∀ t, 0 < η t) (hη₁ : ∀ t, η t < 1)
    (hζ : ∀ t, 0 < ζ t)
    (hquad : ∀ t ≥ 1, θ t * lipConst L_own L_other ^ 2 * α t ^ 2 * lam t ^ 2 ≤
      θ (t - 1) * η t * (1 - η (t - 1)))
    (htele : ∀ t ≥ 1, θ (t + 1) * α (t + 1) * lam (t + 1) = θ t * α t)
    {k : ℕ} (hk : 1 ≤ k) :
    let X := admSeq Ω hne hclosed hconv J W α lam X₀
    let L := lipConst L_own L_other
    let Xstar := consensusLift x
    let c₁ := fun t ↦ (1 - η t) / 2 - α t * ζ t
    let c₂ := fun t ↦ (1 - η t) / 2 - α t * (L + L ^ 2 / ζ t)
    let b₁ := fun t ↦ (1 + η t * ‖1 - W‖ ^ 2) / 2
    let b₂ := fun t ↦ ((1 - η t) * σ ^ 2 + η t * (1 + ‖1 - W‖ ^ 2)) / 2
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * α t * inner ℝ (pseudoGradient J x) (diagVec (X (t + 1)) - x) +
        θ t * c₁ t * ‖consensusMat (X (t + 1)) - Xstar‖ ^ 2 +
        θ t * c₂ t * ‖disagreementMat (X (t + 1))‖ ^ 2) -
      L ^ 2 * θ k * α k ^ 2 / (2 * (1 - η k)) * ‖X (k + 1) - Xstar‖ ^ 2 ≤
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * b₁ t * ‖consensusMat (X t) - Xstar‖ ^ 2 +
        θ t * b₂ t * ‖disagreementMat (X t)‖ ^ 2) := by
  intro X L Xstar c₁ c₂ b₁ b₂
  refine le_trans (sub_le_sub_right ?_ _)
    (prop_3points hne hclosed hconv hlip hW hσ X₀ hx hθ hη₀ hη₁ hquad htele hk)
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hm := mul_le_mul_of_nonneg_left (mon_inner_step hlip hmono (X (t + 1)) x (hζ t))
    (mul_nonneg (hθ t).le (hα t).le)
  have hrew : θ t * α t * (inner ℝ (pseudoGradient J x) (diagVec (X (t + 1)) - x) -
        ζ t * ‖consensusMat (X (t + 1)) - Xstar‖ ^ 2 -
        (L + L ^ 2 / ζ t) * ‖disagreementMat (X (t + 1))‖ ^ 2) +
        (θ t * (1 - η t) / 2) * ‖X (t + 1) - Xstar‖ ^ 2 =
      θ t * α t * inner ℝ (pseudoGradient J x) (diagVec (X (t + 1)) - x) +
        θ t * c₁ t * ‖consensusMat (X (t + 1)) - Xstar‖ ^ 2 +
        θ t * c₂ t * ‖disagreementMat (X (t + 1))‖ ^ 2 := by
    dsimp only [c₁, c₂, L, Xstar]; rw [norm_sub_consensusLift_sq_eq (X (t + 1)) x]; ring
  dsimp only [L, Xstar] at hm ⊢; linarith

/-- Mismatch-aware monotone three-point inequality derived from `prop_3points_with_mismatch`,
subtracting the telescoping mismatch slack `(θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1))² *
L² / (θ t² * (1 - η t))` from `c₁ t` and `c₂ t`. -/
theorem lem_3point_mon_with_mismatch {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ}
    (hlip : IsGlobalLipschitzGame J L_own L_other)
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ (pseudoGradient J))
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix G W) {σ : ℝ} (hσ : IsSpectralContraction W σ)
    {α lam θ η ζ : ℕ → ℝ} (X₀ : Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ jointSet Ω)
    (hα : ∀ t, 0 < α t) (hθ : ∀ t, 0 < θ t) (hη₀ : ∀ t, 0 < η t) (hη₁ : ∀ t, η t < 1)
    (hζ : ∀ t, 0 < ζ t)
    (hquad : ∀ t ≥ 1, θ t * lipConst L_own L_other ^ 2 * α t ^ 2 * lam t ^ 2 ≤
      θ (t - 1) * η t * (1 - η (t - 1)) / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    let X := admSeq Ω hne hclosed hconv J W α lam X₀
    let L := lipConst L_own L_other
    let Xstar := consensusLift x
    let slack := fun t ↦
      (θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) ^ 2 * L ^ 2 / (θ t ^ 2 * (1 - η t))
    let c₁ := fun t ↦ (1 - η t) / 2 - α t * ζ t - slack t
    let c₂ := fun t ↦ (1 - η t) / 2 - α t * (L + L ^ 2 / ζ t) - slack t
    let b₁ := fun t ↦ (1 + η t * ‖1 - W‖ ^ 2) / 2
    let b₂ := fun t ↦ ((1 - η t) * σ ^ 2 + η t * (1 + ‖1 - W‖ ^ 2)) / 2
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * α t * inner ℝ (pseudoGradient J x) (diagVec (X (t + 1)) - x) +
        θ t * c₁ t * ‖consensusMat (X (t + 1)) - Xstar‖ ^ 2 +
        θ t * c₂ t * ‖disagreementMat (X (t + 1))‖ ^ 2) -
      L ^ 2 * θ k * α k ^ 2 / (2 * (1 - η k)) * ‖X (k + 1) - Xstar‖ ^ 2 ≤
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * b₁ t * ‖consensusMat (X t) - Xstar‖ ^ 2 +
        θ t * b₂ t * ‖disagreementMat (X t)‖ ^ 2) := by
  intro X L Xstar slack c₁ c₂ b₁ b₂
  have hprop := prop_3points_with_mismatch hne hclosed hconv hlip hW hσ X₀ hx hθ hη₀ hη₁
    hquad hk
  refine le_trans ?_ hprop
  have hstep : ∑ t ∈ Finset.Icc 1 k,
      (θ t * α t * inner ℝ (pseudoGradient J x) (diagVec (X (t + 1)) - x) +
        θ t * c₁ t * ‖consensusMat (X (t + 1)) - Xstar‖ ^ 2 +
        θ t * c₂ t * ‖disagreementMat (X (t + 1))‖ ^ 2) ≤
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * α t * inner ℝ (augPseudoGradient J (X (t + 1))) (X (t + 1) - Xstar) +
          (θ t * (1 - η t) / 2 -
            (θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) ^ 2 * L ^ 2 /
              (θ t * (1 - η t))) * ‖X (t + 1) - Xstar‖ ^ 2) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hm := mul_le_mul_of_nonneg_left (mon_inner_step hlip hmono (X (t + 1)) x (hζ t))
      (mul_nonneg (hθ t).le (hα t).le)
    have h_eq : θ t * slack t =
        (θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) ^ 2 * L ^ 2 / (θ t * (1 - η t)) := by
      dsimp only [slack]; field_simp [(hθ t).ne', (sub_pos.mpr (hη₁ t)).ne']
    have hrew : θ t * α t * (inner ℝ (pseudoGradient J x) (diagVec (X (t + 1)) - x) -
          ζ t * ‖consensusMat (X (t + 1)) - Xstar‖ ^ 2 -
          (L + L ^ 2 / ζ t) * ‖disagreementMat (X (t + 1))‖ ^ 2) +
          (θ t * (1 - η t) / 2 -
            (θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) ^ 2 * L ^ 2 /
              (θ t * (1 - η t))) * ‖X (t + 1) - Xstar‖ ^ 2 =
        θ t * α t * inner ℝ (pseudoGradient J x) (diagVec (X (t + 1)) - x) +
          θ t * c₁ t * ‖consensusMat (X (t + 1)) - Xstar‖ ^ 2 +
          θ t * c₂ t * ‖disagreementMat (X (t + 1))‖ ^ 2 := by
      dsimp only [c₁, c₂, L, Xstar]; rw [norm_sub_consensusLift_sq_eq (X (t + 1)) x, ← h_eq]; ring
    dsimp only [L, Xstar] at hm ⊢; linarith
  exact sub_le_sub_right hstep _

end MonotoneThreePoint

/-! ### 2. Weighted Iterate Average (`\label{eq:av}`) -/

section WeightedAverage

/-- Weighted ergodic average `\bar{x}^k` of the diagonal actions `diagVec (X^{t+1})` over
`t = 1, …, k` with weights `θ t * α t`. -/
noncomputable def admAvg {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam θ : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (∑ t ∈ Finset.Icc 1 k, θ t * α t)⁻¹ •
    ∑ t ∈ Finset.Icc 1 k, (θ t * α t) •
      diagVec (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1))

/-- Definitional equality for `admAvg`. -/
theorem admAvg_def {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam θ : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    admAvg Ω hne hclosed hconv J W α lam θ X₀ k =
      (∑ t ∈ Finset.Icc 1 k, θ t * α t)⁻¹ •
        ∑ t ∈ Finset.Icc 1 k, (θ t * α t) •
          diagVec (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1)) := rfl

/-- Feasibility `admAvg ... k ∈ jointSet Ω` for `k ≥ 1` under positive weights `θ t, α t > 0`. -/
theorem admAvg_mem_jointSet {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    {α lam θ : ℕ → ℝ} (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (hθ : ∀ t, 0 < θ t) (hα : ∀ t, 0 < α t) {k : ℕ} (hk : 1 ≤ k) :
    admAvg Ω hne hclosed hconv J W α lam θ X₀ k ∈ jointSet Ω := by
  change (Finset.Icc 1 k).centerMass (fun t ↦ θ t * α t)
      (fun t ↦ diagVec (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1))) ∈ jointSet Ω
  refine (convex_jointSet hconv).centerMass_mem (fun t _ ↦ mul_nonneg (hθ t).le (hα t).le)
    (Finset.sum_pos (fun t _ ↦ mul_pos (hθ t) (hα t)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩)
    fun t ht ↦ ?_
  have ht2 : 2 ≤ t + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp ht).1
  have hmem := admSeq_mem_augActionSet_of_two_le Ω hne hclosed hconv J W α lam X₀ ht2
  intro i
  simpa only [diagVec_apply] using (mem_augActionSet_iff.mp hmem) i

/-- Weighted linear identity for the gap pairing of `admAvg`. -/
theorem inner_pseudoGradient_admAvg_sub_eq {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    {α lam θ : ℕ → ℝ} (X₀ : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hsum : ∑ t ∈ Finset.Icc 1 k, θ t * α t ≠ 0) :
    (∑ t ∈ Finset.Icc 1 k, θ t * α t) *
        inner ℝ (pseudoGradient J x)
          (admAvg Ω hne hclosed hconv J W α lam θ X₀ k - x) =
      ∑ t ∈ Finset.Icc 1 k,
        θ t * α t *
          inner ℝ (pseudoGradient J x)
            (diagVec (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1)) - x) := by
  let S : ℝ := ∑ t ∈ Finset.Icc 1 k, θ t * α t
  have hvec : S • (admAvg Ω hne hclosed hconv J W α lam θ X₀ k - x) =
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * α t) • (diagVec (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1)) - x) := by
    rw [smul_sub, admAvg_def, ← mul_smul, mul_inv_cancel₀ hsum, one_smul]
    change (∑ t ∈ Finset.Icc 1 k, (θ t * α t) •
        diagVec (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1))) - S • x = _
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ (smul_sub _ _ _).symm
  rw [← real_inner_smul_right, hvec, inner_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [real_inner_smul_right]

end WeightedAverage

/-! ### 3. Main Sublinear Convergence Rate (`\label{th:main}`) and Nash Limit Points -/

section MonotoneConvergenceTheorem

private lemma rpow_sq {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : (x ^ y) ^ 2 = x ^ (2 * y) := by
  rw [← Real.rpow_natCast (x ^ y) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

private lemma rpow_one_add {x : ℝ} (hx : 0 < x) (r : ℝ) : x ^ (1 + r) = x * x ^ r := by
  rw [Real.rpow_add hx, Real.rpow_one]

private lemma one_sub_mul_le_one_sub_rpow {p u : ℝ} (hp : 1 ≤ p) (hu1 : u ≤ 1) :
    1 - p * u ≤ (1 - u) ^ p := by
  have hp_pos : 0 < p := by linarith
  have hw₁ : 0 ≤ 1 / p := by positivity
  have hw₂ : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one_of_le₀ hp hp_pos.le)
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ (Real.rpow_nonneg h1u p) zero_le_one
    (add_sub_cancel _ _)
  simp only [one_div, Real.one_rpow, mul_one] at hgm
  rw [Real.rpow_rpow_inv h1u hp_pos.ne'] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm hp_pos.le
  have h1 : p * (p⁻¹ * (1 - u) ^ p + (1 - p⁻¹)) = (1 - u) ^ p + p - 1 := by
    field_simp [hp_pos.ne']; ring
  linarith

private lemma one_sub_rpow_le_one_sub_mul {b u : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hu1 : u ≤ 1) :
    (1 - u) ^ b ≤ 1 - b * u := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hb0 (sub_nonneg.mpr hb1) (sub_nonneg.mpr hu1)
    zero_le_one (add_sub_cancel _ _)
  rw [Real.one_rpow, mul_one] at hgm
  linarith

private lemma tendsto_const_div_nat_add_one_rpow {c r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℕ ↦ c / ((t : ℝ) + 1) ^ r) atTop (𝓝 0) := by
  have hbase : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hmul := ((tendsto_rpow_neg_atTop hr).comp hbase).const_mul c
  rw [mul_zero] at hmul
  exact hmul.congr fun t ↦ by dsimp only [Function.comp_def]; rw [Real.rpow_neg (by positivity),
    div_eq_mul_inv]

private lemma tendsto_const_div_nat_rpow {c r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℕ ↦ c / (t : ℝ) ^ r) atTop (𝓝 0) := by
  have hmul := ((tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop).const_mul c
  rw [mul_zero] at hmul
  exact hmul.congr fun t ↦ by
    dsimp only [Function.comp_def]; rw [Real.rpow_neg (Nat.cast_nonneg t), div_eq_mul_inv]

private lemma tendsto_nat_div_add_one_rpow {b : ℝ} :
    Tendsto (fun t : ℕ ↦ ((t : ℝ) / ((t : ℝ) + 1)) ^ b) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℕ ↦ 1 - 1 / ((t : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (by simpa only [Real.rpow_one] using
      tendsto_const_div_nat_add_one_rpow (c := 1) zero_lt_one)
  rw [sub_zero] at h1
  have hdiv : Tendsto (fun t : ℕ ↦ (t : ℝ) / ((t : ℝ) + 1)) atTop (𝓝 1) := h1.congr fun t ↦ by
    have hpos : (t : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]; ring
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ b) 1 := continuousAt_id.rpow_const (Or.inl one_ne_zero)
  simpa only [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hdiv

private lemma sum_Icc_split_head_tail {f g : ℕ → ℝ} {T k : ℕ} (hT : 1 ≤ T) (hTk : T < k) :
    ∑ t ∈ Finset.Icc 1 k, g t - ∑ t ∈ Finset.Icc 1 k, f (t + 1) =
      g 1 + ∑ t ∈ Finset.Icc 2 T, (g t - f t) +
        ∑ t ∈ Finset.Icc (T + 1) k, (g t - f t) - f (k + 1) := by
  have hg1 : ∑ t ∈ Finset.Icc 1 k, g t = g 1 + ∑ t ∈ Finset.Icc 2 k, g t := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    refine congrArg (g 1 + ·) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext t; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have hsplit_2k : ∀ h : ℕ → ℝ, ∑ t ∈ Finset.Icc 2 k, h t =
      ∑ t ∈ Finset.Icc 2 T, h t + ∑ t ∈ Finset.Icc (T + 1) k, h t := fun h ↦ by
    rw [show Finset.Icc 2 k = Finset.Icc 2 T ∪ Finset.Icc (T + 1) k by
        ext t; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
      Finset.sum_union (Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
        rw [Finset.mem_Icc] at ha hb; omega)]
  have hf1 : ∑ t ∈ Finset.Icc 1 k, f (t + 1) = ∑ t ∈ Finset.Icc 2 (k + 1), f t :=
    Finset.sum_bij (fun t _ ↦ t + 1) (fun t ht ↦ by rw [Finset.mem_Icc] at ht ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun t ht ↦ by
        rw [Finset.mem_Icc] at ht
        exact ⟨t - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.sub_add_cancel (by omega)⟩)
      fun _ _ ↦ rfl
  have hf2 : ∑ t ∈ Finset.Icc 2 (k + 1), f t = ∑ t ∈ Finset.Icc 2 k, f t + f (k + 1) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    refine congrArg (· + f (k + 1)) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext t; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [hg1, hsplit_2k g, hf1, hf2, hsplit_2k f, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

private lemma sum_theta_alpha_lower_bound {a b A : ℝ} (ha : 1 / 2 < a) (hb : 0 < b) (hA : 0 < A)
    {k : ℕ} (hk : 1 ≤ k) :
    (A / 2) * ((k + 1 : ℝ) ^ (1 - a - b)) ≤
      ∑ t ∈ Finset.Icc 1 k, (1 / ((t + 1 : ℝ) ^ b)) * (A / ((t + 1 : ℝ) ^ a)) := by
  have hab_nonneg : 0 ≤ a + b := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hterm : ∀ t ∈ Finset.Icc 1 k,
      A / ((k : ℝ) + 1) ^ (a + b) ≤ (1 / ((t + 1 : ℝ) ^ b)) * (A / ((t + 1 : ℝ) ^ a)) := by
    intro t ht
    have htk : (t : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (Finset.mem_Icc.mp ht).2
    have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    rw [div_mul_div_comm, one_mul, ← Real.rpow_add ht_pos, add_comm b a]
    exact div_le_div_of_nonneg_left hA.le (Real.rpow_pos_of_pos ht_pos _)
      (Real.rpow_le_rpow ht_pos.le htk hab_nonneg)
  have hsum_le : (k : ℝ) * (A / ((k : ℝ) + 1) ^ (a + b)) ≤
      ∑ t ∈ Finset.Icc 1 k, (1 / ((t + 1 : ℝ) ^ b)) * (A / ((t + 1 : ℝ) ^ a)) := by
    calc (k : ℝ) * (A / ((k : ℝ) + 1) ^ (a + b))
        = ∑ _t ∈ Finset.Icc 1 k, (A / ((k : ℝ) + 1) ^ (a + b)) := by
          rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hterm
  have hk_half : ((k : ℝ) + 1) / 2 ≤ (k : ℝ) := by
    linarith [(Nat.one_le_cast.mpr hk : (1 : ℝ) ≤ k)]
  have hhead : (A / 2) * ((k + 1 : ℝ) ^ (1 - a - b)) =
      (((k : ℝ) + 1) / 2) * (A / ((k : ℝ) + 1) ^ (a + b)) := by
    rw [show (1 - a - b : ℝ) = 1 - (a + b) by ring, Real.rpow_sub hk_pos, Real.rpow_one]; ring
  rw [hhead]
  exact (mul_le_mul_of_nonneg_right hk_half (by positivity)).trans hsum_le

private lemma half_le_one_sub_eta {a : ℝ} (ha : 1 / 2 < a) (t : ℕ) :
    1 / 2 ≤ 1 - 1 / (2 * ((t : ℝ) + 1) ^ (a + 1 / 2)) := by
  have h1 : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ (a + 1 / 2) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by linarith)
  have h2 : 1 / (2 * ((t : ℝ) + 1) ^ (a + 1 / 2)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  linarith

private lemma mon_quad_cond {L a b A : ℝ} (ha : 1 / 2 < a) (hb : 0 < b)
    (hstep : 8 * L ^ 2 * A ^ 2 ≤ 1) :
    let α : ℕ → ℝ := fun t ↦ A / ((t + 1 : ℝ) ^ a)
    let lam : ℕ → ℝ := fun t ↦ ((t : ℝ) / (t + 1 : ℝ)) ^ (a + b)
    let θ : ℕ → ℝ := fun t ↦ 1 / ((t + 1 : ℝ) ^ b)
    let η : ℕ → ℝ := fun t ↦ 1 / (2 * ((t + 1 : ℝ) ^ (a + 1 / 2)))
    ∀ t ≥ 1, θ t * L ^ 2 * α t ^ 2 * lam t ^ 2 ≤ θ (t - 1) * η t * (1 - η (t - 1)) / 2 := by
  intro α lam θ η t ht
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hprev : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by rw [Nat.cast_sub ht, Nat.cast_one]; ring
  have h1m : 1 / 2 ≤ 1 - η (t - 1) := half_le_one_sub_eta ha (t - 1)
  have h_lhs : θ t * L ^ 2 * α t ^ 2 * lam t ^ 2 =
      L ^ 2 * A ^ 2 * (t : ℝ) ^ (2 * a + 2 * b) / ((t : ℝ) + 1) ^ (4 * a + 3 * b) := by
    dsimp only [θ, α, lam]
    rw [Real.div_rpow ht_pos.le ht1_pos.le, div_pow, div_pow,
      rpow_sq ht_pos.le, rpow_sq ht1_pos.le, rpow_sq ht1_pos.le]
    have hexp : ((t : ℝ) + 1) ^ b * ((t : ℝ) + 1) ^ (2 * a) * ((t : ℝ) + 1) ^ (2 * (a + b)) =
        ((t : ℝ) + 1) ^ (4 * a + 3 * b) := by
      rw [← Real.rpow_add ht1_pos, ← Real.rpow_add ht1_pos]; ring_nf
    calc (1 / ((t : ℝ) + 1) ^ b) * L ^ 2 * (A ^ 2 / ((t : ℝ) + 1) ^ (2 * a)) *
            ((t : ℝ) ^ (2 * (a + b)) / ((t : ℝ) + 1) ^ (2 * (a + b)))
        = L ^ 2 * A ^ 2 * (t : ℝ) ^ (2 * (a + b)) /
            (((t : ℝ) + 1) ^ b * ((t : ℝ) + 1) ^ (2 * a) * ((t : ℝ) + 1) ^ (2 * (a + b))) := by ring
      _ = _ := by rw [hexp]; ring_nf
  have h_rhs : 1 / (8 * (t : ℝ) ^ b * ((t : ℝ) + 1) ^ (a + 1 / 2)) ≤
      θ (t - 1) * η t * (1 - η (t - 1)) / 2 := by
    have hθp : θ (t - 1) = 1 / (t : ℝ) ^ b := by dsimp only [θ]; rw [hprev]
    have hη_nonneg : 0 ≤ η t := by dsimp only [η]; positivity
    rw [hθp]
    calc 1 / (8 * (t : ℝ) ^ b * ((t : ℝ) + 1) ^ (a + 1 / 2))
        = (1 / (t : ℝ) ^ b) * η t * (1 / 2) / 2 := by dsimp only [η]; ring
      _ ≤ (1 / (t : ℝ) ^ b) * η t * (1 - η (t - 1)) / 2 := by gcongr
  have hmain_pow : 8 * L ^ 2 * A ^ 2 * (t : ℝ) ^ (2 * a + 3 * b) ≤
      ((t : ℝ) + 1) ^ (3 * a + 3 * b - 1 / 2) := by
    have hpow_cmp : (t : ℝ) ^ (2 * a + 3 * b) ≤ ((t : ℝ) + 1) ^ (3 * a + 3 * b - 1 / 2) :=
      (Real.rpow_le_rpow ht_pos.le (by linarith : (t : ℝ) ≤ (t : ℝ) + 1)
        (by linarith : 0 ≤ 2 * a + 3 * b)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith :
        2 * a + 3 * b ≤ 3 * a + 3 * b - 1 / 2))
    exact (mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg ht_pos.le _)).trans
      (by simpa only [one_mul] using hpow_cmp)
  have h_mid : L ^ 2 * A ^ 2 * (t : ℝ) ^ (2 * a + 2 * b) / ((t : ℝ) + 1) ^ (4 * a + 3 * b) ≤
      1 / (8 * (t : ℝ) ^ b * ((t : ℝ) + 1) ^ (a + 1 / 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hexp_t : (t : ℝ) ^ (2 * a + 2 * b) * (t : ℝ) ^ b = (t : ℝ) ^ (2 * a + 3 * b) := by
      rw [← Real.rpow_add ht_pos]; ring_nf
    have hexp_t1 : ((t : ℝ) + 1) ^ (3 * a + 3 * b - 1 / 2) * ((t : ℝ) + 1) ^ (a + 1 / 2) =
        ((t : ℝ) + 1) ^ (4 * a + 3 * b) := by rw [← Real.rpow_add ht1_pos]; ring_nf
    calc L ^ 2 * A ^ 2 * (t : ℝ) ^ (2 * a + 2 * b) *
            (8 * (t : ℝ) ^ b * ((t : ℝ) + 1) ^ (a + 1 / 2))
        = 8 * L ^ 2 * A ^ 2 * ((t : ℝ) ^ (2 * a + 2 * b) * (t : ℝ) ^ b) *
            ((t : ℝ) + 1) ^ (a + 1 / 2) := by ring
      _ ≤ ((t : ℝ) + 1) ^ (3 * a + 3 * b - 1 / 2) * ((t : ℝ) + 1) ^ (a + 1 / 2) := by
          rw [hexp_t]; exact mul_le_mul_of_nonneg_right hmain_pow (Real.rpow_nonneg ht1_pos.le _)
      _ = ((t : ℝ) + 1) ^ (4 * a + 3 * b) := hexp_t1
  exact h_lhs.le.trans (h_mid.trans h_rhs)

private lemma mon_mismatch_slack_bound {L a b A : ℝ} (ha : 1 / 2 < a) (hb : 0 < b) (hA : 0 < A) :
    let α : ℕ → ℝ := fun t ↦ A / ((t + 1 : ℝ) ^ a)
    let lam : ℕ → ℝ := fun t ↦ ((t : ℝ) / (t + 1 : ℝ)) ^ (a + b)
    let θ : ℕ → ℝ := fun t ↦ 1 / ((t + 1 : ℝ) ^ b)
    let η : ℕ → ℝ := fun t ↦ 1 / (2 * ((t + 1 : ℝ) ^ (a + 1 / 2)))
    let slack : ℕ → ℝ := fun t ↦
      (θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) ^ 2 * L ^ 2 / (θ t ^ 2 * (1 - η t))
    (∀ t, 0 ≤ θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) ∧
      (∀ t, slack t ≤ 8 * L ^ 2 * A ^ 2 * (a + b) ^ 2 / ((t : ℝ) + 1) ^ (2 * a + 2)) := by
  intro α lam θ η slack
  have hδ_eq : ∀ t, θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1) =
      (A / ((t : ℝ) + 1) ^ (a + b)) * (1 - (((t : ℝ) + 1) / ((t : ℝ) + 2)) ^ (2 * (a + b))) := by
    intro t
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
    have h1 : θ t * α t = A / ((t : ℝ) + 1) ^ (a + b) := by
      dsimp only [θ, α]; rw [div_mul_div_comm, one_mul, ← Real.rpow_add ht1_pos, add_comm a b]
    have h2 : θ (t + 1) * α (t + 1) * lam (t + 1) =
        (A / ((t : ℝ) + 1) ^ (a + b)) * (((t : ℝ) + 1) / ((t : ℝ) + 2)) ^ (2 * (a + b)) := by
      dsimp only [θ, α, lam]; push_cast
      rw [show (t : ℝ) + 1 + 1 = (t : ℝ) + 2 by ring, Real.div_rpow ht1_pos.le ht2_pos.le,
        Real.div_rpow ht1_pos.le ht2_pos.le]
      have ha1 : ((t : ℝ) + 2) ^ b * ((t : ℝ) + 2) ^ a * ((t : ℝ) + 2) ^ (a + b) =
          ((t : ℝ) + 2) ^ (2 * (a + b)) := by
        rw [← Real.rpow_add ht2_pos, ← Real.rpow_add ht2_pos]; ring_nf
      have ha2 : ((t : ℝ) + 1) ^ (2 * (a + b)) =
          ((t : ℝ) + 1) ^ (a + b) * ((t : ℝ) + 1) ^ (a + b) := by
        rw [← Real.rpow_add ht1_pos]; ring_nf
      have hne1 : ((t : ℝ) + 1) ^ (a + b) ≠ 0 := (Real.rpow_pos_of_pos ht1_pos _).ne'
      calc (1 / ((t : ℝ) + 2) ^ b) * (A / ((t : ℝ) + 2) ^ a) *
              (((t : ℝ) + 1) ^ (a + b) / ((t : ℝ) + 2) ^ (a + b))
          = (A * ((t : ℝ) + 1) ^ (a + b)) / ((t : ℝ) + 2) ^ (2 * (a + b)) := by rw [← ha1]; ring
        _ = (A / ((t : ℝ) + 1) ^ (a + b)) *
              (((t : ℝ) + 1) ^ (a + b) * ((t : ℝ) + 1) ^ (a + b) /
                ((t : ℝ) + 2) ^ (2 * (a + b))) := by field_simp [hne1]
        _ = _ := by rw [← ha2]
    rw [h1, h2]; ring
  have hmis_all : ∀ t, 0 ≤ θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1) := fun t ↦ by
    rw [hδ_eq t]; exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.rpow_le_one
      (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)) (by linarith)))
  refine ⟨hmis_all, fun t ↦ ?_⟩
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have hθ_pos : 0 < θ t := div_pos one_pos (Real.rpow_pos_of_pos ht1_pos b)
  have h1mη_half : 1 / 2 ≤ 1 - η t := half_le_one_sub_eta ha t
  have h1mη_pos : 0 < 1 - η t := by linarith
  have hbern : 1 - 2 * (a + b) / ((t : ℝ) + 2) ≤
      (((t : ℝ) + 1) / ((t : ℝ) + 2)) ^ (2 * (a + b)) := by
    rw [show ((t : ℝ) + 1) / ((t : ℝ) + 2) = 1 - 1 / ((t : ℝ) + 2) by
        field_simp [ht2_pos.ne']; ring,
      show 2 * (a + b) / ((t : ℝ) + 2) = (2 * (a + b)) * (1 / ((t : ℝ) + 2)) by ring]
    exact one_sub_mul_le_one_sub_rpow (by linarith)
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) t]) ht2_pos.le)
  have hdiff_le : 1 - (((t : ℝ) + 1) / ((t : ℝ) + 2)) ^ (2 * (a + b)) ≤
      2 * (a + b) / ((t : ℝ) + 1) := by
    linarith [div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ 2 * (a + b)) ht1_pos
      (by linarith : (t : ℝ) + 1 ≤ (t : ℝ) + 2)]
  have hδ_div : (θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) / θ t ≤
      2 * A * (a + b) / ((t : ℝ) + 1) ^ (a + 1) := by
    have hnum : (θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) / θ t =
        (A / ((t : ℝ) + 1) ^ a) * (1 - (((t : ℝ) + 1) / ((t : ℝ) + 2)) ^ (2 * (a + b))) := by
      rw [hδ_eq t, Real.rpow_add ht1_pos a b]
      have hne_a : ((t : ℝ) + 1) ^ a ≠ 0 := (Real.rpow_pos_of_pos ht1_pos a).ne'
      have hne_b : ((t : ℝ) + 1) ^ b ≠ 0 := (Real.rpow_pos_of_pos ht1_pos b).ne'
      dsimp only [θ]; field_simp [hne_a, hne_b]
    rw [hnum]
    calc (A / ((t : ℝ) + 1) ^ a) * (1 - (((t : ℝ) + 1) / ((t : ℝ) + 2)) ^ (2 * (a + b)))
        ≤ (A / ((t : ℝ) + 1) ^ a) * (2 * (a + b) / ((t : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ = 2 * A * (a + b) / ((t : ℝ) + 1) ^ (a + 1) := by
          rw [Real.rpow_add ht1_pos a 1, Real.rpow_one]
          have hne_a : ((t : ℝ) + 1) ^ a ≠ 0 := (Real.rpow_pos_of_pos ht1_pos a).ne'
          field_simp [hne_a, ht1_pos.ne']
  have hslack_eq : slack t =
      ((θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) / θ t) ^ 2 * L ^ 2 / (1 - η t) := by
    dsimp only [slack]; field_simp [hθ_pos.ne', h1mη_pos.ne']
  have hsq_le : ((θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) / θ t) ^ 2 ≤
      4 * A ^ 2 * (a + b) ^ 2 / ((t : ℝ) + 1) ^ (2 * a + 2) :=
    (pow_le_pow_left₀ (div_nonneg (hmis_all t) hθ_pos.le) hδ_div 2).trans_eq
      (by rw [div_pow, rpow_sq ht1_pos.le]; ring_nf)
  rw [hslack_eq]
  calc ((θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) / θ t) ^ 2 * L ^ 2 / (1 - η t)
      ≤ (4 * A ^ 2 * (a + b) ^ 2 / ((t : ℝ) + 1) ^ (2 * a + 2)) * L ^ 2 / (1 - η t) := by gcongr
    _ ≤ (4 * A ^ 2 * (a + b) ^ 2 / ((t : ℝ) + 1) ^ (2 * a + 2)) * L ^ 2 / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h1mη_half
    _ = 8 * L ^ 2 * A ^ 2 * (a + b) ^ 2 / ((t : ℝ) + 1) ^ (2 * a + 2) := by ring

private noncomputable abbrev monEta (a : ℝ) (t : ℕ) : ℝ := 1 / (2 * ((t + 1 : ℝ) ^ (a + 1 / 2)))
private noncomputable abbrev monZeta (t : ℕ) : ℝ := 1 / Real.sqrt (t + 1 : ℝ)
private noncomputable abbrev monSlack (L : ℝ) (α lam θ η : ℕ → ℝ) (t : ℕ) : ℝ :=
  (θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) ^ 2 * L ^ 2 / (θ t ^ 2 * (1 - η t))
private noncomputable abbrev monC1 (α η ζ slack : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 - η t) / 2 - α t * ζ t - slack t
private noncomputable abbrev monC2 (L : ℝ) (α η ζ slack : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 - η t) / 2 - α t * (L + L ^ 2 / ζ t) - slack t

private lemma mon_eventually_step_b1 {L norm1mW a b A : ℝ} (ha : 1 / 2 < a) (hb : 0 < b)
    (hb_lt1 : b < 1) (hA : 0 < A) :
    let α : ℕ → ℝ := fun t ↦ A / ((t + 1 : ℝ) ^ a)
    let lam : ℕ → ℝ := fun t ↦ ((t : ℝ) / (t + 1 : ℝ)) ^ (a + b)
    let θ : ℕ → ℝ := fun t ↦ 1 / ((t + 1 : ℝ) ^ b)
    let η : ℕ → ℝ := monEta a
    let slack : ℕ → ℝ := monSlack L α lam θ η
    let c₁ : ℕ → ℝ := monC1 α η monZeta slack
    let b₁ : ℕ → ℝ := fun t ↦ (1 + η t * norm1mW ^ 2) / 2
    ∀ᶠ t in atTop, θ t * b₁ t ≤ θ (t - 1) * c₁ (t - 1) := by
  intro α lam θ η slack c₁ b₁
  let ζ := monZeta
  have hθ_pos : ∀ t, 0 < θ t := fun t ↦ div_pos one_pos (Real.rpow_pos_of_pos (by positivity) b)
  have hη_pos : ∀ t, 0 < η t := fun t ↦
    div_pos one_pos (mul_pos two_pos (Real.rpow_pos_of_pos (by positivity) (a + 1 / 2)))
  have hslack_bd := (mon_mismatch_slack_bound (L := L) ha hb hA).2
  have hslack_nonneg : ∀ t, 0 ≤ slack t := fun t ↦ by
    have : 0 < 1 - η t := by linarith [half_le_one_sub_eta ha t]
    dsimp only [slack, monSlack]; positivity
  have hprev_eq : ∀ {t : ℕ}, 1 ≤ t → ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := fun {t} ht ↦ by
    rw [Nat.cast_sub ht, Nat.cast_one]; ring
  have h2t_le : ∀ {t : ℕ}, 1 ≤ t → (t : ℝ) + 1 ≤ 2 * (t : ℝ) := fun {t} ht ↦ by
    linarith [(Nat.one_le_cast.mpr ht : (1 : ℝ) ≤ t)]
  have h1 : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) * (norm1mW ^ 2 / 2 * η t)) atTop (𝓝 0) :=
    (tendsto_const_div_nat_add_one_rpow (c := norm1mW ^ 2 / 4) (r := a - 1 / 2)
      (by linarith)).congr fun t ↦ by
        have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
        dsimp only [η, monEta]; rw [show a + 1 / 2 = 1 + (a - 1 / 2) by ring, rpow_one_add ht1]
        field_simp [ht1.ne']; ring
  have h2 : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) * (η (t - 1) / 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_nat_rpow (c := 1 / 2) (r := a - 1 / 2) (by linarith))
      (Eventually.of_forall fun t ↦ by dsimp only [η, monEta]; positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    dsimp only [η, monEta]; rw [hprev_eq ht]
    calc ((t : ℝ) + 1) * (1 / (2 * (t : ℝ) ^ (a + 1 / 2)) / 2)
        ≤ (2 * (t : ℝ)) * (1 / (2 * (t : ℝ) ^ (a + 1 / 2)) / 2) := by gcongr; exact h2t_le ht
      _ = (1 / 2) / (t : ℝ) ^ (a - 1 / 2) := by
          rw [show a + 1 / 2 = 1 + (a - 1 / 2) by ring, rpow_one_add ht_pos]
          field_simp [ht_pos.ne']
  have h3 : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) * (α (t - 1) * ζ (t - 1))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_nat_rpow (c := 2 * A) (r := a - 1 / 2) (by linarith))
      (Eventually.of_forall fun t ↦ by dsimp only [α, ζ, monZeta]; positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have ha_eq : (t : ℝ) ^ a * (t : ℝ) ^ (1 / 2 : ℝ) = (t : ℝ) * (t : ℝ) ^ (a - 1 / 2) := by
      rw [← Real.rpow_add ht_pos, ← rpow_one_add ht_pos]; congr 1; ring
    have hne3 : (t : ℝ) ^ (a - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    dsimp only [α, ζ, monZeta]; rw [hprev_eq ht, Real.sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_right (h2t_le ht) (by positivity)).trans_eq ?_
    rw [show (2 * (t : ℝ)) * ((A / (t : ℝ) ^ a) * (1 / (t : ℝ) ^ (1 / 2 : ℝ))) =
        (2 * A * (t : ℝ)) / ((t : ℝ) * (t : ℝ) ^ (a - 1 / 2)) by rw [← ha_eq]; ring]
    field_simp [ht_pos.ne', hne3]
  have h4 : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) * slack (t - 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_nat_rpow (c := 16 * L ^ 2 * A ^ 2 * (a + b) ^ 2)
        (r := 2 * a + 1) (by linarith))
      (Eventually.of_forall fun t ↦ mul_nonneg (by positivity) (hslack_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hsl := hslack_bd (t - 1); rw [hprev_eq ht] at hsl
    refine (mul_le_mul_of_nonneg_right (h2t_le ht) (hslack_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hsl (by positivity)).trans_eq ?_)
    rw [show (2 * a + 2 : ℝ) = 1 + (2 * a + 1) by ring, rpow_one_add ht_pos]
    field_simp [ht_pos.ne']; ring
  have hsub_lim : Tendsto (fun t : ℕ ↦ b / 2 - ((t : ℝ) + 1) * (norm1mW ^ 2 / 2 * η t +
      η (t - 1) / 2 + α (t - 1) * ζ (t - 1) + slack (t - 1))) atTop (𝓝 (b / 2)) := by
    have hsum := ((h1.add h2).add h3).add h4; simp only [add_zero] at hsum
    simpa only [sub_zero] using tendsto_const_nhds.sub (hsum.congr fun t ↦ by ring)
  filter_upwards [eventually_ge_atTop 1,
    hsub_lim.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < b / 2))] with t ht hdiff
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hratio : θ t / θ (t - 1) ≤ 1 - b / ((t : ℝ) + 1) := by
    dsimp only [θ]; rw [hprev_eq ht, div_div_div_eq, one_mul, mul_one,
      ← Real.div_rpow (Nat.cast_nonneg t) ht1_pos.le,
      show (t : ℝ) / ((t : ℝ) + 1) = 1 - 1 / ((t : ℝ) + 1) by field_simp [ht1_pos.ne']; ring,
      show b / ((t : ℝ) + 1) = b * (1 / ((t : ℝ) + 1)) by ring]
    exact one_sub_rpow_le_one_sub_mul hb.le hb_lt1.le
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) t]) ht1_pos.le)
  have h_upper : θ t / θ (t - 1) * b₁ t ≤
      (1 - b / ((t : ℝ) + 1)) / 2 + norm1mW ^ 2 / 2 * η t := by
    have hle1 : θ t / θ (t - 1) ≤ 1 := by linarith [show 0 ≤ b / ((t : ℝ) + 1) by positivity]
    have h_second := mul_le_mul_of_nonneg_right hle1
      (mul_nonneg (div_nonneg (sq_nonneg norm1mW) two_pos.le) (hη_pos t).le)
    dsimp only [b₁]; rw [show (1 + η t * norm1mW ^ 2) / 2 =
      1 / 2 + norm1mW ^ 2 / 2 * η t by ring, mul_add]; linarith
  have hc_le : θ t / θ (t - 1) * b₁ t ≤ c₁ (t - 1) := by
    have h_eq : ((t : ℝ) + 1) * (c₁ (t - 1) - ((1 - b / ((t : ℝ) + 1)) / 2 +
        norm1mW ^ 2 / 2 * η t)) = b / 2 - ((t : ℝ) + 1) * (norm1mW ^ 2 / 2 * η t +
        η (t - 1) / 2 + α (t - 1) * ζ (t - 1) + slack (t - 1)) := by
      dsimp only [c₁, monC1, ζ, monZeta]; field_simp [ht1_pos.ne']; ring
    linarith [nonneg_of_mul_nonneg_right (by rw [h_eq]; linarith) ht1_pos]
  have hmul := mul_le_mul_of_nonneg_left hc_le (hθ_pos (t - 1)).le
  rwa [mul_comm (θ (t - 1)) _, div_mul_eq_mul_div, div_mul_cancel₀ _ (hθ_pos (t - 1)).ne'] at hmul

private lemma mon_eventually_step_bounds {L σ norm1mW a b A : ℝ} (hσ0 : 0 ≤ σ) (hσ_lt : σ < 1)
    (ha : 1 / 2 < a) (hb : 0 < b) (hab : a + b < 1) (hA : 0 < A) :
    let α : ℕ → ℝ := fun t ↦ A / ((t + 1 : ℝ) ^ a)
    let lam : ℕ → ℝ := fun t ↦ ((t : ℝ) / (t + 1 : ℝ)) ^ (a + b)
    let θ : ℕ → ℝ := fun t ↦ 1 / ((t + 1 : ℝ) ^ b)
    let η : ℕ → ℝ := monEta a
    let ζ : ℕ → ℝ := monZeta
    let slack : ℕ → ℝ := monSlack L α lam θ η
    let c₁ : ℕ → ℝ := monC1 α η ζ slack
    let c₂ : ℕ → ℝ := monC2 L α η ζ slack
    let b₁ : ℕ → ℝ := fun t ↦ (1 + η t * norm1mW ^ 2) / 2
    let b₂ : ℕ → ℝ := fun t ↦ ((1 - η t) * σ ^ 2 + η t * (1 + norm1mW ^ 2)) / 2
    ∃ T ≥ 1, ∀ t > T, θ t * b₁ t ≤ θ (t - 1) * c₁ (t - 1) ∧
      θ t * b₂ t ≤ θ (t - 1) * c₂ (t - 1) ∧
      L ^ 2 * α t ^ 2 / (2 * (1 - η t)) ≤ min (c₁ t) (c₂ t) := by
  intro α lam θ η ζ slack c₁ c₂ b₁ b₂
  have hθ_pos : ∀ t, 0 < θ t := fun t ↦ div_pos one_pos (Real.rpow_pos_of_pos (by positivity) b)
  have h1mη_half : ∀ t, 1 / 2 ≤ 1 - η t := fun t ↦ half_le_one_sub_eta ha t
  have hslack_bd := (mon_mismatch_slack_bound (L := L) ha hb hA).2
  have hslack_nonneg : ∀ t, 0 ≤ slack t := fun t ↦ by
    have : 0 < 1 - η t := by linarith [h1mη_half t]
    dsimp only [slack, monSlack]; positivity
  have hη_lim : Tendsto η atTop (𝓝 0) :=
    (tendsto_const_div_nat_add_one_rpow (c := (1 / 2 : ℝ)) (r := a + 1 / 2) (by linarith)).congr
      fun t ↦ by dsimp only [η, monEta]; ring
  have hslack_lim : Tendsto slack atTop (𝓝 0) :=
    squeeze_zero hslack_nonneg hslack_bd (tendsto_const_div_nat_add_one_rpow (by linarith))
  have hc1_lim : Tendsto c₁ atTop (𝓝 (1 / 2)) := by
    have hαζ_lim : Tendsto (fun t ↦ α t * ζ t) atTop (𝓝 0) :=
      (tendsto_const_div_nat_add_one_rpow (c := A) (r := a + 1 / 2) (by linarith)).congr fun t ↦ by
        have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
        dsimp only [α, ζ, monZeta]; rw [Real.sqrt_eq_rpow, div_mul_div_comm, mul_one,
          ← Real.rpow_add ht1]
    simpa only [sub_zero] using
      (((tendsto_const_nhds.sub hη_lim).div_const 2).sub hαζ_lim).sub hslack_lim
  have hc2_lim : Tendsto c₂ atTop (𝓝 (1 / 2)) := by
    have hαL_lim : Tendsto (fun t ↦ α t * (L + L ^ 2 / ζ t)) atTop (𝓝 0) := by
      have hsum := (tendsto_const_div_nat_add_one_rpow (c := A * L) (r := a) (by linarith)).add
        (tendsto_const_div_nat_add_one_rpow (c := A * L ^ 2) (r := a - 1 / 2) (by linarith))
      rw [add_zero] at hsum
      refine hsum.congr fun t ↦ ?_
      have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hrpow : ((t : ℝ) + 1) ^ a = ((t : ℝ) + 1) ^ (a - 1 / 2) * ((t : ℝ) + 1) ^ (1 / 2 : ℝ) :=
        by rw [← Real.rpow_add ht1]; congr 1; ring
      have hne1 : ((t : ℝ) + 1) ^ (a - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos ht1 _).ne'
      have hne2 : ((t : ℝ) + 1) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht1 _).ne'
      dsimp only [α, ζ, monZeta]; rw [Real.sqrt_eq_rpow, hrpow]; field_simp [hne1, hne2]
    simpa only [sub_zero] using
      (((tendsto_const_nhds.sub hη_lim).div_const 2).sub hαL_lim).sub hslack_lim
  have htail_lim : Tendsto (fun t ↦ L ^ 2 * α t ^ 2 / (2 * (1 - η t))) atTop (𝓝 0) := by
    refine squeeze_zero
      (fun t ↦ div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [h1mη_half t]))
      (fun t ↦ ?_)
      (tendsto_const_div_nat_add_one_rpow (c := L ^ 2 * A ^ 2) (r := 2 * a) (by linarith))
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hnum : L ^ 2 * α t ^ 2 = L ^ 2 * A ^ 2 / ((t : ℝ) + 1) ^ (2 * a) := by
      dsimp only [α]; rw [div_pow, rpow_sq ht1.le]; ring
    rw [← hnum]
    exact div_le_self (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [h1mη_half t])
  have hev_tail : ∀ᶠ t in atTop, L ^ 2 * α t ^ 2 / (2 * (1 - η t)) ≤ min (c₁ t) (c₂ t) := by
    have h1 := hc1_lim.sub htail_lim; have h2 := hc2_lim.sub htail_lim
    rw [sub_zero] at h1 h2
    filter_upwards [h1.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h2.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht1 ht2
    exact le_min (by linarith) (by linarith)
  have hev_b2 : ∀ᶠ t in atTop, θ t * b₂ t ≤ θ (t - 1) * c₂ (t - 1) := by
    have hb2_lim : Tendsto b₂ atTop (𝓝 (σ ^ 2 / 2)) := by
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using
        ((((tendsto_const_nhds (x := (1 : ℝ))).sub hη_lim).mul_const (σ ^ 2)).add
          (hη_lim.mul_const (1 + norm1mW ^ 2))).div_const 2
    have hratio_lim : Tendsto (fun t : ℕ ↦ ((t : ℝ) / ((t : ℝ) + 1)) ^ b * b₂ t) atTop
        (𝓝 (σ ^ 2 / 2)) := by simpa only [one_mul] using tendsto_nat_div_add_one_rpow.mul hb2_lim
    have hdiff_lim := (hc2_lim.comp (tendsto_sub_atTop_nat 1)).sub hratio_lim
    have hgap_pos : 0 < 1 / 2 - σ ^ 2 / 2 := by
      linarith [(by simpa using pow_lt_pow_left₀ hσ_lt hσ0 two_ne_zero : σ ^ 2 < 1)]
    filter_upwards [eventually_ge_atTop 1,
      hdiff_lim.eventually (Ioi_mem_nhds hgap_pos)] with t ht hdiff
    dsimp only [Function.comp_def] at hdiff
    have hratio : θ t / θ (t - 1) = ((t : ℝ) / ((t : ℝ) + 1)) ^ b := by
      have hprev : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by rw [Nat.cast_sub ht, Nat.cast_one]; ring
      dsimp only [θ]; rw [hprev, div_div_div_eq, one_mul, mul_one,
        Real.div_rpow (Nat.cast_nonneg t) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left
      (show θ t / θ (t - 1) * b₂ t ≤ c₂ (t - 1) by rw [hratio]; linarith) (hθ_pos (t - 1)).le
    rwa [mul_comm (θ (t - 1)) _, div_mul_eq_mul_div,
      div_mul_cancel₀ _ (hθ_pos (t - 1)).ne'] at hmul
  have hev_b1 := mon_eventually_step_b1 (L := L) (norm1mW := norm1mW) ha hb (by linarith) hA
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hev_b1.and (hev_b2.and hev_tail))
  exact ⟨max 1 T₀, le_max_left _ _, fun t ht ↦ hT₀ t ((le_max_right 1 T₀).trans (Nat.le_of_lt ht))⟩

private lemma mon_telescope_gap_bound {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω)
    (hlip : IsGlobalLipschitzGame J L_own L_other) (W : Matrix (Fin n) (Fin n) ℝ)
    {α lam θ η c₁ c₂ b₁ b₂ : ℕ → ℝ} (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (hα : ∀ t, 0 < α t) (hθ : ∀ t, 0 < θ t) (hb₁ : ∀ t, 0 ≤ b₁ t) (hb₂ : ∀ t, 0 ≤ b₂ t)
    {T : ℕ} (hT1 : 1 ≤ T)
    (hlem : ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ jointSet Ω → ∀ k ≥ 1,
      let X := admSeq Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam X₀
      let Xstar := consensusLift x
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * α t * inner ℝ (pseudoGradient J x) (diagVec (X (t + 1)) - x) +
          θ t * c₁ t * ‖consensusMat (X (t + 1)) - Xstar‖ ^ 2 +
          θ t * c₂ t * ‖disagreementMat (X (t + 1))‖ ^ 2) -
        lipConst L_own L_other ^ 2 * θ k * α k ^ 2 / (2 * (1 - η k)) *
          ‖X (k + 1) - Xstar‖ ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * b₁ t * ‖consensusMat (X t) - Xstar‖ ^ 2 +
          θ t * b₂ t * ‖disagreementMat (X t)‖ ^ 2))
    (hT_prop : ∀ t > T, θ t * b₁ t ≤ θ (t - 1) * c₁ (t - 1) ∧
      θ t * b₂ t ≤ θ (t - 1) * c₂ (t - 1) ∧
      lipConst L_own L_other ^ 2 * α t ^ 2 / (2 * (1 - η t)) ≤ min (c₁ t) (c₂ t)) :
    ∃ C₀ ≥ 0, ∀ k > T,
      gapFunction Ω J (admAvg Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam θ X₀ k) ≤
        C₀ / ∑ t ∈ Finset.Icc 1 k, θ t * α t := by
  let X := admSeq Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam X₀
  let xAvg := admAvg Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam θ X₀
  have hcomp_joint := isCompact_jointSet_of_isConvexGame_isBoundedGame hconv hbdd
  obtain ⟨R, hR⟩ := hcomp_joint.isBounded.subset_closedBall 0
  have hX_lift_bd : ∀ (t : ℕ) {x : EuclideanSpace ℝ (Fin n)}, x ∈ jointSet Ω →
      ‖consensusMat (X t) - consensusLift x‖ ^ 2 ≤
        2 * ‖consensusMat (X t)‖ ^ 2 + 2 * (n : ℝ) * R ^ 2 := fun t x hx ↦ by
    have hxR : ‖x‖ ≤ R := by simpa only [mem_closedBall_zero_iff] using hR hx
    have hsq : ‖consensusMat (X t) - consensusLift x‖ ^ 2 ≤
        2 * ‖consensusMat (X t)‖ ^ 2 + 2 * ‖consensusLift x‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le (consensusMat (X t)) (consensusLift x)) 2
      nlinarith [sq_nonneg (‖consensusMat (X t)‖ - ‖consensusLift x‖)]
    have hcl : ‖consensusLift x‖ ^ 2 ≤ (n : ℝ) * R ^ 2 := by
      rw [norm_consensusLift_sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxR 2) (Nat.cast_nonneg n)
    linarith
  let C₀ : ℝ :=
    θ 1 * b₁ 1 * (2 * ‖consensusMat (X 1)‖ ^ 2 + 2 * (n : ℝ) * R ^ 2) +
      θ 1 * b₂ 1 * ‖disagreementMat (X 1)‖ ^ 2 +
      ∑ t ∈ Finset.Icc 2 T,
        (max 0 (θ t * b₁ t - θ (t - 1) * c₁ (t - 1)) *
            (2 * ‖consensusMat (X t)‖ ^ 2 + 2 * (n : ℝ) * R ^ 2) +
          max 0 (θ t * b₂ t - θ (t - 1) * c₂ (t - 1)) * ‖disagreementMat (X t)‖ ^ 2)
  have hC₀_nonneg : 0 ≤ C₀ := add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg (hθ 1).le (hb₁ 1)) (by positivity))
      (mul_nonneg (mul_nonneg (hθ 1).le (hb₂ 1)) (sq_nonneg _)))
    (Finset.sum_nonneg fun t _ ↦
      add_nonneg (mul_nonneg (le_max_left _ _) (by positivity))
        (mul_nonneg (le_max_left _ _) (sq_nonneg _)))
  refine ⟨C₀, hC₀_nonneg, fun k hkT ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hsum_pos : 0 < ∑ t ∈ Finset.Icc 1 k, θ t * α t :=
    Finset.sum_pos (fun t _ ↦ mul_pos (hθ t) (hα t)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩⟩
  have hgap_pt : ∀ x ∈ jointSet Ω,
      (∑ t ∈ Finset.Icc 1 k, θ t * α t) * inner ℝ (pseudoGradient J x) (xAvg k - x) ≤ C₀ := by
    intro x hx
    have hlem_k := hlem hx k hk1
    dsimp only at hlem_k
    have hinner_eq := inner_pseudoGradient_admAvg_sub_eq hconv.nonempty hconv.isClosed
      hconv.convex J W (lam := lam) X₀ x hsum_pos.ne'
    let f : ℕ → ℝ := fun t ↦
      θ (t - 1) * c₁ (t - 1) * ‖consensusMat (X t) - consensusLift x‖ ^ 2 +
        θ (t - 1) * c₂ (t - 1) * ‖disagreementMat (X t)‖ ^ 2
    let g : ℕ → ℝ := fun t ↦
      θ t * b₁ t * ‖consensusMat (X t) - consensusLift x‖ ^ 2 +
        θ t * b₂ t * ‖disagreementMat (X t)‖ ^ 2
    have hf_eq : ∑ t ∈ Finset.Icc 1 k,
          (θ t * c₁ t * ‖consensusMat (X (t + 1)) - consensusLift x‖ ^ 2 +
            θ t * c₂ t * ‖disagreementMat (X (t + 1))‖ ^ 2) =
        ∑ t ∈ Finset.Icc 1 k, f (t + 1) :=
      Finset.sum_congr rfl fun t _ ↦ by dsimp only [f]; simp only [Nat.add_sub_cancel]
    have hsum_split : ∑ t ∈ Finset.Icc 1 k,
          (θ t * α t * inner ℝ (pseudoGradient J x) (diagVec (X (t + 1)) - x) +
            θ t * c₁ t * ‖consensusMat (X (t + 1)) - consensusLift x‖ ^ 2 +
            θ t * c₂ t * ‖disagreementMat (X (t + 1))‖ ^ 2) =
        (∑ t ∈ Finset.Icc 1 k, θ t * α t) * inner ℝ (pseudoGradient J x) (xAvg k - x) +
          ∑ t ∈ Finset.Icc 1 k, f (t + 1) := by
      calc ∑ t ∈ Finset.Icc 1 k,
              (θ t * α t * inner ℝ (pseudoGradient J x) (diagVec (X (t + 1)) - x) +
                θ t * c₁ t * ‖consensusMat (X (t + 1)) - consensusLift x‖ ^ 2 +
                θ t * c₂ t * ‖disagreementMat (X (t + 1))‖ ^ 2)
          = ∑ t ∈ Finset.Icc 1 k,
              (θ t * α t * inner ℝ (pseudoGradient J x) (diagVec (X (t + 1)) - x) +
                (θ t * c₁ t * ‖consensusMat (X (t + 1)) - consensusLift x‖ ^ 2 +
                  θ t * c₂ t * ‖disagreementMat (X (t + 1))‖ ^ 2)) :=
            Finset.sum_congr rfl fun t _ ↦ by ring
        _ = (∑ t ∈ Finset.Icc 1 k,
                θ t * α t * inner ℝ (pseudoGradient J x) (diagVec (X (t + 1)) - x)) +
              ∑ t ∈ Finset.Icc 1 k,
                (θ t * c₁ t * ‖consensusMat (X (t + 1)) - consensusLift x‖ ^ 2 +
                  θ t * c₂ t * ‖disagreementMat (X (t + 1))‖ ^ 2) := Finset.sum_add_distrib
        _ = (∑ t ∈ Finset.Icc 1 k, θ t * α t) * inner ℝ (pseudoGradient J x) (xAvg k - x) +
              ∑ t ∈ Finset.Icc 1 k, f (t + 1) := by rw [← hinner_eq, hf_eq]
    have hrearr : (∑ t ∈ Finset.Icc 1 k, θ t * α t) *
          inner ℝ (pseudoGradient J x) (xAvg k - x) ≤
        (∑ t ∈ Finset.Icc 1 k, g t - ∑ t ∈ Finset.Icc 1 k, f (t + 1)) +
          lipConst L_own L_other ^ 2 * θ k * α k ^ 2 / (2 * (1 - η k)) *
            ‖X (k + 1) - consensusLift x‖ ^ 2 := by
      change _ ≤ _ at hlem_k; dsimp only [g]; linarith
    rw [sum_Icc_split_head_tail hT1 hkT] at hrearr
    have htail_nonpos :
        lipConst L_own L_other ^ 2 * θ k * α k ^ 2 / (2 * (1 - η k)) *
            ‖X (k + 1) - consensusLift x‖ ^ 2 - f (k + 1) ≤ 0 := by
      obtain ⟨_, _, hmin⟩ := hT_prop k hkT
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hmin.trans (min_le_left _ _)) (hθ k).le)
        (sq_nonneg ‖consensusMat (X (k + 1)) - consensusLift x‖)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hmin.trans (min_le_right _ _)) (hθ k).le) (sq_nonneg ‖disagreementMat (X (k + 1))‖)
      dsimp only [f]; simp only [Nat.add_sub_cancel]
      rw [show lipConst L_own L_other ^ 2 * θ k * α k ^ 2 / (2 * (1 - η k)) =
          θ k * (lipConst L_own L_other ^ 2 * α k ^ 2 / (2 * (1 - η k))) by ring,
        norm_sub_consensusLift_sq_eq (X (k + 1)) x, mul_add]
      linarith
    have hdrop_tail : ∑ t ∈ Finset.Icc (T + 1) k, (g t - f t) ≤ 0 :=
      Finset.sum_nonpos fun t ht ↦ by
        obtain ⟨hb1t, hb2t, _⟩ := hT_prop t (by linarith [(Finset.mem_Icc.mp ht).1])
        have h1 := mul_le_mul_of_nonneg_right hb1t
          (sq_nonneg ‖consensusMat (X t) - consensusLift x‖)
        have h2 := mul_le_mul_of_nonneg_right hb2t (sq_nonneg ‖disagreementMat (X t)‖)
        dsimp only [g, f]; linarith
    have hhead1 : g 1 ≤ θ 1 * b₁ 1 * (2 * ‖consensusMat (X 1)‖ ^ 2 + 2 * (n : ℝ) * R ^ 2) +
        θ 1 * b₂ 1 * ‖disagreementMat (X 1)‖ ^ 2 := by
      dsimp only [g]; gcongr; exacts [mul_nonneg (hθ 1).le (hb₁ 1), hX_lift_bd 1 hx]
    have hhead2 : ∑ t ∈ Finset.Icc 2 T, (g t - f t) ≤
        ∑ t ∈ Finset.Icc 2 T,
          (max 0 (θ t * b₁ t - θ (t - 1) * c₁ (t - 1)) *
              (2 * ‖consensusMat (X t)‖ ^ 2 + 2 * (n : ℝ) * R ^ 2) +
            max 0 (θ t * b₂ t - θ (t - 1) * c₂ (t - 1)) * ‖disagreementMat (X t)‖ ^ 2) :=
      Finset.sum_le_sum fun t _ ↦ by
        dsimp only [g, f]
        have h1 := mul_le_mul (le_max_right 0 (θ t * b₁ t - θ (t - 1) * c₁ (t - 1)))
          (hX_lift_bd t hx) (sq_nonneg _) (le_max_left _ _)
        have h2 := mul_le_mul_of_nonneg_right
          (le_max_right 0 (θ t * b₂ t - θ (t - 1) * c₂ (t - 1))) (sq_nonneg ‖disagreementMat (X t)‖)
        linarith
    dsimp only [C₀]; linarith
  have hbd_gap := bddAbove_gapFunction_image hconv hbdd
    (continuousOn_pseudoGradient (hlip.isLipschitzGame Ω)) (xAvg k)
  rw [gapFunction_le_iff (nonempty_jointSet hconv.nonempty) hbd_gap]
  exact fun x hx ↦ (le_div_iff₀' hsum_pos).mpr (hgap_pt x hx)

/-- Core convergence theorem for the monotone case under the sharp step-size bound
`8 * lipConst L_own L_other ^ 2 * A ^ 2 ≤ 1`. -/
theorem th_main_of_eight_mul_sq_le_one {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    {σ a b A : ℝ}
    (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω)
    (hlip : IsGlobalLipschitzGame J L_own L_other)
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ (pseudoGradient J))
    (hW : IsConnectedMixingMatrix G W) (hσ : IsSpectralContraction W σ) (hσ_lt : σ < 1)
    (ha : 1 / 2 < a) (hb : 0 < b) (hab : a + b < 1) (hA : 0 < A)
    (hstep : 8 * lipConst L_own L_other ^ 2 * A ^ 2 ≤ 1)
    (X₀ : Matrix (Fin n) (Fin n) ℝ) :
    let α : ℕ → ℝ := fun t ↦ A / ((t + 1 : ℝ) ^ a)
    let lam : ℕ → ℝ := fun t ↦ ((t : ℝ) / (t + 1 : ℝ)) ^ (a + b)
    let θ : ℕ → ℝ := fun t ↦ 1 / ((t + 1 : ℝ) ^ b)
    ∃ C ≥ 0, ∀ k ≥ 1,
      gapFunction Ω J (admAvg Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam θ X₀ k) ≤
        C / ((k + 1 : ℝ) ^ (1 - a - b)) := by
  intro α lam θ
  let L : ℝ := lipConst L_own L_other
  let xAvg := admAvg Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam θ X₀
  let η : ℕ → ℝ := monEta a
  let ζ : ℕ → ℝ := monZeta
  let slack : ℕ → ℝ := monSlack L α lam θ η
  let c₁ : ℕ → ℝ := monC1 α η ζ slack
  let c₂ : ℕ → ℝ := monC2 L α η ζ slack
  let b₁ : ℕ → ℝ := fun t ↦ (1 + η t * ‖1 - W‖ ^ 2) / 2
  let b₂ : ℕ → ℝ := fun t ↦ ((1 - η t) * σ ^ 2 + η t * (1 + ‖1 - W‖ ^ 2)) / 2
  have hα_pos : ∀ t, 0 < α t := fun t ↦ div_pos hA (Real.rpow_pos_of_pos (by positivity) a)
  have hθ_pos : ∀ t, 0 < θ t := fun t ↦ div_pos one_pos (Real.rpow_pos_of_pos (by positivity) b)
  have hη_pos : ∀ t, 0 < η t := fun t ↦
    div_pos one_pos (mul_pos two_pos (Real.rpow_pos_of_pos (by positivity) (a + 1 / 2)))
  have hη_lt1 : ∀ t, η t < 1 := fun t ↦ by linarith [half_le_one_sub_eta ha t]
  have hζ_pos : ∀ t, 0 < ζ t := fun t ↦ div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
  have hquad := mon_quad_cond (L := L) ha hb hstep
  obtain ⟨T, hT1, hT_prop⟩ :=
    mon_eventually_step_bounds (norm1mW := ‖1 - W‖) hσ.1 hσ_lt ha hb hab hA
  have hb1_nonneg : ∀ t, 0 ≤ b₁ t := fun t ↦ by dsimp only [b₁]; positivity
  have hb2_nonneg : ∀ t, 0 ≤ b₂ t := fun t ↦ by
    have : 0 ≤ 1 - η t := sub_nonneg.mpr (hη_lt1 t).le
    have : 0 ≤ σ := hσ.1
    dsimp only [b₂]; positivity
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := mon_telescope_gap_bound hconv hbdd hlip W (α := α) (lam := lam)
    (θ := θ) (η := η) (c₁ := c₁) (c₂ := c₂) (b₁ := b₁) (b₂ := b₂) X₀ hα_pos hθ_pos hb1_nonneg
    hb2_nonneg hT1
    (fun hx k hk ↦ lem_3point_mon_with_mismatch hconv.nonempty hconv.isClosed hconv.convex hlip
      hmono hW hσ X₀ hx hα_pos hθ_pos hη_pos hη_lt1 hζ_pos hquad hk)
    hT_prop
  have htail_gap : ∀ k > T,
      gapFunction Ω J (xAvg k) ≤ (2 * C₀ / A) / ((k + 1 : ℝ) ^ (1 - a - b)) := fun k hkT ↦ by
    have hk1 : 1 ≤ k := by omega
    have hsum_lb := sum_theta_alpha_lower_bound ha hb hA hk1
    have hden_pos : 0 < (A / 2) * ((k + 1 : ℝ) ^ (1 - a - b)) := by positivity
    calc gapFunction Ω J (xAvg k)
        ≤ C₀ / ∑ t ∈ Finset.Icc 1 k, θ t * α t := hC₀ k hkT
      _ ≤ C₀ / ((A / 2) * ((k + 1 : ℝ) ^ (1 - a - b))) :=
          div_le_div_of_nonneg_left hC₀_nonneg hden_pos hsum_lb
      _ = (2 * C₀ / A) / ((k + 1 : ℝ) ^ (1 - a - b)) := by ring
  let I : Finset ℕ := Finset.Icc 1 T
  have hI_ne : I.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
  let C₁ : ℝ := I.sup' hI_ne (fun k ↦ gapFunction Ω J (xAvg k) * ((k + 1 : ℝ) ^ (1 - a - b)))
  have hC₁_nonneg : 0 ≤ C₁ := by
    have h1_mem := admAvg_mem_jointSet hconv.nonempty hconv.isClosed hconv.convex J W (lam := lam)
      X₀ hθ_pos hα_pos le_rfl
    have h1_gap := gapFunction_nonneg_of_mem (bddAbove_gapFunction_image hconv hbdd
      (continuousOn_pseudoGradient (hlip.isLipschitzGame Ω)) (xAvg 1)) h1_mem
    exact (mul_nonneg h1_gap (by positivity)).trans (Finset.le_sup' (fun k ↦ gapFunction Ω J
      (xAvg k) * ((k + 1 : ℝ) ^ (1 - a - b))) (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩))
  refine ⟨max (2 * C₀ / A) C₁, le_trans hC₁_nonneg (le_max_right _ _), fun k hk ↦ ?_⟩
  by_cases hkT : T < k
  · exact (htail_gap k hkT).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hsup := Finset.le_sup' (fun j ↦ gapFunction Ω J (xAvg j) *
      ((j + 1 : ℝ) ^ (1 - a - b))) (Finset.mem_Icc.mpr ⟨hk, Nat.le_of_not_lt hkT⟩)
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℝ) ^ (1 - a - b))).mpr
      (hsup.trans (le_max_right _ _))

/-- Sublinear convergence rate `O((k + 1)^{-(1 - a - b)})` of the variational gap function for
`admAvg` in monotone games. -/
theorem th_main {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    {σ a b A : ℝ}
    (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω)
    (hlip : IsGlobalLipschitzGame J L_own L_other)
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ (pseudoGradient J))
    (hW : IsConnectedMixingMatrix G W) (hσ : IsSpectralContraction W σ) (hσ_lt : σ < 1)
    (ha : 1 / 2 < a) (hb : 0 < b) (hab : a + b < 1) (hA : 0 < A)
    (hstep : 2 * lipConst L_own L_other * (2 : ℝ) ^ (a + b / 2) * A < 1)
    (X₀ : Matrix (Fin n) (Fin n) ℝ) :
    let α : ℕ → ℝ := fun t ↦ A / ((t + 1 : ℝ) ^ a)
    let lam : ℕ → ℝ := fun t ↦ ((t : ℝ) / (t + 1 : ℝ)) ^ (a + b)
    let θ : ℕ → ℝ := fun t ↦ 1 / ((t + 1 : ℝ) ^ b)
    ∃ C ≥ 0, ∀ k ≥ 1,
      gapFunction Ω J (admAvg Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam θ X₀ k) ≤
        C / ((k + 1 : ℝ) ^ (1 - a - b)) := by
  have h2_le : (2 : ℝ) ≤ ((2 : ℝ) ^ (a + b / 2)) ^ 2 := by
    rw [rpow_sq zero_le_two]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : 1 ≤ 2 * (a + b / 2))
  have hsq : 8 * lipConst L_own L_other ^ 2 * A ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 2 * lipConst L_own L_other * (2 : ℝ) ^ (a + b / 2) * A :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (lipConst_nonneg _ _)) (by positivity)) hA.le
    have hprod_le := pow_le_pow_left₀ h0 hstep.le 2; rw [one_pow] at hprod_le
    calc 8 * lipConst L_own L_other ^ 2 * A ^ 2
        = 4 * lipConst L_own L_other ^ 2 * 2 * A ^ 2 := by ring
      _ ≤ 4 * lipConst L_own L_other ^ 2 * ((2 : ℝ) ^ (a + b / 2)) ^ 2 * A ^ 2 := by gcongr
      _ = (2 * lipConst L_own L_other * (2 : ℝ) ^ (a + b / 2) * A) ^ 2 := by ring
      _ ≤ 1 := hprod_le
  exact th_main_of_eight_mul_sq_le_one hconv hbdd hlip hmono hW hσ hσ_lt ha hb hab hA hsq X₀

private theorem cluster_point_nash_of_gapFunction_rate {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ}
    (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω)
    (hlip : IsGlobalLipschitzGame J L_own L_other)
    (W : Matrix (Fin n) (Fin n) ℝ) {α lam θ : ℕ → ℝ} (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (hθ : ∀ t, 0 < θ t) (hα : ∀ t, 0 < α t) {C r : ℝ} (hr : 0 < r)
    (hgap : ∀ k ≥ 1,
      gapFunction Ω J (admAvg Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam θ X₀ k) ≤
        C / ((k + 1 : ℝ) ^ r)) :
    (∀ xBar : EuclideanSpace ℝ (Fin n), MapClusterPt xBar atTop
        (admAvg Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam θ X₀) →
        IsNashEquilibrium Ω J xBar) ∧
      (∃ xBar : EuclideanSpace ℝ (Fin n), MapClusterPt xBar atTop
        (admAvg Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam θ X₀) ∧
        IsNashEquilibrium Ω J xBar) := by
  let xAvg := admAvg Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam θ X₀
  have hlip_game := hlip.isLipschitzGame Ω
  have hmem : ∀ k ≥ 1, xAvg k ∈ jointSet Ω := fun k hk ↦
    admAvg_mem_jointSet hconv.nonempty hconv.isClosed hconv.convex J W X₀ hθ hα hk
  have htend_zero : Tendsto (fun k ↦ gapFunction Ω J (xAvg k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_nat_add_one_rpow (c := C) hr) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact gapFunction_nonneg_of_mem (bddAbove_gapFunction_image hconv hbdd
        (continuousOn_pseudoGradient hlip_game) (xAvg k)) (hmem k hk)
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact hgap k hk
  have hcluster_nash : ∀ xBar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xBar atTop xAvg → IsNashEquilibrium Ω J xBar := fun xBar hxBar ↦ by
    have hxBar_mem : xBar ∈ jointSet Ω := (isClosed_jointSet hconv.isClosed).mem_of_mapClusterPt
      hxBar (by filter_upwards [eventually_ge_atTop 1] with k hk; exact hmem k hk)
    obtain ⟨φ, hφ_mono, hφ_lim⟩ :=
      (hxBar.tendsto_comp (continuous_gapFunction hconv hbdd hlip_game).continuousAt).tendsto_subseq
    exact isNashEquilibrium_of_gapFunction_eq_zero hconv hbdd hlip_game hxBar_mem
      (tendsto_nhds_unique hφ_lim (htend_zero.comp hφ_mono.tendsto_atTop))
  have hex_cluster : ∃ xBar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xBar atTop xAvg ∧ IsNashEquilibrium Ω J xBar := by
    have hcomp := isCompact_jointSet_of_isConvexGame_isBoundedGame hconv hbdd
    have hle : Filter.map xAvg atTop ≤ 𝓟 (jointSet Ω) := by
      rw [le_principal_iff, mem_map]
      filter_upwards [eventually_ge_atTop 1] with k hk; exact hmem k hk
    obtain ⟨xBar, _, hxBar⟩ := hcomp.exists_clusterPt hle
    exact ⟨xBar, hxBar, hcluster_nash xBar hxBar⟩
  exact ⟨hcluster_nash, hex_cluster⟩

/-- Nash equilibrium existence and cluster-point convergence for `admAvg` under `th_main`. -/
theorem th_main_cluster_point_nash {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    {σ a b A : ℝ}
    (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω)
    (hlip : IsGlobalLipschitzGame J L_own L_other)
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ (pseudoGradient J))
    (hW : IsConnectedMixingMatrix G W) (hσ : IsSpectralContraction W σ) (hσ_lt : σ < 1)
    (ha : 1 / 2 < a) (hb : 0 < b) (hab : a + b < 1) (hA : 0 < A)
    (hstep : 2 * lipConst L_own L_other * (2 : ℝ) ^ (a + b / 2) * A < 1)
    (X₀ : Matrix (Fin n) (Fin n) ℝ) :
    let α : ℕ → ℝ := fun t ↦ A / ((t + 1 : ℝ) ^ a)
    let lam : ℕ → ℝ := fun t ↦ ((t : ℝ) / (t + 1 : ℝ)) ^ (a + b)
    let θ : ℕ → ℝ := fun t ↦ 1 / ((t + 1 : ℝ) ^ b)
    let xAvg : ℕ → EuclideanSpace ℝ (Fin n) :=
      admAvg Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam θ X₀
    (∃ xStar : EuclideanSpace ℝ (Fin n), IsNashEquilibrium Ω J xStar) ∧
      (∀ xBar : EuclideanSpace ℝ (Fin n),
        MapClusterPt xBar atTop xAvg → IsNashEquilibrium Ω J xBar) ∧
      (∃ xBar : EuclideanSpace ℝ (Fin n),
        MapClusterPt xBar atTop xAvg ∧ IsNashEquilibrium Ω J xBar) := by
  obtain ⟨C, _, hC⟩ := th_main hconv hbdd hlip hmono hW hσ hσ_lt ha hb hab hA hstep X₀
  have hcl := cluster_point_nash_of_gapFunction_rate hconv hbdd hlip W X₀
    (fun t ↦ div_pos one_pos (Real.rpow_pos_of_pos (by positivity) b))
    (fun t ↦ div_pos hA (Real.rpow_pos_of_pos (by positivity) a))
    (by linarith : 0 < 1 - a - b) hC
  exact ⟨exists_isNashEquilibrium_of_isLipschitzGame hconv hbdd (hlip.isLipschitzGame Ω),
    hcl.1, hcl.2⟩

end MonotoneConvergenceTheorem

/-! ### 4. Erratum 4 (`\label{cor:results_mon}`) and Repaired Corollary 1 -/

section CorollaryMonotone

private def erratum4Omega : Fin 2 → Set ℝ := fun _ ↦ Set.Icc 0 1
private noncomputable def erratum4Cost : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i ^ 2 / 2 + x i

private lemma erratum4Cost_update (i : Fin 2) (x : Fin 2 → ℝ) :
    (fun y ↦ erratum4Cost i (Function.update x i y)) = fun y : ℝ ↦ y ^ 2 / 2 + y := by
  ext y; simp [erratum4Cost]

private lemma convexOn_erratum4Phi : ConvexOn ℝ Set.univ (fun y : ℝ ↦ y ^ 2 / 2 + y) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]; have hb_eq : b = 1 - a := by linarith
  have h1a : 0 ≤ 1 - a := by linarith
  linarith [show 0 ≤ a * (1 - a) * (x - y) ^ 2 / 2 by positivity,
    show a * (x ^ 2 / 2 + x) + b * (y ^ 2 / 2 + y) -
      ((a * x + b * y) ^ 2 / 2 + (a * x + b * y)) =
      a * (1 - a) * (x - y) ^ 2 / 2 by rw [hb_eq]; ring]

private lemma hasDerivAt_erratum4Phi (y : ℝ) :
    HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2 + w) (y + 1) y := by
  convert ((hasDerivAt_pow 2 y).div_const 2).add (hasDerivAt_id y) using 1
  · ext w; simp
  · ring

private lemma partialDeriv_erratum4Cost (i : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv erratum4Cost i x = x i + 1 := by
  rw [partialDeriv_apply, erratum4Cost_update, (hasDerivAt_erratum4Phi (x i)).deriv]

/-- Counterexample showing that for `n = 2`, `Ωᵢ = [0, 1]`, `Jᵢ(x) = xᵢ²/2 + xᵢ`,
`W = completeConsensus (Fin 2)` (`σ = 0`), `X₀ = ![![1, 1], ![1, 1]]`, `ε = 2/5`, `A = 1/(2√2)`,
`α_t = A / (t + 1)^(1/2 + ε/2)`, `λ_t = (t / (t + 1))^(1/2 + ε)`, and the unadjusted weight
`θ_t = 1 / (t + 1)^ε`, all monotone-game assumptions hold, yet `∑ θ_t α_t` is summable
(`p = 11/10 > 1`) and `gapFunction` stays bounded below by `c₀ > 0` for all `k ≥ 1`. -/
theorem erratum4_cor_results_mon_false :
    ∃ (Ω : Fin 2 → Set ℝ) (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
      (hconv : ∀ i, Convex ℝ (Ω i)) (J : Fin 2 → (Fin 2 → ℝ) → ℝ)
      (L_own L_other : Fin 2 → ℝ) (G : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (σ ε A : ℝ) (X₀ : Matrix (Fin 2) (Fin 2) ℝ),
      IsConvexGame Ω J ∧ IsBoundedGame Ω ∧ IsGlobalLipschitzGame J L_own L_other ∧
        GameTheory.IsMonotoneOperatorOn Set.univ (pseudoGradient J) ∧
        IsConnectedMixingMatrix G W ∧ IsSpectralContraction W σ ∧ σ < 1 ∧
        0 < lipConst L_own L_other ∧ X₀ ∈ augActionSet Ω ∧
        0 < ε ∧ ε < 1 / 2 ∧ 0 < A ∧ 2 * lipConst L_own L_other * Real.sqrt 2 * A ≤ 1 ∧
        let α : ℕ → ℝ := fun t ↦ A / ((t + 1 : ℝ) ^ (1 / 2 + ε / 2))
        let lam : ℕ → ℝ := fun t ↦ ((t : ℝ) / (t + 1 : ℝ)) ^ (1 / 2 + ε)
        let θ : ℕ → ℝ := fun t ↦ 1 / ((t + 1 : ℝ) ^ ε)
        (∃ c₀ > 0, ∀ k ≥ 1,
          c₀ ≤ gapFunction Ω J (admAvg Ω hne hclosed hconv J W α lam θ X₀ k)) ∧
        ∀ C ≥ 0, ∃ k : ℕ, 1 ≤ k ∧
          C / ((k : ℝ) ^ (1 / 2 - ε)) <
            gapFunction Ω J (admAvg Ω hne hclosed hconv J W α lam θ X₀ k) := by
  let hne : ∀ i : Fin 2, (erratum4Omega i).Nonempty := fun _ ↦ ⟨0, by simp [erratum4Omega]⟩
  let hclosed : ∀ i : Fin 2, IsClosed (erratum4Omega i) := fun _ ↦ isClosed_Icc
  let hconv : ∀ i : Fin 2, Convex ℝ (erratum4Omega i) := fun _ ↦ convex_Icc _ _
  let L_own : Fin 2 → ℝ := fun _ ↦ 1
  let L_other : Fin 2 → ℝ := fun _ ↦ 0
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.completeConsensus (Fin 2)
  let ε : ℝ := 2 / 5
  let A : ℝ := 1 / (2 * Real.sqrt 2)
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  let α : ℕ → ℝ := fun t ↦ A / ((t + 1 : ℝ) ^ (1 / 2 + ε / 2))
  let lam : ℕ → ℝ := fun t ↦ ((t : ℝ) / (t + 1 : ℝ)) ^ (1 / 2 + ε)
  let θ : ℕ → ℝ := fun t ↦ 1 / ((t + 1 : ℝ) ^ ε)
  have hconv_game : IsConvexGame erratum4Omega erratum4Cost := ⟨hne, hclosed, hconv, fun i x ↦ by
    rw [erratum4Cost_update]; exact ⟨convexOn_erratum4Phi, by fun_prop⟩⟩
  have hbdd : IsBoundedGame erratum4Omega := fun _ ↦ Metric.isBounded_Icc 0 1
  have hlip : IsGlobalLipschitzGame erratum4Cost L_own L_other := by
    refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun i x y₁ y₂ _ _ ↦ ?_, fun i y _ x₁ x₂ ↦ ?_⟩
    · rw [partialDeriv_erratum4Cost, partialDeriv_erratum4Cost]
      simp only [Function.update_self, L_own, one_mul, add_sub_add_right_eq_sub, le_refl]
    · rw [partialDeriv_erratum4Cost, partialDeriv_erratum4Cost]
      simp only [Function.update_self, L_other, zero_mul, sub_self, abs_zero, le_refl]
  have hmono : GameTheory.IsMonotoneOperatorOn Set.univ (pseudoGradient erratum4Cost) := by
    intro x _ y _; rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, pseudoGradient_apply, partialDeriv_erratum4Cost, RCLike.inner_apply,
      conj_trivial]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have hW : IsConnectedMixingMatrix (⊤ : SimpleGraph (Fin 2)) W := by
    refine ⟨⟨fun u v ↦ by fin_cases u <;> fin_cases v <;>
        first | exact .rfl | exact SimpleGraph.Adj.reachable (by decide)⟩,
      fun i j ↦ ?_, Matrix.isSymm_completeConsensus (Fin 2), fun i ↦ ?_, fun i j hij ↦ ?_⟩ <;>
      simp_all [W, Matrix.completeConsensus_apply]
  have hσ : IsSpectralContraction W 0 := isSpectralContraction_completeConsensus 2
  have hL_eq : lipConst L_own L_other = 1 := by
    rw [lipConst_eq_sup' (by decide : 0 < 2)]
    refine le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp [L_own, L_other]) ?_
    exact (by simp [L_own, L_other] : (1 : ℝ) ≤ Real.sqrt (L_own 0 ^ 2 + L_other 0 ^ 2)).trans
      (Finset.le_sup' (fun i : Fin 2 ↦ Real.sqrt (L_own i ^ 2 + L_other i ^ 2)) (Finset.mem_univ 0))
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hstep : 2 * lipConst L_own L_other * Real.sqrt 2 * A ≤ 1 := by
    rw [hL_eq, mul_one]; dsimp only [A]
    have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    field_simp [hsq2]; norm_num
  let X := admSeq erratum4Omega hne hclosed hconv erratum4Cost W α lam X₀
  let H := admHat erratum4Omega hne hclosed hconv erratum4Cost W α lam X₀
  have hX1_eq : X 1 = X₀ := by
    ext i j; dsimp only [X]; rw [admSeq_one, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.completeConsensus_apply, X₀] <;> norm_num
  have hH0_eq : H 0 = X₀ := hX1_eq
  have hH1_eq : H 1 = X₀ := by
    ext i j; change (W * X 1) i j = X₀ i j; rw [hX1_eq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.completeConsensus_apply, X₀] <;> norm_num
  have hα1_le : α 1 ≤ 1 / 4 := by
    have hsqrt2_le : Real.sqrt 2 ≤ (2 : ℝ) ^ (1 / 2 + ε / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [ε]; norm_num)
    have hden : 4 ≤ 2 * Real.sqrt 2 * (2 : ℝ) ^ (1 / 2 + ε / 2) := by
      nlinarith [Real.mul_self_sqrt zero_le_two, Real.sqrt_nonneg 2]
    dsimp only [α, A]; push_cast
    rw [show (1 : ℝ) + 1 = 2 by ring, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hα1_pos : 0 < α 1 := div_pos hA_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hX2_ge : ∀ i : Fin 2, 1 / 4 ≤ X 2 i i := fun i ↦ by
    change admSeq erratum4Omega hne hclosed hconv erratum4Cost W α lam X₀ (1 + 1) i i ≥ 1 / 4
    rw [admSeq_diag_eq _ hne hclosed hconv _ _ _ _ _ le_rfl i]
    change GameTheory.hilbertProjection (erratum4Omega i) (hne i) (hclosed i).isComplete
        (hconv i) (H 1 i i - α 1 * (partialDeriv erratum4Cost i (H 1 i) +
          lam 1 * (partialDeriv erratum4Cost i (X 1 i) -
            partialDeriv erratum4Cost i (H 0 i)))) ≥ 1 / 4
    rw [hH0_eq, hH1_eq, hX1_eq, sub_self, mul_zero, add_zero, partialDeriv_erratum4Cost]
    have hX0_ii : X₀ i i = 1 := by fin_cases i <;> simp [X₀]
    rw [hX0_ii, show (1 : ℝ) - α 1 * (1 + 1) = 1 - 2 * α 1 by ring,
      GameTheory.hilbertProjection_eq_self (hne i) (hclosed i).isComplete (hconv i)
        ⟨by linarith, by linarith⟩]
    linarith
  have hXt_nonneg : ∀ t ≥ 1, ∀ i : Fin 2, 0 ≤ X (t + 1) i i := fun t ht i ↦
    (mem_augActionSet_iff.mp (admSeq_mem_augActionSet_of_two_le erratum4Omega hne hclosed hconv
      erratum4Cost W α lam X₀ (Nat.succ_le_succ ht)) i).1
  have hprod_eq : ∀ t : ℕ, θ t * α t = A / ((t : ℝ) + 1) ^ (11 / 10 : ℝ) := fun t ↦ by
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    dsimp only [θ, α, ε]; rw [div_mul_div_comm, one_mul, ← Real.rpow_add ht1_pos]; norm_num
  have hsumm : Summable (fun t : ℕ ↦ θ t * α t) := by
    have h2 : Summable (fun t : ℕ ↦ 1 / ((t : ℝ) + 1) ^ (11 / 10 : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by norm_num))
    rw [show (fun t : ℕ ↦ θ t * α t) = fun t : ℕ ↦ A * (1 / ((t : ℝ) + 1) ^ (11 / 10 : ℝ)) from
      funext fun t ↦ by rw [hprod_eq t]; ring]
    exact h2.mul_left A
  let S_inf : ℝ := ∑' t : ℕ, θ t * α t
  have hw_pos : ∀ t : ℕ, 0 < θ t * α t := fun t ↦ by
    rw [hprod_eq]; exact div_pos hA_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hS_inf_pos : 0 < S_inf := (hw_pos 0).trans_le (hsumm.le_tsum 0 (fun t _ ↦ (hw_pos t).le))
  let c₀ : ℝ := (θ 1 * α 1) / (2 * S_inf)
  have hc₀_pos : 0 < c₀ := div_pos (hw_pos 1) (mul_pos two_pos hS_inf_pos)
  have hgap_lb : ∀ k ≥ 1, c₀ ≤ gapFunction erratum4Omega erratum4Cost
      (admAvg erratum4Omega hne hclosed hconv erratum4Cost W α lam θ X₀ k) := fun k hk ↦ by
    let xAvg := admAvg erratum4Omega hne hclosed hconv erratum4Cost W α lam θ X₀ k
    let S_k : ℝ := ∑ t ∈ Finset.Icc 1 k, θ t * α t
    have hS_k_pos : 0 < S_k :=
      Finset.sum_pos (fun t _ ↦ hw_pos t) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
    have hS_k_le : S_k ≤ S_inf :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ Finset.mem_range.mpr
        (by rw [Finset.mem_Icc] at ht; omega)) (fun t _ _ ↦ (hw_pos t).le)).trans
        (hsumm.sum_le_tsum (Finset.range (k + 1)) fun t _ ↦ (hw_pos t).le)
    have hxAvg_i : ∀ i : Fin 2, c₀ / 2 ≤ xAvg i := fun i ↦ by
      have hsum_i : (θ 1 * α 1) * (1 / 4) ≤
          ∑ t ∈ Finset.Icc 1 k, (θ t * α t) * X (t + 1) i i :=
        (mul_le_mul_of_nonneg_left (hX2_ge i) (hw_pos 1).le).trans (Finset.single_le_sum
          (fun t ht ↦ mul_nonneg (hw_pos t).le (hXt_nonneg t (Finset.mem_Icc.mp ht).1 i))
          (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩))
      have hcoord : xAvg i = S_k⁻¹ * ∑ t ∈ Finset.Icc 1 k, (θ t * α t) * X (t + 1) i i := by
        dsimp only [xAvg, admAvg, S_k]; rw [PiLp.smul_apply, smul_eq_mul]; congr 1
        change (∑ t ∈ Finset.Icc 1 k, (θ t * α t) • diagVec (X (t + 1))).ofLp i = _
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun t _ ↦ by
          rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; rfl
      have h1 : (θ 1 * α 1) * (1 / 4) / S_inf ≤ (θ 1 * α 1) * (1 / 4) / S_k :=
        div_le_div_of_nonneg_left (by positivity) hS_k_pos hS_k_le
      have h2 : (θ 1 * α 1) * (1 / 4) / S_k ≤ xAvg i := by
        rw [hcoord, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hsum_i (inv_nonneg.mpr hS_k_pos.le)
      linarith [show c₀ / 2 = (θ 1 * α 1) * (1 / 4) / S_inf by dsimp only [c₀]; ring]
    have hbd := bddAbove_gapFunction_image hconv_game hbdd
      (continuousOn_pseudoGradient (hlip.isLipschitzGame erratum4Omega)) xAvg
    have hle := le_gapFunction hbd (fun _ ↦ by simp [erratum4Omega] :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ jointSet erratum4Omega)
    have hinner : inner ℝ (pseudoGradient erratum4Cost 0) (xAvg - 0) = xAvg 0 + xAvg 1 := by
      rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [pseudoGradient_apply, RCLike.inner_apply, conj_trivial]
      change xAvg 0 * partialDeriv erratum4Cost 0 0 + xAvg 1 * partialDeriv erratum4Cost 1 0 = _
      rw [partialDeriv_erratum4Cost, partialDeriv_erratum4Cost]; simp
    linarith [hxAvg_i 0, hxAvg_i 1]
  refine ⟨erratum4Omega, hne, hclosed, hconv, erratum4Cost, L_own, L_other,
    (⊤ : SimpleGraph (Fin 2)), W, 0, ε, A, X₀, hconv_game, hbdd, hlip, hmono, hW, hσ, zero_lt_one,
    by rw [hL_eq]; exact one_pos, fun i ↦ by fin_cases i <;> simp [X₀, erratum4Omega],
    by norm_num [ε], by norm_num [ε], hA_pos, hstep, ⟨c₀, hc₀_pos, hgap_lb⟩, fun C hC ↦ ?_⟩
  have htend : Tendsto (fun k : ℕ ↦ C / ((k : ℝ) ^ (1 / 2 - ε))) atTop (𝓝 0) :=
    tendsto_const_div_nat_rpow (by dsimp only [ε]; norm_num)
  obtain ⟨k, hk1, hk_lt⟩ :=
    ((eventually_ge_atTop 1).and (htend.eventually (gt_mem_nhds hc₀_pos))).exists
  exact ⟨k, hk1, hk_lt.trans_le (hgap_lb k hk1)⟩

/-- **Appendix A telescoping mismatch (`\label{app1}`)**: for any `a, b, A > 0` and all `t : ℕ`,
`θ (t + 1) * α (t + 1) * λ (t + 1) < θ t * α t`, refuting the equality claimed in Appendix A. -/
theorem erratum5_app1_tele_false {a b A : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (t : ℕ) :
    let α : ℕ → ℝ := fun s ↦ A / ((s + 1 : ℝ) ^ a)
    let lam : ℕ → ℝ := fun s ↦ ((s : ℝ) / (s + 1 : ℝ)) ^ (a + b)
    let θ : ℕ → ℝ := fun s ↦ 1 / ((s + 1 : ℝ) ^ b)
    θ (t + 1) * α (t + 1) * lam (t + 1) < θ t * α t := by
  intro α lam θ
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h1 : θ (t + 1) * α (t + 1) < θ t * α t := by
    dsimp only [θ, α]; push_cast
    rw [div_mul_div_comm, one_mul, div_mul_div_comm, one_mul,
      ← Real.rpow_add (by positivity : (0 : ℝ) < (t : ℝ) + 1 + 1),
      ← Real.rpow_add ht1, add_comm b a]
    exact div_lt_div_of_pos_left hA (Real.rpow_pos_of_pos ht1 _)
      (Real.rpow_lt_rpow ht1.le (by linarith) (by linarith))
  have hlam : lam (t + 1) ≤ 1 := Real.rpow_le_one (by positivity)
    (div_le_one_of_le₀ (by push_cast; linarith) (by positivity)) (by linarith)
  exact (mul_le_of_le_one_right (by dsimp only [θ, α]; positivity) hlam).trans_lt h1

/-- Repaired monotone rate corollary: choosing `a = 1/2 + ε/2` and `b = ε/2` for
`0 < ε < 1/2`, with `θ_t = 1 / (t + 1)^(ε/2)` and `2 L √2 A ≤ 1`, guarantees Nash equilibrium
existence, cluster-point Nash convergence, and the `O((k + 1)^{-(1/2 - ε)})` gap bound. -/
theorem cor_results_mon {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    {σ ε A : ℝ}
    (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω)
    (hlip : IsGlobalLipschitzGame J L_own L_other)
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ (pseudoGradient J))
    (hW : IsConnectedMixingMatrix G W) (hσ : IsSpectralContraction W σ) (hσ_lt : σ < 1)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hA : 0 < A)
    (hstep : 2 * lipConst L_own L_other * Real.sqrt 2 * A ≤ 1)
    (X₀ : Matrix (Fin n) (Fin n) ℝ) :
    let α : ℕ → ℝ := fun t ↦ A / ((t + 1 : ℝ) ^ (1 / 2 + ε / 2))
    let lam : ℕ → ℝ := fun t ↦ ((t : ℝ) / (t + 1 : ℝ)) ^ (1 / 2 + ε)
    let θ : ℕ → ℝ := fun t ↦ 1 / ((t + 1 : ℝ) ^ (ε / 2))
    let xAvg : ℕ → EuclideanSpace ℝ (Fin n) :=
      admAvg Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam θ X₀
    (∃ xStar : EuclideanSpace ℝ (Fin n), IsNashEquilibrium Ω J xStar) ∧
      (∀ xBar : EuclideanSpace ℝ (Fin n),
        MapClusterPt xBar atTop xAvg → IsNashEquilibrium Ω J xBar) ∧
      (∃ xBar : EuclideanSpace ℝ (Fin n),
        MapClusterPt xBar atTop xAvg ∧ IsNashEquilibrium Ω J xBar) ∧
      (∃ C ≥ 0, ∀ k ≥ 1, gapFunction Ω J (xAvg k) ≤ C / ((k + 1 : ℝ) ^ (1 / 2 - ε))) := by
  have hsq : 8 * lipConst L_own L_other ^ 2 * A ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 2 * lipConst L_own L_other * Real.sqrt 2 * A :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (lipConst_nonneg _ _)) (Real.sqrt_nonneg _))
        hA.le
    have hpow := pow_le_pow_left₀ h0 hstep 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, one_pow] at hpow; linarith
  obtain ⟨C, hC0, hC⟩ := th_main_of_eight_mul_sq_le_one hconv hbdd hlip hmono hW hσ hσ_lt
    (by linarith : 1 / 2 < 1 / 2 + ε / 2) (by linarith : 0 < ε / 2)
    (by linarith : (1 / 2 + ε / 2) + ε / 2 < 1) hA hsq X₀
  have hC' : ∃ C ≥ 0, ∀ k ≥ 1,
      gapFunction Ω J (admAvg Ω hconv.nonempty hconv.isClosed hconv.convex J W
        (fun t ↦ A / ((t + 1 : ℝ) ^ (1 / 2 + ε / 2)))
        (fun t ↦ ((t : ℝ) / (t + 1 : ℝ)) ^ (1 / 2 + ε))
        (fun t ↦ 1 / ((t + 1 : ℝ) ^ (ε / 2))) X₀ k) ≤ C / ((k + 1 : ℝ) ^ (1 / 2 - ε)) :=
    ⟨C, hC0, fun k hk ↦ by
      simpa only [show (1 / 2 + ε / 2 : ℝ) + ε / 2 = 1 / 2 + ε by ring,
        show (1 : ℝ) - (1 / 2 + ε / 2) - ε / 2 = 1 / 2 - ε by ring] using hC k hk⟩
  obtain ⟨C', hC'0, hC'bd⟩ := hC'
  have hcl := cluster_point_nash_of_gapFunction_rate hconv hbdd hlip W X₀
    (fun t ↦ div_pos one_pos (Real.rpow_pos_of_pos (by positivity) (ε / 2)))
    (fun t ↦ div_pos hA (Real.rpow_pos_of_pos (by positivity) (1 / 2 + ε / 2)))
    (by linarith : 0 < 1 / 2 - ε) hC'bd
  exact ⟨exists_isNashEquilibrium_of_isLipschitzGame hconv hbdd (hlip.isLipschitzGame Ω),
    hcl.1, hcl.2, ⟨C', hC'0, hC'bd⟩⟩

/-- Approximate Nash equilibrium rate under the repaired monotone rate setup: for sufficiently
large `k`, `admAvg ... k` is an `O((k + 1)^{-(1/4 - ε/2)})`-Nash equilibrium. -/
theorem cor_results_mon_eps_nash {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    {σ ε A : ℝ}
    (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω)
    (hlip : IsGlobalLipschitzGame J L_own L_other)
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ (pseudoGradient J))
    (hW : IsConnectedMixingMatrix G W) (hσ : IsSpectralContraction W σ) (hσ_lt : σ < 1)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hA : 0 < A)
    (hstep : 2 * lipConst L_own L_other * Real.sqrt 2 * A ≤ 1)
    (X₀ : Matrix (Fin n) (Fin n) ℝ) :
    let α : ℕ → ℝ := fun t ↦ A / ((t + 1 : ℝ) ^ (1 / 2 + ε / 2))
    let lam : ℕ → ℝ := fun t ↦ ((t : ℝ) / (t + 1 : ℝ)) ^ (1 / 2 + ε)
    let θ : ℕ → ℝ := fun t ↦ 1 / ((t + 1 : ℝ) ^ (ε / 2))
    let xAvg : ℕ → EuclideanSpace ℝ (Fin n) :=
      admAvg Ω hconv.nonempty hconv.isClosed hconv.convex J W α lam θ X₀
    ∃ C ≥ 0, ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K,
      GameTheory.IsEpsNashEquilibriumOn Ω (fun i z ↦ -J i z)
        (C / ((k + 1 : ℝ) ^ (1 / 4 - ε / 2))) (WithLp.ofLp (xAvg k)) := by
  intro α lam θ xAvg
  obtain ⟨_, _, _, ⟨C₀, _, hC₀⟩⟩ :=
    cor_results_mon hconv hbdd hlip hmono hW hσ hσ_lt hε₀ hε₁ hA hstep X₀
  let D : ℝ := sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    ‖p.1 - p.2‖ ^ 2) '' (jointSet Ω ×ˢ jointSet Ω))
  have hcomp_joint := isCompact_jointSet_of_isConvexGame_isBoundedGame hconv hbdd
  have hbdd_D : BddAbove ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1 - p.2‖ ^ 2) '' (jointSet Ω ×ˢ jointSet Ω)) :=
    ((hcomp_joint.prod hcomp_joint).image_of_continuousOn
      ((continuous_fst.sub continuous_snd).norm.pow 2).continuousOn).bddAbove
  have hD_nonneg : 0 ≤ D := by
    obtain ⟨x₀, hx₀⟩ := nonempty_jointSet hconv.nonempty
    exact (by simp : ‖x₀ - x₀‖ ^ 2 = 0) ▸ le_csSup hbdd_D ⟨(x₀, x₀), ⟨hx₀, hx₀⟩, rfl⟩
  have htend : Tendsto (fun k : ℕ ↦ (C₀ + 1) / ((k : ℝ) + 1) ^ (1 / 2 - ε)) atTop (𝓝 0) :=
    tendsto_const_div_nat_add_one_rpow (by linarith)
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (htend.eventually (gt_mem_nhds zero_lt_one)))
  let C_nash : ℝ := (1 + pseudoGradLipConst L_own L_other * D) * Real.sqrt (C₀ + 1)
  have hC_nash_nonneg : 0 ≤ C_nash := mul_nonneg (add_nonneg zero_le_one
    (mul_nonneg (pseudoGradLipConst_nonneg _ _) hD_nonneg)) (Real.sqrt_nonneg _)
  refine ⟨C_nash, hC_nash_nonneg, K, (hK K le_rfl).1, fun k hk ↦ ?_⟩
  obtain ⟨hk1, hk_lt1⟩ := hK k hk
  let δ : ℝ := (C₀ + 1) / ((k + 1 : ℝ) ^ (1 / 2 - ε))
  have hgap_lt : gapFunction Ω J (xAvg k) < δ :=
    (hC₀ k hk1).trans_lt (div_lt_div_of_pos_right (by linarith) (by positivity))
  have hmem : xAvg k ∈ jointSet Ω := admAvg_mem_jointSet hconv.nonempty hconv.isClosed hconv.convex
    J W X₀ (fun t ↦ div_pos one_pos (Real.rpow_pos_of_pos (by positivity) (ε / 2)))
    (fun t ↦ div_pos hA (Real.rpow_pos_of_pos (by positivity) (1 / 2 + ε / 2))) hk1
  have heps := isEpsNashEquilibrium_of_gapFunction_lt hconv hbdd (hlip.isLipschitzGame Ω)
    (div_pos (by linarith) (by positivity)) hk_lt1 hmem hgap_lt
  have hsqrt_eq : (1 + pseudoGradLipConst L_own L_other * D) * Real.sqrt δ =
      C_nash / ((k + 1 : ℝ) ^ (1 / 4 - ε / 2)) := by
    have h1 : Real.sqrt δ = Real.sqrt (C₀ + 1) / ((k + 1 : ℝ) ^ (1 / 4 - ε / 2)) := by
      dsimp only [δ]; rw [Real.sqrt_div (by linarith)]; simp only [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]; congr 2; ring
    dsimp only [C_nash]; rw [h1]; ring
  dsimp only [D] at hsqrt_eq; exact hsqrt_eq ▸ heps

end CorollaryMonotone

end Papers.arxiv_2507_11703
