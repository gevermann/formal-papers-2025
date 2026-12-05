module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danni Zhang, Dongling Wang, "Convergence to
   equilibrium for fully discretizations of nonlocal Cahn-Hilliard equation", arXiv:2509.10180
   (v1), https://arxiv.org/abs/2509.10180. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.NhdsWithin
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import PaperLib.Optimization.VariationalAnalysis.AnalyticKL
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Łojasiewicz Inequalities, Semi-Algebraic Truncated Potentials, and Sequence Convergence

This module formalizes the finite-dimensional Łojasiewicz gradient inequality, discrete
gradient-flow sequence convergence under descent and relative-error conditions (`H1` and `H2`),
the `C²` bounded-second-derivative truncated double-well potential `F_K`, Kurdyka's Łojasiewicz
theorem for `C¹` semi-algebraic functions, and the `C²` nonnegativity and semi-algebraicity of
the separable truncated potential `F_{K, M}`.

## Main declarations

- `Papers.«arxiv-2509.10180».SatisfiesLojasiewiczAt`, `satisfiesLojasiewiczAt_def`,
  `satisfiesLojasiewiczAt_iff`: the finite-dimensional Łojasiewicz gradient inequality at a point.
- `Papers.«arxiv-2509.10180».satisfiesLojasiewiczAt_of_analyticAt`,
  `satisfiesLojasiewiczAt_of_analyticOnNhd`: Łojasiewicz gradient inequality for real-analytic
  functions.
- `Papers.«arxiv-2509.10180».tendsto_of_lojasiewicz_gradient_descent`,
  `tendsto_of_analytic_gradient_descent`, `tendsto_of_semialgebraic_gradient_descent`:
  convergence of bounded discrete sequences satisfying `H1` and `H2`.
- `Papers.«arxiv-2509.10180».HasBoundedSecondDeriv`, `hasBoundedSecondDeriv_def`,
  `hasBoundedSecondDeriv_iff`: global second-derivative bound on `ℝ`.
- `Papers.«arxiv-2509.10180».doubleWell`, `truncPotential`, `truncPotentialDeriv`,
  `truncPotentialSecondDeriv`, `contDiff_truncPotential`,
  `hasBoundedSecondDeriv_truncPotential`: the double-well potential and its `C²` truncation `F_K`.
- `Papers.«arxiv-2509.10180».satisfiesLojasiewiczAt_of_isSemialgebraicMap`: Łojasiewicz gradient
  inequality for `C¹` semi-algebraic functions on `ℝ^M`.
- `Papers.«arxiv-2509.10180».truncPotentialVec`, `truncPotentialVec_nonneg`,
  `contDiff_truncPotentialVec`, `isSemialgebraicMap_truncPotentialVec`,
  `isSemialgebraicEReal_truncPotentialVec`: nonnegativity, `C²` regularity, and
  semi-algebraicity of `F_{K, M}`.

## Source correspondence

- Definition 3.1 (`NCHV3.tex`, lines 346–352, `\label{eq8}`):
  `SatisfiesLojasiewiczAt`.
- Theorem 3.1 (`NCHV3.tex`, lines 354–356, `\label{lem3}`):
  `satisfiesLojasiewiczAt_of_analyticAt`, `satisfiesLojasiewiczAt_of_analyticOnNhd`.
- Theorem 3.2 (`NCHV3.tex`, lines 359–372, `\label{the1}`):
  `tendsto_of_lojasiewicz_gradient_descent`, `tendsto_of_analytic_gradient_descent`,
  `tendsto_of_semialgebraic_gradient_descent`.
- Assumption 3.1 (`NCHV3.tex`, lines 623–630, `\label{assum1}`):
  `HasBoundedSecondDeriv`.
- Equation (3.27) (`NCHV3.tex`, lines 632–650, `\label{eq411}`):
  `doubleWell`, `truncPotential`, `truncPotentialDeriv`, `contDiff_truncPotential`,
  `hasBoundedSecondDeriv_truncPotential`.
- Theorem 3.8 (`NCHV3.tex`, lines 725–727, `\label{the8}`):
  `satisfiesLojasiewiczAt_of_isSemialgebraicMap`.
- Lemma 3.1 (`NCHV3.tex`, lines 729–731, `\label{lem6}`):
  `truncPotentialVec`, `truncPotentialVec_nonneg`, `contDiff_truncPotentialVec`,
  `isSemialgebraicMap_truncPotentialVec`, `isSemialgebraicEReal_truncPotentialVec`.
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2509_10180

/-! ### Definition 3.1 and Theorem 3.1: Łojasiewicz Inequality for Real-Analytic Functions -/

/-- A function `G : EuclideanSpace ℝ (Fin M) → ℝ` satisfies the Łojasiewicz inequality at `U_star`
if there exist `ν ∈ (0, 1 / 2]`, `γ₁ > 0`, and `σ > 0` such that
`|G V - G U_star| ^ (1 - ν) ≤ γ₁ * ‖gradient G V‖` whenever `‖V - U_star‖ < σ`. -/
def SatisfiesLojasiewiczAt {M : ℕ} (G : EuclideanSpace ℝ (Fin M) → ℝ)
    (U_star : EuclideanSpace ℝ (Fin M)) : Prop :=
  ∃ ν ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ γ₁ > (0 : ℝ), ∃ σ > (0 : ℝ),
    ∀ V : EuclideanSpace ℝ (Fin M), ‖V - U_star‖ < σ →
      |G V - G U_star| ^ (1 - ν) ≤ γ₁ * ‖gradient G V‖

theorem satisfiesLojasiewiczAt_def {M : ℕ} (G : EuclideanSpace ℝ (Fin M) → ℝ)
    (U_star : EuclideanSpace ℝ (Fin M)) :
    SatisfiesLojasiewiczAt G U_star =
      (∃ ν ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ γ₁ > (0 : ℝ), ∃ σ > (0 : ℝ),
        ∀ V : EuclideanSpace ℝ (Fin M), ‖V - U_star‖ < σ →
          |G V - G U_star| ^ (1 - ν) ≤ γ₁ * ‖gradient G V‖) := by
  unfold SatisfiesLojasiewiczAt
  rfl

@[simp]
theorem satisfiesLojasiewiczAt_iff {M : ℕ} {G : EuclideanSpace ℝ (Fin M) → ℝ}
    {U_star : EuclideanSpace ℝ (Fin M)} :
    SatisfiesLojasiewiczAt G U_star ↔
      ∃ ν ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ γ₁ > (0 : ℝ), ∃ σ > (0 : ℝ),
        ∀ V : EuclideanSpace ℝ (Fin M), ‖V - U_star‖ < σ →
          |G V - G U_star| ^ (1 - ν) ≤ γ₁ * ‖gradient G V‖ := by
  unfold SatisfiesLojasiewiczAt
  rfl

/-- Every function `G : EuclideanSpace ℝ (Fin M) → ℝ` that is real-analytic at `U_star` satisfies
the Łojasiewicz inequality at `U_star`. -/
theorem satisfiesLojasiewiczAt_of_analyticAt {M : ℕ} {G : EuclideanSpace ℝ (Fin M) → ℝ}
    {U_star : EuclideanSpace ℝ (Fin M)} (hG : AnalyticAt ℝ G U_star) :
    SatisfiesLojasiewiczAt G U_star := by
  obtain ⟨U, hU, μ, hμ, β, hβ, hineq⟩ :=
    VariationalAnalysis.exists_lojasiewicz_gradient_ineq_of_analyticAt hG
  obtain ⟨σ, hσ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ.1
  have hβ_inv_pos : 0 < β⁻¹ := inv_pos.2 hβ_pos
  have hβ_inv_lt : β⁻¹ < 1 := (inv_lt_one₀ hβ_pos).2 hβ.1
  have hhalf_le : (1 / 2 : ℝ) ≤ β⁻¹ := by
    simpa only [one_div] using inv_anti₀ hβ_pos hβ.2
  refine ⟨1 - β⁻¹, ⟨sub_pos.2 hβ_inv_lt, by linarith⟩, (μ⁻¹) ^ β⁻¹,
    Real.rpow_pos_of_pos (inv_pos.2 hμ) _, σ, hσ, fun V hV ↦ ?_⟩
  have hV_mem : V ∈ U := hball (by simpa only [Metric.mem_ball, dist_eq_norm] using hV)
  have h1 : |G V - G U_star| ≤ μ⁻¹ * ‖gradient G V‖ ^ β := by
    have hmul := mul_le_mul_of_nonneg_left (hineq V hV_mem) (inv_pos.2 hμ).le
    rwa [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul] at hmul
  have hpow := Real.rpow_le_rpow (abs_nonneg _) h1 hβ_inv_pos.le
  rw [Real.mul_rpow (inv_pos.2 hμ).le (Real.rpow_nonneg (norm_nonneg _) β),
    ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hβ_pos.ne', Real.rpow_one] at hpow
  have hexp : 1 - (1 - β⁻¹) = β⁻¹ := by ring
  rwa [hexp]

/-- Every globally real-analytic function `G : EuclideanSpace ℝ (Fin M) → ℝ` satisfies the
Łojasiewicz inequality at every point `U_star`. -/
theorem satisfiesLojasiewiczAt_of_analyticOnNhd {M : ℕ} {G : EuclideanSpace ℝ (Fin M) → ℝ}
    (hG : AnalyticOnNhd ℝ G Set.univ) (U_star : EuclideanSpace ℝ (Fin M)) :
    SatisfiesLojasiewiczAt G U_star :=
  satisfiesLojasiewiczAt_of_analyticAt (hG U_star (Set.mem_univ _))

/-! ### Theorem 3.2: Discrete Gradient-Flow Sequence Convergence under H1 and H2 -/

private lemma rpow_concave_sub_ge {ν a b : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (hb : 0 < b) (hba : b ≤ a) :
    ν * a ^ (ν - 1) * (a - b) ≤ a ^ ν - b ^ ν := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp
  · have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ ν) (Set.Icc b a) := fun t ht ↦
      (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hb ht.1).ne')).differentiableAt
        |>.differentiableWithinAt
    have hderiv : ∀ t ∈ Set.Ioo b a,
        HasDerivAt (fun s : ℝ ↦ s ^ ν) (ν * t ^ (ν - 1)) t := fun t ht ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_trans hb ht.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ ν) (fun t ↦ ν * t ^ (ν - 1)) hlt
        hdiff.continuousOn hderiv
    have hpow_le : a ^ (ν - 1) ≤ ξ ^ (ν - 1) :=
      Real.rpow_le_rpow_of_nonpos (lt_trans hb hξ.1) hξ.2.le (by linarith)
    have hsub_pos : 0 < a - b := sub_pos.2 hlt
    have hval : a ^ ν - b ^ ν = ν * ξ ^ (ν - 1) * (a - b) := by
      have h := (div_eq_iff hsub_pos.ne').1 hslope.symm
      linarith
    rw [hval]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le hν0.le) hsub_pos.le

private lemma step_norm_le_rpow_diff {ν γ₁ c₂ c₃ a b s g : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2) (hγ₁ : 0 < γ₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hb : 0 < b) (hba : b ≤ a) (ha1 : a ≤ 1) (hs : 0 ≤ s)
    (hH1 : c₂ * s ^ 2 ≤ a - b) (hH2 : g ≤ c₃ * s) (hLoj : b ^ (1 - ν) ≤ γ₁ * g) :
    s ≤ max ((γ₁ * c₃) / (ν * (2 : ℝ) ^ (ν - 1) * c₂))
      (c₂ ^ (-(1 / 2 : ℝ)) / (1 - (2 : ℝ) ^ (-ν))) * (a ^ ν - b ^ ν) := by
  have hab_pow : 0 ≤ a ^ ν - b ^ ν := sub_nonneg.2 (Real.rpow_le_rpow hb.le hba hν0.le)
  have ha_pos : 0 < a := lt_of_lt_of_le hb hba
  rcases le_or_gt a (2 * b) with ha2b | ha2b
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hab_pow)
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · positivity
    · have hpow_a : (2 : ℝ) ^ (ν - 1) * b ^ (ν - 1) ≤ a ^ (ν - 1) := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hb.le]
        exact Real.rpow_le_rpow_of_nonpos ha_pos ha2b (by linarith)
      have hdiff_bound : ν * (2 : ℝ) ^ (ν - 1) * b ^ (ν - 1) * (c₂ * s ^ 2) ≤ a ^ ν - b ^ ν := by
        have h1 : ν * (2 : ℝ) ^ (ν - 1) * b ^ (ν - 1) * (a - b) ≤ a ^ ν - b ^ ν :=
          le_trans (mul_le_mul_of_nonneg_right
            (by nlinarith [hν0, Real.rpow_pos_of_pos hb (ν - 1)]) (sub_nonneg.2 hba))
            (rpow_concave_sub_ge hν0 hν1 hb hba)
        exact le_trans (mul_le_mul_of_nonneg_left hH1 (by positivity)) h1
      have hgrad_bound : b ^ (1 - ν) ≤ (γ₁ * c₃) * s := by
        calc b ^ (1 - ν) ≤ γ₁ * g := hLoj
          _ ≤ γ₁ * (c₃ * s) := mul_le_mul_of_nonneg_left hH2 hγ₁.le
          _ = (γ₁ * c₃) * s := by ring
      have hprod := mul_le_mul hgrad_bound hdiff_bound (by positivity) (by positivity)
      have hcancel : b ^ (1 - ν) * (ν * (2 : ℝ) ^ (ν - 1) * b ^ (ν - 1) * (c₂ * s ^ 2)) =
          (ν * (2 : ℝ) ^ (ν - 1) * c₂) * s ^ 2 := by
        calc b ^ (1 - ν) * (ν * (2 : ℝ) ^ (ν - 1) * b ^ (ν - 1) * (c₂ * s ^ 2))
            = (ν * (2 : ℝ) ^ (ν - 1) * c₂) * (b ^ (1 - ν) * b ^ (ν - 1)) * s ^ 2 := by ring
          _ = (ν * (2 : ℝ) ^ (ν - 1) * c₂) * 1 * s ^ 2 := by
              rw [← Real.rpow_add hb, show (1 - ν) + (ν - 1) = 0 by ring, Real.rpow_zero]
          _ = (ν * (2 : ℝ) ^ (ν - 1) * c₂) * s ^ 2 := by ring
      rw [hcancel] at hprod
      have hdenom_pos : 0 < ν * (2 : ℝ) ^ (ν - 1) * c₂ := by positivity
      have hsq : (ν * (2 : ℝ) ^ (ν - 1) * c₂) * s ≤ (γ₁ * c₃) * (a ^ ν - b ^ ν) := by
        nlinarith [sq_nonneg s, hs_pos]
      rw [div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
      linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hab_pow)
    have hb_pow : b ^ ν ≤ (2 : ℝ) ^ (-ν) * a ^ ν := by
      have h1 : b ^ ν ≤ (a / 2) ^ ν := Real.rpow_le_rpow hb.le (by linarith) hν0.le
      rw [div_eq_inv_mul, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2⁻¹) ha_pos.le,
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        at h1
      exact h1
    have h1_sub_pos : 0 < 1 - (2 : ℝ) ^ (-ν) := by
      have hlt1 : (2 : ℝ) ^ (-ν) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.2 hν0)
      linarith
    have hs_sq : s ^ 2 ≤ c₂⁻¹ * a := by
      have h2 := mul_le_mul_of_nonneg_left (show c₂ * s ^ 2 ≤ a by linarith) (inv_pos.2 hc₂).le
      rwa [← mul_assoc, inv_mul_cancel₀ hc₂.ne', one_mul] at h2
    have hs_le : s ≤ c₂ ^ (-(1 / 2 : ℝ)) * a ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (sq_nonneg s) hs_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs, Nat.cast_ofNat,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
        Real.mul_rpow (inv_pos.2 hc₂).le ha_pos.le,
        Real.inv_rpow hc₂.le, ← Real.rpow_neg hc₂.le] at h1
      exact h1
    calc s ≤ c₂ ^ (-(1 / 2 : ℝ)) * a ^ (1 / 2 : ℝ) := hs_le
      _ ≤ c₂ ^ (-(1 / 2 : ℝ)) * a ^ ν :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ha_pos ha1 hν1)
            (Real.rpow_nonneg hc₂.le _)
      _ = (c₂ ^ (-(1 / 2 : ℝ)) / (1 - (2 : ℝ) ^ (-ν))) * ((1 - (2 : ℝ) ^ (-ν)) * a ^ ν) := by
          field_simp [h1_sub_pos.ne']
      _ ≤ (c₂ ^ (-(1 / 2 : ℝ)) / (1 - (2 : ℝ) ^ (-ν))) * (a ^ ν - b ^ ν) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Discrete Łojasiewicz Convergence Theorem**: if `G : EuclideanSpace ℝ (Fin M) → ℝ` is `C¹`
and satisfies the Łojasiewicz inequality at every point, and `(U n)` is a bounded sequence in
`EuclideanSpace ℝ (Fin M)` satisfying the descent condition `H1` and relative gradient bound `H2`,
then the whole sequence `(U n)` converges in `EuclideanSpace ℝ (Fin M)`. -/
theorem tendsto_of_lojasiewicz_gradient_descent {M : ℕ}
    {G : EuclideanSpace ℝ (Fin M) → ℝ} (hG_diff : ContDiff ℝ 1 G)
    {U : ℕ → EuclideanSpace ℝ (Fin M)} (hU_bdd : Bornology.IsBounded (Set.range U))
    (hH1 : ∃ c₂ > (0 : ℝ), ∀ n : ℕ, G (U n) - G (U (n + 1)) ≥ c₂ * ‖U (n + 1) - U n‖ ^ 2)
    (hH2 : ∃ c₃ > (0 : ℝ), ∀ n : ℕ, ‖gradient G (U (n + 1))‖ ≤ c₃ * ‖U (n + 1) - U n‖)
    (hLoj : ∀ U_star : EuclideanSpace ℝ (Fin M), SatisfiesLojasiewiczAt G U_star) :
    ∃ U_star : EuclideanSpace ℝ (Fin M), Tendsto U atTop (𝓝 U_star) := by
  obtain ⟨c₂, hc₂, hH1⟩ := hH1
  obtain ⟨c₃, hc₃, hH2⟩ := hH2
  have hG_anti : Antitone (fun n ↦ G (U n)) := antitone_nat_of_succ_le fun n ↦ by
    have h := hH1 n
    have hnonneg : 0 ≤ c₂ * ‖U (n + 1) - U n‖ ^ 2 := by positivity
    linarith
  obtain ⟨U_star, _, φ, hφ_mono, hφ_lim⟩ :=
    hU_bdd.isCompact_closure.tendsto_subseq (fun n ↦ subset_closure (Set.mem_range_self n))
  have hG_subseq : Tendsto (fun k ↦ G (U (φ k))) atTop (𝓝 (G U_star)) :=
    (hG_diff.continuous.tendsto U_star).comp hφ_lim
  have hG_ge : ∀ n : ℕ, G U_star ≤ G (U n) := fun n ↦ by
    refine le_of_tendsto' (hG_subseq.comp (tendsto_add_atTop_nat n)) fun k ↦ ?_
    exact hG_anti (le_trans (Nat.le_add_left n k) (hφ_mono.id_le (k + n)))
  have hG_lim : Tendsto (fun n ↦ G (U n)) atTop (𝓝 (G U_star)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hG_subseq) ε hε
    refine ⟨φ K, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hG_ge n))]
    have h1 := hK K le_rfl
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hG_ge (φ K)))] at h1
    linarith [hG_anti hn]
  by_cases hstat : ∃ N₀ : ℕ, G (U N₀) = G U_star
  · obtain ⟨N₀, hN₀⟩ := hstat
    have hconst : ∀ n ≥ N₀, U n = U N₀ := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep_eq : G (U (N₀ + m)) = G (U (N₀ + m + 1)) := by
          linarith [hG_ge (N₀ + m + 1), hG_anti (Nat.le_add_right (N₀ + m) 1),
            hG_anti (Nat.le_add_right N₀ m)]
        have hsq : c₂ * ‖U (N₀ + m + 1) - U (N₀ + m)‖ ^ 2 ≤ 0 := by linarith [hH1 (N₀ + m)]
        have hstep_id : U (N₀ + m + 1) = U (N₀ + m) := by
          by_contra hne
          have hpos : 0 < c₂ * ‖U (N₀ + m + 1) - U (N₀ + m)‖ ^ 2 :=
            mul_pos hc₂ (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))
          linarith
        rw [← add_assoc, hstep_id, ih (Nat.le_add_right N₀ m)]
    refine ⟨U N₀, Metric.tendsto_atTop.2 fun ε hε ↦ ⟨N₀, fun n hn ↦ ?_⟩⟩
    simpa [hconst n hn] using hε
  · push Not at hstat
    let e : ℕ → ℝ := fun n ↦ G (U n) - G U_star
    have he_pos : ∀ n, 0 < e n := fun n ↦
      lt_of_le_of_ne (sub_nonneg.2 (hG_ge n)) (Ne.symm (sub_ne_zero.2 (hstat n)))
    have he_anti : Antitone e := fun m n hmn ↦ sub_le_sub_right (hG_anti hmn) _
    have he_lim : Tendsto e atTop (𝓝 0) := by simpa [e] using hG_lim.sub_const (G U_star)
    obtain ⟨ν, hν, γ₁, hγ₁, σ, hσ, hLoj_ball⟩ := hLoj U_star
    let C : ℝ := max ((γ₁ * c₃) / (ν * (2 : ℝ) ^ (ν - 1) * c₂))
      (c₂ ^ (-(1 / 2 : ℝ)) / (1 - (2 : ℝ) ^ (-ν)))
    have hC_pos : 0 < C :=
      lt_of_lt_of_le (div_pos (mul_pos hγ₁ hc₃)
        (mul_pos (mul_pos hν.1 (Real.rpow_pos_of_pos two_pos _)) hc₂)) (le_max_left _ _)
    have he_pow_lim : Tendsto (fun n ↦ e n ^ ν) atTop (𝓝 0) := by
      rw [← Real.zero_rpow hν.1.ne']
      exact (Real.continuous_rpow_const hν.1.le).tendsto 0 |>.comp he_lim
    have hev : ∀ᶠ k in atTop,
        e (φ k) ≤ 1 ∧ e (φ k) < c₂ * (σ / 2) ^ 2 ∧
        ‖U (φ k) - U_star‖ + C * e (φ k) ^ ν < σ / 2 := by
      refine ((he_lim.comp hφ_mono.tendsto_atTop).eventually
        (Iic_mem_nhds zero_lt_one)).and ?_
      refine ((he_lim.comp hφ_mono.tendsto_atTop).eventually
        (Iio_mem_nhds (mul_pos hc₂ (sq_pos_of_pos (half_pos hσ))))).and ?_
      have h1 : Tendsto (fun k ↦ ‖U (φ k) - U_star‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.1
          (by
            have hsub := hφ_lim.sub (tendsto_const_nhds (x := U_star))
            rwa [sub_self] at hsub)
      have hsum := h1.add
        ((tendsto_const_nhds (x := C)).mul (he_pow_lim.comp hφ_mono.tendsto_atTop))
      rw [zero_add, mul_zero] at hsum
      exact hsum.eventually (Iio_mem_nhds (half_pos hσ))
    obtain ⟨K₀, hK₀_e1, _, hK₀_sum⟩ := hev.exists
    let N₀ : ℕ := φ K₀
    have hstep_small : ∀ n ≥ N₀, ‖U (n + 1) - U n‖ < σ / 2 := by
      intro n hn
      have h1 : c₂ * ‖U (n + 1) - U n‖ ^ 2 ≤ e n := by
        have := (he_pos (n + 1)).le
        dsimp [e] at this ⊢
        linarith [hH1 n]
      have h2 : ‖U (n + 1) - U n‖ ^ 2 < (σ / 2) ^ 2 := by nlinarith [he_anti hn]
      nlinarith [norm_nonneg (U (n + 1) - U n), half_pos hσ]
    have hind : ∀ m : ℕ,
        (∑ i ∈ Finset.range m, ‖U (N₀ + i + 1) - U (N₀ + i)‖) ≤ C * (e N₀ ^ ν - e (N₀ + m) ^ ν) ∧
        ‖U (N₀ + m) - U_star‖ + C * e (N₀ + m) ^ ν < σ / 2 := by
      intro m
      induction m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero, sub_self, mul_zero, le_refl,
          true_and]
        exact hK₀_sum
      | succ m ih =>
        obtain ⟨ih_sum, ih_ball⟩ := ih
        have h_in_ball : ‖U (N₀ + m + 1) - U_star‖ < σ := by
          have htri : ‖U (N₀ + m + 1) - U_star‖ ≤
              ‖U (N₀ + m + 1) - U (N₀ + m)‖ + ‖U (N₀ + m) - U_star‖ := by
            simpa only [sub_add_sub_cancel] using
              norm_add_le (U (N₀ + m + 1) - U (N₀ + m)) (U (N₀ + m) - U_star)
          have hprev : ‖U (N₀ + m) - U_star‖ < σ / 2 := by
            have := Real.rpow_pos_of_pos (he_pos (N₀ + m)) ν
            nlinarith
          linarith [hstep_small (N₀ + m) (Nat.le_add_right N₀ m)]
        have hLoj_step : e (N₀ + m + 1) ^ (1 - ν) ≤ γ₁ * ‖gradient G (U (N₀ + m + 1))‖ := by
          have h := hLoj_ball (U (N₀ + m + 1)) h_in_ball
          rwa [abs_of_pos (he_pos (N₀ + m + 1))] at h
        have hstep_le : ‖U (N₀ + m + 1) - U (N₀ + m)‖ ≤
            C * (e (N₀ + m) ^ ν - e (N₀ + m + 1) ^ ν) :=
          step_norm_le_rpow_diff hν.1 hν.2 hγ₁ hc₂ hc₃ (he_pos (N₀ + m + 1))
            (he_anti (Nat.le_add_right (N₀ + m) 1))
            (le_trans (he_anti (Nat.le_add_right N₀ m)) hK₀_e1)
            (norm_nonneg _)
            (by dsimp [e]; linarith [hH1 (N₀ + m)]) (hH2 (N₀ + m)) hLoj_step
        have hsum_succ :
            (∑ i ∈ Finset.range (m + 1), ‖U (N₀ + i + 1) - U (N₀ + i)‖) ≤
              C * (e N₀ ^ ν - e (N₀ + (m + 1)) ^ ν) := by
          rw [Finset.sum_range_succ, ← add_assoc]
          linarith
        refine ⟨hsum_succ, ?_⟩
        have hteles : ‖U (N₀ + (m + 1)) - U_star‖ ≤
            ‖U N₀ - U_star‖ + ∑ i ∈ Finset.range (m + 1), ‖U (N₀ + i + 1) - U (N₀ + i)‖ := by
          clear ih_sum ih_ball h_in_ball hLoj_step hstep_le hsum_succ
          induction m with
          | zero =>
            simp only [zero_add, Finset.range_one, Finset.sum_singleton]
            rw [add_comm ‖U N₀ - U_star‖]
            have htri := norm_add_le (U (N₀ + 1) - U N₀) (U N₀ - U_star)
            simpa only [add_zero, sub_add_sub_cancel] using htri
          | succ k ihk =>
            rw [Finset.sum_range_succ]
            have htri : ‖U (N₀ + (k + 1 + 1)) - U_star‖ ≤
                ‖U (N₀ + (k + 1)) - U_star‖ + ‖U (N₀ + (k + 1) + 1) - U (N₀ + (k + 1))‖ := by
              rw [add_comm ‖U (N₀ + (k + 1)) - U_star‖, ← add_assoc]
              simpa only [sub_add_sub_cancel] using
                norm_add_le (U (N₀ + (k + 1) + 1) - U (N₀ + (k + 1))) (U (N₀ + (k + 1)) - U_star)
            linarith
        linarith
    have hsummable : Summable (fun i : ℕ ↦ dist (U (N₀ + i)) (U (N₀ + i + 1))) := by
      refine summable_of_sum_range_le (c := C * e N₀ ^ ν) (fun _ ↦ dist_nonneg) fun m ↦ ?_
      have h1 := (hind m).1
      have hnonneg : 0 ≤ C * e (N₀ + m) ^ ν :=
        mul_nonneg hC_pos.le (Real.rpow_nonneg (he_pos _).le _)
      have hdist : ∀ i, dist (U (N₀ + i)) (U (N₀ + i + 1)) = ‖U (N₀ + i + 1) - U (N₀ + i)‖ :=
        fun i ↦ by rw [dist_comm, dist_eq_norm]
      simp_rw [hdist]
      linarith
    have hcauchy_shift := cauchySeq_of_summable_dist hsummable
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
    obtain ⟨M₁, hM₁⟩ := Metric.cauchySeq_iff.1 hcauchy_shift ε hε
    refine ⟨N₀ + M₁, fun m hm n hn ↦ ?_⟩
    obtain ⟨km, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N₀ M₁) hm)
    obtain ⟨kn, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N₀ M₁) hn)
    exact hM₁ km (by omega) kn (by omega)

/-- **Discrete Real-Analytic Convergence Theorem**: if `G : EuclideanSpace ℝ (Fin M) → ℝ` is
real-analytic everywhere and `(U n)` is a bounded sequence satisfying `H1` and `H2`, then `(U n)`
converges in `EuclideanSpace ℝ (Fin M)`. -/
theorem tendsto_of_analytic_gradient_descent {M : ℕ}
    {G : EuclideanSpace ℝ (Fin M) → ℝ} (hG_an : AnalyticOnNhd ℝ G Set.univ)
    {U : ℕ → EuclideanSpace ℝ (Fin M)} (hU_bdd : Bornology.IsBounded (Set.range U))
    (hH1 : ∃ c₂ > (0 : ℝ), ∀ n : ℕ, G (U n) - G (U (n + 1)) ≥ c₂ * ‖U (n + 1) - U n‖ ^ 2)
    (hH2 : ∃ c₃ > (0 : ℝ), ∀ n : ℕ, ‖gradient G (U (n + 1))‖ ≤ c₃ * ‖U (n + 1) - U n‖) :
    ∃ U_star : EuclideanSpace ℝ (Fin M), Tendsto U atTop (𝓝 U_star) :=
  tendsto_of_lojasiewicz_gradient_descent (hG_an.contDiff) hU_bdd hH1 hH2
    (satisfiesLojasiewiczAt_of_analyticOnNhd hG_an)

/-! ### Assumption 3.1 and Equation (3.27): Truncated Double-Well Potential `F_K` -/

/-- A function `f : ℝ → ℝ` satisfies the global second-derivative bound with constant `β > 0`
if `f` is `C²` and `|f''(s)| ≤ β` for all `s ∈ ℝ`. -/
def HasBoundedSecondDeriv (f : ℝ → ℝ) (β : ℝ) : Prop :=
  0 < β ∧ ContDiff ℝ 2 f ∧ ∀ s : ℝ, |deriv (deriv f) s| ≤ β

theorem hasBoundedSecondDeriv_def (f : ℝ → ℝ) (β : ℝ) :
    HasBoundedSecondDeriv f β =
      (0 < β ∧ ContDiff ℝ 2 f ∧ ∀ s : ℝ, |deriv (deriv f) s| ≤ β) := by
  unfold HasBoundedSecondDeriv
  rfl

@[simp]
theorem hasBoundedSecondDeriv_iff {f : ℝ → ℝ} {β : ℝ} :
    HasBoundedSecondDeriv f β ↔
      0 < β ∧ ContDiff ℝ 2 f ∧ ∀ s : ℝ, |deriv (deriv f) s| ≤ β := by
  unfold HasBoundedSecondDeriv
  rfl

/-- The standard double-well potential `F(r) = (1 / 4) * (r ^ 2 - 1) ^ 2`. -/
def doubleWell (r : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (r ^ 2 - 1) ^ 2

theorem doubleWell_def :
    doubleWell = fun r : ℝ ↦ (1 / 4 : ℝ) * (r ^ 2 - 1) ^ 2 := by
  unfold doubleWell
  rfl

@[simp]
theorem doubleWell_apply (r : ℝ) :
    doubleWell r = (1 / 4 : ℝ) * (r ^ 2 - 1) ^ 2 := by
  unfold doubleWell
  rfl

theorem doubleWell_nonneg (r : ℝ) : 0 ≤ doubleWell r := by
  rw [doubleWell_apply]
  positivity

theorem hasDerivAt_doubleWell (r : ℝ) :
    HasDerivAt doubleWell (r ^ 3 - r) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).sub_const (1 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) * (x ^ 2 - 1) ^ 2)
      ((1 / 4 : ℝ) * (2 * (r ^ 2 - 1) ^ 1 * (2 * r))) r :=
    (h1.pow 2).const_mul (1 / 4 : ℝ)
  have heq : doubleWell = fun x : ℝ ↦ (1 / 4 : ℝ) * (x ^ 2 - 1) ^ 2 := doubleWell_def
  rw [heq]
  convert h2 using 1
  ring

theorem deriv_doubleWell (r : ℝ) :
    deriv doubleWell r = r ^ 3 - r :=
  (hasDerivAt_doubleWell r).deriv

theorem hasDerivAt_deriv_doubleWell (r : ℝ) :
    HasDerivAt (deriv doubleWell) (3 * r ^ 2 - 1) r := by
  rw [show deriv doubleWell = fun x : ℝ ↦ x ^ 3 - x from funext deriv_doubleWell]
  simpa using (hasDerivAt_pow 3 r).fun_sub (hasDerivAt_id r)

theorem deriv_deriv_doubleWell (r : ℝ) :
    deriv (deriv doubleWell) r = 3 * r ^ 2 - 1 :=
  (hasDerivAt_deriv_doubleWell r).deriv

/-- The `C²` quadratic-tail truncated double-well potential `F_K` (`K > 1`). -/
def truncPotential (K r : ℝ) : ℝ :=
  if K < r then
    ((3 * K ^ 2 - 1) / 2) * r ^ 2 - 2 * K ^ 3 * r + (1 / 4 : ℝ) * (3 * K ^ 4 + 1)
  else if -K ≤ r then
    (1 / 4 : ℝ) * (r ^ 2 - 1) ^ 2
  else
    ((3 * K ^ 2 - 1) / 2) * r ^ 2 + 2 * K ^ 3 * r + (1 / 4 : ℝ) * (3 * K ^ 4 + 1)

theorem truncPotential_def (K : ℝ) :
    truncPotential K = fun r : ℝ ↦
      if K < r then
        ((3 * K ^ 2 - 1) / 2) * r ^ 2 - 2 * K ^ 3 * r + (1 / 4 : ℝ) * (3 * K ^ 4 + 1)
      else if -K ≤ r then
        (1 / 4 : ℝ) * (r ^ 2 - 1) ^ 2
      else
        ((3 * K ^ 2 - 1) / 2) * r ^ 2 + 2 * K ^ 3 * r + (1 / 4 : ℝ) * (3 * K ^ 4 + 1) := by
  unfold truncPotential
  rfl

@[simp]
theorem truncPotential_apply (K r : ℝ) :
    truncPotential K r =
      if K < r then
        ((3 * K ^ 2 - 1) / 2) * r ^ 2 - 2 * K ^ 3 * r + (1 / 4 : ℝ) * (3 * K ^ 4 + 1)
      else if -K ≤ r then
        (1 / 4 : ℝ) * (r ^ 2 - 1) ^ 2
      else
        ((3 * K ^ 2 - 1) / 2) * r ^ 2 + 2 * K ^ 3 * r + (1 / 4 : ℝ) * (3 * K ^ 4 + 1) := by
  unfold truncPotential
  rfl

/-- Explicit first derivative `F_K'` of the truncated double-well potential `F_K`. -/
def truncPotentialDeriv (K r : ℝ) : ℝ :=
  if K < r then
    (3 * K ^ 2 - 1) * r - 2 * K ^ 3
  else if -K ≤ r then
    r ^ 3 - r
  else
    (3 * K ^ 2 - 1) * r + 2 * K ^ 3

/-- Explicit second derivative `F_K''` of the truncated double-well potential `F_K`. -/
def truncPotentialSecondDeriv (K r : ℝ) : ℝ :=
  if K < r then
    3 * K ^ 2 - 1
  else if -K ≤ r then
    3 * r ^ 2 - 1
  else
    3 * K ^ 2 - 1

theorem truncPotential_eq_doubleWell_of_abs_le {K r : ℝ} (hr : |r| ≤ K) :
    truncPotential K r = doubleWell r := by
  rw [abs_le] at hr
  simp [truncPotential_apply, not_lt.2 hr.2, hr.1]

theorem truncPotential_nonneg {K : ℝ} (hK : 1 < K) (r : ℝ) :
    0 ≤ truncPotential K r := by
  simp only [truncPotential_apply]
  have hK2 : 1 < K ^ 2 := by nlinarith
  have hK3 : K < K ^ 3 := by nlinarith
  split_ifs with h1 h2
  · have hid : ((3 * K ^ 2 - 1) / 2) * r ^ 2 - 2 * K ^ 3 * r + (1 / 4 : ℝ) * (3 * K ^ 4 + 1) =
        ((3 * K ^ 2 - 1) / 2) * (r - K) ^ 2 + (K ^ 3 - K) * (r - K) +
          (1 / 4 : ℝ) * (K ^ 2 - 1) ^ 2 := by ring
    rw [hid]
    have ha : 0 ≤ ((3 * K ^ 2 - 1) / 2) * (r - K) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hb : 0 ≤ (K ^ 3 - K) * (r - K) := mul_nonneg (by linarith) (by linarith)
    have hc : 0 ≤ (1 / 4 : ℝ) * (K ^ 2 - 1) ^ 2 := by positivity
    linarith
  · positivity
  · have hid : ((3 * K ^ 2 - 1) / 2) * r ^ 2 + 2 * K ^ 3 * r + (1 / 4 : ℝ) * (3 * K ^ 4 + 1) =
        ((3 * K ^ 2 - 1) / 2) * (r + K) ^ 2 + (K ^ 3 - K) * (-K - r) +
          (1 / 4 : ℝ) * (K ^ 2 - 1) ^ 2 := by ring
    rw [hid]
    have ha : 0 ≤ ((3 * K ^ 2 - 1) / 2) * (r + K) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hb : 0 ≤ (K ^ 3 - K) * (-K - r) := mul_nonneg (by linarith) (by linarith)
    have hc : 0 ≤ (1 / 4 : ℝ) * (K ^ 2 - 1) ^ 2 := by positivity
    linarith

private lemma ite_two_left {K x : ℝ} (hx : K < x) (a b c : ℝ) :
    (if K < x then a else if -K ≤ x then b else c) = a :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma ite_two_mid {K x : ℝ} (hx1 : x ≤ K) (hx2 : -K ≤ x) (a b c : ℝ) :
    (if K < x then a else if -K ≤ x then b else c) = b := by
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hx1),
    ite_eq_left_iff.mpr fun h ↦ absurd hx2 h]

private lemma ite_two_right {K x : ℝ} (hx1 : x ≤ K) (hx2 : x < -K) (a b c : ℝ) :
    (if K < x then a else if -K ≤ x then b else c) = c := by
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hx1),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hx2)]

private lemma hasDerivAt_piecewise_two_knots {K : ℝ} (hK : 0 < K)
    (f₁ f₂ f₃ g₁ g₂ g₃ : ℝ → ℝ)
    (hd₁ : ∀ x, HasDerivAt f₁ (g₁ x) x) (hd₂ : ∀ x, HasDerivAt f₂ (g₂ x) x)
    (hd₃ : ∀ x, HasDerivAt f₃ (g₃ x) x)
    (hfK : f₁ K = f₂ K) (hgK : g₁ K = g₂ K)
    (hfNK : f₂ (-K) = f₃ (-K)) (hgNK : g₂ (-K) = g₃ (-K)) (r : ℝ) :
    HasDerivAt (fun x ↦ if K < x then f₁ x else if -K ≤ x then f₂ x else f₃ x)
      (if K < r then g₁ r else if -K ≤ r then g₂ r else g₃ r) r := by
  by_cases hgt : K < r
  · rw [ite_two_left hgt]
    exact (hd₁ r).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ ite_two_left hx _ _ _)
  · by_cases hlt : r < -K
    · rw [ite_two_right (not_lt.1 hgt) hlt]
      exact (hd₃ r).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x hx ↦
          ite_two_right (by linarith [hx.out]) hx.out _ _ _)
    · push Not at hgt hlt
      rcases lt_or_eq_of_le hgt with hrK | hrK
      · rcases lt_or_eq_of_le hlt with hKr | hKr
        · rw [ite_two_mid hrK.le hKr.le]
          exact (hd₂ r).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hKr hrK) fun x hx ↦
              ite_two_mid hx.2.le hx.1.le _ _ _)
        · subst hKr
          rw [ite_two_mid (by linarith) le_rfl]
          have hright : HasDerivWithinAt
              (fun x ↦ if K < x then f₁ x else if -K ≤ x then f₂ x else f₃ x)
              (g₂ (-K)) (Set.Ici (-K)) (-K) := by
            refine (hd₂ (-K)).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
            · refine Filter.eventuallyEq_of_mem
                (inter_mem_nhdsWithin (Set.Ici (-K)) (Iio_mem_nhds (by linarith : -K < K)))
                fun x hx ↦ ite_two_mid hx.2.le hx.1 _ _ _
            · exact ite_two_mid (by linarith) le_rfl _ _ _
          have hleft : HasDerivWithinAt
              (fun x ↦ if K < x then f₁ x else if -K ≤ x then f₂ x else f₃ x)
              (g₂ (-K)) (Set.Iic (-K)) (-K) := by
            rw [hgNK]
            refine (hd₃ (-K)).hasDerivWithinAt.congr ?_ ?_
            · intro x hx
              rcases lt_or_eq_of_le hx with hlt' | rfl
              · exact ite_two_right (by linarith) hlt' _ _ _
              · rw [ite_two_mid (by linarith) le_rfl, hfNK]
            · rw [ite_two_mid (by linarith) le_rfl, hfNK]
          simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
      · subst hrK
        rw [ite_two_mid le_rfl (by linarith)]
        have hright : HasDerivWithinAt
            (fun x ↦ if r < x then f₁ x else if -r ≤ x then f₂ x else f₃ x)
            (g₂ r) (Set.Ici r) r := by
          rw [← hgK]
          refine (hd₁ r).hasDerivWithinAt.congr ?_ ?_
          · intro x hx
            rcases lt_or_eq_of_le hx with hgt' | rfl
            · exact ite_two_left hgt' _ _ _
            · rw [ite_two_mid le_rfl (by linarith), hfK]
          · rw [ite_two_mid le_rfl (by linarith), hfK]
        have hleft : HasDerivWithinAt
            (fun x ↦ if r < x then f₁ x else if -r ≤ x then f₂ x else f₃ x)
            (g₂ r) (Set.Iic r) r := by
          refine (hd₂ r).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
          · refine Filter.eventuallyEq_of_mem
              (inter_mem_nhdsWithin (Set.Iic r) (Ioi_mem_nhds (by linarith : -r < r)))
              fun x hx ↦ ite_two_mid hx.1 hx.2.le _ _ _
          · exact ite_two_mid le_rfl (by linarith) _ _ _
        simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright

theorem hasDerivAt_truncPotential {K : ℝ} (hK : 1 < K) (r : ℝ) :
    HasDerivAt (truncPotential K) (truncPotentialDeriv K r) r := by
  rw [truncPotential_def]
  refine hasDerivAt_piecewise_two_knots (by linarith)
    (fun x ↦ ((3 * K ^ 2 - 1) / 2) * x ^ 2 - 2 * K ^ 3 * x + (1 / 4 : ℝ) * (3 * K ^ 4 + 1))
    doubleWell
    (fun x ↦ ((3 * K ^ 2 - 1) / 2) * x ^ 2 + 2 * K ^ 3 * x + (1 / 4 : ℝ) * (3 * K ^ 4 + 1))
    (fun x ↦ (3 * K ^ 2 - 1) * x - 2 * K ^ 3)
    (fun x ↦ x ^ 3 - x)
    (fun x ↦ (3 * K ^ 2 - 1) * x + 2 * K ^ 3)
    (fun x ↦ ?_) hasDerivAt_doubleWell (fun x ↦ ?_)
    (by simp only [doubleWell_apply]; ring) (by ring)
    (by simp only [doubleWell_apply]; ring) (by ring) r
  · have hd := (((hasDerivAt_pow 2 x).const_mul ((3 * K ^ 2 - 1) / 2)).fun_sub
      ((hasDerivAt_id x).const_mul (2 * K ^ 3))).add_const ((1 / 4 : ℝ) * (3 * K ^ 4 + 1))
    simpa only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] using
      hd.congr_deriv (by ring)
  · have hd := (((hasDerivAt_pow 2 x).const_mul ((3 * K ^ 2 - 1) / 2)).fun_add
      ((hasDerivAt_id x).const_mul (2 * K ^ 3))).add_const ((1 / 4 : ℝ) * (3 * K ^ 4 + 1))
    simpa only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] using
      hd.congr_deriv (by ring)

theorem deriv_truncPotential {K : ℝ} (hK : 1 < K) (r : ℝ) :
    deriv (truncPotential K) r = truncPotentialDeriv K r :=
  (hasDerivAt_truncPotential hK r).deriv

theorem hasDerivAt_truncPotentialDeriv {K : ℝ} (hK : 1 < K) (r : ℝ) :
    HasDerivAt (truncPotentialDeriv K) (truncPotentialSecondDeriv K r) r := by
  refine hasDerivAt_piecewise_two_knots (by linarith)
    (fun x ↦ (3 * K ^ 2 - 1) * x - 2 * K ^ 3)
    (fun x ↦ x ^ 3 - x)
    (fun x ↦ (3 * K ^ 2 - 1) * x + 2 * K ^ 3)
    (fun _ ↦ 3 * K ^ 2 - 1)
    (fun x ↦ 3 * x ^ 2 - 1)
    (fun _ ↦ 3 * K ^ 2 - 1)
    (fun x ↦ by simpa using ((hasDerivAt_id x).const_mul (3 * K ^ 2 - 1)).sub_const (2 * K ^ 3))
    (fun x ↦ by simpa using (hasDerivAt_pow 3 x).fun_sub (hasDerivAt_id x))
    (fun x ↦ by simpa using ((hasDerivAt_id x).const_mul (3 * K ^ 2 - 1)).add_const (2 * K ^ 3))
    (by ring) rfl (by ring) (by ring) r

theorem deriv_truncPotentialDeriv {K : ℝ} (hK : 1 < K) (r : ℝ) :
    deriv (truncPotentialDeriv K) r = truncPotentialSecondDeriv K r :=
  (hasDerivAt_truncPotentialDeriv hK r).deriv

theorem continuous_truncPotentialSecondDeriv {K : ℝ} (hK : 1 < K) :
    Continuous (truncPotentialSecondDeriv K) := by
  have heq : truncPotentialSecondDeriv K = fun r : ℝ ↦ 3 * (max (-K) (min K r)) ^ 2 - 1 := by
    ext r
    simp only [truncPotentialSecondDeriv]
    split_ifs with h1 h2
    · rw [min_eq_left h1.le, max_eq_right (by linarith)]
    · rw [min_eq_right (not_lt.1 h1), max_eq_right h2]
    · have hlt : r < -K := not_le.1 h2
      rw [min_eq_right (by linarith), max_eq_left hlt.le]
      ring
  rw [heq]
  fun_prop

/-- For `1 < K`, the truncated potential `F_K` is `C²` on `ℝ`. -/
theorem contDiff_truncPotential {K : ℝ} (hK : 1 < K) :
    ContDiff ℝ 2 (truncPotential K) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_truncPotential hK r).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv (truncPotential K) = truncPotentialDeriv K from funext (deriv_truncPotential hK),
    show ((1 : ℕ∞) : WithTop ℕ∞) = 1 by rfl, contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_truncPotentialDeriv hK r).differentiableAt, ?_⟩
  rw [show deriv (truncPotentialDeriv K) = truncPotentialSecondDeriv K from
    funext (deriv_truncPotentialDeriv hK)]
  exact continuous_truncPotentialSecondDeriv hK

/-- For `1 < K`, the truncated potential `F_K` satisfies `HasBoundedSecondDeriv` with
`β = 3 * K ^ 2 - 1`. -/
theorem hasBoundedSecondDeriv_truncPotential {K : ℝ} (hK : 1 < K) :
    HasBoundedSecondDeriv (truncPotential K) (3 * K ^ 2 - 1) := by
  have hpos : 0 < 3 * K ^ 2 - 1 := by nlinarith
  refine ⟨hpos, contDiff_truncPotential hK, fun s ↦ ?_⟩
  rw [show deriv (truncPotential K) = truncPotentialDeriv K from funext (deriv_truncPotential hK),
    deriv_truncPotentialDeriv hK s]
  simp only [truncPotentialSecondDeriv]
  split_ifs with h1 h2
  · exact le_of_eq (abs_of_pos hpos)
  · have hs : s ^ 2 ≤ K ^ 2 := by nlinarith [not_lt.1 h1]
    rw [abs_le]
    constructor <;> nlinarith
  · exact le_of_eq (abs_of_pos hpos)

/-! ### Theorem 3.8 and Lemma 3.1: Semi-Algebraic Łojasiewicz Inequality and `F_{K, M}` -/

private lemma isSemialgebraicMap_truncPotential (K : ℝ) :
    TauCeti.IsSemialgebraicMap (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ truncPotential K (x 0)) := by
  rw [← TauCeti.isSemialgebraicOn_univ]
  open MvPolynomial in
  let p₁ : MvPolynomial (Fin 1) ℝ :=
    C ((3 * K ^ 2 - 1) / 2) * X 0 ^ 2 - C (2 * K ^ 3) * X 0 + C ((1 / 4 : ℝ) * (3 * K ^ 4 + 1))
  let p₂ : MvPolynomial (Fin 1) ℝ := C (1 / 4 : ℝ) * (X 0 ^ 2 - 1) ^ 2
  let p₃ : MvPolynomial (Fin 1) ℝ :=
    C ((3 * K ^ 2 - 1) / 2) * X 0 ^ 2 + C (2 * K ^ 3) * X 0 + C ((1 / 4 : ℝ) * (3 * K ^ 4 + 1))
  let s₁ : Set (Fin 1 → ℝ) := {x | eval x (C K) < eval x (X 0)}
  let s₂ : Set (Fin 1 → ℝ) := {x | eval x (C (-K)) ≤ eval x (X 0)}
  have hs₁ : TauCeti.IsSemialgebraic s₁ := TauCeti.isSemialgebraic_eval_lt _ _
  have hs₂ : TauCeti.IsSemialgebraic s₂ := TauCeti.isSemialgebraic_eval_le _ _
  refine TauCeti.IsSemialgebraicOn.glue (s := Set.univ) (t := s₁)
    ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · refine (TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ p₁)
      (TauCeti.isSemialgebraic_univ.inter hs₁)).congr fun x hx ↦ ?_
    ext ⟨⟩
    have hgt : K < x 0 := by simpa [s₁] using hx.2
    simp [truncPotential_apply, hgt, p₁]
  · refine TauCeti.IsSemialgebraicOn.glue (s := Set.univ \ s₁) (t := s₂) ?_ ?_
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · refine (TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ p₂)
        ((TauCeti.isSemialgebraic_univ.sdiff hs₁).inter hs₂)).congr fun x hx ↦ ?_
      ext ⟨⟩
      have hgt : ¬ K < x 0 := by simpa [s₁] using hx.1.2
      have hge : -K ≤ x 0 := by simpa [s₂] using hx.2
      simp [truncPotential_apply, hgt, hge, p₂]
    · refine (TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ p₃)
        ((TauCeti.isSemialgebraic_univ.sdiff hs₁).sdiff hs₂)).congr fun x hx ↦ ?_
      ext ⟨⟩
      have hgt : ¬ K < x 0 := by simpa [s₁] using hx.1.2
      have hge : ¬ -K ≤ x 0 := by simpa [s₂] using hx.2
      simp [truncPotential_apply, hgt, hge, p₃]

private lemma isSemialgebraicMap_of_isSemialgebraicEReal_coe {M : ℕ}
    {f : (Fin M → ℝ) → ℝ}
    (hf : VariationalAnalysis.IsSemialgebraicEReal (fun x ↦ (f x : EReal))) :
    TauCeti.IsSemialgebraicMap (fun (x : Fin M → ℝ) (_ : Unit) ↦ f x) := by
  rw [TauCeti.isSemialgebraicMap_def]
  have hset : TauCeti.IsSemialgebraic {z : Fin (M + 1) → ℝ | f (Fin.init z) = z (Fin.last M)} := by
    simpa only [EReal.coe_eq_coe_iff] using (VariationalAnalysis.isSemialgebraicEReal_iff.1 hf).2
  let e : Fin (M + 1) ≃ Fin M ⊕ Unit :=
    (finSumFinEquiv (m := M) (n := 1)).symm.trans
      ((Equiv.refl (Fin M)).sumCongr finOneEquiv)
  have hpre := (TauCeti.isSemialgebraic_preimage_comp_equiv (s :=
    {z : Fin (M + 1) → ℝ | f (Fin.init z) = z (Fin.last M)}) e).2 hset
  convert hpre using 1
  ext w
  rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
  simp only [Set.mem_univ, true_and, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
  have hinit : Fin.init (w ∘ e) = w ∘ Sum.inl := by
    ext i
    simp [Fin.init, e]
  have hlast : e (Fin.last M) = Sum.inr () := by
    have h1 : (finSumFinEquiv (m := M) (n := 1)) (Sum.inr 0) = Fin.last M := by
      ext
      simp [finSumFinEquiv_apply_right, Fin.natAdd]
    simp [e, ← h1]
  rw [hinit, hlast]

private lemma rpow_le_fderiv_of_subdiffKL_pos {M : ℕ} {f : (Fin M → ℝ) → ℝ}
    {U : Set (Fin M → ℝ)} {x₀ x : Fin M → ℝ} {η c θᵢ θ : ℝ}
    (hf_diff : ContDiff ℝ 1 f) (hθᵢ : θᵢ ∈ Set.Ico (0 : ℝ) 1) (hc : 0 < c)
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (fun y ↦ (f y : EReal)) U
      ((f x₀ : EReal)).toReal η (TauCeti.lojasiewiczProfile c θᵢ))
    (hxU : x ∈ U) (hpos : 0 < f x - f x₀) (heta : f x - f x₀ < η)
    (hle1 : f x - f x₀ ≤ 1) (hθ_ge : θᵢ ≤ θ) :
    c⁻¹ * (f x - f x₀) ^ θ ≤ ‖fderiv ℝ f x‖ := by
  have hsub := (VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl).2 x hxU
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    ⟨by simpa only [EReal.toReal_coe, EReal.coe_lt_coe_iff] using sub_pos.1 hpos,
      by simpa only [EReal.toReal_coe, ← EReal.coe_add, EReal.coe_lt_coe_iff] using
        show f x < f x₀ + η by linarith⟩
    (fderiv ℝ f x)
    (by rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hf_diff.contDiffAt,
          Set.mem_singleton_iff])
  simp only [EReal.toReal_coe] at hsub
  rw [TauCeti.deriv_lojasiewiczProfile hθᵢ.2 hpos] at hsub
  have hmul := mul_le_mul_of_nonneg_left hsub
    (mul_nonneg (inv_pos.2 hc).le (Real.rpow_nonneg hpos.le θᵢ))
  have hcancel : c⁻¹ * (f x - f x₀) ^ θᵢ * (c * (f x - f x₀) ^ (-θᵢ) * ‖fderiv ℝ f x‖) =
      ‖fderiv ℝ f x‖ := by
    calc c⁻¹ * (f x - f x₀) ^ θᵢ * (c * (f x - f x₀) ^ (-θᵢ) * ‖fderiv ℝ f x‖)
        = (c⁻¹ * c) * ((f x - f x₀) ^ θᵢ * (f x - f x₀) ^ (-θᵢ)) * ‖fderiv ℝ f x‖ := by ring
      _ = 1 * 1 * ‖fderiv ℝ f x‖ := by
          rw [inv_mul_cancel₀ hc.ne', ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
      _ = ‖fderiv ℝ f x‖ := by ring
  rw [mul_one, hcancel] at hmul
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hpos hle1 hθ_ge) (inv_pos.2 hc).le) hmul

/-- **Kurdyka's Łojasiewicz Theorem for Semi-Algebraic Functions**: if
`G : EuclideanSpace ℝ (Fin M) → ℝ` is `C¹` and semi-algebraic, then `G` satisfies the
Łojasiewicz inequality at every point `U_star : EuclideanSpace ℝ (Fin M)`. -/
theorem satisfiesLojasiewiczAt_of_isSemialgebraicMap {M : ℕ}
    {G : EuclideanSpace ℝ (Fin M) → ℝ} (hG_diff : ContDiff ℝ 1 G)
    (hG_sa : TauCeti.IsSemialgebraicMap (fun (x : Fin M → ℝ) (_ : Unit) ↦ G (WithLp.toLp 2 x)))
    (U_star : EuclideanSpace ℝ (Fin M)) :
    SatisfiesLojasiewiczAt G U_star := by
  let g : (Fin M → ℝ) → ℝ := fun x ↦ G (WithLp.toLp 2 x)
  let x₀ : Fin M → ℝ := WithLp.ofLp U_star
  have hx₀ : WithLp.toLp 2 x₀ = U_star := rfl
  let e := (EuclideanSpace.equiv (Fin M) ℝ).symm
  have hg_diff : ContDiff ℝ 1 g := hG_diff.comp e.contDiff
  have hφ₁ : VariationalAnalysis.IsSemialgebraicEReal (fun x ↦ (g x : EReal)) :=
    VariationalAnalysis.isSemialgebraicEReal_coe hG_sa
  have hφ₂ : VariationalAnalysis.IsSemialgebraicEReal (fun x ↦ ((-g x : ℝ) : EReal)) :=
    VariationalAnalysis.isSemialgebraicEReal_coe hG_sa.neg
  obtain ⟨U₁, hU₁, η₁, c₁, θ₁, hc₁, hθ₁, hkl₁⟩ :=
    VariationalAnalysis.exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal hφ₁ x₀
  obtain ⟨U₂, hU₂, η₂, c₂, θ₂, hc₂, hθ₂, hkl₂⟩ :=
    VariationalAnalysis.exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal hφ₂ x₀
  have hη₁ : 0 < η₁ := (VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl₁).1.1
  have hη₂ : 0 < η₂ := (VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl₂).1.1
  let θ : ℝ := max (1 / 2 : ℝ) (max θ₁ θ₂)
  have hθ_half : (1 / 2 : ℝ) ≤ θ := le_max_left _ _
  have hθ₁_le : θ₁ ≤ θ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hθ₂_le : θ₂ ≤ θ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hθ_lt : θ < 1 := max_lt (by norm_num) (max_lt hθ₁.2 hθ₂.2)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ_half
  let c : ℝ := max c₁ c₂
  have hc_pos : 0 < c := lt_of_lt_of_le hc₁ (le_max_left _ _)
  have hnhds : {V : EuclideanSpace ℝ (Fin M) |
      WithLp.ofLp V ∈ U₁ ∩ U₂ ∧ |G V - G U_star| < min η₁ η₂ ∧
        |G V - G U_star| ≤ 1} ∈ 𝓝 U_star := by
    have h1 : (fun V : EuclideanSpace ℝ (Fin M) ↦ WithLp.ofLp V) ⁻¹' (U₁ ∩ U₂) ∈ 𝓝 U_star :=
      (EuclideanSpace.equiv (Fin M) ℝ).continuous.continuousAt (Filter.inter_mem hU₁ hU₂)
    have hcont : ContinuousAt (fun V ↦ |G V - G U_star|) U_star :=
      (hG_diff.continuous.sub continuous_const).abs.continuousAt
    have h2 : (fun V ↦ |G V - G U_star|) ⁻¹' Set.Iio (min η₁ η₂) ∈ 𝓝 U_star :=
      hcont (by simpa only [sub_self, abs_zero] using Iio_mem_nhds (lt_min hη₁ hη₂))
    have h3 : (fun V ↦ |G V - G U_star|) ⁻¹' Set.Iic 1 ∈ 𝓝 U_star :=
      hcont (by simpa only [sub_self, abs_zero] using Iic_mem_nhds zero_lt_one)
    exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
      fun _ ⟨hx1, hx2, hx3⟩ ↦ ⟨hx1, hx2, hx3⟩
  obtain ⟨σ, hσ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hnorm_bound : ∀ x : Fin M → ℝ,
      ‖fderiv ℝ g x‖ ≤ Real.sqrt M * ‖gradient G (WithLp.toLp 2 x)‖ := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hfderiv : fderiv ℝ g x v =
        fderiv ℝ G (WithLp.toLp 2 x) (WithLp.toLp 2 v) := by
      have hcomp : fderiv ℝ (G ∘ e) x = (fderiv ℝ G (e x)).comp (e : (Fin M → ℝ) →L[ℝ] _) := by
        rw [fderiv_comp x (hG_diff.differentiable one_ne_zero (e x)) e.differentiableAt, e.fderiv]
      exact DFunLike.congr_fun hcomp v
    rw [hfderiv, Real.norm_eq_abs]
    have h1 : ‖(fderiv ℝ G (WithLp.toLp 2 x)) (WithLp.toLp 2 v)‖ ≤
        ‖fderiv ℝ G (WithLp.toLp 2 x)‖ * ‖WithLp.toLp 2 v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hgrad : ‖fderiv ℝ G (WithLp.toLp 2 x)‖ = ‖gradient G (WithLp.toLp 2 x)‖ := by
      rw [← toDual_gradient (𝕜 := ℝ) (f := G) (x := WithLp.toLp 2 x),
        LinearIsometryEquiv.norm_map]
    have hv_norm : ‖WithLp.toLp 2 v‖ ≤ Real.sqrt M * ‖v‖ := by
      have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (Real.sqrt M * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
        calc ∑ i : Fin M, ‖v i‖ ^ 2
            ≤ ∑ _i : Fin M, ‖v‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
          _ = (M : ℝ) * ‖v‖ ^ 2 := by simp
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    rw [Real.norm_eq_abs, hgrad] at h1
    nlinarith [norm_nonneg (gradient G (WithLp.toLp 2 x))]
  refine ⟨1 - θ, ⟨sub_pos.2 hθ_lt, by linarith⟩, c * (Real.sqrt M + 1), by positivity, σ, hσ,
    fun V hV ↦ ?_⟩
  rcases hball (by simpa only [Metric.mem_ball, dist_eq_norm] using hV) with
    ⟨⟨hVU₁, hVU₂⟩, hV_eta, hV_one⟩
  rw [show 1 - (1 - θ) = θ by ring]
  rcases lt_trichotomy (G V) (G U_star) with hlt | heq | hgt
  · have hpos : 0 < G U_star - G V := sub_pos.2 hlt
    have habs : |G V - G U_star| = G U_star - G V := by rw [abs_sub_comm, abs_of_pos hpos]
    rw [habs]
    have hbnd := rpow_le_fderiv_of_subdiffKL_pos hg_diff.neg hθ₂ hc₂ hkl₂ hVU₂
      (by dsimp [g, x₀]; linarith)
      (by dsimp [g, x₀]; have := (abs_lt.1 (lt_of_lt_of_le hV_eta (min_le_right _ _))).1; linarith)
      (by dsimp [g, x₀]; have := (abs_le.1 hV_one).1; linarith) hθ₂_le
    have hfn : (fun y ↦ -g y) = -g := rfl
    rw [hfn, fderiv_neg, norm_neg] at hbnd
    dsimp [g, x₀] at hbnd
    have h1 : (G U_star - G V) ^ θ ≤ c * (Real.sqrt M * ‖gradient G V‖) := by
      rw [neg_sub_neg] at hbnd
      have hmul := mul_le_mul_of_nonneg_left
        (le_trans hbnd (hnorm_bound (WithLp.ofLp V))) hc_pos.le
      have hVlp : WithLp.toLp 2 (WithLp.ofLp V) = V := rfl
      rw [hVlp] at hmul
      have hle : 1 ≤ c * c₂⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hc₂]
        exact le_max_right c₁ c₂
      nlinarith [Real.rpow_nonneg hpos.le θ]
    nlinarith [norm_nonneg (gradient G V)]
  · rw [heq, sub_self, abs_zero, Real.zero_rpow hθ_pos.ne']
    positivity
  · have hpos : 0 < G V - G U_star := sub_pos.2 hgt
    have habs : |G V - G U_star| = G V - G U_star := abs_of_pos hpos
    rw [habs]
    have hbnd := rpow_le_fderiv_of_subdiffKL_pos hg_diff hθ₁ hc₁ hkl₁ hVU₁
      (by dsimp [g, x₀]; exact hpos)
      (by dsimp [g, x₀]; have := (abs_lt.1 (lt_of_lt_of_le hV_eta (min_le_left _ _))).2; linarith)
      (by dsimp [g, x₀]; have := (abs_le.1 hV_one).2; linarith) hθ₁_le
    dsimp [g, x₀] at hbnd
    have h1 : (G V - G U_star) ^ θ ≤ c * (Real.sqrt M * ‖gradient G V‖) := by
      have hmul := mul_le_mul_of_nonneg_left
        (le_trans hbnd (hnorm_bound (WithLp.ofLp V))) hc_pos.le
      have hVlp : WithLp.toLp 2 (WithLp.ofLp V) = V := rfl
      rw [hVlp] at hmul
      have hle : 1 ≤ c * c₁⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hc₁]
        exact le_max_left c₁ c₂
      nlinarith [Real.rpow_nonneg hpos.le θ]
    nlinarith [norm_nonneg (gradient G V)]

/-- **Discrete Semi-Algebraic Convergence Theorem**: if `G : EuclideanSpace ℝ (Fin M) → ℝ` is
`C¹` and semi-algebraic and `(U n)` is a bounded sequence satisfying `H1` and `H2`, then `(U n)`
converges in `EuclideanSpace ℝ (Fin M)`. -/
theorem tendsto_of_semialgebraic_gradient_descent {M : ℕ}
    {G : EuclideanSpace ℝ (Fin M) → ℝ} (hG_diff : ContDiff ℝ 1 G)
    (hG_sa : TauCeti.IsSemialgebraicMap (fun (x : Fin M → ℝ) (_ : Unit) ↦ G (WithLp.toLp 2 x)))
    {U : ℕ → EuclideanSpace ℝ (Fin M)} (hU_bdd : Bornology.IsBounded (Set.range U))
    (hH1 : ∃ c₂ > (0 : ℝ), ∀ n : ℕ, G (U n) - G (U (n + 1)) ≥ c₂ * ‖U (n + 1) - U n‖ ^ 2)
    (hH2 : ∃ c₃ > (0 : ℝ), ∀ n : ℕ, ‖gradient G (U (n + 1))‖ ≤ c₃ * ‖U (n + 1) - U n‖) :
    ∃ U_star : EuclideanSpace ℝ (Fin M), Tendsto U atTop (𝓝 U_star) :=
  tendsto_of_lojasiewicz_gradient_descent hG_diff hU_bdd hH1 hH2
    (satisfiesLojasiewiczAt_of_isSemialgebraicMap hG_diff hG_sa)

/-- Separable vector-valued truncated potential `F_{K, M}(v) = ∑_{i=1}^M F_K(v_i)`. -/
def truncPotentialVec (K : ℝ) {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ∑ i : Fin M, truncPotential K (v i)

theorem truncPotentialVec_def (K : ℝ) (M : ℕ) :
    (fun v : EuclideanSpace ℝ (Fin M) ↦ truncPotentialVec K v) =
      fun v : EuclideanSpace ℝ (Fin M) ↦ ∑ i : Fin M, truncPotential K (v i) := by
  unfold truncPotentialVec
  rfl

@[simp]
theorem truncPotentialVec_apply (K : ℝ) {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) :
    truncPotentialVec K v = ∑ i : Fin M, truncPotential K (v i) := by
  unfold truncPotentialVec
  rfl

/-- For `1 < K`, `F_{K, M}` is nonnegative on `EuclideanSpace ℝ (Fin M)`. -/
theorem truncPotentialVec_nonneg {K : ℝ} (hK : 1 < K) {M : ℕ}
    (v : EuclideanSpace ℝ (Fin M)) :
    0 ≤ truncPotentialVec K v :=
  Finset.sum_nonneg fun i _ ↦ truncPotential_nonneg hK (v i)

/-- For `1 < K`, `F_{K, M}` is `C²` on `EuclideanSpace ℝ (Fin M)`. -/
theorem contDiff_truncPotentialVec {K : ℝ} (hK : 1 < K) (M : ℕ) :
    ContDiff ℝ 2 (fun v : EuclideanSpace ℝ (Fin M) ↦ truncPotentialVec K v) :=
  ContDiff.sum fun i _ ↦
    (contDiff_truncPotential hK).comp
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).contDiff

/-- For every `K : ℝ`, the extended-real lift of `F_{K, M}` is semi-algebraic. -/
theorem isSemialgebraicEReal_truncPotentialVec (K : ℝ) (M : ℕ) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin M → ℝ ↦ (truncPotentialVec K (WithLp.toLp 2 x) : EReal)) := by
  have h1 : VariationalAnalysis.IsSemialgebraicEReal
      (fun y : Fin 1 → ℝ ↦ (truncPotential K (y 0) : EReal)) :=
    VariationalAnalysis.isSemialgebraicEReal_coe (isSemialgebraicMap_truncPotential K)
  have hcoord : ∀ i : Fin M,
      VariationalAnalysis.IsSemialgebraicEReal
        (fun x : Fin M → ℝ ↦ (truncPotential K (x i) : EReal)) := fun i ↦
    VariationalAnalysis.isSemialgebraicEReal_preimage_coord h1 (fun _ : Fin 1 ↦ i)
  have hsum : ∀ s : Finset (Fin M),
      VariationalAnalysis.IsSemialgebraicEReal
        (fun x : Fin M → ℝ ↦ ((∑ i ∈ s, truncPotential K (x i) : ℝ) : EReal)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty, EReal.coe_zero] using
        VariationalAnalysis.isSemialgebraicEReal_const (n := M) 0
    | insert a s ha ih =>
      have hrew : (fun x : Fin M → ℝ ↦
          ((∑ i ∈ insert a s, truncPotential K (x i) : ℝ) : EReal)) =
          fun x : Fin M → ℝ ↦
            (truncPotential K (x a) : EReal) +
              ((∑ i ∈ s, truncPotential K (x i) : ℝ) : EReal) := by
        ext x
        rw [Finset.sum_insert ha, EReal.coe_add]
      rw [hrew]
      exact VariationalAnalysis.isSemialgebraicEReal_add (hcoord a) ih
  simpa only [truncPotentialVec_apply, WithLp.ofLp_toLp] using hsum Finset.univ

/-- For every `K : ℝ`, `F_{K, M}` is a semi-algebraic function on `ℝ^M`. -/
theorem isSemialgebraicMap_truncPotentialVec (K : ℝ) (M : ℕ) :
    TauCeti.IsSemialgebraicMap
      (fun (x : Fin M → ℝ) (_ : Unit) ↦ truncPotentialVec K (WithLp.toLp 2 x)) :=
  isSemialgebraicMap_of_isSemialgebraicEReal_coe (isSemialgebraicEReal_truncPotentialVec K M)

end Papers.arxiv_2509_10180
