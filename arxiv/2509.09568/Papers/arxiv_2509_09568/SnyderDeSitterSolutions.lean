module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, E. L. F. de Lima,
   "Symplectic realization of generalized Snyder-Poisson algebra", arXiv:2509.09568 (v1),
   https://arxiv.org/abs/2509.09568, DOI: https://doi.org/10.3390/universe11100339. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2509_09568.CanonicalAnsatz
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Separation.Hausdorff

/-!
# `z`-Linear Canonical Realizations of the Snyder–de Sitter Algebra

This module formalizes the general `z`-dependent reduction and linearization analysis together with
the two `z`-linear canonical phase-space realizations (Possibilities 1 and 2) of the Snyder–de
Sitter algebra from Section 2.1 of `arXiv:2509.09568v1` under standard Lean axioms:

1. **General `z`-dependent reduction and linearization (Section 2.1)**: reduction of the master
   PDE-algebraic system when `(a, b, c, d)` depend only on `z`, quadratic constraint and
   square-root branches for `a d`, discriminant factorization, and the joint commutative/flat limit
   condition `t = ±1/2` selecting the `z`-linear branches.
2. **`z`-linear Possibility 1 (Section 2.1)**: master system verification for `a = 1`,
   `b = β^2 z`, `c = -(α/β)`, `d = 1 - α β z` (`β ≠ 0`), two-sided phase-space inversion on
   `1 + β^2 ξ̄^2 ≠ 0` and `1 + (α x + β p)^2 ≠ 0`, covariant and contravariant Snyder–de Sitter
   Poisson brackets, and non-existence of a finite `β → 0` limit when `α ≠ 0`.
3. **`z`-linear Possibility 2 (Section 2.1)**: master system verification for `a = 1 - α β z`,
   `b = -(β/α)`, `c = α^2 z`, `d = 1` (`α ≠ 0`), two-sided phase-space inversion on
   `1 + α^2 ỹ^2 ≠ 0` and `1 + (α x + β p)^2 ≠ 0`, non-existence of a finite `α → 0` limit when
   `β ≠ 0`, and full Snyder–de Sitter Poisson brackets.

Possibility 3 (the nonlinear `z`-dependent family) and the `v`-dependent and `u`-dependent
canonical realizations from Sections 2.1–2.3 are formalized in
`Papers.arxiv_2509_09568.NonlinearAndUVSolutions`.

## Main declarations

- `Papers.arxiv_2509_09568.areAnsatzCoefficients_zOnly_iff`,
  `Papers.arxiv_2509_09568.zDep_ad_quadratic`,
  `Papers.arxiv_2509_09568.zDep_ad_eq_branches_iff`,
  `Papers.arxiv_2509_09568.zDep_linearization_discriminant`,
  `Papers.arxiv_2509_09568.zDep_linearization_ad_branches`,
  `Papers.arxiv_2509_09568.zDep_linearization_param_iff`: `z`-dependent ODE reduction, quadratic
  constraint on `a d`, and linearization parameter condition.
- `Papers.arxiv_2509_09568.zLin1XConVec`, `Papers.arxiv_2509_09568.zLin1PConVec`,
  `Papers.arxiv_2509_09568.areAnsatzCoefficients_zLin1`,
  `Papers.arxiv_2509_09568.zLin1_leftInv`, `Papers.arxiv_2509_09568.zLin1_rightInv`,
  `Papers.arxiv_2509_09568.canonicalBracket_zLin1XCon_zLin1PCon`,
  `Papers.arxiv_2509_09568.isSnyderDeSitterBrackets_zLin1`,
  `Papers.arxiv_2509_09568.not_exists_tendsto_zLin1P_beta_zero`: `z`-linear Possibility 1.
- `Papers.arxiv_2509_09568.zLin2XConVec`, `Papers.arxiv_2509_09568.zLin2PConVec`,
  `Papers.arxiv_2509_09568.areAnsatzCoefficients_zLin2`,
  `Papers.arxiv_2509_09568.zLin2_leftInv`, `Papers.arxiv_2509_09568.zLin2_rightInv`,
  `Papers.arxiv_2509_09568.not_exists_tendsto_zLin2X_alpha_zero`,
  `Papers.arxiv_2509_09568.isSnyderDeSitterBrackets_zLin2`: `z`-linear Possibility 2.

## Source correspondence

- Section 2.1, lines 664–688: `areAnsatzCoefficients_zOnly_iff`,
  `zDep_b_eq_div`, `zDep_c_eq_div`, `zDep_ad_quadratic`, `zDep_ad_eq_branches_iff`,
  `zDep_ad_eq_branches`, `zDep_linearization_discriminant`, `zDep_linearization_ad_branches`,
  `zDep_linearization_tendsto_pos_iff`, `zDep_linearization_tendsto_neg_iff`,
  `zDep_linearization_param_iff`.
- Section 2.1, Possibility 1, lines 690–710 (`\label{e1}`–`\label{e4}`):
  `areAnsatzCoefficients_zLin1`, `zLin1_leftInv`, `zLin1_rightInv`,
  `canonicalBracket_zLin1X_zLin1P_darboux`, `canonicalBracket_zLin1X_zLin1P`,
  `canonicalBracket_zLin1XCon_zLin1PCon_darboux`, `canonicalBracket_zLin1XCon_zLin1PCon`,
  `isSnyderDeSitterBrackets_zLin1`, `not_exists_tendsto_zLin1P_beta_zero`.
- Section 2.1, Possibility 2, lines 714–725 (`\label{e5}`–`\label{e6}`):
  `areAnsatzCoefficients_zLin2`, `zLin2_leftInv`, `zLin2_rightInv`,
  `not_exists_tendsto_zLin2X_alpha_zero`, `canonicalBracket_zLin2X_zLin2P_darboux`,
  `canonicalBracket_zLin2X_zLin2P`, `isSnyderDeSitterBrackets_zLin2`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_09568

open scoped BigOperators InnerProductSpace Topology

/-! ### 0. Internal Bilinear, Bracket, and Singular-Limit Helpers -/

section InternalHelpers

variable {ι : Type*} [Fintype ι]

private theorem lowerVec_add (η : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    lowerVec η (u + v) = lowerVec η u + lowerVec η v := by
  ext μ
  simp only [lowerVec_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ν _ ↦ by ring

private theorem lowerVec_sub (η : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    lowerVec η (u - v) = lowerVec η u - lowerVec η v := by
  ext μ
  simp only [lowerVec_apply, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ν _ ↦ by ring

private theorem lowerVec_smul (η : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    lowerVec η (c • v) = c • lowerVec η v := by
  ext μ
  simp only [lowerVec_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by ring

private theorem minkowskiInner_add_left (η : Matrix ι ι ℝ) (u₁ u₂ v : EuclideanSpace ℝ ι) :
    minkowskiInner η (u₁ + u₂) v = minkowskiInner η u₁ v + minkowskiInner η u₂ v := by
  rw [← inner_lowerVec_right, ← inner_lowerVec_right, ← inner_lowerVec_right, inner_add_left]

private theorem minkowskiInner_add_right (η : Matrix ι ι ℝ) (u v₁ v₂ : EuclideanSpace ℝ ι) :
    minkowskiInner η u (v₁ + v₂) = minkowskiInner η u v₁ + minkowskiInner η u v₂ := by
  rw [← inner_lowerVec_right, lowerVec_add, inner_add_right, inner_lowerVec_right,
    inner_lowerVec_right]

private theorem minkowskiInner_sub_left (η : Matrix ι ι ℝ) (u₁ u₂ v : EuclideanSpace ℝ ι) :
    minkowskiInner η (u₁ - u₂) v = minkowskiInner η u₁ v - minkowskiInner η u₂ v := by
  rw [← inner_lowerVec_right, ← inner_lowerVec_right, ← inner_lowerVec_right, inner_sub_left]

private theorem minkowskiInner_sub_right (η : Matrix ι ι ℝ) (u v₁ v₂ : EuclideanSpace ℝ ι) :
    minkowskiInner η u (v₁ - v₂) = minkowskiInner η u v₁ - minkowskiInner η u v₂ := by
  rw [← inner_lowerVec_right, lowerVec_sub, inner_sub_right, inner_lowerVec_right,
    inner_lowerVec_right]

private theorem minkowskiInner_smul_left (η : Matrix ι ι ℝ) (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    minkowskiInner η (c • u) v = c * minkowskiInner η u v := by
  rw [← inner_lowerVec_right, ← inner_lowerVec_right, real_inner_smul_left]

private theorem minkowskiInner_smul_right (η : Matrix ι ι ℝ) (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    minkowskiInner η u (c • v) = c * minkowskiInner η u v := by
  rw [← inner_lowerVec_right, lowerVec_smul, real_inner_smul_right, inner_lowerVec_right]

private theorem minkowskiNormSq_smul (η : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    minkowskiNormSq η (c • v) = c ^ 2 * minkowskiNormSq η v := by
  rw [minkowskiNormSq_def, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiNormSq_def]
  ring

private theorem minkowskiInner_fst_raiseVec_snd [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) (w : PhaseSpace ι) :
    minkowskiInner η w.1 (raiseVec η w.2) = invZ w := by
  rw [← inner_lowerVec_right, lowerVec_raiseVec hη, ← invZ_eq_inner]

private theorem canonicalBracket_finset_sum_left {α : Type*} (s : Finset α)
    {F : α → PhaseSpace ι → ℝ} (G : PhaseSpace ι → ℝ) {w : PhaseSpace ι}
    (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) w) :
    canonicalBracket (fun w' ↦ ∑ a ∈ s, F a w') G w =
      ∑ a ∈ s, canonicalBracket (F a) G w := by
  classical
  simp only [canonicalBracket_eq_sum, partialY_finset_sum _ s hF, partialXi_finset_sum _ s hF,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

private theorem canonicalBracket_finset_sum_right {α : Type*} (F : PhaseSpace ι → ℝ)
    (s : Finset α) {G : α → PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hG : ∀ a ∈ s, DifferentiableAt ℝ (G a) w) :
    canonicalBracket F (fun w' ↦ ∑ a ∈ s, G a w') w =
      ∑ a ∈ s, canonicalBracket F (G a) w := by
  classical
  simp only [canonicalBracket_eq_sum, partialY_finset_sum _ s hG, partialXi_finset_sum _ s hG,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

private theorem not_exists_tendsto_div_add_nhdsWithin_zero {c g₀ h₀ : ℝ}
    {g h : ℝ → ℝ} (hc : c ≠ 0) (hg₀ : g₀ ≠ 0)
    (hg : Filter.Tendsto g (𝓝[≠] 0) (𝓝 g₀))
    (hh : Filter.Tendsto h (𝓝[≠] 0) (𝓝 h₀)) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun t ↦ (c / t) * g t + h t) (𝓝[≠] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hdiv : Filter.Tendsto (fun t ↦ (c / t) * g t) (𝓝[≠] 0) (𝓝 (L - h₀)) := by
    have hsub := hL.sub hh
    simpa only [add_sub_cancel_right] using hsub
  have hid : Filter.Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    (Filter.tendsto_id (x := 𝓝 0)).mono_left nhdsWithin_le_nhds
  have hmul : Filter.Tendsto (fun t ↦ t * ((c / t) * g t)) (𝓝[≠] 0) (𝓝 (0 * (L - h₀))) :=
    hid.mul hdiv
  have hev : (fun t : ℝ ↦ t * ((c / t) * g t)) =ᶠ[𝓝[≠] 0] fun t ↦ c * g t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    field_simp
  have hcg : Filter.Tendsto (fun t ↦ c * g t) (𝓝[≠] 0) (𝓝 (c * g₀)) :=
    tendsto_const_nhds.mul hg
  have heq : 0 * (L - h₀) = c * g₀ := tendsto_nhds_unique_of_eventuallyEq hmul hcg hev
  rw [zero_mul] at heq
  exact mul_ne_zero hc hg₀ heq.symm

end InternalHelpers

/-! ### 1. General `z`-Dependent Reduction and Linearization -/

section ZDependentGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Any two phase-space functions depending only on `z` commute under `canonicalBracket`. -/
theorem HasInvariantPartials.canonicalBracket_eq_zero_of_zOnly (hη : IsMinkowskiMetric η)
    {a b : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {dza dzb : ℝ}
    (ha : HasInvariantPartials η a w 0 0 dza)
    (hb : HasInvariantPartials η b w 0 0 dzb) :
    canonicalBracket a b w = 0 := by
  rw [ha.canonicalBracket_eq hη hb]
  ring

/-- When `(a, b, c, d)` depend only on `z`, the master system `AreAnsatzCoefficients` reduces to
`a ∂_z b + b ∂_z a = β^2`, `c ∂_z d + d ∂_z c = α^2`, and `a d - b c = 1`. -/
theorem areAnsatzCoefficients_zOnly_iff {α β : ℝ} {a b c d : PhaseSpace ι → ℝ}
    {w : PhaseSpace ι} {dza dzb dzc dzd : ℝ}
    (ha : HasInvariantPartials η a w 0 0 dza)
    (hb : HasInvariantPartials η b w 0 0 dzb)
    (hc : HasInvariantPartials η c w 0 0 dzc)
    (hd : HasInvariantPartials η d w 0 0 dzd) :
    AreAnsatzCoefficients η α β a b c d w 0 0 dza 0 0 dzb 0 0 dzc 0 0 dzd ↔
      a w * dzb + b w * dza = β ^ 2 ∧
        c w * dzd + d w * dzc = α ^ 2 ∧
        a w * d w - b w * c w = 1 := by
  constructor
  · rintro ⟨_, _, _, _, hs1, hs2, hs3⟩
    exact ⟨by linarith, by linarith, hs3⟩
  · rintro ⟨hs1, hs2, hs3⟩
    exact ⟨ha, hb, hc, hd, by linarith, by linarith, hs3⟩

/-- Solving `a b = β^2 z + k5` for `b` when `a ≠ 0`. -/
theorem zDep_b_eq_div {a b β z k5 : ℝ} (hab : a * b = β ^ 2 * z + k5) (ha : a ≠ 0) :
    b = (β ^ 2 * z + k5) / a := by
  rw [← hab, mul_div_cancel_left₀ b ha]

/-- Solving `c d = α^2 z + k6` for `c` when `d ≠ 0`. -/
theorem zDep_c_eq_div {c d α z k6 : ℝ} (hcd : c * d = α ^ 2 * z + k6) (hd : d ≠ 0) :
    c = (α ^ 2 * z + k6) / d := by
  rw [← hcd, mul_div_cancel_right₀ c hd]

/-- Quadratic equation `(a d)^2 - a d - (β^2 z + k5) (α^2 z + k6) = 0` implied by
`a b = β^2 z + k5`, `c d = α^2 z + k6`, and `a d - b c = 1`. -/
theorem zDep_ad_quadratic {a b c d α β z k5 k6 : ℝ}
    (hab : a * b = β ^ 2 * z + k5) (hcd : c * d = α ^ 2 * z + k6)
    (hdet : a * d - b * c = 1) :
    (a * d) ^ 2 - a * d - (β ^ 2 * z + k5) * (α ^ 2 * z + k6) = 0 := by
  calc
    (a * d) ^ 2 - a * d - (β ^ 2 * z + k5) * (α ^ 2 * z + k6) =
        (a * d) * (a * d - 1) - (a * b) * (c * d) := by rw [hab, hcd]; ring
    _ = (a * d) * (b * c) - (a * b) * (c * d) := by
      have hbc : a * d - 1 = b * c := by linarith
      rw [hbc]
    _ = 0 := by ring

/-- Equivalence between the quadratic constraint `(a d)^2 - a d - P = 0` and its two square-root
branches `a d = (1 ± √(1 + 4 P)) / 2` whenever `0 ≤ 1 + 4 P`. -/
theorem zDep_ad_eq_branches_iff {a d α β z k5 k6 : ℝ}
    (hdisc : 0 ≤ 1 + 4 * ((β ^ 2 * z + k5) * (α ^ 2 * z + k6))) :
    (a * d) ^ 2 - a * d - (β ^ 2 * z + k5) * (α ^ 2 * z + k6) = 0 ↔
      a * d = (1 + Real.sqrt (1 + 4 * ((β ^ 2 * z + k5) * (α ^ 2 * z + k6)))) / 2 ∨
        a * d = (1 - Real.sqrt (1 + 4 * ((β ^ 2 * z + k5) * (α ^ 2 * z + k6)))) / 2 := by
  set P := (β ^ 2 * z + k5) * (α ^ 2 * z + k6)
  set S := Real.sqrt (1 + 4 * P)
  have hS : S ^ 2 = 1 + 4 * P := Real.sq_sqrt hdisc
  have hfac : (a * d) ^ 2 - a * d - P =
      (a * d - (1 + S) / 2) * (a * d - (1 - S) / 2) := by
    have hP : P = (S ^ 2 - 1) / 4 := by linarith
    rw [hP]; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Solution branches `a d = (1 ± √(1 + 4 (β^2 z + k5)(α^2 z + k6))) / 2` for the `z`-dependent
system under nonnegativity of the discriminant. -/
theorem zDep_ad_eq_branches {a b c d α β z k5 k6 : ℝ}
    (hab : a * b = β ^ 2 * z + k5) (hcd : c * d = α ^ 2 * z + k6)
    (hdet : a * d - b * c = 1)
    (hdisc : 0 ≤ 1 + 4 * ((β ^ 2 * z + k5) * (α ^ 2 * z + k6))) :
    a * d = (1 + Real.sqrt (1 + 4 * ((β ^ 2 * z + k5) * (α ^ 2 * z + k6)))) / 2 ∨
      a * d = (1 - Real.sqrt (1 + 4 * ((β ^ 2 * z + k5) * (α ^ 2 * z + k6)))) / 2 :=
  (zDep_ad_eq_branches_iff hdisc).mp (zDep_ad_quadratic hab hcd hdet)

/-- For `k5 = s (β / α) (t - 1/2)` and `k6 = s (α / β) (t + 1/2)` with `s^2 = 1` and `α, β ≠ 0`,
the discriminant `1 + 4 (β^2 z + k5) (α^2 z + k6)` is the exact square `(2 α β z + 2 s t)^2`. -/
theorem zDep_linearization_discriminant {α β z s t : ℝ}
    (hs : s ^ 2 = 1) (hα : α ≠ 0) (hβ : β ≠ 0) :
    1 + 4 * ((β ^ 2 * z + s * (β / α) * (t - 1 / 2)) *
        (α ^ 2 * z + s * (α / β) * (t + 1 / 2))) =
      (2 * α * β * z + 2 * s * t) ^ 2 := by
  field_simp
  calc
    2 ^ 2 + 4 * (β * z * α * 2 + s * (t * 2 - 1)) * (β * z * α * 2 + s * (t * 2 + 1)) =
        2 ^ 4 * (β * z * α + s * t) ^ 2 + 4 * (1 - s ^ 2) := by ring
    _ = 2 ^ 4 * (β * z * α + s * t) ^ 2 := by rw [hs]; ring

/-- Linearized branches `a d = 1/2 ± (α β z + s t)` when `k5 = s (β / α) (t - 1/2)` and
`k6 = s (α / β) (t + 1/2)` with `s^2 = 1`. -/
theorem zDep_linearization_ad_branches {a b c d α β z s t : ℝ}
    (hs : s ^ 2 = 1) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hab : a * b = β ^ 2 * z + s * (β / α) * (t - 1 / 2))
    (hcd : c * d = α ^ 2 * z + s * (α / β) * (t + 1 / 2))
    (hdet : a * d - b * c = 1) :
    a * d = 1 / 2 + (α * β * z + s * t) ∨ a * d = 1 / 2 - (α * β * z + s * t) := by
  have hdisc_eq := zDep_linearization_discriminant (z := z) (t := t) hs hα hβ
  have hdisc : 0 ≤ 1 + 4 * ((β ^ 2 * z + s * (β / α) * (t - 1 / 2)) *
      (α ^ 2 * z + s * (α / β) * (t + 1 / 2))) := by
    rw [hdisc_eq]; positivity
  have hbr := zDep_ad_eq_branches hab hcd hdet hdisc
  rw [hdisc_eq, Real.sqrt_sq_eq_abs] at hbr
  rcases le_or_gt 0 (2 * α * β * z + 2 * s * t) with hle | hlt
  · rw [abs_of_nonneg hle] at hbr
    rcases hbr with h | h
    · left; linarith
    · right; linarith
  · rw [abs_of_neg hlt] at hbr
    rcases hbr with h | h
    · right; linarith
    · left; linarith

/-- Joint commutative/flat limit `lim_{(α, β) → (0, 0)} (1/2 + (α β z + s t)) = 1` holds if and
only if `s t = 1/2`. -/
theorem zDep_linearization_tendsto_pos_iff (z s t : ℝ) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) + (p.1 * p.2 * z + s * t))
      (𝓝 (0, 0)) (𝓝 1) ↔ s * t = 1 / 2 := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) + (p.1 * p.2 * z + s * t)) := by fun_prop
  have hlim : Filter.Tendsto (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) + (p.1 * p.2 * z + s * t))
      (𝓝 (0, 0)) (𝓝 ((1 / 2 : ℝ) + s * t)) := by
    simpa using hcont.tendsto (0, 0)
  constructor
  · intro h
    have heq : (1 / 2 : ℝ) + s * t = 1 := tendsto_nhds_unique hlim h
    linarith
  · intro hst
    have heq : (1 / 2 : ℝ) + s * t = 1 := by linarith
    rwa [heq] at hlim

/-- Joint commutative/flat limit `lim_{(α, β) → (0, 0)} (1/2 - (α β z + s t)) = 1` holds if and
only if `s t = -1/2`. -/
theorem zDep_linearization_tendsto_neg_iff (z s t : ℝ) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) - (p.1 * p.2 * z + s * t))
      (𝓝 (0, 0)) (𝓝 1) ↔ s * t = -(1 / 2) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) - (p.1 * p.2 * z + s * t)) := by fun_prop
  have hlim : Filter.Tendsto (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) - (p.1 * p.2 * z + s * t))
      (𝓝 (0, 0)) (𝓝 ((1 / 2 : ℝ) - s * t)) := by
    simpa using hcont.tendsto (0, 0)
  constructor
  · intro h
    have heq : (1 / 2 : ℝ) - s * t = 1 := tendsto_nhds_unique hlim h
    linarith
  · intro hst
    have heq : (1 / 2 : ℝ) - s * t = 1 := by linarith
    rwa [heq] at hlim

/-- Under `s^2 = 1`, the limit condition `s t = ±1/2` selects `t = 1/2` or `t = -1/2`. -/
theorem zDep_linearization_param_iff {s t : ℝ} (hs : s ^ 2 = 1) :
    (s * t = 1 / 2 ∨ s * t = -(1 / 2)) ↔ (t = 1 / 2 ∨ t = -(1 / 2)) := by
  have hs_cases : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  rcases hs_cases with rfl | rfl <;> constructor <;> intro h <;> rcases h with h | h
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

end ZDependentGeneral

/-! ### 2. `z`-Linear Realization: Possibility 1 -/

section Possibility1

variable {ι : Type*} [Fintype ι]

/-- Bundled contravariant position vector `x^μ(w)` of `z`-linear Possibility 1. -/
noncomputable def zLin1XConVec (η : Matrix ι ι ℝ) (β : ℝ) (w : PhaseSpace ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ zLin1XCon η β μ w

theorem zLin1XConVec_def (η : Matrix ι ι ℝ) (β : ℝ) (w : PhaseSpace ι) :
    zLin1XConVec η β w = WithLp.toLp 2 fun μ ↦ zLin1XCon η β μ w := by
  rw [zLin1XConVec]

@[simp, grind =] theorem zLin1XConVec_apply (η : Matrix ι ι ℝ) (β : ℝ) (w : PhaseSpace ι) (μ : ι) :
    zLin1XConVec η β w μ = zLin1XCon η β μ w := by
  rw [zLin1XConVec_def]

/-- Bundled contravariant momentum vector `p^μ(w)` of `z`-linear Possibility 1. -/
noncomputable def zLin1PConVec (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ zLin1PCon η α β μ w

theorem zLin1PConVec_def (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    zLin1PConVec η α β w = WithLp.toLp 2 fun μ ↦ zLin1PCon η α β μ w := by
  rw [zLin1PConVec]

@[simp, grind =] theorem zLin1PConVec_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (w : PhaseSpace ι) (μ : ι) :
    zLin1PConVec η α β w μ = zLin1PCon η α β μ w := by
  rw [zLin1PConVec_def]

variable {η : Matrix ι ι ℝ}

/-- Key contravariant linear combination `α x^μ + β p^μ = β ξ̄^μ` for Possibility 1. -/
theorem zLin1_linComb_con {α β : ℝ} (hβ : β ≠ 0) (μ : ι) (w : PhaseSpace ι) :
    α * zLin1XCon η β μ w + β * zLin1PCon η α β μ w = β * coordXiCon η μ w := by
  simp only [zLin1XCon_apply, zLin1PCon_apply]
  field_simp
  ring

/-- Key covariant linear combination `α x_μ + β p_μ = β ξ̄_μ` for Possibility 1. -/
theorem zLin1_linComb_cov {α β : ℝ} (hβ : β ≠ 0) (μ : ι) (w : PhaseSpace ι) :
    α * zLin1X η β μ w + β * zLin1P η α β μ w = β * coordXi μ w := by
  simp only [zLin1X_apply, zLin1P_apply]
  field_simp
  ring

private theorem zLin1_linComb_vec {α β : ℝ} (hβ : β ≠ 0) (w : PhaseSpace ι) :
    α • zLin1XConVec η β w + β • zLin1PConVec η α β w = β • raiseVec η w.2 := by
  ext μ
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coordXiCon_apply] using
    zLin1_linComb_con (η := η) hβ μ w

/-- Left-inverse momentum recovery `zLin1InvXiCon(x(w), p(w)) = ξ̄^μ(w)` for Possibility 1. -/
theorem zLin1InvXiCon_leftInv {α β : ℝ} (hβ : β ≠ 0) (w : PhaseSpace ι) :
    zLin1InvXiCon α β (zLin1XConVec η β w) (zLin1PConVec η α β w) = raiseVec η w.2 := by
  ext μ
  simp only [zLin1InvXiCon_apply, zLin1XConVec_apply, zLin1PConVec_apply, zLin1XCon_apply,
    zLin1PCon_apply, coordXiCon_apply]
  field_simp
  ring

/-- Non-existence of a finite commutative limit `β → 0` (`β ≠ 0`) for `zLin1P` when `α ≠ 0` and
`ȳ_μ(w) ≠ 0`. -/
theorem not_exists_tendsto_zLin1P_beta_zero {α : ℝ} (hα : α ≠ 0) (μ : ι) (w : PhaseSpace ι)
    (hy : coordYCov η μ w ≠ 0) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun β ↦ zLin1P η α β μ w) (𝓝[≠] 0) (𝓝 L) := by
  have heq : (fun β ↦ zLin1P η α β μ w) =
      fun β ↦ ((-α) / β) * coordYCov η μ w + (1 - α * β * invZ w) * coordXi μ w := by
    ext β; simp only [zLin1P_apply]; ring
  rw [heq]
  have hh : Continuous (fun β : ℝ ↦ (1 - α * β * invZ w) * coordXi μ w) := by fun_prop
  exact not_exists_tendsto_div_add_nhdsWithin_zero (neg_ne_zero.mpr hα) hy
    tendsto_const_nhds (hh.tendsto 0 |>.mono_left nhdsWithin_le_nhds)

variable [DecidableEq ι]

/-- Raising `zLin1X` recovers `zLin1XCon` under `IsMinkowskiMetric η`. -/
theorem zLin1XCon_eq_sum_eta_zLin1X (hη : IsMinkowskiMetric η) (β : ℝ)
    (μ : ι) (w : PhaseSpace ι) :
    zLin1XCon η β μ w = ∑ ρ, η μ ρ * zLin1X η β ρ w := by
  have hy : coordY μ w = ∑ ρ, η μ ρ * coordYCov η ρ w := by
    have h := raiseVec_lowerVec_apply hη w.1 μ
    simpa only [raiseVec_apply, coordYCov_apply, coordY_apply] using h.symm
  rw [zLin1XCon_apply, hy, coordXiCon_eq_sum]
  simp only [zLin1X_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ ↦ by ring

/-- Raising `zLin1P` recovers `zLin1PCon` under `IsMinkowskiMetric η`. -/
theorem zLin1PCon_eq_sum_eta_zLin1P (hη : IsMinkowskiMetric η) (α β : ℝ)
    (μ : ι) (w : PhaseSpace ι) :
    zLin1PCon η α β μ w = ∑ ρ, η μ ρ * zLin1P η α β ρ w := by
  have hy : coordY μ w = ∑ ρ, η μ ρ * coordYCov η ρ w := by
    have h := raiseVec_lowerVec_apply hη w.1 μ
    simpa only [raiseVec_apply, coordYCov_apply, coordY_apply] using h.symm
  rw [zLin1PCon_apply, hy, coordXiCon_eq_sum]
  simp only [zLin1P_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ ↦ by ring

/-- Master PDE-algebraic verification `AreAnsatzCoefficients` for `z`-linear Possibility 1:
`a = 1`, `b = β^2 z`, `c = -(α/β)`, `d = 1 - α β z` when `β ≠ 0`. -/
theorem areAnsatzCoefficients_zLin1 {α β : ℝ} (hβ : β ≠ 0) (w : PhaseSpace ι) :
    AreAnsatzCoefficients η α β
      (fun _ ↦ 1) (fun w' ↦ β ^ 2 * invZ w')
      (fun _ ↦ -(α / β)) (fun w' ↦ 1 - α * β * invZ w')
      w 0 0 0 0 0 (β ^ 2) 0 0 0 0 0 (-(α * β)) := by
  have ha : HasInvariantPartials η (fun _ ↦ (1 : ℝ)) w 0 0 0 :=
    hasInvariantPartials_const η 1 w
  have hb : HasInvariantPartials η (fun w' ↦ β ^ 2 * invZ w') w 0 0 (β ^ 2) := by
    simpa using (hasInvariantPartials_invZ η w).const_mul (β ^ 2)
  have hc : HasInvariantPartials η (fun _ ↦ -(α / β)) w 0 0 0 :=
    hasInvariantPartials_const η (-(α / β)) w
  have hd : HasInvariantPartials η (fun w' ↦ 1 - α * β * invZ w') w 0 0 (-(α * β)) := by
    simpa using (hasInvariantPartials_const η 1 w).sub
      ((hasInvariantPartials_invZ η w).const_mul (α * β))
  rw [areAnsatzCoefficients_zOnly_iff ha hb hc hd]
  refine ⟨by ring, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring

/-- Norm identity `1 + (α x + β p)^2 = 1 + β^2 ξ̄^2` for Possibility 1. -/
theorem zLin1_one_add_normSq_linComb (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0)
    (w : PhaseSpace ι) :
    1 + minkowskiNormSq η (α • zLin1XConVec η β w + β • zLin1PConVec η α β w) =
      1 + β ^ 2 * minkowskiNormSq η w.2 := by
  rw [zLin1_linComb_vec hβ w, minkowskiNormSq_smul, minkowskiNormSq_raiseVec hη]

/-- Left-inverse position recovery `zLin1InvY(x(w), p(w)) = ȳ^μ(w)` on `1 + β^2 ξ̄^2 ≠ 0`. -/
theorem zLin1InvY_leftInv (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0)
    (w : PhaseSpace ι) (hden : 1 + β ^ 2 * minkowskiNormSq η w.2 ≠ 0) :
    zLin1InvY η α β (zLin1XConVec η β w) (zLin1PConVec η α β w) = w.1 := by
  have hx_eq : zLin1XConVec η β w = w.1 + (β ^ 2 * invZ w) • raiseVec η w.2 := by
    ext μ; simp [coordY_apply, coordXiCon_apply, mul_assoc]
  have hnum : α * minkowskiNormSq η (zLin1XConVec η β w) +
      β * minkowskiInner η (zLin1XConVec η β w) (zLin1PConVec η α β w) =
      β * invZ w * (1 + β ^ 2 * minkowskiNormSq η w.2) := by
    calc
      α * minkowskiNormSq η (zLin1XConVec η β w) +
          β * minkowskiInner η (zLin1XConVec η β w) (zLin1PConVec η α β w) =
          minkowskiInner η (zLin1XConVec η β w)
            (α • zLin1XConVec η β w + β • zLin1PConVec η α β w) := by
        rw [minkowskiInner_add_right, minkowskiInner_smul_right, minkowskiInner_smul_right,
          minkowskiNormSq_def]
      _ = minkowskiInner η (w.1 + (β ^ 2 * invZ w) • raiseVec η w.2) (β • raiseVec η w.2) := by
        rw [zLin1_linComb_vec hβ w, hx_eq]
      _ = β * invZ w * (1 + β ^ 2 * minkowskiNormSq η w.2) := by
        rw [minkowskiInner_add_left, minkowskiInner_smul_right, minkowskiInner_smul_left,
          minkowskiInner_smul_right, minkowskiInner_fst_raiseVec_snd hη, ← minkowskiNormSq_def,
          minkowskiNormSq_raiseVec hη]
        ring
  ext μ
  rw [zLin1InvY_apply, hnum, zLin1_one_add_normSq_linComb hη hβ w,
    mul_div_cancel_right₀ _ hden]
  have hlin := zLin1_linComb_con (η := η) (α := α) hβ μ w
  simp only [zLin1XConVec_apply, zLin1PConVec_apply]
  rw [hlin, zLin1XCon_apply, coordY_apply]
  ring

/-- Full phase-space left inverse for `z`-linear Possibility 1 on `1 + β^2 ξ̄^2 ≠ 0`. -/
theorem zLin1_leftInv (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0)
    (w : PhaseSpace ι) (hden : 1 + β ^ 2 * minkowskiNormSq η w.2 ≠ 0) :
    (zLin1InvY η α β (zLin1XConVec η β w) (zLin1PConVec η α β w),
      lowerVec η (zLin1InvXiCon α β (zLin1XConVec η β w) (zLin1PConVec η α β w))) = w := by
  ext μ
  · exact congr_arg (fun v : EuclideanSpace ℝ ι ↦ v μ) (zLin1InvY_leftInv hη hβ w hden)
  · rw [zLin1InvXiCon_leftInv hβ w, lowerVec_raiseVec hη]

/-- Right inverse for `z`-linear Possibility 1 on `1 + (α x + β p)^2 ≠ 0`. -/
theorem zLin1_rightInv (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0)
    (xCon pCon : EuclideanSpace ℝ ι)
    (hden : 1 + minkowskiNormSq η (α • xCon + β • pCon) ≠ 0) :
    let w' : PhaseSpace ι :=
      (zLin1InvY η α β xCon pCon, lowerVec η (zLin1InvXiCon α β xCon pCon))
    1 + β ^ 2 * minkowskiNormSq η w'.2 ≠ 0 ∧
      zLin1XConVec η β w' = xCon ∧
      zLin1PConVec η α β w' = pCon := by
  intro w'
  set u := α • xCon + β • pCon
  set D := 1 + minkowskiNormSq η u
  set N := α * minkowskiNormSq η xCon + β * minkowskiInner η xCon pCon
  have hN : N = minkowskiInner η xCon u := by
    simp only [N, u, minkowskiInner_add_right, minkowskiInner_smul_right, minkowskiNormSq_def]
  have hxi : zLin1InvXiCon α β xCon pCon = (1 / β) • u := by
    ext μ
    simp only [zLin1InvXiCon_apply, u, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp
    ring
  have hy : zLin1InvY η α β xCon pCon = xCon - (N / D) • u := by
    ext μ
    simp only [zLin1InvY_apply, N, D, u, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul]
  have hdom : 1 + β ^ 2 * minkowskiNormSq η w'.2 ≠ 0 := by
    have heq : 1 + β ^ 2 * minkowskiNormSq η w'.2 = D := by
      simp only [w', minkowskiNormSq_lowerVec hη, hxi, minkowskiNormSq_smul, D]
      field_simp
    rwa [heq]
  have hz' : invZ w' = (1 / β) * (N / D) := by
    rw [← minkowskiInner_fst_raiseVec_snd hη w']
    simp only [w', raiseVec_lowerVec hη, hy, hxi, minkowskiInner_sub_left,
      minkowskiInner_smul_right, minkowskiInner_smul_left, ← minkowskiNormSq_def, ← hN]
    have hD_sub : minkowskiNormSq η u = D - 1 := by simp [D]
    rw [hD_sub]
    field_simp
    ring
  refine ⟨hdom, ?_, ?_⟩
  · ext μ
    rw [zLin1XConVec_apply, zLin1XCon_apply, hz']
    simp only [w', coordY_apply, coordXiCon_apply, raiseVec_lowerVec hη, hy, hxi,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  · ext μ
    rw [zLin1PConVec_apply, zLin1PCon_apply, hz']
    simp only [w', coordY_apply, coordXiCon_apply, raiseVec_lowerVec hη, hy, hxi, u,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp
    ring

/-- Covariant Darboux-variable expansion of `{x_μ, p_ν}` for Possibility 1:
`{x_μ, p_ν} = η_{μν} - α β ȳ_μ ξ̄_ν + α β ξ̄_μ ȳ_ν + β^2 ξ̄_μ ξ̄_ν`. -/
theorem canonicalBracket_zLin1X_zLin1P_darboux (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (zLin1X η β μ) (zLin1P η α β ν) w =
      η μ ν - α * β * coordYCov η μ w * coordXi ν w +
        α * β * coordXi μ w * coordYCov η ν w +
        β ^ 2 * coordXi μ w * coordXi ν w := by
  have hs := areAnsatzCoefficients_zLin1 (η := η) (α := α) hβ w
  rw [zLin1X_def, zLin1P_def, canonicalBracket_ansatzX_ansatzP hη hs.ha hs.hb hs.hc hs.hd,
    hs.ha.canonicalBracket_eq_zero_of_zOnly hη hs.hc,
    hs.ha.canonicalBracket_eq_zero_of_zOnly hη hs.hd,
    hs.hb.canonicalBracket_eq_zero_of_zOnly hη hs.hc,
    hs.hb.canonicalBracket_eq_zero_of_zOnly hη hs.hd, hs.eq_s3]
  field_simp
  ring

/-- Covariant physical-variable expansion of `{x_μ, p_ν}` for Possibility 1. -/
theorem canonicalBracket_zLin1X_zLin1P (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (zLin1X η β μ) (zLin1P η α β ν) w =
      η μ ν + β ^ 2 * zLin1P η α β μ w * zLin1P η α β ν w +
        α ^ 2 * zLin1X η β μ w * zLin1X η β ν w +
        2 * α * β * zLin1P η α β μ w * zLin1X η β ν w := by
  rw [canonicalBracket_zLin1X_zLin1P_darboux hη hβ μ ν w]
  simp only [zLin1X_apply, zLin1P_apply]
  field_simp
  ring

/-- Possibility 1 satisfies the full Snyder–de Sitter Poisson algebra `IsSnyderDeSitterBrackets`
whenever `β ≠ 0`. -/
theorem isSnyderDeSitterBrackets_zLin1 (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) (w : PhaseSpace ι) :
    IsSnyderDeSitterBrackets η α β (zLin1X η β) (zLin1P η α β) w where
  xx μ ν := by
    have hs := areAnsatzCoefficients_zLin1 (η := η) (α := α) hβ w
    simpa only [← zLin1X_def, ← zLin1P_def] using hs.canonicalBracket_ansatzX_ansatzX hη μ ν
  pp μ ν := by
    have hs := areAnsatzCoefficients_zLin1 (η := η) (α := α) hβ w
    simpa only [← zLin1X_def, ← zLin1P_def] using hs.canonicalBracket_ansatzP_ansatzP hη μ ν
  xp μ ν := canonicalBracket_zLin1X_zLin1P hη hβ μ ν w

/-- Contravariant Darboux-variable expansion `{x^μ, p^ν} = η^{μν} - α β ȳ^μ ξ̄^ν + α β ξ̄^μ ȳ^ν
+ β^2 ξ̄^μ ξ̄^ν` for Possibility 1. -/
theorem canonicalBracket_zLin1XCon_zLin1PCon_darboux (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (zLin1XCon η β μ) (zLin1PCon η α β ν) w =
      η μ ν - α * β * coordY μ w * coordXiCon η ν w +
        α * β * coordXiCon η μ w * coordY ν w +
        β ^ 2 * coordXiCon η μ w * coordXiCon η ν w := by
  have hx_eq : zLin1XCon η β μ = fun w' ↦ ∑ ρ, η μ ρ * zLin1X η β ρ w' :=
    funext (zLin1XCon_eq_sum_eta_zLin1X hη β μ)
  have hp_eq : zLin1PCon η α β ν = fun w' ↦ ∑ σ, η ν σ * zLin1P η α β σ w' :=
    funext (zLin1PCon_eq_sum_eta_zLin1P hη α β ν)
  have hs := areAnsatzCoefficients_zLin1 (η := η) (α := α) hβ w
  have hdx : ∀ ρ ∈ Finset.univ, DifferentiableAt ℝ (fun w' ↦ η μ ρ * zLin1X η β ρ w') w := by
    intro ρ _
    rw [zLin1X_def]
    exact (differentiableAt_ansatzX η hs.ha.diff hs.hb.diff ρ).const_mul (η μ ρ)
  have hdp : ∀ σ ∈ Finset.univ, DifferentiableAt ℝ (fun w' ↦ η ν σ * zLin1P η α β σ w') w := by
    intro σ _
    rw [zLin1P_def]
    exact (differentiableAt_ansatzP η hs.hc.diff hs.hd.diff σ).const_mul (η ν σ)
  rw [hx_eq, hp_eq, canonicalBracket_finset_sum_left Finset.univ _ hdx]
  have hinner : ∀ ρ, canonicalBracket (fun w' ↦ η μ ρ * zLin1X η β ρ w')
      (fun w' ↦ ∑ σ, η ν σ * zLin1P η α β σ w') w =
      ∑ σ, η μ ρ * η ν σ * canonicalBracket (zLin1X η β ρ) (zLin1P η α β σ) w := fun ρ ↦ by
    rw [canonicalBracket_finset_sum_right _ Finset.univ hdp]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [canonicalBracket_const_mul_left, canonicalBracket_const_mul_right]
    ring
  simp_rw [hinner, canonicalBracket_zLin1X_zLin1P_darboux hη hβ]
  have hsum_eta : (∑ ρ, ∑ σ, η μ ρ * η ν σ * η ρ σ) = η μ ν := by
    have h1 : ∀ ρ, (∑ σ, η μ ρ * η ν σ * η ρ σ) = η μ ρ * (∑ σ, η ν σ * η ρ σ) := fun ρ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
    simp_rw [h1, hη.sum_mul_right]; simp
  have hy_raise : ∀ τ, (∑ ρ, η τ ρ * coordYCov η ρ w) = coordY τ w := fun τ ↦ by
    have h := raiseVec_lowerVec_apply hη w.1 τ
    simpa only [raiseVec_apply, coordYCov_apply, coordY_apply] using h
  have hprod : ∀ (c : ℝ) (f g : ι → ℝ),
      c * (∑ ρ, f ρ) * (∑ σ, g σ) = ∑ ρ, ∑ σ, c * f ρ * g σ := fun c f g ↦ by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by ring
  have hsplit : (∑ ρ, ∑ σ, η μ ρ * η ν σ *
      (η ρ σ - α * β * coordYCov η ρ w * coordXi σ w +
        α * β * coordXi ρ w * coordYCov η σ w + β ^ 2 * coordXi ρ w * coordXi σ w)) =
      (∑ ρ, ∑ σ, η μ ρ * η ν σ * η ρ σ) -
      α * β * (∑ ρ, η μ ρ * coordYCov η ρ w) * (∑ σ, η ν σ * coordXi σ w) +
      α * β * (∑ ρ, η μ ρ * coordXi ρ w) * (∑ σ, η ν σ * coordYCov η σ w) +
      β ^ 2 * (∑ ρ, η μ ρ * coordXi ρ w) * (∑ σ, η ν σ * coordXi σ w) := by
    rw [hprod, hprod, hprod]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [hsplit, hsum_eta, hy_raise μ, hy_raise ν, ← coordXiCon_eq_sum, ← coordXiCon_eq_sum]

/-- Contravariant physical-variable expansion `{x^μ, p^ν} = η^{μν} + α^2 x^μ x^ν + β^2 p^μ p^ν
+ 2 α β x^ν p^μ` for Possibility 1. -/
theorem canonicalBracket_zLin1XCon_zLin1PCon (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (zLin1XCon η β μ) (zLin1PCon η α β ν) w =
      η μ ν + α ^ 2 * zLin1XCon η β μ w * zLin1XCon η β ν w +
        β ^ 2 * zLin1PCon η α β μ w * zLin1PCon η α β ν w +
        2 * α * β * zLin1XCon η β ν w * zLin1PCon η α β μ w := by
  rw [canonicalBracket_zLin1XCon_zLin1PCon_darboux hη hβ μ ν w]
  simp only [zLin1XCon_apply, zLin1PCon_apply]
  field_simp
  ring

end Possibility1

/-! ### 3. `z`-Linear Realization: Possibility 2 -/

section Possibility2

variable {ι : Type*} [Fintype ι]

/-- Bundled contravariant position vector `x^μ(w)` of `z`-linear Possibility 2. -/
noncomputable def zLin2XConVec (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ zLin2XCon η α β μ w

theorem zLin2XConVec_def (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    zLin2XConVec η α β w = WithLp.toLp 2 fun μ ↦ zLin2XCon η α β μ w := by
  rw [zLin2XConVec]

@[simp, grind =] theorem zLin2XConVec_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (w : PhaseSpace ι) (μ : ι) :
    zLin2XConVec η α β w μ = zLin2XCon η α β μ w := by
  rw [zLin2XConVec_def]

/-- Bundled contravariant momentum vector `p^μ(w)` of `z`-linear Possibility 2. -/
noncomputable def zLin2PConVec (η : Matrix ι ι ℝ) (α : ℝ) (w : PhaseSpace ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ zLin2PCon η α μ w

theorem zLin2PConVec_def (η : Matrix ι ι ℝ) (α : ℝ) (w : PhaseSpace ι) :
    zLin2PConVec η α w = WithLp.toLp 2 fun μ ↦ zLin2PCon η α μ w := by
  rw [zLin2PConVec]

@[simp, grind =] theorem zLin2PConVec_apply (η : Matrix ι ι ℝ) (α : ℝ)
    (w : PhaseSpace ι) (μ : ι) :
    zLin2PConVec η α w μ = zLin2PCon η α μ w := by
  rw [zLin2PConVec_def]

variable {η : Matrix ι ι ℝ}

/-- Key contravariant linear combination `α x^μ + β p^μ = α ỹ^μ` for Possibility 2. -/
theorem zLin2_linComb_con {α β : ℝ} (hα : α ≠ 0) (μ : ι) (w : PhaseSpace ι) :
    α * zLin2XCon η α β μ w + β * zLin2PCon η α μ w = α * coordY μ w := by
  simp only [zLin2XCon_apply, zLin2PCon_apply]
  field_simp
  ring

/-- Key covariant linear combination `α x_μ + β p_μ = α ỹ_μ` for Possibility 2. -/
theorem zLin2_linComb_cov {α β : ℝ} (hα : α ≠ 0) (μ : ι) (w : PhaseSpace ι) :
    α * zLin2X η α β μ w + β * zLin2P η α μ w = α * coordYCov η μ w := by
  simp only [zLin2X_apply, zLin2P_apply]
  field_simp
  ring

private theorem zLin2_linComb_vec {α β : ℝ} (hα : α ≠ 0) (w : PhaseSpace ι) :
    α • zLin2XConVec η α β w + β • zLin2PConVec η α w = α • w.1 := by
  ext μ
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coordY_apply] using
    zLin2_linComb_con (η := η) (β := β) hα μ w

/-- Norm identity `1 + (α x + β p)^2 = 1 + α^2 ỹ^2` for Possibility 2. -/
theorem zLin2_one_add_normSq_linComb {α β : ℝ} (hα : α ≠ 0) (w : PhaseSpace ι) :
    1 + minkowskiNormSq η (α • zLin2XConVec η α β w + β • zLin2PConVec η α w) =
      1 + α ^ 2 * minkowskiNormSq η w.1 := by
  rw [zLin2_linComb_vec hα w, minkowskiNormSq_smul]

/-- Left-inverse position recovery `zLin2InvY(x(w), p(w)) = ỹ^μ(w)` for Possibility 2. -/
theorem zLin2InvY_leftInv {α β : ℝ} (hα : α ≠ 0) (w : PhaseSpace ι) :
    zLin2InvY α β (zLin2XConVec η α β w) (zLin2PConVec η α w) = w.1 := by
  ext μ
  simp only [zLin2InvY_apply, zLin2XConVec_apply, zLin2PConVec_apply, zLin2XCon_apply,
    zLin2PCon_apply, coordY_apply]
  field_simp
  ring

/-- Non-existence of a finite flat limit `α → 0` (`α ≠ 0`) for `zLin2X` when `β ≠ 0` and
`ξ̃_μ(w) ≠ 0`. -/
theorem not_exists_tendsto_zLin2X_alpha_zero {β : ℝ} (hβ : β ≠ 0) (μ : ι) (w : PhaseSpace ι)
    (hxi : coordXi μ w ≠ 0) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun α ↦ zLin2X η α β μ w) (𝓝[≠] 0) (𝓝 L) := by
  have heq : (fun α ↦ zLin2X η α β μ w) =
      fun α ↦ ((-β) / α) * coordXi μ w + (1 - α * β * invZ w) * coordYCov η μ w := by
    ext α; simp only [zLin2X_apply]; ring
  rw [heq]
  have hh : Continuous (fun α : ℝ ↦ (1 - α * β * invZ w) * coordYCov η μ w) := by fun_prop
  exact not_exists_tendsto_div_add_nhdsWithin_zero (neg_ne_zero.mpr hβ) hxi
    tendsto_const_nhds (hh.tendsto 0 |>.mono_left nhdsWithin_le_nhds)

variable [DecidableEq ι]

/-- Master PDE-algebraic verification `AreAnsatzCoefficients` for `z`-linear Possibility 2:
`a = 1 - α β z`, `b = -(β/α)`, `c = α^2 z`, `d = 1` when `α ≠ 0`. -/
theorem areAnsatzCoefficients_zLin2 {α β : ℝ} (hα : α ≠ 0) (w : PhaseSpace ι) :
    AreAnsatzCoefficients η α β
      (fun w' ↦ 1 - α * β * invZ w') (fun _ ↦ -(β / α))
      (fun w' ↦ α ^ 2 * invZ w') (fun _ ↦ 1)
      w 0 0 (-(α * β)) 0 0 0 0 0 (α ^ 2) 0 0 0 := by
  have ha : HasInvariantPartials η (fun w' ↦ 1 - α * β * invZ w') w 0 0 (-(α * β)) := by
    simpa using (hasInvariantPartials_const η 1 w).sub
      ((hasInvariantPartials_invZ η w).const_mul (α * β))
  have hb : HasInvariantPartials η (fun _ ↦ -(β / α)) w 0 0 0 :=
    hasInvariantPartials_const η (-(β / α)) w
  have hc : HasInvariantPartials η (fun w' ↦ α ^ 2 * invZ w') w 0 0 (α ^ 2) := by
    simpa using (hasInvariantPartials_invZ η w).const_mul (α ^ 2)
  have hd : HasInvariantPartials η (fun _ ↦ (1 : ℝ)) w 0 0 0 :=
    hasInvariantPartials_const η 1 w
  rw [areAnsatzCoefficients_zOnly_iff ha hb hc hd]
  refine ⟨?_, by ring, ?_⟩
  · field_simp; ring
  · field_simp; ring

/-- Left-inverse momentum recovery `zLin2InvXiCon(x(w), p(w)) = ξ̃^μ(w)` on `1 + α^2 ỹ^2 ≠ 0`. -/
theorem zLin2InvXiCon_leftInv (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0)
    (w : PhaseSpace ι) (hden : 1 + α ^ 2 * minkowskiNormSq η w.1 ≠ 0) :
    zLin2InvXiCon η α β (zLin2XConVec η α β w) (zLin2PConVec η α w) = raiseVec η w.2 := by
  have hp_eq : zLin2PConVec η α w = (α ^ 2 * invZ w) • w.1 + raiseVec η w.2 := by
    ext μ; simp [coordY_apply, coordXiCon_apply, mul_assoc]
  have hnum : α * minkowskiInner η (zLin2XConVec η α β w) (zLin2PConVec η α w) +
      β * minkowskiNormSq η (zLin2PConVec η α w) =
      α * invZ w * (1 + α ^ 2 * minkowskiNormSq η w.1) := by
    calc
      α * minkowskiInner η (zLin2XConVec η α β w) (zLin2PConVec η α w) +
          β * minkowskiNormSq η (zLin2PConVec η α w) =
          minkowskiInner η (α • zLin2XConVec η α β w + β • zLin2PConVec η α w)
            (zLin2PConVec η α w) := by
        rw [minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
          minkowskiNormSq_def]
      _ = minkowskiInner η (α • w.1) ((α ^ 2 * invZ w) • w.1 + raiseVec η w.2) := by
        rw [zLin2_linComb_vec hα w, hp_eq]
      _ = α * invZ w * (1 + α ^ 2 * minkowskiNormSq η w.1) := by
        rw [minkowskiInner_add_right, minkowskiInner_smul_left, minkowskiInner_smul_right,
          minkowskiInner_smul_left, minkowskiInner_fst_raiseVec_snd hη, ← minkowskiNormSq_def]
        ring
  ext μ
  rw [zLin2InvXiCon_apply, hnum, zLin2_one_add_normSq_linComb hα w,
    mul_div_cancel_right₀ _ hden]
  have hlin := zLin2_linComb_con (η := η) (β := β) hα μ w
  simp only [zLin2XConVec_apply, zLin2PConVec_apply]
  rw [hlin, zLin2PCon_apply, coordXiCon_apply]
  ring

/-- Full phase-space left inverse for `z`-linear Possibility 2 on `1 + α^2 ỹ^2 ≠ 0`. -/
theorem zLin2_leftInv (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0)
    (w : PhaseSpace ι) (hden : 1 + α ^ 2 * minkowskiNormSq η w.1 ≠ 0) :
    (zLin2InvY α β (zLin2XConVec η α β w) (zLin2PConVec η α w),
      lowerVec η (zLin2InvXiCon η α β (zLin2XConVec η α β w) (zLin2PConVec η α w))) = w := by
  ext μ
  · exact congr_arg (fun v : EuclideanSpace ℝ ι ↦ v μ) (zLin2InvY_leftInv hα w)
  · rw [zLin2InvXiCon_leftInv hη hα w hden, lowerVec_raiseVec hη]

/-- Right inverse for `z`-linear Possibility 2 on `1 + (α x + β p)^2 ≠ 0`. -/
theorem zLin2_rightInv (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0)
    (xCon pCon : EuclideanSpace ℝ ι)
    (hden : 1 + minkowskiNormSq η (α • xCon + β • pCon) ≠ 0) :
    let w' : PhaseSpace ι :=
      (zLin2InvY α β xCon pCon, lowerVec η (zLin2InvXiCon η α β xCon pCon))
    1 + α ^ 2 * minkowskiNormSq η w'.1 ≠ 0 ∧
      zLin2XConVec η α β w' = xCon ∧
      zLin2PConVec η α w' = pCon := by
  intro w'
  set u := α • xCon + β • pCon
  set D := 1 + minkowskiNormSq η u
  set N := α * minkowskiInner η xCon pCon + β * minkowskiNormSq η pCon
  have hN : N = minkowskiInner η u pCon := by
    simp only [N, u, minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiNormSq_def]
  have hy : zLin2InvY α β xCon pCon = (1 / α) • u := by
    ext μ
    simp only [zLin2InvY_apply, u, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp
  have hxi : zLin2InvXiCon η α β xCon pCon = pCon - (N / D) • u := by
    ext μ
    simp only [zLin2InvXiCon_apply, N, D, u, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul]
  have hdom : 1 + α ^ 2 * minkowskiNormSq η w'.1 ≠ 0 := by
    have heq : 1 + α ^ 2 * minkowskiNormSq η w'.1 = D := by
      simp only [w', hy, minkowskiNormSq_smul, D]
      field_simp
    rwa [heq]
  have hz' : invZ w' = (1 / α) * (N / D) := by
    rw [← minkowskiInner_fst_raiseVec_snd hη w']
    simp only [w', raiseVec_lowerVec hη, hy, hxi, minkowskiInner_smul_left,
      minkowskiInner_sub_right, minkowskiInner_smul_right, ← minkowskiNormSq_def, ← hN]
    have hD_sub : minkowskiNormSq η u = D - 1 := by simp [D]
    rw [hD_sub]
    field_simp
    ring
  refine ⟨hdom, ?_, ?_⟩
  · ext μ
    rw [zLin2XConVec_apply, zLin2XCon_apply, hz']
    simp only [w', coordY_apply, coordXiCon_apply, raiseVec_lowerVec hη, hy, hxi, u,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp
    ring
  · ext μ
    rw [zLin2PConVec_apply, zLin2PCon_apply, hz']
    simp only [w', coordY_apply, coordXiCon_apply, raiseVec_lowerVec hη, hy, hxi,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- Covariant Darboux-variable expansion of `{x_μ, p_ν}` for Possibility 2:
`{x_μ, p_ν} = η_{μν} + α^2 ỹ_μ ỹ_ν - α β ỹ_μ ξ̃_ν + α β ξ̃_μ ỹ_ν`. -/
theorem canonicalBracket_zLin2X_zLin2P_darboux (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hα : α ≠ 0) (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (zLin2X η α β μ) (zLin2P η α ν) w =
      η μ ν + α ^ 2 * coordYCov η μ w * coordYCov η ν w -
        α * β * coordYCov η μ w * coordXi ν w +
        α * β * coordXi μ w * coordYCov η ν w := by
  have hs := areAnsatzCoefficients_zLin2 (η := η) (β := β) hα w
  rw [zLin2X_def, zLin2P_def, canonicalBracket_ansatzX_ansatzP hη hs.ha hs.hb hs.hc hs.hd,
    hs.ha.canonicalBracket_eq_zero_of_zOnly hη hs.hc,
    hs.ha.canonicalBracket_eq_zero_of_zOnly hη hs.hd,
    hs.hb.canonicalBracket_eq_zero_of_zOnly hη hs.hc,
    hs.hb.canonicalBracket_eq_zero_of_zOnly hη hs.hd, hs.eq_s3]
  field_simp
  ring

/-- Covariant physical-variable expansion of `{x_μ, p_ν}` for Possibility 2. -/
theorem canonicalBracket_zLin2X_zLin2P (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hα : α ≠ 0) (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (zLin2X η α β μ) (zLin2P η α ν) w =
      η μ ν + β ^ 2 * zLin2P η α μ w * zLin2P η α ν w +
        α ^ 2 * zLin2X η α β μ w * zLin2X η α β ν w +
        2 * α * β * zLin2P η α μ w * zLin2X η α β ν w := by
  rw [canonicalBracket_zLin2X_zLin2P_darboux hη hα μ ν w]
  simp only [zLin2X_apply, zLin2P_apply]
  field_simp
  ring

/-- Possibility 2 satisfies the full Snyder–de Sitter Poisson algebra `IsSnyderDeSitterBrackets`
whenever `α ≠ 0`. -/
theorem isSnyderDeSitterBrackets_zLin2 (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hα : α ≠ 0) (w : PhaseSpace ι) :
    IsSnyderDeSitterBrackets η α β (zLin2X η α β) (zLin2P η α) w where
  xx μ ν := by
    have hs := areAnsatzCoefficients_zLin2 (η := η) (β := β) hα w
    simpa only [← zLin2X_def, ← zLin2P_def] using hs.canonicalBracket_ansatzX_ansatzX hη μ ν
  pp μ ν := by
    have hs := areAnsatzCoefficients_zLin2 (η := η) (β := β) hα w
    simpa only [← zLin2X_def, ← zLin2P_def] using hs.canonicalBracket_ansatzP_ansatzP hη μ ν
  xp μ ν := canonicalBracket_zLin2X_zLin2P hη hα μ ν w

end Possibility2

end Papers.arxiv_2509_09568
end
