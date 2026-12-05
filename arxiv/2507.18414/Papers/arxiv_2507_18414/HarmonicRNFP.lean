module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohd Vaseem, "Real non-attractive fixed
   point conjecture for complex harmonic functions", arXiv:2507.18414 (v1),
   https://arxiv.org/abs/2507.18414. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RationalParameterTeichmuller.ResidueIndex
public import Papers.arxiv_2507_18414.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Real Non-Attractive Fixed-Point Theorems for Rational and Polynomial Harmonic Mappings

This module formalizes the main theorems, multiplier balance remarks, sharpness counterexample
family $R_n(z) = 1 / z^{n - 1}$, and intended-domain non-vacuity witness from Mohd. Vaseem,
*Real non-attractive fixed point conjecture for complex harmonic functions* (`arXiv:2507.18414v1`,
Section 1), under standard Lean axioms.

## Main declarations

- **Rational harmonic real non-attractive fixed-point theorems**:
  `Papers.arxiv_2507_18414.exists_ne_superattracting_isExtendedHFixedPair_one_le_re`,
  `Papers.arxiv_2507_18414.exists_isExtendedHFixedPair_one_le_re_projMultiplier`,
  `Papers.arxiv_2507_18414.exists_finite_inducedHFixed_one_le_re`,
  `Papers.arxiv_2507_18414.exists_finite_inducedHFixed_one_le_re_of_infty_notMem`.
- **Polynomial harmonic real non-attractive fixed-point theorems**:
  `Papers.arxiv_2507_18414.exists_isInducedHFixedPair_one_le_re_hMultiplier`,
  `Papers.arxiv_2507_18414.IsPolyHarmonicPair.exists_isInducedHFixedPair_one_le_re_hMultiplier`,
  `Papers.arxiv_2507_18414.exists_isFiniteHFixedPt_one_le_re_hMultiplier`.
- **Multiplier balance remarks and Example 4 ($R_n(z) = 1 / z^{n - 1}$)**:
  `Papers.arxiv_2507_18414.exists_isExtendedHFixedPair_re_projMultiplier_le_one`,
  `Papers.arxiv_2507_18414.exists_isInducedHFixedPair_re_hMultiplier_le_one`,
  `Papers.arxiv_2507_18414.exists_isExtendedHFixedPair_re_projMultiplier_lt_one_of_forall_ne_one`,
  `Papers.arxiv_2507_18414.exists_isInducedHFixedPair_re_hMultiplier_lt_one`,
  `Papers.arxiv_2507_18414.exists_isExtendedHFixedPair_nonneg_im_projMultiplier`,
  `Papers.arxiv_2507_18414.exists_isInducedHFixedPair_nonneg_im_hMultiplier`,
  `Papers.arxiv_2507_18414.re_projMultiplier_lt_one_of_isExtendedHFixedPair_invPowRatMap`,
  `Papers.arxiv_2507_18414.isInducedHFixedPair_inv_pow_sub_one_iff_and_multipliers`.
- **Intended-domain non-vacuity witness (unequal-degree non-polynomial rational harmonic pair)**:
  `Papers.arxiv_2507_18414.nonPolyDegreeTwoRat`,
  `Papers.arxiv_2507_18414.nonPolyDegreeThreeRat`,
  `Papers.arxiv_2507_18414.nonPolyUnequalDegree_harmonicRNFP_witness`.

## Source correspondence

Corresponds to `RNFP.tex` (`arXiv:2507.18414v1`, Section 1):

- Section 1, Theorem 3 (`\label{T1}`, `RNFP.tex`, lines 222–266):
  `exists_ne_superattracting_isExtendedHFixedPair_one_le_re`,
  `exists_isExtendedHFixedPair_one_le_re_projMultiplier`,
  `exists_finite_inducedHFixed_one_le_re`,
  `exists_finite_inducedHFixed_one_le_re_of_infty_notMem`,
  `nonPolyUnequalDegree_harmonicRNFP_witness`.
- Section 1, Remark items 1–3 (`RNFP.tex`, lines 268–288):
  `exists_isExtendedHFixedPair_re_projMultiplier_le_one`,
  `exists_isInducedHFixedPair_re_hMultiplier_le_one`,
  `exists_isExtendedHFixedPair_re_projMultiplier_lt_one_of_forall_ne_one`,
  `exists_isInducedHFixedPair_re_hMultiplier_lt_one`,
  `exists_isExtendedHFixedPair_nonneg_im_projMultiplier`,
  `exists_isInducedHFixedPair_nonneg_im_hMultiplier`.
- Section 1, Theorem 4 (`\label{T2}`, `RNFP.tex`, lines 290–298):
  `exists_isInducedHFixedPair_one_le_re_hMultiplier`,
  `IsPolyHarmonicPair.exists_isInducedHFixedPair_one_le_re_hMultiplier`,
  `exists_isFiniteHFixedPt_one_le_re_hMultiplier`.
- Section 1, Example 4 (`RNFP.tex`, lines 322–333):
  `re_projMultiplier_lt_one_of_isExtendedHFixedPair_invPowRatMap`,
  `isInducedHFixedPair_inv_pow_sub_one_iff_and_multipliers`.

## Formalization Notes

- **Section 1, Theorems 3 and 4 (`\label{T1}` and `\label{T2}`, `RNFP.tex`, lines 225, 261, 265,
  291, `arXiv:2507.18414v1`)**:
  (1) Both theorem statements print $\mathrm{Re}(\theta = \partial_z g(\mu)) \ge 1$ instead of
  evaluating the co-analytic multiplier at $\omega$, $\mathrm{Re}(\theta = \partial_z g(\omega))
  \ge 1$ (refuted in `Examples.lean` by
  `not_exists_isInducedHFixedPair_same_point_hMultiplierRight`).
  (2) In Theorem 3, the fixed points of $h$ and $g$ on $\widehat{\mathbb{C}}$ with
  multiplier real part at least $1$ can occur at $\infty \in \mathbb{P}^1(\mathbb{C})$ (forming an
  extended $\mathfrak{h}$-fixed point $\mu + \overline{\infty}$, $\infty + \overline{\omega}$, or
  $\infty + \overline{\infty}$ as defined on lines 181–186) rather than in $\mathbb{C}$ (refuted
  for purely affine fixed points in `Examples.lean` by `allAffineSuperattractingRat_counterexample`,
  and repaired below both projectively via `exists_isExtendedHFixedPair_one_le_re_projMultiplier`
  and under the sharp affine hypothesis at $\infty$ via `exists_finite_inducedHFixed_one_le_re`).
-/

public section

namespace Papers.arxiv_2507_18414

open Complex Dynamics Dynamics.RatMap Polynomial
open scoped ComplexConjugate MatrixGroups Pointwise Polynomial

/-! ### 1. Rational Harmonic Real Non-Attractive Fixed-Point Theorems -/

section RationalHarmonicRNFP

/-- Distinct-point projective form of the rational harmonic real non-attractive fixed-point theorem:
if `h : RatMap d₁ ℂ` (`2 ≤ d₁`) and `g : RatMap d₂ ℂ` (`2 ≤ d₂`) have projective superattracting
fixed points `z₁` and `z₂`, then there exists an extended $\mathfrak{h}$-fixed pair `(μ, ω)` with
`μ ≠ z₁`, `ω ≠ z₂`, `1 ≤ (h.projMultiplier μ).re`, `1 ≤ (g.projMultiplier ω).re`, and both `μ` and
`ω` projectively weakly repelling. -/
theorem exists_ne_superattracting_isExtendedHFixedPair_one_le_re {d₁ d₂ : ℕ}
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (h : RatMap d₁ ℂ) (g : RatMap d₂ ℂ)
    {z₁ z₂ : P1 ℂ} (hz₁ : h.IsSuperattractingFixedPt z₁) (hz₂ : g.IsSuperattractingFixedPt z₂) :
    ∃ μ ω : P1 ℂ,
      IsExtendedHFixedPair h g μ ω ∧
        μ ≠ z₁ ∧ ω ≠ z₂ ∧
        1 ≤ (h.projMultiplier μ).re ∧ 1 ≤ (g.projMultiplier ω).re ∧
        h.IsWeaklyRepellingFixedPt μ ∧ g.IsWeaklyRepellingFixedPt ω := by
  obtain ⟨μ, hμ, hμ_ne, hμ_re⟩ := exists_ne_superattracting_one_le_re_projMultiplier hd₁ h hz₁
  obtain ⟨ω, hω, hω_ne, hω_re⟩ := exists_ne_superattracting_one_le_re_projMultiplier hd₂ g hz₂
  exact ⟨μ, ω, isExtendedHFixedPair_iff.mpr ⟨hμ, hω⟩, hμ_ne, hω_ne, hμ_re, hω_re,
    isWeaklyRepellingFixedPt_of_one_le_re_projMultiplier hμ hμ_re,
    isWeaklyRepellingFixedPt_of_one_le_re_projMultiplier hω hω_re⟩

/-- Projective rational harmonic real non-attractive fixed-point theorem: every pair of complex
rational maps `h : RatMap d₁ ℂ` (`2 ≤ d₁`) and `g : RatMap d₂ ℂ` (`2 ≤ d₂`), each possessing a
projective superattracting fixed point on $\mathbb{P}^1(\mathbb{C})$, admits an extended
$\mathfrak{h}$-fixed pair `(μ, ω)` satisfying `1 ≤ (h.projMultiplier μ).re` and
`1 ≤ (g.projMultiplier ω).re`. -/
theorem exists_isExtendedHFixedPair_one_le_re_projMultiplier {d₁ d₂ : ℕ}
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (h : RatMap d₁ ℂ) (g : RatMap d₂ ℂ)
    (hh : ∃ z₁ : P1 ℂ, h.IsSuperattractingFixedPt z₁)
    (hg : ∃ z₂ : P1 ℂ, g.IsSuperattractingFixedPt z₂) :
    ∃ μ ω : P1 ℂ,
      IsExtendedHFixedPair h g μ ω ∧
        1 ≤ (h.projMultiplier μ).re ∧ 1 ≤ (g.projMultiplier ω).re := by
  rcases hh with ⟨z₁, hz₁⟩
  rcases hg with ⟨z₂, hz₂⟩
  obtain ⟨μ, ω, hp, -, -, hre₁, hre₂, -, -⟩ :=
    exists_ne_superattracting_isExtendedHFixedPair_one_le_re hd₁ hd₂ h g hz₁ hz₂
  exact ⟨μ, ω, hp, hre₁, hre₂⟩

/-- Finite affine rational harmonic real non-attractive fixed-point theorem: if
`h = mkPair p₁ q₁ h₁` (`2 ≤ d₁`) and `g = mkPair p₂ q₂ h₂` (`2 ≤ d₂`) each possess a projective
superattracting fixed point on $\mathbb{P}^1(\mathbb{C})$ and neither fixes `P1.infty` with
multiplier real part at least `1`, then there exist affine fixed points `μ, ω : ℂ` forming an
induced (and hence finite) $\mathfrak{h}$-fixed pair for `p₁ / q₁` and `p₂ / q₂` with both
multiplier real parts at least `1`. -/
theorem exists_finite_inducedHFixed_one_le_re {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    {p₁ q₁ p₂ q₂ : ℂ[X]} {h₁ : IsRationalMapPair d₁ p₁ q₁} {h₂ : IsRationalMapPair d₂ p₂ q₂}
    (hh_sup : ∃ z₁ : P1 ℂ, (mkPair p₁ q₁ h₁).IsSuperattractingFixedPt z₁)
    (hg_sup : ∃ z₂ : P1 ℂ, (mkPair p₂ q₂ h₂).IsSuperattractingFixedPt z₂)
    (hh_inf : P1.infty ∈ (mkPair p₁ q₁ h₁).fixedPoints →
      ((mkPair p₁ q₁ h₁).projMultiplier P1.infty).re < 1)
    (hg_inf : P1.infty ∈ (mkPair p₂ q₂ h₂).fixedPoints →
      ((mkPair p₂ q₂ h₂).projMultiplier P1.infty).re < 1) :
    ∃ μ ω : ℂ,
      P1.finite μ ∈ (mkPair p₁ q₁ h₁).fixedPoints ∧
        P1.finite ω ∈ (mkPair p₂ q₂ h₂).fixedPoints ∧
        IsInducedHFixedPair (fun z ↦ p₁.eval z / q₁.eval z)
          (fun z ↦ p₂.eval z / q₂.eval z) μ ω ∧
        IsFiniteHFixedPt (fun z ↦ p₁.eval z / q₁.eval z)
          (fun z ↦ p₂.eval z / q₂.eval z) (μ + conj ω) ∧
        1 ≤ (hMultiplierLeft (fun z ↦ p₁.eval z / q₁.eval z) μ).re ∧
        1 ≤ (hMultiplierRight (fun z ↦ p₂.eval z / q₂.eval z) ω).re := by
  obtain ⟨zμ, zω, hp_ext, hre₁, hre₂⟩ :=
    exists_isExtendedHFixedPair_one_le_re_projMultiplier hd₁ hd₂
      (mkPair p₁ q₁ h₁) (mkPair p₂ q₂ h₂) hh_sup hg_sup
  rcases isExtendedHFixedPair_iff.mp hp_ext with ⟨hμ, hω⟩
  cases zμ with
  | infty => exact absurd hre₁ (not_le_of_gt (hh_inf hμ))
  | finite μ =>
    cases zω with
    | infty => exact absurd hre₂ (not_le_of_gt (hg_inf hω))
    | finite ω =>
      have hp := isInducedHFixedPair_div_of_finite_mem_fixedPoints hμ hω
      refine ⟨μ, ω, hμ, hω, hp, hp.isInducedHFixedPt.isFiniteHFixedPt, ?_, ?_⟩
      · rwa [hMultiplierLeft_div_eq_projMultiplier hμ]
      · rwa [hMultiplierRight_div_eq_projMultiplier hω]

/-- Specialization of `exists_finite_inducedHFixed_one_le_re` when neither rational component fixes
`P1.infty`. -/
theorem exists_finite_inducedHFixed_one_le_re_of_infty_notMem {d₁ d₂ : ℕ}
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) {p₁ q₁ p₂ q₂ : ℂ[X]}
    {h₁ : IsRationalMapPair d₁ p₁ q₁} {h₂ : IsRationalMapPair d₂ p₂ q₂}
    (hh_sup : ∃ z₁ : P1 ℂ, (mkPair p₁ q₁ h₁).IsSuperattractingFixedPt z₁)
    (hg_sup : ∃ z₂ : P1 ℂ, (mkPair p₂ q₂ h₂).IsSuperattractingFixedPt z₂)
    (hh_inf : P1.infty ∉ (mkPair p₁ q₁ h₁).fixedPoints)
    (hg_inf : P1.infty ∉ (mkPair p₂ q₂ h₂).fixedPoints) :
    ∃ μ ω : ℂ,
      P1.finite μ ∈ (mkPair p₁ q₁ h₁).fixedPoints ∧
        P1.finite ω ∈ (mkPair p₂ q₂ h₂).fixedPoints ∧
        IsInducedHFixedPair (fun z ↦ p₁.eval z / q₁.eval z)
          (fun z ↦ p₂.eval z / q₂.eval z) μ ω ∧
        IsFiniteHFixedPt (fun z ↦ p₁.eval z / q₁.eval z)
          (fun z ↦ p₂.eval z / q₂.eval z) (μ + conj ω) ∧
        1 ≤ (hMultiplierLeft (fun z ↦ p₁.eval z / q₁.eval z) μ).re ∧
        1 ≤ (hMultiplierRight (fun z ↦ p₂.eval z / q₂.eval z) ω).re :=
  exists_finite_inducedHFixed_one_le_re hd₁ hd₂ hh_sup hg_sup
    (fun hm ↦ absurd hm hh_inf) (fun hm ↦ absurd hm hg_inf)

end RationalHarmonicRNFP

/-! ### 2. Polynomial Harmonic Real Non-Attractive Fixed-Point Theorems -/

section PolynomialHarmonicRNFP

/-- Polynomial harmonic real non-attractive fixed-point theorem: for any complex polynomials
`h, g : ℂ[X]` of degrees at least `2`, there exists an induced $\mathfrak{h}$-fixed pair
`(μ, ω) ∈ ℂ × ℂ` of `(h.eval, g.eval)` whose multipliers satisfy
`1 ≤ (hMultiplierLeft h.eval μ).re` and `1 ≤ (hMultiplierRight g.eval ω).re`. -/
theorem exists_isInducedHFixedPair_one_le_re_hMultiplier {h g : ℂ[X]}
    (hh : 2 ≤ h.natDegree) (hg : 2 ≤ g.natDegree) :
    ∃ μ ω : ℂ,
      IsInducedHFixedPair h.eval g.eval μ ω ∧
        1 ≤ (hMultiplierLeft h.eval μ).re ∧
        1 ≤ (hMultiplierRight g.eval ω).re := by
  obtain ⟨μ, hμ, hre_μ⟩ := exists_isFixedPt_one_le_re_derivative hh
  obtain ⟨ω, hω, hre_ω⟩ := exists_isFixedPt_one_le_re_derivative hg
  refine ⟨μ, ω, isInducedHFixedPair_iff.mpr ⟨hμ, hω⟩, ?_, ?_⟩
  · rwa [hMultiplierLeft_poly_eval]
  · rwa [hMultiplierRight_poly_eval]

/-- `IsPolyHarmonicPair` projection of `exists_isInducedHFixedPair_one_le_re_hMultiplier`. -/
theorem IsPolyHarmonicPair.exists_isInducedHFixedPair_one_le_re_hMultiplier {h g : ℂ[X]}
    (hp : IsPolyHarmonicPair h g) :
    ∃ μ ω : ℂ,
      IsInducedHFixedPair h.eval g.eval μ ω ∧
        1 ≤ (hMultiplierLeft h.eval μ).re ∧
        1 ≤ (hMultiplierRight g.eval ω).re :=
  Papers.arxiv_2507_18414.exists_isInducedHFixedPair_one_le_re_hMultiplier
    hp.two_le_natDegree_left hp.two_le_natDegree_right

/-- Finite $\mathfrak{h}$-fixed point form of the polynomial harmonic real non-attractive
fixed-point theorem: for any `h, g : ℂ[X]` with `2 ≤ h.natDegree` and `2 ≤ g.natDegree`, there
exist `ζ, μ, ω : ℂ` with `ζ = μ + conj ω`, `IsFiniteHFixedPair h.eval g.eval μ ω`,
`IsFiniteHFixedPt h.eval g.eval ζ`, and both multiplier real parts at least `1`. -/
theorem exists_isFiniteHFixedPt_one_le_re_hMultiplier {h g : ℂ[X]}
    (hh : 2 ≤ h.natDegree) (hg : 2 ≤ g.natDegree) :
    ∃ ζ μ ω : ℂ,
      ζ = μ + conj ω ∧
        IsFiniteHFixedPair h.eval g.eval μ ω ∧
        IsFiniteHFixedPt h.eval g.eval ζ ∧
        1 ≤ (hMultiplierLeft h.eval μ).re ∧
        1 ≤ (hMultiplierRight g.eval ω).re := by
  obtain ⟨μ, ω, hp, hre₁, hre₂⟩ := exists_isInducedHFixedPair_one_le_re_hMultiplier hh hg
  exact ⟨μ + conj ω, μ, ω, rfl, hp.isFiniteHFixedPair, hp.isInducedHFixedPt.isFiniteHFixedPt,
    hre₁, hre₂⟩

end PolynomialHarmonicRNFP

/-! ### 3. Multiplier Balance Remarks and Example 4 ($R_n(z) = 1 / z^{n - 1}$) -/

section HarmonicBalanceRemarks

/-- Dual upper-bound balance for rational harmonic maps: if `h : RatMap d₁ ℂ` (`2 ≤ d₁`) and
`g : RatMap d₂ ℂ` (`2 ≤ d₂`) have projective superattracting fixed points `z₁` and `z₂`, there
exists an extended $\mathfrak{h}$-fixed pair `(μ, ω)` with `μ ≠ z₁`, `ω ≠ z₂`,
`(h.projMultiplier μ).re ≤ 1`, and `(g.projMultiplier ω).re ≤ 1`. -/
theorem exists_isExtendedHFixedPair_re_projMultiplier_le_one {d₁ d₂ : ℕ}
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (h : RatMap d₁ ℂ) (g : RatMap d₂ ℂ)
    {z₁ z₂ : P1 ℂ} (hz₁ : h.IsSuperattractingFixedPt z₁) (hz₂ : g.IsSuperattractingFixedPt z₂) :
    ∃ μ ω : P1 ℂ,
      IsExtendedHFixedPair h g μ ω ∧ μ ≠ z₁ ∧ ω ≠ z₂ ∧
        (h.projMultiplier μ).re ≤ 1 ∧ (g.projMultiplier ω).re ≤ 1 := by
  obtain ⟨μ, hμ, hμ_ne, hμ_le⟩ := exists_ne_superattracting_re_projMultiplier_le_one hd₁ h hz₁
  obtain ⟨ω, hω, hω_ne, hω_le⟩ := exists_ne_superattracting_re_projMultiplier_le_one hd₂ g hz₂
  exact ⟨μ, ω, isExtendedHFixedPair_iff.mpr ⟨hμ, hω⟩, hμ_ne, hω_ne, hμ_le, hω_le⟩

/-- Unconditional strict `Re < 1` balance for simple rational harmonic maps: if `h : RatMap d₁ ℂ`
(`1 ≤ d₁`) and `g : RatMap d₂ ℂ` (`1 ≤ d₂`) are non-identity and all their fixed points are simple,
then there exists an extended $\mathfrak{h}$-fixed pair `(μ, ω)` with
`(h.projMultiplier μ).re < 1` and `(g.projMultiplier ω).re < 1`. -/
theorem exists_isExtendedHFixedPair_re_projMultiplier_lt_one_of_forall_ne_one {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) {h : RatMap d₁ ℂ} {g : RatMap d₂ ℂ}
    (hh_ni : h.IsNotIdentity) (hg_ni : g.IsNotIdentity)
    (hh_simp : ∀ z ∈ h.fixedPoints, h.projMultiplier z ≠ 1)
    (hg_simp : ∀ z ∈ g.fixedPoints, g.projMultiplier z ≠ 1) :
    ∃ μ ω : P1 ℂ,
      IsExtendedHFixedPair h g μ ω ∧
        (h.projMultiplier μ).re < 1 ∧ (g.projMultiplier ω).re < 1 := by
  obtain ⟨μ, hμ, hμ_lt⟩ := exists_re_projMultiplier_lt_one_of_forall_ne_one hd₁ hh_ni hh_simp
  obtain ⟨ω, hω, hω_lt⟩ := exists_re_projMultiplier_lt_one_of_forall_ne_one hd₂ hg_ni hg_simp
  exact ⟨μ, ω, isExtendedHFixedPair_iff.mpr ⟨hμ, hω⟩, hμ_lt, hω_lt⟩

/-- Imaginary-part non-negativity balance for rational harmonic maps: if `h : RatMap d₁ ℂ`
(`1 ≤ d₁`) and `g : RatMap d₂ ℂ` (`1 ≤ d₂`) are non-identity, there exists an extended
$\mathfrak{h}$-fixed pair `(μ, ω)` with `0 ≤ (h.projMultiplier μ).im` and
`0 ≤ (g.projMultiplier ω).im`. -/
theorem exists_isExtendedHFixedPair_nonneg_im_projMultiplier {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) {h : RatMap d₁ ℂ} {g : RatMap d₂ ℂ}
    (hh_ni : h.IsNotIdentity) (hg_ni : g.IsNotIdentity) :
    ∃ μ ω : P1 ℂ,
      IsExtendedHFixedPair h g μ ω ∧
        0 ≤ (h.projMultiplier μ).im ∧ 0 ≤ (g.projMultiplier ω).im := by
  obtain ⟨μ, hμ, hμ_im⟩ := exists_nonneg_im_projMultiplier hd₁ hh_ni
  obtain ⟨ω, hω, hω_im⟩ := exists_nonneg_im_projMultiplier hd₂ hg_ni
  exact ⟨μ, ω, isExtendedHFixedPair_iff.mpr ⟨hμ, hω⟩, hμ_im, hω_im⟩

/-- Sharpness of the superattracting hypothesis for rational harmonic maps (`invPowRatMap`): for
every `n ≥ 3`, `invPowRatMap n hn2` has formal degree `n - 1 ≥ 2`, yet every extended
$\mathfrak{h}$-fixed pair `(μ, ω)` has both multiplier real parts strictly less than `1`. -/
theorem re_projMultiplier_lt_one_of_isExtendedHFixedPair_invPowRatMap {n : ℕ}
    (hn : 3 ≤ n) (hn2 : 2 ≤ n) {μ ω : P1 ℂ}
    (hp : IsExtendedHFixedPair (invPowRatMap n hn2) (invPowRatMap n hn2) μ ω) :
    ((invPowRatMap n hn2).projMultiplier μ).re < 1 ∧
      ((invPowRatMap n hn2).projMultiplier ω).re < 1 := by
  have heq : invPowRatMap n hn2 = invPowRatMap n (by omega) := rfl
  rw [heq] at hp ⊢
  rcases isExtendedHFixedPair_iff.mp hp with ⟨hμ, hω⟩
  exact ⟨re_projMultiplier_invPowRatMap_lt_one hn μ hμ,
    re_projMultiplier_invPowRatMap_lt_one hn ω hω⟩

/-- Dual upper-bound balance for polynomial harmonic maps: for any `h, g : ℂ[X]` of degrees at
least `2`, there exists an induced $\mathfrak{h}$-fixed pair `(μ, ω)` whose multipliers satisfy
`(hMultiplierLeft h.eval μ).re ≤ 1` and `(hMultiplierRight g.eval ω).re ≤ 1`. -/
theorem exists_isInducedHFixedPair_re_hMultiplier_le_one {h g : ℂ[X]}
    (hh : 2 ≤ h.natDegree) (hg : 2 ≤ g.natDegree) :
    ∃ μ ω : ℂ,
      IsInducedHFixedPair h.eval g.eval μ ω ∧
        (hMultiplierLeft h.eval μ).re ≤ 1 ∧
        (hMultiplierRight g.eval ω).re ≤ 1 := by
  obtain ⟨μ, hμ, hμ_le⟩ := exists_isFixedPt_re_derivative_le_one hh
  obtain ⟨ω, hω, hω_le⟩ := exists_isFixedPt_re_derivative_le_one hg
  refine ⟨μ, ω, isInducedHFixedPair_iff.mpr ⟨hμ, hω⟩, ?_, ?_⟩
  · rwa [hMultiplierLeft_poly_eval]
  · rwa [hMultiplierRight_poly_eval]

/-- Strict `Re < 1` balance for simple polynomial harmonic maps: if `h, g : ℂ[X]` have degrees at
least `2`, all finite fixed points of `h` and `g` have derivative `≠ 1`, and both `h` and `g` have
a finite fixed point with multiplier real part `> 1`, then there exists an induced
$\mathfrak{h}$-fixed pair `(μ, ω)` with both multiplier real parts `< 1`. -/
theorem exists_isInducedHFixedPair_re_hMultiplier_lt_one {h g : ℂ[X]}
    (hh : 2 ≤ h.natDegree) (hg : 2 ≤ g.natDegree)
    (hh_simp : ∀ z : ℂ, Function.IsFixedPt h.eval z → h.derivative.eval z ≠ 1)
    (hg_simp : ∀ z : ℂ, Function.IsFixedPt g.eval z → g.derivative.eval z ≠ 1)
    (hh_gt : ∃ z₁ : ℂ, Function.IsFixedPt h.eval z₁ ∧ 1 < (h.derivative.eval z₁).re)
    (hg_gt : ∃ z₂ : ℂ, Function.IsFixedPt g.eval z₂ ∧ 1 < (g.derivative.eval z₂).re) :
    ∃ μ ω : ℂ,
      IsInducedHFixedPair h.eval g.eval μ ω ∧
        (hMultiplierLeft h.eval μ).re < 1 ∧
        (hMultiplierRight g.eval ω).re < 1 := by
  rcases hh_gt with ⟨z₁, hz₁, hgt₁⟩
  rcases hg_gt with ⟨z₂, hz₂, hgt₂⟩
  obtain ⟨μ, hμ_mem, hμ_lt⟩ := exists_re_derivative_lt_one_of_one_lt_re hh
    (fun z hz ↦ hh_simp z ((mem_fixedPointFinset_iff_of_two_le_natDegree hh).mp hz))
    ⟨z₁, (mem_fixedPointFinset_iff_of_two_le_natDegree hh).mpr hz₁, hgt₁⟩
  obtain ⟨ω, hω_mem, hω_lt⟩ := exists_re_derivative_lt_one_of_one_lt_re hg
    (fun z hz ↦ hg_simp z ((mem_fixedPointFinset_iff_of_two_le_natDegree hg).mp hz))
    ⟨z₂, (mem_fixedPointFinset_iff_of_two_le_natDegree hg).mpr hz₂, hgt₂⟩
  refine ⟨μ, ω, isInducedHFixedPair_iff.mpr
    ⟨(mem_fixedPointFinset_iff_of_two_le_natDegree hh).mp hμ_mem,
      (mem_fixedPointFinset_iff_of_two_le_natDegree hg).mp hω_mem⟩, ?_, ?_⟩
  · rwa [hMultiplierLeft_poly_eval]
  · rwa [hMultiplierRight_poly_eval]

/-- Imaginary-part non-negativity balance for polynomial harmonic maps: for any `h, g : ℂ[X]` of
degrees at least `2`, there exists an induced $\mathfrak{h}$-fixed pair `(μ, ω)` whose multipliers
satisfy `0 ≤ (hMultiplierLeft h.eval μ).im` and `0 ≤ (hMultiplierRight g.eval ω).im`. -/
theorem exists_isInducedHFixedPair_nonneg_im_hMultiplier {h g : ℂ[X]}
    (hh : 2 ≤ h.natDegree) (hg : 2 ≤ g.natDegree) :
    ∃ μ ω : ℂ,
      IsInducedHFixedPair h.eval g.eval μ ω ∧
        0 ≤ (hMultiplierLeft h.eval μ).im ∧
        0 ≤ (hMultiplierRight g.eval ω).im := by
  obtain ⟨μ, hμ, hμ_im⟩ := exists_isFixedPt_nonneg_im_derivative hh
  obtain ⟨ω, hω, hω_im⟩ := exists_isFixedPt_nonneg_im_derivative hg
  refine ⟨μ, ω, isInducedHFixedPair_iff.mpr ⟨hμ, hω⟩, ?_, ?_⟩
  · rwa [hMultiplierLeft_poly_eval]
  · rwa [hMultiplierRight_poly_eval]

/-- Affine formulation of the $R_n(z) = 1 / z^{n - 1}$ ($n \ge 3$) sharpness counterexample: for
any nonzero `μ, ω : ℂ`, `(μ, ω)` is an induced $\mathfrak{h}$-fixed pair of
`z ↦ 1 / z ^ (n - 1)` iff `μ ^ n = 1 ∧ ω ^ n = 1`, and in that case both multipliers equal
`(1 : ℂ) - n` with real part strictly less than `1`. -/
theorem isInducedHFixedPair_inv_pow_sub_one_iff_and_multipliers {n : ℕ} (hn : 3 ≤ n)
    {μ ω : ℂ} (hμ0 : μ ≠ 0) (hω0 : ω ≠ 0) :
    (IsInducedHFixedPair (fun z : ℂ ↦ 1 / z ^ (n - 1)) (fun z : ℂ ↦ 1 / z ^ (n - 1)) μ ω ↔
      μ ^ n = 1 ∧ ω ^ n = 1) ∧
    (IsInducedHFixedPair (fun z : ℂ ↦ 1 / z ^ (n - 1)) (fun z : ℂ ↦ 1 / z ^ (n - 1)) μ ω →
      hMultiplierLeft (fun z : ℂ ↦ 1 / z ^ (n - 1)) μ = (1 : ℂ) - n ∧
      hMultiplierRight (fun z : ℂ ↦ 1 / z ^ (n - 1)) ω = (1 : ℂ) - n ∧
      (hMultiplierLeft (fun z : ℂ ↦ 1 / z ^ (n - 1)) μ).re < 1 ∧
      (hMultiplierRight (fun z : ℂ ↦ 1 / z ^ (n - 1)) ω).re < 1) := by
  have hfix : ∀ {z : ℂ}, z ≠ 0 →
      (Function.IsFixedPt (fun w : ℂ ↦ 1 / w ^ (n - 1)) z ↔ z ^ n = 1) := fun {z} hz0 ↦ by
    have hpow_ne : z ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hz0
    have hpow_eq : z * z ^ (n - 1) = z ^ n := by
      conv_rhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    rw [Function.IsFixedPt, div_eq_iff hpow_ne, hpow_eq, eq_comm]
  have hiff :
      IsInducedHFixedPair (fun z : ℂ ↦ 1 / z ^ (n - 1)) (fun z : ℂ ↦ 1 / z ^ (n - 1)) μ ω ↔
        μ ^ n = 1 ∧ ω ^ n = 1 := by
    rw [isInducedHFixedPair_iff, hfix hμ0, hfix hω0]
  refine ⟨hiff, fun hp ↦ ?_⟩
  rcases hiff.mp hp with ⟨hμn, hωn⟩
  have hn2 : 2 ≤ n := by omega
  have hfn : (fun z : ℂ ↦ (1 : ℂ[X]).eval z / (X ^ (n - 1) : ℂ[X]).eval z) =
      fun z : ℂ ↦ 1 / z ^ (n - 1) := by ext z; simp
  have hmem_μ : P1.finite μ ∈ (invPowRatMap n hn2).fixedPoints :=
    (mem_fixedPoints_invPowRatMap_iff hn2 _).mpr ⟨μ, rfl, hμn⟩
  have hmem_ω : P1.finite ω ∈ (invPowRatMap n hn2).fixedPoints :=
    (mem_fixedPoints_invPowRatMap_iff hn2 _).mpr ⟨ω, rfl, hωn⟩
  have hm_μ : hMultiplierLeft (fun z : ℂ ↦ 1 / z ^ (n - 1)) μ = (1 : ℂ) - n := by
    rw [← hfn, hMultiplierLeft_div_eq_projMultiplier (by rwa [← invPowRatMap_def n hn2]),
      ← invPowRatMap_def n hn2, projMultiplier_invPowRatMap hn2 hμn]
  have hm_ω : hMultiplierRight (fun z : ℂ ↦ 1 / z ^ (n - 1)) ω = (1 : ℂ) - n := by
    rw [← hfn, hMultiplierRight_div_eq_projMultiplier (by rwa [← invPowRatMap_def n hn2]),
      ← invPowRatMap_def n hn2, projMultiplier_invPowRatMap hn2 hωn]
  have hlt : (((1 : ℂ) - n)).re < 1 := by
    simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re]
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact ⟨hm_μ, hm_ω, hm_μ ▸ hlt, hm_ω ▸ hlt⟩

end HarmonicBalanceRemarks

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- Coprime degree-`2` rational map pair `(3 * X ^ 2, 2 * X ^ 2 + 1)` over `ℂ`. -/
lemma isRationalMapPair_nonPolyDegreeTwo :
    IsRationalMapPair 2 (C 3 * X ^ 2 : ℂ[X]) (C 2 * X ^ 2 + 1) := by
  rw [isRationalMapPair_iff]
  have hd₁ : (C 3 * X ^ 2 : ℂ[X]).natDegree = 2 := by
    rw [natDegree_C_mul (by norm_num), natDegree_X_pow]
  have hd₂ : (C 2 * X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul (by norm_num), natDegree_X_pow]
    · rw [natDegree_one, natDegree_C_mul (by norm_num), natDegree_X_pow]; decide
  refine ⟨Or.inl (mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero 2 X_ne_zero)),
    by omega, C (-2 / 3 : ℂ), 1, ?_⟩
  calc
    C (-2 / 3 : ℂ) * (C 3 * X ^ 2) + 1 * (C 2 * X ^ 2 + 1)
        = C ((-2 / 3 : ℂ) * 3 + 2) * X ^ 2 + 1 := by simp only [C_add, C_mul]; ring
    _ = 1 := by norm_num

/-- Non-polynomial degree-`2` rational map $h_0(z) = \frac{3 z^2}{2 z^2 + 1}$ on
$\mathbb{P}^1(\mathbb{C})$. -/
noncomputable def nonPolyDegreeTwoRat : RatMap 2 ℂ :=
  mkPair (C 3 * X ^ 2) (C 2 * X ^ 2 + 1) isRationalMapPair_nonPolyDegreeTwo
/-- Definitional unfolding of `nonPolyDegreeTwoRat`. -/
lemma nonPolyDegreeTwoRat_def :
    nonPolyDegreeTwoRat =
      mkPair (C 3 * X ^ 2) (C 2 * X ^ 2 + 1) isRationalMapPair_nonPolyDegreeTwo := by
  rfl

/-- Coprime degree-`3` rational map pair `(4 * X ^ 3, 3 * X ^ 3 + 1)` over `ℂ`. -/
lemma isRationalMapPair_nonPolyDegreeThree :
    IsRationalMapPair 3 (C 4 * X ^ 3 : ℂ[X]) (C 3 * X ^ 3 + 1) := by
  rw [isRationalMapPair_iff]
  have hd₁ : (C 4 * X ^ 3 : ℂ[X]).natDegree = 3 := by
    rw [natDegree_C_mul (by norm_num), natDegree_X_pow]
  have hd₂ : (C 3 * X ^ 3 + 1 : ℂ[X]).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul (by norm_num), natDegree_X_pow]
    · rw [natDegree_one, natDegree_C_mul (by norm_num), natDegree_X_pow]; decide
  refine ⟨Or.inl (mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero 3 X_ne_zero)),
    by omega, C (-3 / 4 : ℂ), 1, ?_⟩
  calc
    C (-3 / 4 : ℂ) * (C 4 * X ^ 3) + 1 * (C 3 * X ^ 3 + 1)
        = C ((-3 / 4 : ℂ) * 4 + 3) * X ^ 3 + 1 := by simp only [C_add, C_mul]; ring
    _ = 1 := by norm_num

/-- Non-polynomial degree-`3` rational map $g_0(z) = \frac{4 z^3}{3 z^3 + 1}$ on
$\mathbb{P}^1(\mathbb{C})$. -/
noncomputable def nonPolyDegreeThreeRat : RatMap 3 ℂ :=
  mkPair (C 4 * X ^ 3) (C 3 * X ^ 3 + 1) isRationalMapPair_nonPolyDegreeThree
/-- Definitional unfolding of `nonPolyDegreeThreeRat`. -/
lemma nonPolyDegreeThreeRat_def :
    nonPolyDegreeThreeRat =
      mkPair (C 4 * X ^ 3) (C 3 * X ^ 3 + 1) isRationalMapPair_nonPolyDegreeThree := by
  rfl

/-- Joint intended-domain non-vacuity witness for `exists_finite_inducedHFixed_one_le_re` on the
unequal-degree, genuinely non-polynomial rational harmonic pair
$h_0(z) = \frac{3 z^2}{2 z^2 + 1}$ (`d₁ = 2`) and $g_0(z) = \frac{4 z^3}{3 z^3 + 1}$ (`d₂ = 3`):
neither fixes `P1.infty`, both have `P1.finite 0` as a superattracting fixed point, `P1.finite (1 /
2)` is an explicit fixed point of `h₀` with multiplier `4 / 3`, and `(h₀, g₀)` admits a finite
induced $\mathfrak{h}$-fixed pair with both multiplier real parts at least `1`. -/
theorem nonPolyUnequalDegree_harmonicRNFP_witness :
    P1.infty ∉ nonPolyDegreeTwoRat.fixedPoints ∧
      P1.infty ∉ nonPolyDegreeThreeRat.fixedPoints ∧
      nonPolyDegreeTwoRat.IsSuperattractingFixedPt (P1.finite 0) ∧
      nonPolyDegreeThreeRat.IsSuperattractingFixedPt (P1.finite 0) ∧
      P1.finite (1 / 2 : ℂ) ∈ nonPolyDegreeTwoRat.fixedPoints ∧
      nonPolyDegreeTwoRat.projMultiplier (P1.finite (1 / 2 : ℂ)) = 4 / 3 ∧
      ∃ μ ω : ℂ,
        IsInducedHFixedPair (fun z : ℂ ↦ 3 * z ^ 2 / (2 * z ^ 2 + 1))
          (fun z : ℂ ↦ 4 * z ^ 3 / (3 * z ^ 3 + 1)) μ ω ∧
        1 ≤ (hMultiplierLeft (fun z : ℂ ↦ 3 * z ^ 2 / (2 * z ^ 2 + 1)) μ).re ∧
        1 ≤ (hMultiplierRight (fun z : ℂ ↦ 4 * z ^ 3 / (3 * z ^ 3 + 1)) ω).re := by
  have hinf₂ : P1.infty ∉ nonPolyDegreeTwoRat.fixedPoints := by
    rw [nonPolyDegreeTwoRat_def, infty_mem_fixedPoints_mkPair_iff]
    simp [coeff_one, coeff_X_pow]
  have hinf₃ : P1.infty ∉ nonPolyDegreeThreeRat.fixedPoints := by
    rw [nonPolyDegreeThreeRat_def, infty_mem_fixedPoints_mkPair_iff]
    simp [coeff_one, coeff_X_pow]
  have h0_mem₂ : P1.finite (0 : ℂ) ∈ nonPolyDegreeTwoRat.fixedPoints := by
    rw [nonPolyDegreeTwoRat_def, finite_mem_fixedPoints_mkPair_iff, eval_fixedPtPoly]; simp
  have h0_sup₂ : nonPolyDegreeTwoRat.IsSuperattractingFixedPt (P1.finite 0) := by
    refine ⟨h0_mem₂, ?_⟩
    rw [nonPolyDegreeTwoRat_def] at h0_mem₂ ⊢
    rw [projMultiplier_mkPair_finite_of_mem h0_mem₂, derivative_mul, derivative_C,
      derivative_X_pow]; simp
  have h0_mem₃ : P1.finite (0 : ℂ) ∈ nonPolyDegreeThreeRat.fixedPoints := by
    rw [nonPolyDegreeThreeRat_def, finite_mem_fixedPoints_mkPair_iff, eval_fixedPtPoly]; simp
  have h0_sup₃ : nonPolyDegreeThreeRat.IsSuperattractingFixedPt (P1.finite 0) := by
    refine ⟨h0_mem₃, ?_⟩
    rw [nonPolyDegreeThreeRat_def] at h0_mem₃ ⊢
    rw [projMultiplier_mkPair_finite_of_mem h0_mem₃, derivative_mul, derivative_C,
      derivative_X_pow]; simp
  have hhalf_mem : P1.finite (1 / 2 : ℂ) ∈ nonPolyDegreeTwoRat.fixedPoints := by
    rw [nonPolyDegreeTwoRat_def, finite_mem_fixedPoints_mkPair_iff, eval_fixedPtPoly]
    norm_num
  have hhalf_mul : nonPolyDegreeTwoRat.projMultiplier (P1.finite (1 / 2 : ℂ)) = 4 / 3 := by
    have hm := hhalf_mem
    rw [nonPolyDegreeTwoRat_def] at hm ⊢
    rw [projMultiplier_mkPair_finite_of_mem hm]
    simp only [derivative_add, derivative_C_mul, derivative_X_pow, derivative_one]
    norm_num
  obtain ⟨μ, ω, -, -, hp, -, hre₁, hre₂⟩ :=
    exists_finite_inducedHFixed_one_le_re_of_infty_notMem (by decide : 2 ≤ 2) (by decide : 2 ≤ 3)
      ⟨P1.finite 0, by rwa [← nonPolyDegreeTwoRat_def]⟩
      ⟨P1.finite 0, by rwa [← nonPolyDegreeThreeRat_def]⟩
      (by rwa [← nonPolyDegreeTwoRat_def])
      (by rwa [← nonPolyDegreeThreeRat_def])
  have hf₁ : (fun z : ℂ ↦ (C 3 * X ^ 2 : ℂ[X]).eval z / (C 2 * X ^ 2 + 1 : ℂ[X]).eval z) =
      fun z : ℂ ↦ 3 * z ^ 2 / (2 * z ^ 2 + 1) := by ext z; simp
  have hf₂ : (fun z : ℂ ↦ (C 4 * X ^ 3 : ℂ[X]).eval z / (C 3 * X ^ 3 + 1 : ℂ[X]).eval z) =
      fun z : ℂ ↦ 4 * z ^ 3 / (3 * z ^ 3 + 1) := by ext z; simp
  rw [hf₁, hf₂] at hp
  rw [hf₁] at hre₁
  rw [hf₂] at hre₂
  exact ⟨hinf₂, hinf₃, h0_sup₂, h0_sup₃, hhalf_mem, hhalf_mul, μ, ω, hp, hre₁, hre₂⟩

end NonVacuityWitness

end Papers.arxiv_2507_18414
end
