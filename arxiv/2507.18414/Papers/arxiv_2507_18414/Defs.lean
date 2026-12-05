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

public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Dynamics.RationalParameterTeichmuller.ProjectiveMultiplier

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Complex Harmonic Decompositions, $\mathfrak{h}$-Fixed Points, and Multipliers

This module formalizes the foundational definitions and harmonic-analytic / projective-dynamical
bridges from Mohd. Vaseem, *Real non-attractive fixed point conjecture for complex harmonic
functions* (`arXiv:2507.18414v1`, Section 1), under standard Lean axioms.

## Main declarations

- **Planar harmonic decompositions and Wirtinger bridges**:
  `Papers.arxiv_2507_18414.harmonicDecomp`,
  `Papers.arxiv_2507_18414.harmonicOnNhd_harmonicDecomp`,
  `Papers.arxiv_2507_18414.exists_harmonicDecomp_ball`,
  `Papers.arxiv_2507_18414.eqOn_of_harmonicDecomp_eqOn_ball`,
  `Papers.arxiv_2507_18414.planarWirtingerDeriv_harmonicDecomp`,
  `Papers.arxiv_2507_18414.planarWirtingerDerivBar_harmonicDecomp`,
  `Papers.arxiv_2507_18414.complexJacobian_harmonicDecomp`,
  `Papers.arxiv_2507_18414.IsPolyHarmonicPair`,
  `Papers.arxiv_2507_18414.polyHarmonicEval`,
  `Papers.arxiv_2507_18414.harmonicOnNhd_polyHarmonicEval_univ`,
  `Papers.arxiv_2507_18414.planarWirtingerDeriv_polyHarmonicEval`,
  `Papers.arxiv_2507_18414.planarWirtingerDerivBar_polyHarmonicEval`,
  `Papers.arxiv_2507_18414.ratHarmonicEval`,
  `Papers.arxiv_2507_18414.harmonicOnNhd_ratHarmonicEval`,
  `Papers.arxiv_2507_18414.planarWirtingerDeriv_ratHarmonicEval`,
  `Papers.arxiv_2507_18414.planarWirtingerDerivBar_ratHarmonicEval`.
- **Finite and induced $\mathfrak{h}$-fixed points and multipliers**:
  `Papers.arxiv_2507_18414.IsFiniteHFixedPair`,
  `Papers.arxiv_2507_18414.IsFiniteHFixedPt`,
  `Papers.arxiv_2507_18414.IsInducedHFixedPair`,
  `Papers.arxiv_2507_18414.IsInducedHFixedPt`,
  `Papers.arxiv_2507_18414.hMultiplierLeft`,
  `Papers.arxiv_2507_18414.hMultiplierRight`,
  `Papers.arxiv_2507_18414.IsInducedHFixedPair.isFiniteHFixedPair`,
  `Papers.arxiv_2507_18414.IsInducedHFixedPt.isFiniteHFixedPt`,
  `Papers.arxiv_2507_18414.isInducedHFixedPt_of_isFixedPt_left_of_map_zero`,
  `Papers.arxiv_2507_18414.isInducedHFixedPt_conj_of_isFixedPt_right_of_map_zero`,
  `Papers.arxiv_2507_18414.isInducedHFixedPt_zero_of_map_zero`,
  `Papers.arxiv_2507_18414.exists_isFiniteHFixedPt_and_not_isInducedHFixedPt`.
- **Extended and infinite $\mathfrak{h}$-fixed points for rational harmonic maps**:
  `Papers.arxiv_2507_18414.IsExtendedHFixedPair`,
  `Papers.arxiv_2507_18414.IsLeftFiniteRightInftyHFixed`,
  `Papers.arxiv_2507_18414.IsLeftInftyRightFiniteHFixed`,
  `Papers.arxiv_2507_18414.IsBothInftyHFixed`,
  `Papers.arxiv_2507_18414.isExtendedHFixedPair_iff_cases`,
  `Papers.arxiv_2507_18414.isInducedHFixedPair_div_of_finite_mem_fixedPoints`,
  `Papers.arxiv_2507_18414.hMultiplierLeft_div_eq_projMultiplier`,
  `Papers.arxiv_2507_18414.hMultiplierRight_div_eq_projMultiplier`.

## Source correspondence

Corresponds to `RNFP.tex` (`arXiv:2507.18414v1`, Section 1):

- Abstract and Section 1 harmonic decomposition $f = h + \overline{g}$, polynomial harmonic
  mappings, and rational harmonic mappings (`RNFP.tex`, lines 36, 42, 165–167, 214–217):
  `harmonicDecomp`, `harmonicOnNhd_harmonicDecomp`, `exists_harmonicDecomp_ball`,
  `eqOn_of_harmonicDecomp_eqOn_ball`, `planarWirtingerDeriv_harmonicDecomp`,
  `planarWirtingerDerivBar_harmonicDecomp`, `IsPolyHarmonicPair`, `polyHarmonicEval`,
  `ratHarmonicEval`, `harmonicOnNhd_ratHarmonicEval`.
- Section 1, Definition 5 of $\mathfrak{h}$-fixed points, induced $\mathfrak{h}$-fixed points, and
  multiplier remark (`RNFP.tex`, lines 169–177, 188–193):
  `IsFiniteHFixedPair`, `IsFiniteHFixedPt`, `IsInducedHFixedPair`, `IsInducedHFixedPt`,
  `hMultiplierLeft`, `hMultiplierRight`, `IsInducedHFixedPair.isFiniteHFixedPair`,
  `IsInducedHFixedPt.isFiniteHFixedPt`, `isInducedHFixedPt_of_isFixedPt_left_of_map_zero`,
  `isInducedHFixedPt_conj_of_isFixedPt_right_of_map_zero`, `isInducedHFixedPt_zero_of_map_zero`.
- Section 1, Infinite $\mathfrak{h}$-fixed points $\mu + \overline{\infty}$,
  $\infty + \overline{\omega}$, and $\infty + \overline{\infty}$ (`RNFP.tex`, lines 181–186):
  `IsExtendedHFixedPair`, `IsLeftFiniteRightInftyHFixed`, `IsLeftInftyRightFiniteHFixed`,
  `IsBothInftyHFixed`, `isExtendedHFixedPair_iff_cases`.
-/

public section

namespace Papers.arxiv_2507_18414

open Complex Dynamics Dynamics.RatMap Polynomial
open scoped ComplexConjugate Polynomial

/-! ### 1. Planar Complex Harmonic Decomposition & Wirtinger Bridges -/

section HarmonicDecomp

/-- Planar harmonic decomposition $f(z) = h(z) + \overline{g(z)}$ associated with two planar maps
`h g : ℂ → ℂ`. -/
def harmonicDecomp (h g : ℂ → ℂ) (z : ℂ) : ℂ := h z + conj (g z)
/-- Function-level unfolding of `harmonicDecomp`. -/
lemma harmonicDecomp_def (h g : ℂ → ℂ) : harmonicDecomp h g = fun z ↦ h z + conj (g z) := by
  rfl
/-- Pointwise evaluation of `harmonicDecomp`. -/
@[simp, grind =] lemma harmonicDecomp_apply (h g : ℂ → ℂ) (z : ℂ) :
    harmonicDecomp h g z = h z + conj (g z) := by
  rfl

/-- If `h` and `g` are complex-analytic on neighborhoods of `D`, then `harmonicDecomp h g` is
harmonic on neighborhoods of `D`. -/
theorem harmonicOnNhd_harmonicDecomp {h g : ℂ → ℂ} {D : Set ℂ}
    (hh : AnalyticOnNhd ℂ h D) (hg : AnalyticOnNhd ℂ g D) :
    InnerProductSpace.HarmonicOnNhd (harmonicDecomp h g) D := by
  rw [harmonicDecomp_def]; exact harmonicOnNhd_add_conj_of_analyticOnNhd hh hg

/-- Every complex-valued harmonic mapping on `Metric.ball c R` admits a canonical decomposition
`f z = harmonicDecomp h g z` on `Metric.ball c R` with `h, g` complex-analytic on `Metric.ball c R`
and `g c = 0`. -/
theorem exists_harmonicDecomp_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball c R)) :
    ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball c R) ∧
      AnalyticOnNhd ℂ g (Metric.ball c R) ∧ g c = 0 ∧
      ∀ z ∈ Metric.ball c R, f z = harmonicDecomp h g z := by
  simpa only [harmonicDecomp_apply] using exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf

/-- Uniqueness of the canonical harmonic decomposition on `Metric.ball c R` (`0 < R`) normalized by
`g₁ c = g₂ c`. -/
theorem eqOn_of_harmonicDecomp_eqOn_ball {h₁ g₁ h₂ g₂ : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hh₁ : AnalyticOnNhd ℂ h₁ (Metric.ball c R)) (hg₁ : AnalyticOnNhd ℂ g₁ (Metric.ball c R))
    (hh₂ : AnalyticOnNhd ℂ h₂ (Metric.ball c R)) (hg₂ : AnalyticOnNhd ℂ g₂ (Metric.ball c R))
    (hg_c : g₁ c = g₂ c)
    (heq : ∀ z ∈ Metric.ball c R, harmonicDecomp h₁ g₁ z = harmonicDecomp h₂ g₂ z) :
    Set.EqOn h₁ h₂ (Metric.ball c R) ∧ Set.EqOn g₁ g₂ (Metric.ball c R) :=
  eqOn_of_add_conj_eqOn_ball hR hh₁ hg₁ hh₂ hg₂ hg_c fun z hz ↦ by
    simpa only [harmonicDecomp_apply] using heq z hz

/-- Holomorphic Wirtinger derivative of `harmonicDecomp h g` at a point where `h` and `g` are
complex-differentiable: $\partial_z(h + \overline{g})(z) = h'(z)$. -/
theorem planarWirtingerDeriv_harmonicDecomp {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    planarWirtingerDeriv (harmonicDecomp h g) z = deriv h z := by
  rw [harmonicDecomp_def]; exact planarWirtingerDeriv_add_conj hh hg

/-- Antiholomorphic Wirtinger derivative of `harmonicDecomp h g` at a point where `h` and `g` are
complex-differentiable: $\partial_{\bar z}(h + \overline{g})(z) = \overline{g'(z)}$. -/
theorem planarWirtingerDerivBar_harmonicDecomp {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    planarWirtingerDerivBar (harmonicDecomp h g) z = conj (deriv g z) := by
  rw [harmonicDecomp_def]; exact planarWirtingerDerivBar_add_conj hh hg

/-- Complex Jacobian of `harmonicDecomp h g` at a point where `h` and `g` are
complex-differentiable: $J_{h + \overline{g}}(z) = \|h'(z)\|^2 - \|g'(z)\|^2$. -/
theorem complexJacobian_harmonicDecomp {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    complexJacobian (harmonicDecomp h g) z = ‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2 := by
  rw [harmonicDecomp_def]; exact complexJacobian_add_conj hh hg

/-- Holomorphic Wirtinger derivative of complex polynomial evaluation `P.eval` at `z`. -/
@[local simp] private theorem planarWirtingerDeriv_poly_eval (P : ℂ[X]) (z : ℂ) :
    planarWirtingerDeriv P.eval z = P.derivative.eval z :=
  planarWirtingerDeriv_of_hasDerivAt (P.hasDerivAt z)
/-- Antiholomorphic Wirtinger derivative of complex polynomial evaluation `P.eval` at `z`. -/
@[local simp] private theorem planarWirtingerDerivBar_poly_eval (P : ℂ[X]) (z : ℂ) :
    planarWirtingerDerivBar P.eval z = 0 :=
  planarWirtingerDerivBar_of_hasDerivAt (P.hasDerivAt z)

end HarmonicDecomp

section PolyHarmonicPair

/-- Predicate stating that `(h, g)` is a polynomial harmonic pair over `ℂ`: both `h` and `g` have
degree at least `2`. -/
def IsPolyHarmonicPair (h g : ℂ[X]) : Prop := 2 ≤ h.natDegree ∧ 2 ≤ g.natDegree
/-- Definitional unfolding of `IsPolyHarmonicPair`. -/
lemma isPolyHarmonicPair_def (h g : ℂ[X]) :
    IsPolyHarmonicPair h g = (2 ≤ h.natDegree ∧ 2 ≤ g.natDegree) := by
  rfl
/-- Characterization of `IsPolyHarmonicPair`. -/
@[simp, grind =] lemma isPolyHarmonicPair_iff {h g : ℂ[X]} :
    IsPolyHarmonicPair h g ↔ 2 ≤ h.natDegree ∧ 2 ≤ g.natDegree := by
  rfl

/-- Left degree bound `2 ≤ h.natDegree` of a polynomial harmonic pair. -/
lemma IsPolyHarmonicPair.two_le_natDegree_left {h g : ℂ[X]} (hp : IsPolyHarmonicPair h g) :
    2 ≤ h.natDegree := hp.1
/-- Right degree bound `2 ≤ g.natDegree` of a polynomial harmonic pair. -/
lemma IsPolyHarmonicPair.two_le_natDegree_right {h g : ℂ[X]} (hp : IsPolyHarmonicPair h g) :
    2 ≤ g.natDegree := hp.2

/-- Nonvanishing guard on the analytic part `h` of a polynomial harmonic pair. -/
lemma IsPolyHarmonicPair.left_ne_zero {h g : ℂ[X]} (hp : IsPolyHarmonicPair h g) : h ≠ 0 := by
  intro hh0; have hdeg := hp.1; rw [hh0, natDegree_zero] at hdeg; omega

/-- Nonvanishing guard on the co-analytic part `g` of a polynomial harmonic pair. -/
lemma IsPolyHarmonicPair.right_ne_zero {h g : ℂ[X]} (hp : IsPolyHarmonicPair h g) : g ≠ 0 := by
  intro hg0; have hdeg := hp.2; rw [hg0, natDegree_zero] at hdeg; omega

/-- Symmetry of `IsPolyHarmonicPair`. -/
lemma IsPolyHarmonicPair.symm {h g : ℂ[X]} (hp : IsPolyHarmonicPair h g) :
    IsPolyHarmonicPair g h := ⟨hp.2, hp.1⟩

end PolyHarmonicPair

section PolyHarmonicEval

/-- Planar polynomial harmonic function $z \mapsto h(z) + \overline{g(z)}$ induced by
`h g : ℂ[X]`. -/
noncomputable def polyHarmonicEval (h g : ℂ[X]) : ℂ → ℂ := harmonicDecomp h.eval g.eval
/-- Function-level unfolding of `polyHarmonicEval`. -/
lemma polyHarmonicEval_def (h g : ℂ[X]) : polyHarmonicEval h g = harmonicDecomp h.eval g.eval := by
  rfl
/-- Pointwise evaluation of `polyHarmonicEval`. -/
@[simp, grind =] lemma polyHarmonicEval_apply (h g : ℂ[X]) (z : ℂ) :
    polyHarmonicEval h g z = h.eval z + conj (g.eval z) := by
  rfl

/-- Every polynomial harmonic mapping `polyHarmonicEval h g` is harmonic on the entire complex
plane `Set.univ`. -/
theorem harmonicOnNhd_polyHarmonicEval_univ (h g : ℂ[X]) :
    InnerProductSpace.HarmonicOnNhd (polyHarmonicEval h g) Set.univ := by
  rw [polyHarmonicEval_def]
  exact harmonicOnNhd_harmonicDecomp (AnalyticOnNhd.eval_polynomial h)
    (AnalyticOnNhd.eval_polynomial g)

/-- Holomorphic Wirtinger derivative of `polyHarmonicEval h g` equals `(h.derivative).eval z`. -/
@[simp, grind =] theorem planarWirtingerDeriv_polyHarmonicEval (h g : ℂ[X]) (z : ℂ) :
    planarWirtingerDeriv (polyHarmonicEval h g) z = h.derivative.eval z := by
  rw [polyHarmonicEval_def,
    planarWirtingerDeriv_harmonicDecomp h.differentiableAt g.differentiableAt, h.deriv]

/-- Antiholomorphic Wirtinger derivative of `polyHarmonicEval h g` equals
`conj (g.derivative.eval z)`. -/
@[simp, grind =] theorem planarWirtingerDerivBar_polyHarmonicEval (h g : ℂ[X]) (z : ℂ) :
    planarWirtingerDerivBar (polyHarmonicEval h g) z = conj (g.derivative.eval z) := by
  rw [polyHarmonicEval_def,
    planarWirtingerDerivBar_harmonicDecomp h.differentiableAt g.differentiableAt, g.deriv]

end PolyHarmonicEval

section RatHarmonicEval

/-- Affine rational harmonic evaluation
$z \mapsto \frac{p_1(z)}{q_1(z)} + \overline{\frac{p_2(z)}{q_2(z)}}$ for polynomial pairs
`(p₁, q₁)` and `(p₂, q₂)` over `ℂ`. -/
noncomputable def ratHarmonicEval (p₁ q₁ p₂ q₂ : ℂ[X]) : ℂ → ℂ :=
  harmonicDecomp (fun z ↦ p₁.eval z / q₁.eval z) (fun z ↦ p₂.eval z / q₂.eval z)
/-- Function-level unfolding of `ratHarmonicEval`. -/
lemma ratHarmonicEval_def (p₁ q₁ p₂ q₂ : ℂ[X]) :
    ratHarmonicEval p₁ q₁ p₂ q₂ =
      harmonicDecomp (fun z ↦ p₁.eval z / q₁.eval z) (fun z ↦ p₂.eval z / q₂.eval z) := by
  rfl
/-- Pointwise evaluation of `ratHarmonicEval`. -/
@[simp, grind =] lemma ratHarmonicEval_apply (p₁ q₁ p₂ q₂ : ℂ[X]) (z : ℂ) :
    ratHarmonicEval p₁ q₁ p₂ q₂ z = p₁.eval z / q₁.eval z + conj (p₂.eval z / q₂.eval z) := by
  rfl

/-- On the pole-free open locus `{z : ℂ | q₁.eval z ≠ 0 ∧ q₂.eval z ≠ 0}`,
`ratHarmonicEval p₁ q₁ p₂ q₂` is harmonic on neighborhoods. -/
theorem harmonicOnNhd_ratHarmonicEval (p₁ q₁ p₂ q₂ : ℂ[X]) :
    InnerProductSpace.HarmonicOnNhd (ratHarmonicEval p₁ q₁ p₂ q₂)
      {z : ℂ | q₁.eval z ≠ 0 ∧ q₂.eval z ≠ 0} := by
  let U : Set ℂ := {z : ℂ | q₁.eval z ≠ 0 ∧ q₂.eval z ≠ 0}
  have han₁ : AnalyticOnNhd ℂ (fun z ↦ p₁.eval z / q₁.eval z) U :=
    ((AnalyticOnNhd.eval_polynomial p₁).mono (Set.subset_univ U)).div
      ((AnalyticOnNhd.eval_polynomial q₁).mono (Set.subset_univ U)) fun _ hz ↦ hz.1
  have han₂ : AnalyticOnNhd ℂ (fun z ↦ p₂.eval z / q₂.eval z) U :=
    ((AnalyticOnNhd.eval_polynomial p₂).mono (Set.subset_univ U)).div
      ((AnalyticOnNhd.eval_polynomial q₂).mono (Set.subset_univ U)) fun _ hz ↦ hz.2
  rw [ratHarmonicEval_def]
  exact harmonicOnNhd_harmonicDecomp han₁ han₂

/-- Holomorphic Wirtinger derivative of `ratHarmonicEval p₁ q₁ p₂ q₂` away from poles of `q₁` and
`q₂`. -/
theorem planarWirtingerDeriv_ratHarmonicEval (p₁ q₁ p₂ q₂ : ℂ[X]) {z : ℂ}
    (hq₁ : q₁.eval z ≠ 0) (hq₂ : q₂.eval z ≠ 0) :
    planarWirtingerDeriv (ratHarmonicEval p₁ q₁ p₂ q₂) z =
      (p₁.derivative.eval z * q₁.eval z - p₁.eval z * q₁.derivative.eval z) /
        (q₁.eval z) ^ 2 := by
  have hd₁ : HasDerivAt (fun w ↦ p₁.eval w / q₁.eval w)
      ((p₁.derivative.eval z * q₁.eval z - p₁.eval z * q₁.derivative.eval z) /
        (q₁.eval z) ^ 2) z := (p₁.hasDerivAt z).div (q₁.hasDerivAt z) hq₁
  have hd₂ : HasDerivAt (fun w ↦ p₂.eval w / q₂.eval w)
      ((p₂.derivative.eval z * q₂.eval z - p₂.eval z * q₂.derivative.eval z) /
        (q₂.eval z) ^ 2) z := (p₂.hasDerivAt z).div (q₂.hasDerivAt z) hq₂
  rw [ratHarmonicEval_def,
    planarWirtingerDeriv_harmonicDecomp hd₁.differentiableAt hd₂.differentiableAt,
    hd₁.deriv]

/-- Antiholomorphic Wirtinger derivative of `ratHarmonicEval p₁ q₁ p₂ q₂` away from poles of `q₁`
and `q₂`. -/
theorem planarWirtingerDerivBar_ratHarmonicEval (p₁ q₁ p₂ q₂ : ℂ[X]) {z : ℂ}
    (hq₁ : q₁.eval z ≠ 0) (hq₂ : q₂.eval z ≠ 0) :
    planarWirtingerDerivBar (ratHarmonicEval p₁ q₁ p₂ q₂) z =
      conj ((p₂.derivative.eval z * q₂.eval z - p₂.eval z * q₂.derivative.eval z) /
        (q₂.eval z) ^ 2) := by
  have hd₁ : HasDerivAt (fun w ↦ p₁.eval w / q₁.eval w)
      ((p₁.derivative.eval z * q₁.eval z - p₁.eval z * q₁.derivative.eval z) /
        (q₁.eval z) ^ 2) z := (p₁.hasDerivAt z).div (q₁.hasDerivAt z) hq₁
  have hd₂ : HasDerivAt (fun w ↦ p₂.eval w / q₂.eval w)
      ((p₂.derivative.eval z * q₂.eval z - p₂.eval z * q₂.derivative.eval z) /
        (q₂.eval z) ^ 2) z := (p₂.hasDerivAt z).div (q₂.hasDerivAt z) hq₂
  rw [ratHarmonicEval_def,
    planarWirtingerDerivBar_harmonicDecomp hd₁.differentiableAt hd₂.differentiableAt,
    hd₂.deriv]

end RatHarmonicEval

/-! ### 2. Finite & Induced $\mathfrak{h}$-Fixed Points and Multipliers -/

section FiniteAndInducedHFixedPoints

/-- A pair `(μ, ω) ∈ ℂ × ℂ` is a finite $\mathfrak{h}$-fixed pair for `(h, g)` if
$\mu + \overline{\omega} = h(\mu) + \overline{g(\omega)}$. -/
def IsFiniteHFixedPair (h g : ℂ → ℂ) (μ ω : ℂ) : Prop := μ + conj ω = h μ + conj (g ω)
/-- Definitional unfolding of `IsFiniteHFixedPair`. -/
lemma isFiniteHFixedPair_def (h g : ℂ → ℂ) (μ ω : ℂ) :
    IsFiniteHFixedPair h g μ ω = (μ + conj ω = h μ + conj (g ω)) := by
  rfl
/-- Characterization of `IsFiniteHFixedPair`. -/
@[simp, grind =] lemma isFiniteHFixedPair_iff {h g : ℂ → ℂ} {μ ω : ℂ} :
    IsFiniteHFixedPair h g μ ω ↔ μ + conj ω = h μ + conj (g ω) := by
  rfl

/-- Zero-sum characterization of `IsFiniteHFixedPair`:
$\mu + \overline{\omega} = h(\mu) + \overline{g(\omega)}$ holds if and only if
$(\mu - h(\mu)) + \overline{\omega - g(\omega)} = 0$. -/
theorem isFiniteHFixedPair_iff_sub_add_conj_sub_eq_zero {h g : ℂ → ℂ} {μ ω : ℂ} :
    IsFiniteHFixedPair h g μ ω ↔ (μ - h μ) + conj (ω - g ω) = 0 := by
  rw [isFiniteHFixedPair_iff, map_sub]; constructor <;> intro h0 <;> linear_combination h0

/-- Diagonal specialization: `(z, z)` is a finite $\mathfrak{h}$-fixed pair for `(h, g)` iff
`harmonicDecomp h g z = z + conj z`. -/
theorem isFiniteHFixedPair_diag_iff {h g : ℂ → ℂ} {z : ℂ} :
    IsFiniteHFixedPair h g z z ↔ harmonicDecomp h g z = z + conj z := by
  rw [isFiniteHFixedPair_iff, harmonicDecomp_apply, eq_comm]

/-- A point `ζ ∈ ℂ` is a finite $\mathfrak{h}$-fixed point for `(h, g)` if there exist `μ, ω ∈ ℂ`
such that $\zeta = \mu + \overline{\omega}$ and `IsFiniteHFixedPair h g μ ω`. -/
def IsFiniteHFixedPt (h g : ℂ → ℂ) (ζ : ℂ) : Prop :=
  ∃ μ ω : ℂ, ζ = μ + conj ω ∧ IsFiniteHFixedPair h g μ ω
/-- Definitional unfolding of `IsFiniteHFixedPt`. -/
lemma isFiniteHFixedPt_def (h g : ℂ → ℂ) (ζ : ℂ) :
    IsFiniteHFixedPt h g ζ = (∃ μ ω : ℂ, ζ = μ + conj ω ∧ IsFiniteHFixedPair h g μ ω) := by
  rfl
/-- Characterization of `IsFiniteHFixedPt`. -/
@[simp, grind =] lemma isFiniteHFixedPt_iff {h g : ℂ → ℂ} {ζ : ℂ} :
    IsFiniteHFixedPt h g ζ ↔ ∃ μ ω : ℂ, ζ = μ + conj ω ∧ IsFiniteHFixedPair h g μ ω := by
  rfl

/-- Every finite $\mathfrak{h}$-fixed pair `(μ, ω)` yields the finite $\mathfrak{h}$-fixed point
`μ + conj ω`. -/
lemma IsFiniteHFixedPair.isFiniteHFixedPt {h g : ℂ → ℂ} {μ ω : ℂ}
    (hp : IsFiniteHFixedPair h g μ ω) : IsFiniteHFixedPt h g (μ + conj ω) :=
  ⟨μ, ω, rfl, hp⟩

/-- A pair `(μ, ω) ∈ ℂ × ℂ` is an induced $\mathfrak{h}$-fixed pair for `(h, g)` if `h μ = μ` and
`g ω = ω`. -/
def IsInducedHFixedPair (h g : ℂ → ℂ) (μ ω : ℂ) : Prop :=
  Function.IsFixedPt h μ ∧ Function.IsFixedPt g ω
/-- Definitional unfolding of `IsInducedHFixedPair`. -/
lemma isInducedHFixedPair_def (h g : ℂ → ℂ) (μ ω : ℂ) :
    IsInducedHFixedPair h g μ ω = (Function.IsFixedPt h μ ∧ Function.IsFixedPt g ω) := by
  rfl
/-- Characterization of `IsInducedHFixedPair`. -/
@[simp, grind =] lemma isInducedHFixedPair_iff {h g : ℂ → ℂ} {μ ω : ℂ} :
    IsInducedHFixedPair h g μ ω ↔ Function.IsFixedPt h μ ∧ Function.IsFixedPt g ω := by
  rfl

/-- Left fixed-point projection of `IsInducedHFixedPair`. -/
lemma IsInducedHFixedPair.isFixedPt_left {h g : ℂ → ℂ} {μ ω : ℂ}
    (hp : IsInducedHFixedPair h g μ ω) : Function.IsFixedPt h μ := hp.1
/-- Right fixed-point projection of `IsInducedHFixedPair`. -/
lemma IsInducedHFixedPair.isFixedPt_right {h g : ℂ → ℂ} {μ ω : ℂ}
    (hp : IsInducedHFixedPair h g μ ω) : Function.IsFixedPt g ω := hp.2

/-- A point `ζ ∈ ℂ` is an induced $\mathfrak{h}$-fixed point for `(h, g)` if $\zeta = \mu +
\overline{\omega}$ for fixed points `μ` of `h` and `ω` of `g`. -/
def IsInducedHFixedPt (h g : ℂ → ℂ) (ζ : ℂ) : Prop :=
  ∃ μ ω : ℂ, ζ = μ + conj ω ∧ IsInducedHFixedPair h g μ ω
/-- Definitional unfolding of `IsInducedHFixedPt`. -/
lemma isInducedHFixedPt_def (h g : ℂ → ℂ) (ζ : ℂ) :
    IsInducedHFixedPt h g ζ = (∃ μ ω : ℂ, ζ = μ + conj ω ∧ IsInducedHFixedPair h g μ ω) := by
  rfl
/-- Characterization of `IsInducedHFixedPt`. -/
@[simp, grind =] lemma isInducedHFixedPt_iff {h g : ℂ → ℂ} {ζ : ℂ} :
    IsInducedHFixedPt h g ζ ↔ ∃ μ ω : ℂ, ζ = μ + conj ω ∧ IsInducedHFixedPair h g μ ω := by
  rfl

/-- Every induced $\mathfrak{h}$-fixed pair `(μ, ω)` yields the induced $\mathfrak{h}$-fixed point
`μ + conj ω`. -/
lemma IsInducedHFixedPair.isInducedHFixedPt {h g : ℂ → ℂ} {μ ω : ℂ}
    (hp : IsInducedHFixedPair h g μ ω) : IsInducedHFixedPt h g (μ + conj ω) :=
  ⟨μ, ω, rfl, hp⟩

/-- Every induced $\mathfrak{h}$-fixed pair is a finite $\mathfrak{h}$-fixed pair. -/
theorem IsInducedHFixedPair.isFiniteHFixedPair {h g : ℂ → ℂ} {μ ω : ℂ}
    (hp : IsInducedHFixedPair h g μ ω) : IsFiniteHFixedPair h g μ ω := by
  rw [isFiniteHFixedPair_iff, hp.1.eq, hp.2.eq]

/-- Every induced $\mathfrak{h}$-fixed point is a finite $\mathfrak{h}$-fixed point. -/
theorem IsInducedHFixedPt.isFiniteHFixedPt {h g : ℂ → ℂ} {ζ : ℂ}
    (hζ : IsInducedHFixedPt h g ζ) : IsFiniteHFixedPt h g ζ := by
  rcases hζ with ⟨μ, ω, rfl, hp⟩; exact ⟨μ, ω, rfl, hp.isFiniteHFixedPair⟩

/-- If `g 0 = 0`, then every fixed point `μ` of `h` is an induced $\mathfrak{h}$-fixed point of
`(h, g)`. -/
theorem isInducedHFixedPt_of_isFixedPt_left_of_map_zero {h g : ℂ → ℂ} {μ : ℂ}
    (hg0 : g 0 = 0) (hμ : Function.IsFixedPt h μ) : IsInducedHFixedPt h g μ :=
  ⟨μ, 0, by simp, hμ, hg0⟩

/-- If `h 0 = 0`, then for every fixed point `ω` of `g`, its conjugate `conj ω` is an induced
$\mathfrak{h}$-fixed point of `(h, g)`. -/
theorem isInducedHFixedPt_conj_of_isFixedPt_right_of_map_zero {h g : ℂ → ℂ} {ω : ℂ}
    (hh0 : h 0 = 0) (hω : Function.IsFixedPt g ω) : IsInducedHFixedPt h g (conj ω) :=
  ⟨0, ω, by simp, hh0, hω⟩

/-- If `h 0 = 0` and `g 0 = 0`, then `0` is an induced $\mathfrak{h}$-fixed point of `(h, g)`. -/
theorem isInducedHFixedPt_zero_of_map_zero {h g : ℂ → ℂ}
    (hh0 : h 0 = 0) (hg0 : g 0 = 0) : IsInducedHFixedPt h g 0 :=
  ⟨0, 0, by simp, hh0, hg0⟩

/-- Strictness witness on a genuine quadratic polynomial harmonic pair: `(X^2 + 1, X^2 - 1)` admits
`0` as a finite $\mathfrak{h}$-fixed point (via `μ = 0, ω = 0`) that is not an induced
$\mathfrak{h}$-fixed point. -/
theorem exists_isFiniteHFixedPt_and_not_isInducedHFixedPt :
    ∃ h g : ℂ[X], IsPolyHarmonicPair h g ∧
      IsFiniteHFixedPt h.eval g.eval 0 ∧ ¬ IsInducedHFixedPt h.eval g.eval 0 := by
  refine ⟨X ^ 2 + 1, X ^ 2 - 1, ?_, ⟨0, 0, by simp, by simp⟩, ?_⟩
  · rw [isPolyHarmonicPair_iff]
    have hd₁ : (X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
    have hd₂ : (X ^ 2 - 1 : ℂ[X]).natDegree = 2 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
    omega
  · rintro ⟨μ, ω, hζ, hμ, hω⟩
    simp only [Function.IsFixedPt, eval_add, eval_sub, eval_pow, eval_X, eval_one] at hμ hω
    have hω_im : ω.im = 0 := by
      have hsq := congrArg Complex.im hω
      simp only [Complex.sub_im, sq, Complex.mul_im, Complex.one_im] at hsq
      have hre : 2 * ω.re - 1 ≠ 0 := fun hre0 ↦ by
        have hre_eq : ω.re = 1 / 2 := by linarith
        have hre_part := congrArg Complex.re hω
        simp only [Complex.sub_re, sq, Complex.mul_re, Complex.one_re, hre_eq] at hre_part
        nlinarith [sq_nonneg ω.im]
      exact (mul_eq_zero.mp (show (2 * ω.re - 1) * ω.im = 0 by linarith)).resolve_left hre
    have hμ_im : μ.im = 0 := by
      have him := congrArg Complex.im hζ
      simp only [Complex.zero_im, Complex.add_im, Complex.conj_im, hω_im, neg_zero, add_zero] at him
      exact him.symm
    have hμ_re := congrArg Complex.re hμ
    simp only [Complex.add_re, sq, Complex.mul_re, Complex.one_re, hμ_im, mul_zero,
      sub_zero] at hμ_re
    nlinarith [sq_nonneg (μ.re - 1 / 2)]

end FiniteAndInducedHFixedPoints

section HarmonicMultipliers

/-- Analytic (left) multiplier $\lambda = \partial_z h(\mu)$ of $f = h + \overline{g}$ at $\mu$. -/
noncomputable def hMultiplierLeft (h : ℂ → ℂ) (μ : ℂ) : ℂ := planarWirtingerDeriv h μ
/-- Function-level unfolding of `hMultiplierLeft`. -/
lemma hMultiplierLeft_def (h : ℂ → ℂ) : hMultiplierLeft h = planarWirtingerDeriv h := by
  rfl
/-- Pointwise evaluation of `hMultiplierLeft`. -/
@[simp, grind =] lemma hMultiplierLeft_apply (h : ℂ → ℂ) (μ : ℂ) :
    hMultiplierLeft h μ = planarWirtingerDeriv h μ := by
  rfl

/-- At a complex-differentiable point `μ`, `hMultiplierLeft h μ = deriv h μ`. -/
theorem hMultiplierLeft_of_differentiableAt {h : ℂ → ℂ} {μ : ℂ}
    (hh : DifferentiableAt ℂ h μ) : hMultiplierLeft h μ = deriv h μ :=
  planarWirtingerDeriv_of_differentiableAt hh

/-- If `HasDerivAt h f' μ`, then `hMultiplierLeft h μ = f'`. -/
theorem hMultiplierLeft_of_hasDerivAt {h : ℂ → ℂ} {f' μ : ℂ}
    (hh : HasDerivAt h f' μ) : hMultiplierLeft h μ = f' :=
  planarWirtingerDeriv_of_hasDerivAt hh

/-- At a complex-differentiable point `μ`, `hMultiplierLeft h μ` agrees with
`Dynamics.fixedPtMultiplier h μ`. -/
theorem hMultiplierLeft_eq_fixedPtMultiplier {h : ℂ → ℂ} {μ : ℂ}
    (hh : DifferentiableAt ℂ h μ) : hMultiplierLeft h μ = fixedPtMultiplier h μ := by
  rw [hMultiplierLeft_of_differentiableAt hh, fixedPtMultiplier_apply]

/-- For a complex polynomial `P`, `hMultiplierLeft P.eval μ = P.derivative.eval μ`. -/
theorem hMultiplierLeft_poly_eval (P : ℂ[X]) (μ : ℂ) :
    hMultiplierLeft P.eval μ = P.derivative.eval μ :=
  hMultiplierLeft_of_hasDerivAt (P.hasDerivAt μ)

/-- Co-analytic (right) multiplier $\theta = \partial_z g(\omega)$ of $f = h + \overline{g}$ at
$\omega$. -/
noncomputable def hMultiplierRight (g : ℂ → ℂ) (ω : ℂ) : ℂ := planarWirtingerDeriv g ω
/-- Function-level unfolding of `hMultiplierRight`. -/
lemma hMultiplierRight_def (g : ℂ → ℂ) : hMultiplierRight g = planarWirtingerDeriv g := by
  rfl
/-- Pointwise evaluation of `hMultiplierRight`. -/
@[simp, grind =] lemma hMultiplierRight_apply (g : ℂ → ℂ) (ω : ℂ) :
    hMultiplierRight g ω = planarWirtingerDeriv g ω := by
  rfl
/-- At a complex-differentiable point `ω`, `hMultiplierRight g ω = deriv g ω`. -/
theorem hMultiplierRight_of_differentiableAt {g : ℂ → ℂ} {ω : ℂ}
    (hg : DifferentiableAt ℂ g ω) : hMultiplierRight g ω = deriv g ω :=
  planarWirtingerDeriv_of_differentiableAt hg
/-- If `HasDerivAt g g' ω`, then `hMultiplierRight g ω = g'`. -/
theorem hMultiplierRight_of_hasDerivAt {g : ℂ → ℂ} {g' ω : ℂ}
    (hg : HasDerivAt g g' ω) : hMultiplierRight g ω = g' :=
  planarWirtingerDeriv_of_hasDerivAt hg
/-- At a complex-differentiable point `ω`, `hMultiplierRight g ω` agrees with
`Dynamics.fixedPtMultiplier g ω`. -/
theorem hMultiplierRight_eq_fixedPtMultiplier {g : ℂ → ℂ} {ω : ℂ}
    (hg : DifferentiableAt ℂ g ω) : hMultiplierRight g ω = fixedPtMultiplier g ω := by
  rw [hMultiplierRight_of_differentiableAt hg, fixedPtMultiplier_apply]
/-- For a complex polynomial `Q`, `hMultiplierRight Q.eval ω = Q.derivative.eval ω`. -/
theorem hMultiplierRight_poly_eval (Q : ℂ[X]) (ω : ℂ) :
    hMultiplierRight Q.eval ω = Q.derivative.eval ω :=
  hMultiplierRight_of_hasDerivAt (Q.hasDerivAt ω)

/-- Holomorphic Wirtinger derivative of `harmonicDecomp h g` expressed via
`hMultiplierLeft`. -/
theorem planarWirtingerDeriv_harmonicDecomp_eq_hMultiplierLeft {h g : ℂ → ℂ} {μ : ℂ}
    (hh : DifferentiableAt ℂ h μ) (hg : DifferentiableAt ℂ g μ) :
    planarWirtingerDeriv (harmonicDecomp h g) μ = hMultiplierLeft h μ := by
  rw [planarWirtingerDeriv_harmonicDecomp hh hg, hMultiplierLeft_of_differentiableAt hh]

/-- Antiholomorphic Wirtinger derivative of `harmonicDecomp h g` expressed via
`conj (hMultiplierRight g ω)`. -/
theorem planarWirtingerDerivBar_harmonicDecomp_eq_conj_hMultiplierRight {h g : ℂ → ℂ} {ω : ℂ}
    (hh : DifferentiableAt ℂ h ω) (hg : DifferentiableAt ℂ g ω) :
    planarWirtingerDerivBar (harmonicDecomp h g) ω =
      conj (hMultiplierRight g ω) := by
  rw [planarWirtingerDerivBar_harmonicDecomp hh hg, hMultiplierRight_of_differentiableAt hg]

end HarmonicMultipliers

/-! ### 3. Infinite & Extended $\mathfrak{h}$-Fixed Points for Rational Harmonic Functions -/

section ExtendedHFixedPoints

/-- Extended $\mathfrak{h}$-fixed pair `(μ, ω) ∈ P1 ℂ × P1 ℂ` for a pair of complex rational maps
`h : RatMap d₁ ℂ` and `g : RatMap d₂ ℂ`, defined by `μ ∈ h.fixedPoints ∧ ω ∈ g.fixedPoints`. -/
def IsExtendedHFixedPair {d₁ d₂ : ℕ} (h : RatMap d₁ ℂ) (g : RatMap d₂ ℂ) (μ ω : P1 ℂ) : Prop :=
  μ ∈ h.fixedPoints ∧ ω ∈ g.fixedPoints
/-- Definitional unfolding of `IsExtendedHFixedPair`. -/
lemma isExtendedHFixedPair_def {d₁ d₂ : ℕ} (h : RatMap d₁ ℂ) (g : RatMap d₂ ℂ) (μ ω : P1 ℂ) :
    IsExtendedHFixedPair h g μ ω = (μ ∈ h.fixedPoints ∧ ω ∈ g.fixedPoints) := by
  rfl
/-- Characterization of `IsExtendedHFixedPair`. -/
@[simp, grind =] lemma isExtendedHFixedPair_iff {d₁ d₂ : ℕ} {h : RatMap d₁ ℂ} {g : RatMap d₂ ℂ}
    {μ ω : P1 ℂ} :
    IsExtendedHFixedPair h g μ ω ↔ μ ∈ h.fixedPoints ∧ ω ∈ g.fixedPoints := by
  rfl

/-- Infinite $\mathfrak{h}$-fixed point of type $\mu + \overline{\infty}$: `P1.finite μ` is fixed by
`h` and `P1.infty` is fixed by `g`. -/
def IsLeftFiniteRightInftyHFixed {d₁ d₂ : ℕ} (h : RatMap d₁ ℂ) (g : RatMap d₂ ℂ) (μ : ℂ) :
    Prop :=
  P1.finite μ ∈ h.fixedPoints ∧ P1.infty ∈ g.fixedPoints
/-- Definitional unfolding of `IsLeftFiniteRightInftyHFixed`. -/
lemma isLeftFiniteRightInftyHFixed_def {d₁ d₂ : ℕ} (h : RatMap d₁ ℂ) (g : RatMap d₂ ℂ) (μ : ℂ) :
    IsLeftFiniteRightInftyHFixed h g μ =
      (P1.finite μ ∈ h.fixedPoints ∧ P1.infty ∈ g.fixedPoints) := by
  rfl
/-- Characterization of `IsLeftFiniteRightInftyHFixed`. -/
@[simp, grind =] lemma isLeftFiniteRightInftyHFixed_iff {d₁ d₂ : ℕ} {h : RatMap d₁ ℂ}
    {g : RatMap d₂ ℂ} {μ : ℂ} :
    IsLeftFiniteRightInftyHFixed h g μ ↔
      P1.finite μ ∈ h.fixedPoints ∧ P1.infty ∈ g.fixedPoints := by
  rfl
/-- `IsLeftFiniteRightInftyHFixed h g μ` coincides with
`IsExtendedHFixedPair h g (P1.finite μ) P1.infty`. -/
lemma isLeftFiniteRightInftyHFixed_iff_isExtendedHFixedPair {d₁ d₂ : ℕ} (h : RatMap d₁ ℂ)
    (g : RatMap d₂ ℂ) (μ : ℂ) :
    IsLeftFiniteRightInftyHFixed h g μ ↔ IsExtendedHFixedPair h g (P1.finite μ) P1.infty := by
  rfl

/-- Infinite $\mathfrak{h}$-fixed point of type $\infty + \overline{\omega}$: `P1.infty` is fixed
by `h` and `P1.finite ω` is fixed by `g`. -/
def IsLeftInftyRightFiniteHFixed {d₁ d₂ : ℕ} (h : RatMap d₁ ℂ) (g : RatMap d₂ ℂ) (ω : ℂ) :
    Prop :=
  P1.infty ∈ h.fixedPoints ∧ P1.finite ω ∈ g.fixedPoints
/-- Definitional unfolding of `IsLeftInftyRightFiniteHFixed`. -/
lemma isLeftInftyRightFiniteHFixed_def {d₁ d₂ : ℕ} (h : RatMap d₁ ℂ) (g : RatMap d₂ ℂ) (ω : ℂ) :
    IsLeftInftyRightFiniteHFixed h g ω =
      (P1.infty ∈ h.fixedPoints ∧ P1.finite ω ∈ g.fixedPoints) := by
  rfl
/-- Characterization of `IsLeftInftyRightFiniteHFixed`. -/
@[simp, grind =] lemma isLeftInftyRightFiniteHFixed_iff {d₁ d₂ : ℕ} {h : RatMap d₁ ℂ}
    {g : RatMap d₂ ℂ} {ω : ℂ} :
    IsLeftInftyRightFiniteHFixed h g ω ↔
      P1.infty ∈ h.fixedPoints ∧ P1.finite ω ∈ g.fixedPoints := by
  rfl
/-- `IsLeftInftyRightFiniteHFixed h g ω` coincides with
`IsExtendedHFixedPair h g P1.infty (P1.finite ω)`. -/
lemma isLeftInftyRightFiniteHFixed_iff_isExtendedHFixedPair {d₁ d₂ : ℕ} (h : RatMap d₁ ℂ)
    (g : RatMap d₂ ℂ) (ω : ℂ) :
    IsLeftInftyRightFiniteHFixed h g ω ↔ IsExtendedHFixedPair h g P1.infty (P1.finite ω) := by
  rfl

/-- Infinite $\mathfrak{h}$-fixed point of type $\infty + \overline{\infty}$: `P1.infty` is fixed
by both `h` and `g`. -/
def IsBothInftyHFixed {d₁ d₂ : ℕ} (h : RatMap d₁ ℂ) (g : RatMap d₂ ℂ) : Prop :=
  P1.infty ∈ h.fixedPoints ∧ P1.infty ∈ g.fixedPoints
/-- Definitional unfolding of `IsBothInftyHFixed`. -/
lemma isBothInftyHFixed_def {d₁ d₂ : ℕ} (h : RatMap d₁ ℂ) (g : RatMap d₂ ℂ) :
    IsBothInftyHFixed h g = (P1.infty ∈ h.fixedPoints ∧ P1.infty ∈ g.fixedPoints) := by
  rfl
/-- Characterization of `IsBothInftyHFixed`. -/
@[simp, grind =] lemma isBothInftyHFixed_iff {d₁ d₂ : ℕ} {h : RatMap d₁ ℂ} {g : RatMap d₂ ℂ} :
    IsBothInftyHFixed h g ↔ P1.infty ∈ h.fixedPoints ∧ P1.infty ∈ g.fixedPoints := by
  rfl
/-- `IsBothInftyHFixed h g` coincides with `IsExtendedHFixedPair h g P1.infty P1.infty`. -/
lemma isBothInftyHFixed_iff_isExtendedHFixedPair {d₁ d₂ : ℕ} (h : RatMap d₁ ℂ) (g : RatMap d₂ ℂ) :
    IsBothInftyHFixed h g ↔ IsExtendedHFixedPair h g P1.infty P1.infty := by
  rfl

/-- Exhaustive four-way classification of `IsExtendedHFixedPair h g μ ω` into a finite affine
fixed-point pair `(P1.finite z₁, P1.finite z₂)` or one of the three infinite $\mathfrak{h}$-fixed
cases ($\mu + \overline{\infty}$, $\infty + \overline{\omega}$, $\infty + \overline{\infty}$). -/
theorem isExtendedHFixedPair_iff_cases {d₁ d₂ : ℕ} (h : RatMap d₁ ℂ) (g : RatMap d₂ ℂ)
    (μ ω : P1 ℂ) :
    IsExtendedHFixedPair h g μ ω ↔
      (∃ z₁ z₂ : ℂ, μ = P1.finite z₁ ∧ ω = P1.finite z₂ ∧
        P1.finite z₁ ∈ h.fixedPoints ∧ P1.finite z₂ ∈ g.fixedPoints) ∨
      (∃ z₁ : ℂ, μ = P1.finite z₁ ∧ ω = P1.infty ∧ IsLeftFiniteRightInftyHFixed h g z₁) ∨
      (∃ z₂ : ℂ, μ = P1.infty ∧ ω = P1.finite z₂ ∧ IsLeftInftyRightFiniteHFixed h g z₂) ∨
      (μ = P1.infty ∧ ω = P1.infty ∧ IsBothInftyHFixed h g) := by
  cases μ <;> cases ω <;> simp

/-- At any affine fixed point `P1.finite z ∈ (mkPair p q hpq).fixedPoints`, the affine quotient
`w ↦ p.eval w / q.eval w` fixes `z`. -/
theorem isFixedPt_div_of_finite_mem_fixedPoints {d : ℕ} {p q : ℂ[X]}
    {hpq : IsRationalMapPair d p q} {z : ℂ}
    (hz : P1.finite z ∈ (mkPair p q hpq).fixedPoints) :
    Function.IsFixedPt (fun w : ℂ ↦ p.eval w / q.eval w) z := by
  have hqz := eval_right_ne_zero_of_finite_mem_fixedPoints hz
  have hfp := (finite_mem_fixedPoints_mkPair_iff p q hpq z).mp hz
  rw [eval_fixedPtPoly, sub_eq_zero] at hfp
  change p.eval z / q.eval z = z
  rw [div_eq_iff hqz, hfp]

/-- Affine fixed points `(P1.finite μ, P1.finite ω)` of `(mkPair p₁ q₁ h₁, mkPair p₂ q₂ h₂)` form
an induced $\mathfrak{h}$-fixed pair for the affine rational maps `p₁ / q₁` and `p₂ / q₂`. -/
theorem isInducedHFixedPair_div_of_finite_mem_fixedPoints {d₁ d₂ : ℕ}
    {p₁ q₁ p₂ q₂ : ℂ[X]} {h₁ : IsRationalMapPair d₁ p₁ q₁}
    {h₂ : IsRationalMapPair d₂ p₂ q₂} {μ ω : ℂ}
    (hμ : P1.finite μ ∈ (mkPair p₁ q₁ h₁).fixedPoints)
    (hω : P1.finite ω ∈ (mkPair p₂ q₂ h₂).fixedPoints) :
    IsInducedHFixedPair (fun z ↦ p₁.eval z / q₁.eval z)
      (fun z ↦ p₂.eval z / q₂.eval z) μ ω :=
  ⟨isFixedPt_div_of_finite_mem_fixedPoints hμ, isFixedPt_div_of_finite_mem_fixedPoints hω⟩

/-- At an affine fixed point `P1.finite μ` of `mkPair p₁ q₁ h₁`, `hMultiplierLeft` of
`z ↦ p₁.eval z / q₁.eval z` coincides with `(mkPair p₁ q₁ h₁).projMultiplier (P1.finite μ)`. -/
theorem hMultiplierLeft_div_eq_projMultiplier {d₁ : ℕ} {p₁ q₁ : ℂ[X]}
    {h₁ : IsRationalMapPair d₁ p₁ q₁} {μ : ℂ}
    (hμ : P1.finite μ ∈ (mkPair p₁ q₁ h₁).fixedPoints) :
    hMultiplierLeft (fun z : ℂ ↦ p₁.eval z / q₁.eval z) μ =
      (mkPair p₁ q₁ h₁).projMultiplier (P1.finite μ) :=
  hMultiplierLeft_of_hasDerivAt (hasDerivAt_div_projMultiplier hμ)

/-- At an affine fixed point `P1.finite ω` of `mkPair p₂ q₂ h₂`, `hMultiplierRight` of
`z ↦ p₂.eval z / q₂.eval z` coincides with `(mkPair p₂ q₂ h₂).projMultiplier (P1.finite ω)`. -/
theorem hMultiplierRight_div_eq_projMultiplier {d₂ : ℕ} {p₂ q₂ : ℂ[X]}
    {h₂ : IsRationalMapPair d₂ p₂ q₂} {ω : ℂ}
    (hω : P1.finite ω ∈ (mkPair p₂ q₂ h₂).fixedPoints) :
    hMultiplierRight (fun z : ℂ ↦ p₂.eval z / q₂.eval z) ω =
      (mkPair p₂ q₂ h₂).projMultiplier (P1.finite ω) :=
  hMultiplierRight_of_hasDerivAt (hasDerivAt_div_projMultiplier hω)

end ExtendedHFixedPoints

end Papers.arxiv_2507_18414
end
