module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Adwan and Nicola Sottocornola,
   "A Characterization of a Subclass of Separate Ratio-Type Copulas", arXiv:2505.14058 (v1),
   https://arxiv.org/abs/2505.14058. Original paper copyright (c) 2025 Ziad Adwan and Nicola
   Sottocornola, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Copula.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Foundations and Sufficiency Theory for Separate Ratio-Type Copulas

This module formalizes the core definitions, differential characterization, parameter-rescaling
normalization, boundary maximum formula, and sufficient parameter-interval theorem for separate
ratio-type bivariate copulas
$$D_\theta(u, v) = \frac{u v}{1 - \theta f(u) g(v)}, \qquad (u, v) \in [0, 1]^2,$$
together with the auxiliary piecewise-linear cap family $h_M$ and derivative-bound function $H$
used in the converse theory.

## Main declarations

* `Papers.arxiv_2505_14058.ratioCopulaFun`, `Papers.arxiv_2505_14058.separateRatioFun`: general
  ratio-type and separate ratio-type copula candidate functions on `unitInterval × unitInterval`.
* `Papers.arxiv_2505_14058.derivWithin_Icc_zero_one_eq_deriv`,
  `Papers.arxiv_2505_14058.derivWithin_Icc_nonpos_of_antitoneOn`: boundary-safe derivative helpers
  on `Set.Icc (0 : ℝ) 1`.
* `Papers.arxiv_2505_14058.separateRatioG`, `Papers.arxiv_2505_14058.separateRatioAlphaMin`,
  `Papers.arxiv_2505_14058.separateRatioAlphaMax`,
  `Papers.arxiv_2505_14058.separateRatioAlphaMin_lt_zero`: auxiliary function
  $G = (f - u f')(g - v g') - 2 u v f' g'$, its extrema $\alpha_1, \alpha_2$ on $[0, 1]^2$, and
  unconditional strict negativity $\alpha_1 < 0$.
* `Papers.arxiv_2505_14058.unitSquareBoundary`,
  `Papers.arxiv_2505_14058.separateRatioBoundaryMax`,
  `Papers.arxiv_2505_14058.separateRatioBoundaryMax_eq_max`: boundary $\partial S$ of the unit
  square, the boundary maximum $\max_{\partial S} G$, and its explicit one-dimensional reduction
  $\max\{\max_I (f - u f'), \max_I (g - v g')\}$.
* `Papers.arxiv_2505_14058.piecewiseLinearCap`, `Papers.arxiv_2505_14058.separateRatioH`:
  shared definitions of $h_M(u)$ and $H(u, v) = f(u)(1 - v g'(v)) + g(v)(1 - u f'(u))$.
* `Papers.arxiv_2505_14058.separateRatioIneqLHS`,
  `Papers.arxiv_2505_14058.isCopula_of_mixed_hasDerivAt_nonneg`,
  `Papers.arxiv_2505_14058.hasDerivWithinAt_separateRatioFun_left`,
  `Papers.arxiv_2505_14058.hasDerivWithinAt_separateRatioFun_mixed`,
  `Papers.arxiv_2505_14058.isCopula_separateRatioFun_iff_ineq`,
  `Papers.arxiv_2505_14058.one_sub_mul_separateRatioG_le_ineqLHS`: smooth copula criterion,
  quotient-rule mixed partial formulas, equivalence between `IsCopula (separateRatioFun θ f g)` and
  nonnegativity of `separateRatioIneqLHS θ f g`, and comparison with $1 - \theta G$.
* `Papers.arxiv_2505_14058.separateRatioFun_rescale`,
  `Papers.arxiv_2505_14058.isCopula_separateRatioFun_rescale_iff`,
  `Papers.arxiv_2505_14058.normedGenerator_properties`: rescaling invariance showing
  $f(0) = g(0) = 1$ may be assumed without loss of generality.
* `Papers.arxiv_2505_14058.separateRatioFun_mem_Icc_of_le_one_sub_mul`,
  `Papers.arxiv_2505_14058.isCopula_separateRatioFun_of_mem_Icc`,
  `Papers.arxiv_2505_14058.Copula.separateRatio`,
  `Papers.arxiv_2505_14058.isCopula_separateRatioFun_of_mem_Icc_unnormalized`: sufficiency of
  $\theta \in [1/\alpha_1, 1/\alpha_2]$ under conditions A1, A2, A3 (normalized and unnormalized).

## Source correspondence

* Section 1 (`lines 187–231` of `2025.A_characterization....tex`):
  `\label{eq_C}` (`ProbabilityTheory.IsCopula`), `\label{eq_D}`
  (`Papers.arxiv_2505_14058.separateRatioFun`), `\label{eq_G}`
  (`Papers.arxiv_2505_14058.separateRatioG`), `\label{eq_alpha}`
  (`Papers.arxiv_2505_14058.separateRatioAlphaMin`,
  `Papers.arxiv_2505_14058.separateRatioAlphaMax`), and the unnormalized sufficiency result
  (`lines 220–231`, `Papers.arxiv_2505_14058.isCopula_separateRatioFun_of_mem_Icc_unnormalized`).
* Section 2 (`lines 253–282`): smooth copula criterion
  (`Papers.arxiv_2505_14058.isCopula_of_mixed_hasDerivAt_nonneg`), mixed-partial quotient formula
  (`line 276`, `Papers.arxiv_2505_14058.hasDerivWithinAt_separateRatioFun_mixed`), and
  `\label{ineq}` (`Papers.arxiv_2505_14058.separateRatioIneqLHS`,
  `Papers.arxiv_2505_14058.isCopula_separateRatioFun_iff_ineq`).
* Section 3 (`lines 292–373`): `\label{rem2}` (`Papers.arxiv_2505_14058.separateRatioFun_rescale`,
  `Papers.arxiv_2505_14058.isCopula_separateRatioFun_rescale_iff`,
  `Papers.arxiv_2505_14058.normedGenerator_properties`), `\label{eq_M1M2}`
  (`Papers.arxiv_2505_14058.separateRatioBoundaryMax_eq_max`), and `\label{th1}`
  (`Papers.arxiv_2505_14058.isCopula_separateRatioFun_of_mem_Icc`,
  `Papers.arxiv_2505_14058.Copula.separateRatio`).
* Shared definitions for Sections 4–6: `\label{eq_h}` (`lines 436–442`,
  `Papers.arxiv_2505_14058.piecewiseLinearCap`) and condition B4 (`line 648`,
  `Papers.arxiv_2505_14058.separateRatioH`).

## Formalization Notes

None in Sections 1–3. Note that in the proof of `\label{eq_M1M2}` (`lines 322–329`), the
intermediate boundary expressions write $\max_u G(u, 1) = -g'(1)$ and $G(1, v) = -f'(1)$ (whereas
for general non-concave generators $G(1, v) = -f'(1)(g(v) + v g'(v))$ need not be constant);
however, since $-g'(1)(f(u) + u f'(u)) \le -g'(1) f(u) \le -g'(1) \le N$ and symmetrically on
$u = 1$, the stated identity $\max_{\partial S} G = \max\{M, N\}$ holds unconditionally for all
antitone $C^1$ generators satisfying $f(0) = g(0) = 1$ and $f(1) = g(1) = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_14058

open Function Set Topology ProbabilityTheory

/-! ### Section 1: Ratio-Type Copula Candidates, Auxiliary Extrema, and Shared Definitions -/

/-- General **ratio-type copula candidate** $B_\theta(u, v) = \frac{u v}{1 - \theta \varphi(u, v)}$
on `unitInterval × unitInterval`. -/
def ratioCopulaFun (θ : ℝ) (φ : unitInterval → unitInterval → ℝ) (u v : unitInterval) : ℝ :=
  ((u : ℝ) * v) / (1 - θ * φ u v)

theorem ratioCopulaFun_def (θ : ℝ) (φ : unitInterval → unitInterval → ℝ) (u v : unitInterval) :
    ratioCopulaFun θ φ u v = ((u : ℝ) * v) / (1 - θ * φ u v) := (rfl)

@[simp, grind =]
theorem ratioCopulaFun_apply (θ : ℝ) (φ : unitInterval → unitInterval → ℝ) (u v : unitInterval) :
    ratioCopulaFun θ φ u v = ((u : ℝ) * v) / (1 - θ * φ u v) := (rfl)

/-- **Separate ratio-type copula candidate** $D_\theta(u, v) = \frac{u v}{1 - \theta f(u) g(v)}$ on
`unitInterval × unitInterval` generated by univariate functions `f g : ℝ → ℝ`. -/
def separateRatioFun (θ : ℝ) (f g : ℝ → ℝ) (u v : unitInterval) : ℝ :=
  ((u : ℝ) * v) / (1 - θ * f u * g v)

theorem separateRatioFun_def (θ : ℝ) (f g : ℝ → ℝ) (u v : unitInterval) :
    separateRatioFun θ f g u v = ((u : ℝ) * v) / (1 - θ * f u * g v) := (rfl)

@[simp, grind =]
theorem separateRatioFun_apply (θ : ℝ) (f g : ℝ → ℝ) (u v : unitInterval) :
    separateRatioFun θ f g u v = ((u : ℝ) * v) / (1 - θ * f u * g v) := (rfl)

/-- `separateRatioFun θ f g` is the specialization of `ratioCopulaFun θ` to the separable product
`(u, v) ↦ f u * g v`. -/
theorem separateRatioFun_eq_ratioCopulaFun (θ : ℝ) (f g : ℝ → ℝ) :
    separateRatioFun θ f g = ratioCopulaFun θ (fun u v ↦ f u * g v) := by
  ext u v; simp only [separateRatioFun_apply, ratioCopulaFun_apply, mul_assoc]

/-- Groundedness of `separateRatioFun θ f g` along the lower boundary `v = 0`. -/
@[grind =]
theorem separateRatioFun_zero_right (θ : ℝ) (f g : ℝ → ℝ) (u : unitInterval) :
    separateRatioFun θ f g u 0 = 0 := by simp

/-- Groundedness of `separateRatioFun θ f g` along the left boundary `u = 0`. -/
@[grind =]
theorem separateRatioFun_zero_left (θ : ℝ) (f g : ℝ → ℝ) (v : unitInterval) :
    separateRatioFun θ f g 0 v = 0 := by simp

/-- When `g 1 = 0`, `separateRatioFun θ f g` has uniform first marginal along `v = 1`. -/
theorem separateRatioFun_one_right (θ : ℝ) (f : ℝ → ℝ) {g : ℝ → ℝ} (hg1 : g 1 = 0)
    (u : unitInterval) : separateRatioFun θ f g u 1 = u := by simp [hg1]

/-- When `f 1 = 0`, `separateRatioFun θ f g` has uniform second marginal along `u = 1`. -/
theorem separateRatioFun_one_left (θ : ℝ) {f : ℝ → ℝ} (hf1 : f 1 = 0) (g : ℝ → ℝ)
    (v : unitInterval) : separateRatioFun θ f g 1 v = v := by simp [hf1]

@[simp]
theorem separateRatioFun_zero_param (f g : ℝ → ℝ) : separateRatioFun 0 f g = Copula.indep := by
  ext u v; simp

/-- At any point `x ∈ Set.Icc (0 : ℝ) 1` where `f` is differentiable in `ℝ`, the derivative within
`Set.Icc 0 1` coincides with the ambient derivative `deriv f x`. -/
theorem derivWithin_Icc_zero_one_eq_deriv {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin f (Set.Icc 0 1) x = deriv f x :=
  hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

/-- If `f` is antitone on `Set.Icc (0 : ℝ) 1`, its derivative within `Set.Icc 0 1` is nonpositive
at every point `x ∈ Set.Icc 0 1`. -/
theorem derivWithin_Icc_nonpos_of_antitoneOn {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin f (Set.Icc 0 1) x ≤ 0 := by
  by_cases hd : DifferentiableWithinAt ℝ f (Set.Icc 0 1) x
  · exact hd.hasDerivWithinAt.nonpos_of_antitoneOn
      (uniqueDiffWithinAt_iff_accPt.mp (uniqueDiffOn_Icc zero_lt_one x hx)) hf
  · simp [derivWithin_zero_of_not_differentiableWithinAt hd]

/-- Auxiliary function $G(u, v) = (f(u) - u f'(u))(g(v) - v g'(v)) - 2 u v f'(u) g'(v)$ on
`unitInterval × unitInterval`, using derivatives within `Set.Icc (0 : ℝ) 1`. -/
def separateRatioG (f g : ℝ → ℝ) (u v : unitInterval) : ℝ :=
  (f u - (u : ℝ) * derivWithin f (Set.Icc 0 1) u) *
      (g v - (v : ℝ) * derivWithin g (Set.Icc 0 1) v) -
    2 * (u : ℝ) * v * derivWithin f (Set.Icc 0 1) u * derivWithin g (Set.Icc 0 1) v

theorem separateRatioG_def (f g : ℝ → ℝ) (u v : unitInterval) :
    separateRatioG f g u v =
      (f u - (u : ℝ) * derivWithin f (Set.Icc 0 1) u) *
          (g v - (v : ℝ) * derivWithin g (Set.Icc 0 1) v) -
        2 * (u : ℝ) * v * derivWithin f (Set.Icc 0 1) u * derivWithin g (Set.Icc 0 1) v := (rfl)

@[simp, grind =]
theorem separateRatioG_apply (f g : ℝ → ℝ) (u v : unitInterval) :
    separateRatioG f g u v =
      (f u - (u : ℝ) * derivWithin f (Set.Icc 0 1) u) *
          (g v - (v : ℝ) * derivWithin g (Set.Icc 0 1) v) -
        2 * (u : ℝ) * v * derivWithin f (Set.Icc 0 1) u * derivWithin g (Set.Icc 0 1) v := (rfl)

/-- Symmetry of `separateRatioG` under simultaneous exchange of `(f, g)` and `(u, v)`. -/
theorem separateRatioG_swap (f g : ℝ → ℝ) (u v : unitInterval) :
    separateRatioG f g u v = separateRatioG g f v u := by
  simp only [separateRatioG_apply]; ring

/-- Evaluation of `separateRatioG f g` along the bottom edge `v = 0`. -/
theorem separateRatioG_zero_right (f g : ℝ → ℝ) (u : unitInterval) :
    separateRatioG f g u 0 = (f u - (u : ℝ) * derivWithin f (Set.Icc 0 1) u) * g 0 := by
  simp [separateRatioG_apply]

/-- Evaluation of `separateRatioG f g` along the left edge `u = 0`. -/
theorem separateRatioG_zero_left (f g : ℝ → ℝ) (v : unitInterval) :
    separateRatioG f g 0 v = f 0 * (g v - (v : ℝ) * derivWithin g (Set.Icc 0 1) v) := by
  simp [separateRatioG_apply]

/-- Evaluation of `separateRatioG f g` along the top edge `v = 1` when `g 1 = 0`. -/
theorem separateRatioG_one_right (f : ℝ → ℝ) {g : ℝ → ℝ} (hg1 : g 1 = 0) (u : unitInterval) :
    separateRatioG f g u 1 =
      -derivWithin g (Set.Icc 0 1) 1 * (f u + (u : ℝ) * derivWithin f (Set.Icc 0 1) u) := by
  simp only [separateRatioG_apply, Icc.coe_one, hg1]; ring

/-- Evaluation of `separateRatioG f g` along the right edge `u = 1` when `f 1 = 0`. -/
theorem separateRatioG_one_left {f : ℝ → ℝ} (hf1 : f 1 = 0) (g : ℝ → ℝ) (v : unitInterval) :
    separateRatioG f g 1 v =
      -derivWithin f (Set.Icc 0 1) 1 * (g v + (v : ℝ) * derivWithin g (Set.Icc 0 1) v) := by
  simp only [separateRatioG_apply, Icc.coe_one, hf1]; ring

/-- Value of `separateRatioG f g` at `(0, 0)` when `f 0 = 1` and `g 0 = 1`. -/
theorem separateRatioG_zero_zero {f g : ℝ → ℝ} (hf0 : f 0 = 1) (hg0 : g 0 = 1) :
    separateRatioG f g 0 0 = 1 := by simp [separateRatioG_apply, hf0, hg0]

/-- Value of `separateRatioG f g` at `(1, 1)` when `f 1 = 0` and `g 1 = 0`. -/
theorem separateRatioG_one_one {f g : ℝ → ℝ} (hf1 : f 1 = 0) (hg1 : g 1 = 0) :
    separateRatioG f g 1 1 = -derivWithin f (Set.Icc 0 1) 1 * derivWithin g (Set.Icc 0 1) 1 := by
  simp only [separateRatioG_apply, Icc.coe_one, hf1, hg1]; ring

/-- Minimum parameter $\alpha_1 = \inf_{(u, v) \in [0, 1]^2} G(u, v)$ of `separateRatioG f g`. -/
def separateRatioAlphaMin (f g : ℝ → ℝ) : ℝ :=
  sInf (Set.range (Function.uncurry (separateRatioG f g)))

theorem separateRatioAlphaMin_def (f g : ℝ → ℝ) :
    separateRatioAlphaMin f g = sInf (Set.range (Function.uncurry (separateRatioG f g))) := (rfl)

/-- Maximum parameter $\alpha_2 = \sup_{(u, v) \in [0, 1]^2} G(u, v)$ of `separateRatioG f g`. -/
def separateRatioAlphaMax (f g : ℝ → ℝ) : ℝ :=
  sSup (Set.range (Function.uncurry (separateRatioG f g)))

theorem separateRatioAlphaMax_def (f g : ℝ → ℝ) :
    separateRatioAlphaMax f g = sSup (Set.range (Function.uncurry (separateRatioG f g))) := (rfl)

private lemma continuous_on_unitInterval_of_continuousOn {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1)) : Continuous (fun u : unitInterval ↦ h u) :=
  hh.comp_continuous continuous_subtype_val fun u ↦ u.2

private lemma continuous_derivWithin_on_unitInterval {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Set.Icc 0 1)) :
    Continuous (fun u : unitInterval ↦ derivWithin h (Set.Icc 0 1) u) :=
  continuous_on_unitInterval_of_continuousOn
    (hh.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)

/-- Joint continuity of `Function.uncurry (separateRatioG f g)` on `unitInterval × unitInterval`
for $C^1$ generators on `[0, 1]`. -/
theorem continuous_uncurry_separateRatioG {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1)) :
    Continuous (Function.uncurry (separateRatioG f g)) := by
  have hfu := (continuous_on_unitInterval_of_continuousOn hf.continuousOn).comp
    (continuous_fst (Y := unitInterval))
  have hgv := (continuous_on_unitInterval_of_continuousOn hg.continuousOn).comp
    (continuous_snd (X := unitInterval))
  have hdf := (continuous_derivWithin_on_unitInterval hf).comp (continuous_fst (Y := unitInterval))
  have hdg := (continuous_derivWithin_on_unitInterval hg).comp (continuous_snd (X := unitInterval))
  have hu := continuous_subtype_val.comp (continuous_fst (X := unitInterval) (Y := unitInterval))
  have hv := continuous_subtype_val.comp (continuous_snd (X := unitInterval) (Y := unitInterval))
  have heq : Function.uncurry (separateRatioG f g) = fun p ↦
      (f p.1 - (p.1 : ℝ) * derivWithin f (Set.Icc 0 1) p.1) *
        (g p.2 - (p.2 : ℝ) * derivWithin g (Set.Icc 0 1) p.2) -
      2 * (p.1 : ℝ) * p.2 * derivWithin f (Set.Icc 0 1) p.1 *
        derivWithin g (Set.Icc 0 1) p.2 := by ext ⟨u, v⟩; rfl
  rw [heq]
  exact ((hfu.sub (hu.mul hdf)).mul (hgv.sub (hv.mul hdg))).sub
    ((((continuous_const.mul hu).mul hv).mul hdf).mul hdg)

private lemma isCompact_range_separateRatioG {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1)) :
    IsCompact (Set.range (Function.uncurry (separateRatioG f g))) :=
  isCompact_range (continuous_uncurry_separateRatioG hf hg)

/-- For $C^1$ generators on `[0, 1]`, `separateRatioAlphaMin f g` is attained at some point of
`unitInterval × unitInterval`. -/
theorem exists_eq_separateRatioAlphaMin {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1)) :
    ∃ u v : unitInterval, separateRatioG f g u v = separateRatioAlphaMin f g := by
  obtain ⟨⟨u, v⟩, hmem⟩ := (isCompact_range_separateRatioG hf hg).sInf_mem (Set.range_nonempty _)
  exact ⟨u, v, hmem⟩

/-- For $C^1$ generators on `[0, 1]`, `separateRatioAlphaMax f g` is attained at some point of
`unitInterval × unitInterval`. -/
theorem exists_eq_separateRatioAlphaMax {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1)) :
    ∃ u v : unitInterval, separateRatioG f g u v = separateRatioAlphaMax f g := by
  obtain ⟨⟨u, v⟩, hmem⟩ := (isCompact_range_separateRatioG hf hg).sSup_mem (Set.range_nonempty _)
  exact ⟨u, v, hmem⟩

/-- Pointwise lower bound `separateRatioAlphaMin f g ≤ separateRatioG f g u v` for $C^1$
generators on `[0, 1]`. -/
theorem separateRatioAlphaMin_le {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (u v : unitInterval) : separateRatioAlphaMin f g ≤ separateRatioG f g u v :=
  csInf_le (isCompact_range_separateRatioG hf hg).bddBelow ⟨(u, v), rfl⟩

/-- Pointwise upper bound `separateRatioG f g u v ≤ separateRatioAlphaMax f g` for $C^1$
generators on `[0, 1]`. -/
theorem le_separateRatioAlphaMax {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (u v : unitInterval) : separateRatioG f g u v ≤ separateRatioAlphaMax f g :=
  le_csSup (isCompact_range_separateRatioG hf hg).bddAbove ⟨(u, v), rfl⟩

/-- Universal lower-bound characterization of `separateRatioAlphaMin f g` for $C^1$ generators. -/
theorem le_separateRatioAlphaMin_iff {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1)) {c : ℝ} :
    c ≤ separateRatioAlphaMin f g ↔ ∀ u v : unitInterval, c ≤ separateRatioG f g u v := by
  rw [separateRatioAlphaMin_def, le_csInf_iff (isCompact_range_separateRatioG hf hg).bddBelow
    (Set.range_nonempty _)]
  exact ⟨fun h u v ↦ h _ ⟨(u, v), rfl⟩, by rintro h _ ⟨⟨u, v⟩, rfl⟩; exact h u v⟩

/-- Universal upper-bound characterization of `separateRatioAlphaMax f g` for $C^1$ generators. -/
theorem separateRatioAlphaMax_le_iff {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1)) {c : ℝ} :
    separateRatioAlphaMax f g ≤ c ↔ ∀ u v : unitInterval, separateRatioG f g u v ≤ c := by
  rw [separateRatioAlphaMax_def, csSup_le_iff (isCompact_range_separateRatioG hf hg).bddAbove
    (Set.range_nonempty _)]
  exact ⟨fun h u v ↦ h _ ⟨(u, v), rfl⟩, by rintro h _ ⟨⟨u, v⟩, rfl⟩; exact h u v⟩

/-- When `f 0 = 1` and `g 0 = 1` for $C^1$ generators on `[0, 1]`,
`1 ≤ separateRatioAlphaMax f g`. -/
theorem one_le_separateRatioAlphaMax {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) : 1 ≤ separateRatioAlphaMax f g := by
  simpa only [separateRatioG_zero_zero hf0 hg0] using le_separateRatioAlphaMax hf hg 0 0

private lemma exists_cubic_mvt_point {f : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hf1 : f 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1)) :
    ∃ u : unitInterval, 0 < f u ∧ 3 * f u < -(u : ℝ) * derivWithin f (Set.Icc 0 1) u := by
  have hhalf_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 3 * f x) (Set.Icc (1 / 2) 1) :=
    (continuous_pow 3).continuousOn.mul
      (hf_reg.continuousOn.mono (Set.Icc_subset_Icc (by norm_num) le_rfl))
  have hderiv : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ 3 * f t)
        (3 * x ^ 2 * f x + x ^ 3 * derivWithin f (Set.Icc 0 1) x) x := fun x hx ↦ by
    have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hdf_at : DifferentiableAt ℝ f x :=
      (hf_reg.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hx_oo.1 hx_oo.2)
    rw [derivWithin_Icc_zero_one_eq_deriv hdf_at (Set.Ioo_subset_Icc_self hx_oo)]
    exact (by simpa using hasDerivAt_pow 3 x : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x).fun_mul
      hdf_at.hasDerivAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ 3 * f t)
    (fun x ↦ 3 * x ^ 2 * f x + x ^ 3 * derivWithin f (Set.Icc 0 1) x) hhalf_lt hcont hderiv
  have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc.1], hc.2.le⟩
  have hfc_pos : 0 < f c := by
    simpa only [hf1] using hf_anti hc_Icc (Set.right_mem_Icc.mpr zero_le_one) hc.2
  have hfhalf_pos : 0 < f (1 / 2) := by
    simpa only [hf1] using hf_anti ⟨by norm_num, by norm_num⟩
      (Set.right_mem_Icc.mpr zero_le_one) hhalf_lt
  have hslope_eq : (1 ^ 3 * f 1 - (1 / 2 : ℝ) ^ 3 * f (1 / 2)) / (1 - 1 / 2) =
      -(1 / 4 : ℝ) * f (1 / 2) := by rw [hf1]; ring
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos (by linarith [hc.1])
  have hmul : c ^ 2 * (3 * f c + c * derivWithin f (Set.Icc 0 1) c) < c ^ 2 * 0 := by
    linarith [hslope, hslope_eq]
  exact ⟨⟨c, hc_Icc⟩, hfc_pos, by linarith [lt_of_mul_lt_mul_left hmul hc2_pos.le]⟩

/-- Unconditional strict negativity $\alpha_1 < 0$ for strictly decreasing $C^1$ generators on
`[0, 1]` vanishing at `1`. -/
theorem separateRatioAlphaMin_lt_zero {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1)) (hg_anti : StrictAntiOn g (Set.Icc 0 1)) :
    separateRatioAlphaMin f g < 0 := by
  obtain ⟨u₀, hfu₀, hbu₀⟩ := exists_cubic_mvt_point hf_reg hf1 hf_anti
  obtain ⟨v₀, hgv₀, hdv₀⟩ := exists_cubic_mvt_point hg_reg hg1 hg_anti
  refine (separateRatioAlphaMin_le hf_reg hg_reg u₀ v₀).trans_lt ?_
  set A := f u₀; set B := -(u₀ : ℝ) * derivWithin f (Set.Icc 0 1) u₀
  set C := g v₀; set D := -(v₀ : ℝ) * derivWithin g (Set.Icc 0 1) v₀
  have hG : separateRatioG f g u₀ v₀ = (A + B) * (C + D) - 2 * B * D := by
    simp only [separateRatioG_apply, A, B, C, D]; ring
  rw [hG]; nlinarith

/-- Boundary $\partial S = \{ (u, v) \in [0, 1]^2 : u \in \{0, 1\} \lor v \in \{0, 1\} \}$ of the
unit square `unitInterval × unitInterval`. -/
def unitSquareBoundary : Set (unitInterval × unitInterval) :=
  {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1}

@[simp, grind =]
theorem mem_unitSquareBoundary_iff {p : unitInterval × unitInterval} :
    p ∈ unitSquareBoundary ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 := Iff.rfl

/-- `unitSquareBoundary` agrees with the topological `frontier` of `[0, 1] × [0, 1]` in `ℝ × ℝ`. -/
theorem mem_unitSquareBoundary_iff_mem_frontier {p : unitInterval × unitInterval} :
    p ∈ unitSquareBoundary ↔
      ((p.1 : ℝ), (p.2 : ℝ)) ∈ frontier (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc zero_le_one]
  simp only [mem_unitSquareBoundary_iff, Set.mem_union, Set.mem_prod, Set.mem_insert_iff,
    Set.mem_singleton_iff, p.1.2, p.2.2, true_and, and_true]
  rw [Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  tauto

/-- `unitSquareBoundary` is compact in `unitInterval × unitInterval`. -/
theorem isCompact_unitSquareBoundary : IsCompact unitSquareBoundary := by
  refine IsClosed.isCompact ?_
  have heq : unitSquareBoundary =
      {p | p.1 = 0} ∪ ({p | p.1 = 1} ∪ ({p | p.2 = 0} ∪ {p | p.2 = 1})) := by
    ext p; simp [mem_unitSquareBoundary_iff]
  rw [heq]
  exact (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_snd continuous_const).union
        (isClosed_eq continuous_snd continuous_const)))

/-- `unitSquareBoundary` is nonempty (containing `(0, 0)`). -/
theorem unitSquareBoundary_nonempty : unitSquareBoundary.Nonempty := ⟨(0, 0), Or.inl rfl⟩

/-- Maximum $\max_{\partial S} G$ of `separateRatioG f g` over `unitSquareBoundary`. -/
def separateRatioBoundaryMax (f g : ℝ → ℝ) : ℝ :=
  sSup (Function.uncurry (separateRatioG f g) '' unitSquareBoundary)

theorem separateRatioBoundaryMax_def (f g : ℝ → ℝ) :
    separateRatioBoundaryMax f g =
      sSup (Function.uncurry (separateRatioG f g) '' unitSquareBoundary) := (rfl)

private lemma isCompact_image_boundary_separateRatioG {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1)) :
    IsCompact (Function.uncurry (separateRatioG f g) '' unitSquareBoundary) :=
  isCompact_unitSquareBoundary.image (continuous_uncurry_separateRatioG hf hg)

/-- For $C^1$ generators on `[0, 1]`, `separateRatioBoundaryMax f g` is attained on
`unitSquareBoundary`. -/
theorem exists_mem_unitSquareBoundary_eq_separateRatioBoundaryMax {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1)) :
    ∃ p ∈ unitSquareBoundary, separateRatioG f g p.1 p.2 = separateRatioBoundaryMax f g := by
  rcases (isCompact_image_boundary_separateRatioG hf hg).sSup_mem
    (unitSquareBoundary_nonempty.image _) with ⟨p, hp, hp_eq⟩
  exact ⟨p, hp, hp_eq⟩

/-- Pointwise bound `separateRatioG f g p.1 p.2 ≤ separateRatioBoundaryMax f g` on
`unitSquareBoundary`. -/
theorem le_separateRatioBoundaryMax {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    {p : unitInterval × unitInterval} (hp : p ∈ unitSquareBoundary) :
    separateRatioG f g p.1 p.2 ≤ separateRatioBoundaryMax f g :=
  le_csSup (isCompact_image_boundary_separateRatioG hf hg).bddAbove ⟨p, hp, rfl⟩

/-- Universal upper-bound characterization of `separateRatioBoundaryMax f g` on
`unitSquareBoundary`. -/
theorem separateRatioBoundaryMax_le_iff {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1)) {c : ℝ} :
    separateRatioBoundaryMax f g ≤ c ↔
      ∀ p ∈ unitSquareBoundary, separateRatioG f g p.1 p.2 ≤ c := by
  rw [separateRatioBoundaryMax_def, csSup_le_iff
    (isCompact_image_boundary_separateRatioG hf hg).bddAbove
    (unitSquareBoundary_nonempty.image _)]
  exact ⟨fun h p hp ↦ h _ ⟨p, hp, rfl⟩, by rintro h _ ⟨p, hp, rfl⟩; exact h p hp⟩

/-- The boundary maximum `separateRatioBoundaryMax f g` never exceeds the global maximum
`separateRatioAlphaMax f g`. -/
theorem separateRatioBoundaryMax_le_alphaMax {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1)) :
    separateRatioBoundaryMax f g ≤ separateRatioAlphaMax f g :=
  (separateRatioBoundaryMax_le_iff hf hg).mpr fun p _ ↦ le_separateRatioAlphaMax hf hg p.1 p.2

/-- Piecewise-linear concave cap $h_M(u) = 1$ for $u \le 1 - 1/M$ and $M(1 - u)$ for
$u > 1 - 1/M$. -/
def piecewiseLinearCap (M : ℝ) (u : ℝ) : ℝ :=
  if u ≤ 1 - 1 / M then 1 else M * (1 - u)

theorem piecewiseLinearCap_def (M : ℝ) (u : ℝ) :
    piecewiseLinearCap M u = if u ≤ 1 - 1 / M then 1 else M * (1 - u) := (rfl)

/-- Evaluation of `piecewiseLinearCap M u` on the flat plateau `u ≤ 1 - 1 / M`. -/
theorem piecewiseLinearCap_of_le {M u : ℝ} (hu : u ≤ 1 - 1 / M) :
    piecewiseLinearCap M u = 1 := by
  rw [piecewiseLinearCap_def, ite_eq_left_iff]; exact fun h ↦ absurd hu h

/-- Evaluation of `piecewiseLinearCap M u` on the affine ramp `1 - 1 / M < u`. -/
theorem piecewiseLinearCap_of_gt {M u : ℝ} (hu : 1 - 1 / M < u) :
    piecewiseLinearCap M u = M * (1 - u) := by
  rw [piecewiseLinearCap_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr hu)

/-- For `0 < M`, `piecewiseLinearCap M u = min 1 (M * (1 - u))`. -/
theorem piecewiseLinearCap_eq_min {M : ℝ} (hM : 0 < M) (u : ℝ) :
    piecewiseLinearCap M u = min 1 (M * (1 - u)) := by
  rw [piecewiseLinearCap_def]
  split_ifs with hu
  · symm; apply min_eq_left
    have h2 := mul_le_mul_of_nonneg_left (show 1 / M ≤ 1 - u by linarith) hM.le
    rwa [mul_one_div_cancel hM.ne'] at h2
  · symm; apply min_eq_right
    have h2 := mul_lt_mul_of_pos_left (show 1 - u < 1 / M by linarith) hM
    rw [mul_one_div_cancel hM.ne'] at h2; exact h2.le

/-- Auxiliary derivative-bound function
$H(u, v) = f(u)(1 - v g'(v)) + g(v)(1 - u f'(u))$ on `unitInterval × unitInterval`. -/
def separateRatioH (f g : ℝ → ℝ) (u v : unitInterval) : ℝ :=
  f u * (1 - (v : ℝ) * derivWithin g (Set.Icc 0 1) v) +
    g v * (1 - (u : ℝ) * derivWithin f (Set.Icc 0 1) u)

theorem separateRatioH_def (f g : ℝ → ℝ) (u v : unitInterval) :
    separateRatioH f g u v =
      f u * (1 - (v : ℝ) * derivWithin g (Set.Icc 0 1) v) +
        g v * (1 - (u : ℝ) * derivWithin f (Set.Icc 0 1) u) := (rfl)

@[simp, grind =]
theorem separateRatioH_apply (f g : ℝ → ℝ) (u v : unitInterval) :
    separateRatioH f g u v =
      f u * (1 - (v : ℝ) * derivWithin g (Set.Icc 0 1) v) +
        g v * (1 - (u : ℝ) * derivWithin f (Set.Icc 0 1) u) := (rfl)

/-! ### Section 2: Smooth Copula Criterion and Differential Characterization -/

/-- Numerator
$1 - \theta\bigl[(f(u) - u f'(u))(g(v) - v g'(v)) - 2 D_\theta(u, v) f'(u) g'(v)\bigr]$
of the mixed partial derivative of `separateRatioFun θ f g`. -/
def separateRatioIneqLHS (θ : ℝ) (f g : ℝ → ℝ) (u v : unitInterval) : ℝ :=
  1 - θ * ((f u - (u : ℝ) * derivWithin f (Set.Icc 0 1) u) *
      (g v - (v : ℝ) * derivWithin g (Set.Icc 0 1) v) -
    2 * separateRatioFun θ f g u v * derivWithin f (Set.Icc 0 1) u *
      derivWithin g (Set.Icc 0 1) v)

theorem separateRatioIneqLHS_def (θ : ℝ) (f g : ℝ → ℝ) (u v : unitInterval) :
    separateRatioIneqLHS θ f g u v =
      1 - θ * ((f u - (u : ℝ) * derivWithin f (Set.Icc 0 1) u) *
          (g v - (v : ℝ) * derivWithin g (Set.Icc 0 1) v) -
        2 * separateRatioFun θ f g u v * derivWithin f (Set.Icc 0 1) u *
          derivWithin g (Set.Icc 0 1) v) := (rfl)

@[simp, grind =]
theorem separateRatioIneqLHS_apply (θ : ℝ) (f g : ℝ → ℝ) (u v : unitInterval) :
    separateRatioIneqLHS θ f g u v =
      1 - θ * ((f u - (u : ℝ) * derivWithin f (Set.Icc 0 1) u) *
          (g v - (v : ℝ) * derivWithin g (Set.Icc 0 1) v) -
        2 * separateRatioFun θ f g u v * derivWithin f (Set.Icc 0 1) u *
          derivWithin g (Set.Icc 0 1) v) := (rfl)

/-- A grounded function `C : unitInterval → unitInterval → ℝ` with uniform marginals that is
continuous in its first coordinate on `[0, 1]`, admits a first partial derivative `C₁(u, v)` on
`u ∈ (0, 1)` continuous in `v ∈ [0, 1]`, and admits a nonnegative mixed partial derivative
`C₁₂(u, v) ≥ 0` on `(0, 1)²` is a bivariate copula (`IsCopula C`). -/
theorem isCopula_of_mixed_hasDerivAt_nonneg {C : unitInterval → unitInterval → ℝ}
    {C₁ C₁₂ : ℝ → ℝ → ℝ}
    (h0r : ∀ u, C u 0 = 0) (h0l : ∀ v, C 0 v = 0)
    (h1r : ∀ u, C u 1 = u) (h1l : ∀ v, C 1 v = v)
    (hcont_u : ∀ v : unitInterval,
      ContinuousOn (fun x : ℝ ↦ C (Set.projIcc 0 1 zero_le_one x) v) (Set.Icc 0 1))
    (hderiv_u : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ v : unitInterval,
      HasDerivAt (fun t : ℝ ↦ C (Set.projIcc 0 1 zero_le_one t) v) (C₁ x v) x)
    (hcont_v : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (C₁ x) (Set.Icc 0 1))
    (hderiv_v : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (C₁ x) (C₁₂ x y) y)
    (hnonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ C₁₂ x y) :
    IsCopula C := by
  rw [isCopula_iff]
  refine ⟨h0r, h0l, h1r, h1l, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  let φ : ℝ → ℝ := fun x ↦
    C (Set.projIcc 0 1 zero_le_one x) v₂ - C (Set.projIcc 0 1 zero_le_one x) v₁
  have hφ_cont : ContinuousOn φ (Set.Icc (u₁ : ℝ) u₂) :=
    ((hcont_u v₂).sub (hcont_u v₁)).mono (Set.Icc_subset_Icc u₁.2.1 u₂.2.2)
  have hφ_mono : MonotoneOn φ (Set.Icc (u₁ : ℝ) u₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hφ_cont
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt u₁.2.1 hx.1, lt_of_lt_of_le hx.2 u₂.2.2⟩
      exact ((hderiv_u x hx_oo v₂).fun_sub
        (hderiv_u x hx_oo v₁)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt u₁.2.1 hx.1, lt_of_lt_of_le hx.2 u₂.2.2⟩
      rw [((hderiv_u x hx_oo v₂).fun_sub (hderiv_u x hx_oo v₁)).deriv, sub_nonneg]
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont_v x hx_oo)
        (fun y hy ↦ ?_) (fun y hy ↦ ?_) v₁.2 v₂.2 hv
      · rw [interior_Icc] at hy
        exact (hderiv_v x hx_oo y hy).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hy; rw [(hderiv_v x hx_oo y hy).deriv]; exact hnonneg x hx_oo y hy
  have hu' : (u₁ : ℝ) ≤ u₂ := hu
  have hle : φ u₁ ≤ φ u₂ := hφ_mono (Set.left_mem_Icc.mpr hu') (Set.right_mem_Icc.mpr hu') hu'
  simp only [φ, projIcc_val] at hle; linarith

/-- First partial derivative of `(u, v) ↦ u v / (1 - θ f(u) g(v))` with respect to `u` within
`Set.Icc 0 1` when `1 - θ f(u) g(v) ≠ 0`. -/
theorem hasDerivWithinAt_separateRatioFun_left (θ : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hden : 1 - θ * f u * g v ≠ 0) :
    HasDerivWithinAt (fun x : ℝ ↦ (x * v) / (1 - θ * f x * g v))
      (v * (1 - θ * g v * (f u - u * derivWithin f (Set.Icc 0 1) u)) /
        (1 - θ * f u * g v) ^ 2)
      (Set.Icc 0 1) u := by
  have hdf := (hf.differentiableOn one_ne_zero u hu).hasDerivWithinAt
  have hnum : HasDerivWithinAt (fun x : ℝ ↦ x * v) (1 * v) (Set.Icc 0 1) u :=
    (hasDerivWithinAt_id u (Set.Icc 0 1)).mul_const v
  have hden_d : HasDerivWithinAt (fun x : ℝ ↦ 1 - θ * f x * g v)
      (0 - θ * derivWithin f (Set.Icc 0 1) u * g v) (Set.Icc 0 1) u :=
    (hasDerivWithinAt_const u (Set.Icc 0 1) (1 : ℝ)).fun_sub ((hdf.const_mul θ).mul_const (g v))
  convert hnum.fun_div hden_d hden using 1; ring

/-- Second mixed partial derivative: differentiating the `u`-partial expression
`v ↦ v * (1 - θ * g v * (f u - u * f'(u))) / (1 - θ * f u * g v) ^ 2` with respect to `v` within
`Set.Icc 0 1` yields `separateRatioIneqLHS θ f g ⟨u, hu⟩ ⟨v, hv⟩ / (1 - θ * f u * g v) ^ 2`. -/
theorem hasDerivWithinAt_separateRatioFun_mixed (θ : ℝ) {f g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1)) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hden : 1 - θ * f u * g v ≠ 0) :
    HasDerivWithinAt
      (fun y : ℝ ↦ y * (1 - θ * g y * (f u - u * derivWithin f (Set.Icc 0 1) u)) /
        (1 - θ * f u * g y) ^ 2)
      (separateRatioIneqLHS θ f g ⟨u, hu⟩ ⟨v, hv⟩ / (1 - θ * f u * g v) ^ 2)
      (Set.Icc 0 1) v := by
  set A := f u - u * derivWithin f (Set.Icc 0 1) u
  have hdg := (hg.differentiableOn one_ne_zero v hv).hasDerivWithinAt
  have hnum : HasDerivWithinAt (fun y : ℝ ↦ y * (1 - θ * g y * A))
      (1 * (1 - θ * g v * A) + v * (0 - θ * derivWithin g (Set.Icc 0 1) v * A))
      (Set.Icc 0 1) v :=
    (hasDerivWithinAt_id v (Set.Icc 0 1)).fun_mul
      ((hasDerivWithinAt_const v (Set.Icc 0 1) (1 : ℝ)).fun_sub ((hdg.const_mul θ).mul_const A))
  have hden2 : HasDerivWithinAt (fun y : ℝ ↦ (1 - θ * f u * g y) ^ 2)
      ((2 : ℕ) * (1 - θ * f u * g v) ^ (2 - 1) * (0 - θ * f u * derivWithin g (Set.Icc 0 1) v))
      (Set.Icc 0 1) v :=
    ((hasDerivWithinAt_const v (Set.Icc 0 1) (1 : ℝ)).fun_sub
      (hdg.const_mul (θ * f u))).fun_pow 2
  convert hnum.fun_div hden2 (pow_ne_zero 2 hden) using 1
  simp only [separateRatioIneqLHS_apply, separateRatioFun_apply, A]; field_simp [hden]; ring

private lemma generator_mem_Icc {f : ℝ → ℝ} (hf0 : f 0 = 1) (hf1 : f 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1)) (u : unitInterval) :
    0 ≤ f u ∧ f u ≤ 1 :=
  ⟨by rw [← hf1]; exact hf_anti.antitoneOn u.2 (Set.right_mem_Icc.mpr zero_le_one) u.2.2,
   by rw [← hf0]; exact hf_anti.antitoneOn (Set.left_mem_Icc.mpr zero_le_one) u.2 u.2.1⟩

private lemma denom_pos_of_le_one {θ : ℝ} {f g : ℝ → ℝ}
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1)) (hg_anti : StrictAntiOn g (Set.Icc 0 1))
    (hθ : θ ≤ 1) {u v : unitInterval} (hne : (u : ℝ) ≠ 0 ∨ (v : ℝ) ≠ 0) :
    0 < 1 - θ * f u * g v := by
  obtain ⟨hfu0, hfu1⟩ := generator_mem_Icc hf0 hf1 hf_anti u
  obtain ⟨hgv0, hgv1⟩ := generator_mem_Icc hg0 hg1 hg_anti v
  have hprod_lt : f u * g v < 1 := by
    rcases hne with hu | hv
    · have hfu_lt : f u < 1 := by
        rw [← hf0]; exact hf_anti (Set.left_mem_Icc.mpr zero_le_one) u.2
          (lt_of_le_of_ne u.2.1 (Ne.symm hu))
      nlinarith
    · have hgv_lt : g v < 1 := by
        rw [← hg0]; exact hg_anti (Set.left_mem_Icc.mpr zero_le_one) v.2
          (lt_of_le_of_ne v.2.1 (Ne.symm hv))
      nlinarith
  have hθprod := mul_le_mul_of_nonneg_right hθ (mul_nonneg hfu0 hgv0)
  linarith

private lemma hasDerivAt_of_within_Icc {F : ℝ → ℝ} {d x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h : HasDerivWithinAt F d (Set.Icc 0 1) x) :
    HasDerivAt F d x :=
  h.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

private lemma theta_le_one_of_isCopula {θ : ℝ} {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hC : IsCopula (separateRatioFun θ f g)) : θ ≤ 1 := by
  let C : Copula := Copula.ofIsCopula (separateRatioFun θ f g) hC
  by_contra! hθ_gt
  have hcont_diag : Continuous (fun u : unitInterval ↦ 1 - θ * f u * g u) :=
    continuous_const.sub ((continuous_const.mul
      (continuous_on_unitInterval_of_continuousOn hf_reg.continuousOn)).mul
      (continuous_on_unitInterval_of_continuousOn hg_reg.continuousOn))
  have h0_neg : (fun u : unitInterval ↦ 1 - θ * f u * g u) 0 < 0 := by
    simp only [Icc.coe_zero, hf0, hg0, mul_one]; linarith
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp
    (hcont_diag.continuousAt.eventually (gt_mem_nhds h0_neg))
  let t_val : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t_val := lt_min (half_pos hε_pos) (by norm_num)
  let u₀ : unitInterval := ⟨t_val, ht_pos.le, (min_le_right _ _).trans (by norm_num)⟩
  have hdist : dist u₀ (0 : unitInterval) < ε := by
    change dist t_val (0 : ℝ) < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  have hC_neg : C u₀ u₀ < 0 := by
    rw [Copula.ofIsCopula_apply, separateRatioFun_apply]
    exact div_neg_of_pos_of_neg (mul_pos ht_pos ht_pos) (hε hdist)
  linarith [C.nonneg u₀ u₀]

private lemma continuous_uncurry_separateRatioIneqLHS_of_isCopula {θ : ℝ} {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hC : IsCopula (separateRatioFun θ f g)) :
    Continuous (Function.uncurry (separateRatioIneqLHS θ f g)) := by
  let C : Copula := Copula.ofIsCopula (separateRatioFun θ f g) hC
  have hC_cont : Continuous (Function.uncurry (separateRatioFun θ f g)) := by
    have hC_eq : Function.uncurry (separateRatioFun θ f g) = Function.uncurry C := by
      ext ⟨u, v⟩; exact (Copula.ofIsCopula_apply _ hC u v).symm
    rw [hC_eq]; exact C.continuous_uncurry
  have hfu := (continuous_on_unitInterval_of_continuousOn hf_reg.continuousOn).comp
    (continuous_fst (Y := unitInterval))
  have hgv := (continuous_on_unitInterval_of_continuousOn hg_reg.continuousOn).comp
    (continuous_snd (X := unitInterval))
  have hdf := (continuous_derivWithin_on_unitInterval hf_reg).comp
    (continuous_fst (Y := unitInterval))
  have hdg := (continuous_derivWithin_on_unitInterval hg_reg).comp
    (continuous_snd (X := unitInterval))
  have hu := continuous_subtype_val.comp (continuous_fst (X := unitInterval) (Y := unitInterval))
  have hv := continuous_subtype_val.comp (continuous_snd (X := unitInterval) (Y := unitInterval))
  have heq : Function.uncurry (separateRatioIneqLHS θ f g) = fun p ↦
      1 - θ * ((f p.1 - (p.1 : ℝ) * derivWithin f (Set.Icc 0 1) p.1) *
        (g p.2 - (p.2 : ℝ) * derivWithin g (Set.Icc 0 1) p.2) -
        2 * Function.uncurry (separateRatioFun θ f g) p *
          derivWithin f (Set.Icc 0 1) p.1 * derivWithin g (Set.Icc 0 1) p.2) := by ext ⟨u, v⟩; rfl
  rw [heq]
  exact continuous_const.sub (continuous_const.mul
    (((hfu.sub (hu.mul hdf)).mul (hgv.sub (hv.mul hdg))).sub
      (((continuous_const.mul hC_cont).mul hdf).mul hdg)))

private lemma continuousOn_separateRatioSlice {θ : ℝ} {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1)) (hg_anti : StrictAntiOn g (Set.Icc 0 1))
    (hθ_le : θ ≤ 1) {v : unitInterval} (hv_ne : (v : ℝ) ≠ 0) :
    ContinuousOn (fun x : ℝ ↦ (x * (v : ℝ)) / (1 - θ * f x * g v)) (Set.Icc 0 1) :=
  (continuousOn_id.mul continuousOn_const).div
    (continuousOn_const.sub ((continuousOn_const.mul hf_reg.continuousOn).mul continuousOn_const))
    fun x hx ↦ (denom_pos_of_le_one hf0 hg0 hf1 hg1 hf_anti hg_anti hθ_le
      (u := ⟨x, hx⟩) (v := v) (Or.inr hv_ne)).ne'

private lemma continuousOn_partialU {θ : ℝ} {f g : ℝ → ℝ}
    (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1)) (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1)) (hg_anti : StrictAntiOn g (Set.Icc 0 1))
    (hθ_le : θ ≤ 1) {x : ℝ} (hx_oo : x ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fun y : ℝ ↦
      y * (1 - θ * g y * (f x - x * derivWithin f (Set.Icc 0 1) x)) / (1 - θ * f x * g y) ^ 2)
      (Set.Icc 0 1) :=
  (continuousOn_id.mul (continuousOn_const.sub
    ((continuousOn_const.mul hg_reg.continuousOn).mul continuousOn_const))).div
    ((continuousOn_const.sub (continuousOn_const.mul hg_reg.continuousOn)).pow 2)
    fun y hy ↦ pow_ne_zero 2 (denom_pos_of_le_one hf0 hg0 hf1 hg1 hf_anti hg_anti hθ_le
      (u := ⟨x, Set.Ioo_subset_Icc_self hx_oo⟩) (v := ⟨y, hy⟩) (Or.inl hx_oo.1.ne')).ne'

private lemma ineqLHS_nonneg_of_isCopula {θ : ℝ} {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1)) (hg_anti : StrictAntiOn g (Set.Icc 0 1))
    (hC : IsCopula (separateRatioFun θ f g)) (u v : unitInterval) :
    0 ≤ separateRatioIneqLHS θ f g u v := by
  let C : Copula := Copula.ofIsCopula (separateRatioFun θ f g) hC
  have hθ_le := theta_le_one_of_isCopula hf_reg hg_reg hf0 hg0 hC
  have hLHS_cont := continuous_uncurry_separateRatioIneqLHS_of_isCopula hf_reg hg_reg hC
  have h_int : ∀ (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1),
      0 ≤ separateRatioIneqLHS θ f g ⟨x, Set.Ioo_subset_Icc_self hx⟩
        ⟨y, Set.Ioo_subset_Icc_self hy⟩ := by
    intro x₀ hx₀ y₀ hy₀; by_contra! hneg
    let p₀ : unitInterval × unitInterval :=
      (⟨x₀, Set.Ioo_subset_Icc_self hx₀⟩, ⟨y₀, Set.Ioo_subset_Icc_self hy₀⟩)
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp
      ((hLHS_cont.continuousAt (x := p₀)).eventually
        (gt_mem_nhds (show Function.uncurry (separateRatioIneqLHS θ f g) p₀ < 0 from hneg)))
    let δ : ℝ := min (min (ε / 2) (x₀ / 2)) (min ((1 - x₀) / 2) (min (y₀ / 2) ((1 - y₀) / 2)))
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hε_pos) (half_pos hx₀.1))
      (lt_min (half_pos (sub_pos.mpr hx₀.2))
        (lt_min (half_pos hy₀.1) (half_pos (sub_pos.mpr hy₀.2))))
    have hδ_ε : δ < ε := (min_le_left _ _).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε_pos))
    have hδ_x0 : δ ≤ x₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_x1 : δ ≤ (1 - x₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_y0 : δ ≤ y₀ / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_y1 : δ ≤ (1 - y₀) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    let u₁ : unitInterval := ⟨x₀ - δ, by linarith [hx₀.1], by linarith [hx₀.2]⟩
    let u₂ : unitInterval := ⟨x₀ + δ, by linarith [hx₀.1], by linarith [hx₀.2]⟩
    let v₁ : unitInterval := ⟨y₀ - δ, by linarith [hy₀.1], by linarith [hy₀.2]⟩
    let v₂ : unitInterval := ⟨y₀ + δ, by linarith [hy₀.1], by linarith [hy₀.2]⟩
    have hu₁₂ : (u₁ : ℝ) < u₂ := by change x₀ - δ < x₀ + δ; linarith
    have hv₁₂ : (v₁ : ℝ) < v₂ := by change y₀ - δ < y₀ + δ; linarith
    have hv₁_pos : 0 < (v₁ : ℝ) := by change 0 < y₀ - δ; linarith [hy₀.1]
    have hv₂_pos : 0 < (v₂ : ℝ) := by change 0 < y₀ + δ; linarith [hy₀.1]
    let F : ℝ → ℝ := fun x ↦
      (x * (v₂ : ℝ)) / (1 - θ * f x * g v₂) - (x * (v₁ : ℝ)) / (1 - θ * f x * g v₁)
    let G₁ : ℝ → ℝ → ℝ := fun x y ↦
      y * (1 - θ * g y * (f x - x * derivWithin f (Set.Icc 0 1) x)) / (1 - θ * f x * g y) ^ 2
    have hF_cont : ContinuousOn F (Set.Icc (u₁ : ℝ) u₂) :=
      ((continuousOn_separateRatioSlice hf_reg hf0 hg0 hf1 hg1 hf_anti hg_anti hθ_le
          hv₂_pos.ne').sub
        (continuousOn_separateRatioSlice hf_reg hf0 hg0 hf1 hg1 hf_anti hg_anti hθ_le
          hv₁_pos.ne')).mono (Set.Icc_subset_Icc u₁.2.1 u₂.2.2)
    have hF_anti : StrictAntiOn F (Set.Icc (u₁ : ℝ) u₂) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hF_cont fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt u₁.2.1 hx.1, lt_of_lt_of_le hx.2 u₂.2.2⟩
      have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx_oo
      have hdF : HasDerivAt F (G₁ x v₂ - G₁ x v₁) x :=
        (hasDerivAt_of_within_Icc hx_oo (hasDerivWithinAt_separateRatioFun_left θ hf_reg hx_Icc
          (denom_pos_of_le_one hf0 hg0 hf1 hg1 hf_anti hg_anti hθ_le
            (u := ⟨x, hx_Icc⟩) (v := v₂) (Or.inr hv₂_pos.ne')).ne')).fun_sub
        (hasDerivAt_of_within_Icc hx_oo (hasDerivWithinAt_separateRatioFun_left θ hf_reg hx_Icc
          (denom_pos_of_le_one hf0 hg0 hf1 hg1 hf_anti hg_anti hθ_le
            (u := ⟨x, hx_Icc⟩) (v := v₁) (Or.inr hv₁_pos.ne')).ne'))
      rw [hdF.deriv, sub_lt_zero]
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        ((continuousOn_partialU hg_reg hf0 hg0 hf1 hg1 hf_anti hg_anti hθ_le hx_oo).mono
          (Set.Icc_subset_Icc v₁.2.1 v₂.2.2)) (fun y hy ↦ ?_)
        (Set.left_mem_Icc.mpr hv₁₂.le) (Set.right_mem_Icc.mpr hv₁₂.le) hv₁₂
      rw [interior_Icc] at hy
      have hy_oo : y ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt v₁.2.1 hy.1, lt_of_lt_of_le hy.2 v₂.2.2⟩
      have hy_Icc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy_oo
      have hden_xy := denom_pos_of_le_one hf0 hg0 hf1 hg1 hf_anti hg_anti hθ_le
        (u := ⟨x, hx_Icc⟩) (v := ⟨y, hy_Icc⟩) (Or.inl hx_oo.1.ne')
      rw [(hasDerivAt_of_within_Icc hy_oo (hasDerivWithinAt_separateRatioFun_mixed θ hg_reg
        hx_Icc hy_Icc hden_xy.ne')).deriv]
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hden_xy)
      change Function.uncurry (separateRatioIneqLHS θ f g) (⟨x, hx_Icc⟩, ⟨y, hy_Icc⟩) < 0
      apply hε; rw [Prod.dist_eq, max_lt_iff]
      change x₀ - δ < x ∧ x < x₀ + δ at hx; change y₀ - δ < y ∧ y < y₀ + δ at hy
      exact ⟨by change dist x x₀ < ε; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩,
             by change dist y y₀ < ε; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩
    have hF_lt := hF_anti (Set.left_mem_Icc.mpr hu₁₂.le) (Set.right_mem_Icc.mpr hu₁₂.le) hu₁₂
    have hvol := C.rectVol_nonneg (Subtype.coe_le_coe.mp hu₁₂.le) (Subtype.coe_le_coe.mp hv₁₂.le)
    rw [Copula.rectVol_def] at hvol
    simp only [C, Copula.ofIsCopula_apply, separateRatioFun_apply] at hvol
    simp only [F] at hF_lt; linarith
  let γ : ℝ → unitInterval × unitInterval := fun t ↦
    (Set.projIcc 0 1 zero_le_one ((1 - t) * (u : ℝ) + t * (1 / 2)),
     Set.projIcc 0 1 zero_le_one ((1 - t) * (v : ℝ) + t * (1 / 2)))
  have hγ0 : γ 0 = (u, v) := by ext <;> simp [γ]
  have hlin : ∀ c : ℝ, Continuous (fun t : ℝ ↦
      Set.projIcc 0 1 zero_le_one ((1 - t) * c + t * (1 / 2))) := fun _ ↦
    continuous_projIcc.comp (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))
  have hγ_cont : Continuous (Function.uncurry (separateRatioIneqLHS θ f g) ∘ γ) :=
    hLHS_cont.comp ((hlin u).prodMk (hlin v))
  have h_tendsto : Filter.Tendsto (Function.uncurry (separateRatioIneqLHS θ f g) ∘ γ)
      (𝓝[Set.Ioo 0 1] 0) (𝓝 (separateRatioIneqLHS θ f g u v)) := by
    have h0 := hγ_cont.continuousAt (x := 0).tendsto
    simp only [Function.comp_apply, hγ0, Function.uncurry_apply_pair] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h_neBot : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo (zero_ne_one' ℝ)]; exact Set.left_mem_Icc.mpr zero_le_one)
  refine ge_of_tendsto h_tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htu_oo : (1 - t) * (u : ℝ) + t * (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by nlinarith [ht.1, ht.2, u.2.1], by nlinarith [ht.1, ht.2, u.2.2]⟩
  have htv_oo : (1 - t) * (v : ℝ) + t * (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by nlinarith [ht.1, ht.2, v.2.1], by nlinarith [ht.1, ht.2, v.2.2]⟩
  simp only [Function.comp_apply, γ,
    projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self htu_oo),
    projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self htv_oo), Function.uncurry_apply_pair]
  exact h_int _ htu_oo _ htv_oo

/-- **Differential characterization of separate ratio-type copulas**: for strictly decreasing $C^1$
generators `f, g` on `[0, 1]` satisfying `f 0 = g 0 = 1` and `f 1 = g 1 = 0`,
`separateRatioFun θ f g` is a bivariate copula if and only if
`0 ≤ separateRatioIneqLHS θ f g u v` for all `u, v : unitInterval`. -/
theorem isCopula_separateRatioFun_iff_ineq {θ : ℝ} {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1)) (hg_anti : StrictAntiOn g (Set.Icc 0 1)) :
    IsCopula (separateRatioFun θ f g) ↔
      ∀ u v : unitInterval, 0 ≤ separateRatioIneqLHS θ f g u v := by
  refine ⟨fun hC u v ↦ ineqLHS_nonneg_of_isCopula hf_reg hg_reg hf0 hg0 hf1 hg1 hf_anti hg_anti
    hC u v, fun hineq ↦ ?_⟩
  have h00 := hineq 0 0
  simp only [separateRatioIneqLHS_apply, separateRatioFun_zero_left, Icc.coe_zero, zero_mul,
    sub_zero, hf0, hg0, mul_one] at h00
  have hθ_le : θ ≤ 1 := by linarith
  rw [isCopula_iff]
  refine ⟨separateRatioFun_zero_right θ f g, separateRatioFun_zero_left θ f g,
    separateRatioFun_one_right θ f hg1, separateRatioFun_one_left θ hf1 g,
    fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  by_cases hv₂0 : v₂ = 0
  · have hv₁0 : v₁ = 0 := le_antisymm (hv.trans_eq hv₂0) (unitInterval.nonneg' (t := v₁))
    subst hv₂0 hv₁0; simp
  · have hv₂_ne : (v₂ : ℝ) ≠ 0 := Subtype.coe_ne_coe.mpr hv₂0
    let F : ℝ → ℝ := fun x ↦ (x * (v₂ : ℝ)) / (1 - θ * f x * g v₂) -
      (if v₁ = 0 then 0 else (x * (v₁ : ℝ)) / (1 - θ * f x * g v₁))
    have hF_eq : ∀ u : unitInterval,
        F u = separateRatioFun θ f g u v₂ - separateRatioFun θ f g u v₁ := fun u ↦ by
      simp only [F]; split_ifs with hv₁0
      · subst hv₁0; simp [separateRatioFun_apply]
      · simp [separateRatioFun_apply]
    have hF_cont : ContinuousOn F (Set.Icc (u₁ : ℝ) u₂) := by
      refine ContinuousOn.mono ((continuousOn_separateRatioSlice hf_reg hf0 hg0 hf1 hg1
        hf_anti hg_anti hθ_le hv₂_ne).sub ?_) (Set.Icc_subset_Icc u₁.2.1 u₂.2.2)
      by_cases hv₁0 : v₁ = 0
      · simp only [hv₁0, ↓reduceIte]; exact continuousOn_const
      · simp only [hv₁0, ↓reduceIte]
        exact continuousOn_separateRatioSlice hf_reg hf0 hg0 hf1 hg1 hf_anti hg_anti hθ_le
          (Subtype.coe_ne_coe.mpr hv₁0)
    let G₁ : ℝ → ℝ → ℝ := fun x y ↦
      y * (1 - θ * g y * (f x - x * derivWithin f (Set.Icc 0 1) x)) / (1 - θ * f x * g y) ^ 2
    have hF_deriv : ∀ x ∈ Set.Ioo (u₁ : ℝ) u₂, HasDerivAt F (G₁ x v₂ - G₁ x v₁) x := fun x hx ↦ by
      have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt u₁.2.1 hx.1, lt_of_lt_of_le hx.2 u₂.2.2⟩
      have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx_oo
      have hd2 := hasDerivAt_of_within_Icc hx_oo (hasDerivWithinAt_separateRatioFun_left θ hf_reg
        hx_Icc (denom_pos_of_le_one hf0 hg0 hf1 hg1 hf_anti hg_anti hθ_le
          (u := ⟨x, hx_Icc⟩) (v := v₂) (Or.inr hv₂_ne)).ne')
      by_cases hv₁0 : v₁ = 0
      · have hF_simp : F = fun t ↦ (t * (v₂ : ℝ)) / (1 - θ * f t * g v₂) := by ext t; simp [F, hv₁0]
        rw [hF_simp, show G₁ x v₁ = 0 by simp [G₁, hv₁0], sub_zero]; exact hd2
      · rw [show F = fun t ↦ (t * (v₂ : ℝ)) / (1 - θ * f t * g v₂) -
            (t * (v₁ : ℝ)) / (1 - θ * f t * g v₁) by ext t; simp [F, hv₁0]]
        exact hd2.fun_sub (hasDerivAt_of_within_Icc hx_oo
          (hasDerivWithinAt_separateRatioFun_left θ hf_reg hx_Icc
            (denom_pos_of_le_one hf0 hg0 hf1 hg1 hf_anti hg_anti hθ_le
              (u := ⟨x, hx_Icc⟩) (v := v₁) (Or.inr (Subtype.coe_ne_coe.mpr hv₁0))).ne'))
    have hF_mono : MonotoneOn F (Set.Icc (u₁ : ℝ) u₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hF_cont
        (fun x hx ↦ by
          rw [interior_Icc] at hx; exact (hF_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_)
      rw [interior_Icc] at hx; rw [(hF_deriv x hx).deriv, sub_nonneg]
      have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt u₁.2.1 hx.1, lt_of_lt_of_le hx.2 u₂.2.2⟩
      have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx_oo
      have hG₁_deriv : ∀ (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1),
          HasDerivAt (G₁ x)
            (separateRatioIneqLHS θ f g ⟨x, hx_Icc⟩ ⟨y, Set.Ioo_subset_Icc_self hy⟩ /
              (1 - θ * f x * g y) ^ 2) y := fun y hy ↦
        hasDerivAt_of_within_Icc hy (hasDerivWithinAt_separateRatioFun_mixed θ hg_reg
          hx_Icc (Set.Ioo_subset_Icc_self hy)
          (denom_pos_of_le_one hf0 hg0 hf1 hg1 hf_anti hg_anti hθ_le
            (u := ⟨x, hx_Icc⟩) (v := ⟨y, Set.Ioo_subset_Icc_self hy⟩) (Or.inl hx_oo.1.ne')).ne')
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (continuousOn_partialU hg_reg hf0 hg0 hf1 hg1 hf_anti hg_anti hθ_le hx_oo)
        (fun y hy ↦ by
          rw [interior_Icc] at hy; exact (hG₁_deriv y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ ?_) v₁.2 v₂.2 hv
      rw [interior_Icc] at hy; rw [(hG₁_deriv y hy).deriv]
      exact div_nonneg (hineq ⟨x, hx_Icc⟩ ⟨y, Set.Ioo_subset_Icc_self hy⟩) (sq_nonneg _)
    have hu' : (u₁ : ℝ) ≤ u₂ := hu
    have hle := hF_mono (Set.left_mem_Icc.mpr hu') (Set.right_mem_Icc.mpr hu') hu'
    rw [hF_eq u₁, hF_eq u₂] at hle; linarith

/-- Pointwise lower bound `1 - θ * separateRatioG f g u v ≤ separateRatioIneqLHS θ f g u v`
whenever `θ ≤ 1` and `f, g` are strictly decreasing $C^1$ generators on `[0, 1]` satisfying
`f 0 = g 0 = 1` and `f 1 = g 1 = 0`. -/
theorem one_sub_mul_separateRatioG_le_ineqLHS {θ : ℝ} {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1)) (hg_anti : StrictAntiOn g (Set.Icc 0 1))
    (hθ : θ ≤ 1) (u v : unitInterval) :
    1 - θ * separateRatioG f g u v ≤ separateRatioIneqLHS θ f g u v := by
  have hdf_le : derivWithin f (Set.Icc 0 1) u ≤ 0 :=
    ((hf_reg.differentiableOn one_ne_zero u u.2).hasDerivWithinAt).nonpos_of_antitoneOn
      (uniqueDiffWithinAt_iff_accPt.mp (uniqueDiffOn_Icc zero_lt_one u u.2)) hf_anti.antitoneOn
  have hdg_le : derivWithin g (Set.Icc 0 1) v ≤ 0 :=
    ((hg_reg.differentiableOn one_ne_zero v v.2).hasDerivWithinAt).nonpos_of_antitoneOn
      (uniqueDiffWithinAt_iff_accPt.mp (uniqueDiffOn_Icc zero_lt_one v v.2)) hg_anti.antitoneOn
  have hfg_deriv_nonneg := mul_nonneg_of_nonpos_of_nonpos hdf_le hdg_le
  have hdiff : separateRatioIneqLHS θ f g u v - (1 - θ * separateRatioG f g u v) =
      2 * θ * (separateRatioFun θ f g u v - (u : ℝ) * v) *
        (derivWithin f (Set.Icc 0 1) u * derivWithin g (Set.Icc 0 1) v) := by
    simp only [separateRatioIneqLHS_apply, separateRatioG_apply]; ring
  suffices hkey : 0 ≤ θ * (separateRatioFun θ f g u v - (u : ℝ) * v) by
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hkey) hfg_deriv_nonneg]
  by_cases huv0 : (u : ℝ) = 0 ∨ (v : ℝ) = 0
  · rcases huv0 with hu0 | hv0
    · have hu0' : u = 0 := Subtype.ext hu0; subst hu0'; simp
    · have hv0' : v = 0 := Subtype.ext hv0; subst hv0'; simp
  · push Not at huv0
    have hden_pos : 0 < 1 - θ * f u * g v :=
      denom_pos_of_le_one hf0 hg0 hf1 hg1 hf_anti hg_anti hθ (Or.inl huv0.1)
    have hident : θ * (separateRatioFun θ f g u v - (u : ℝ) * v) =
        θ ^ 2 * ((u : ℝ) * v) * (f u * g v) / (1 - θ * f u * g v) := by
      rw [separateRatioFun_apply]; field_simp [hden_pos.ne']; ring
    rw [hident]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg θ) (mul_nonneg u.2.1 v.2.1))
      (mul_nonneg (generator_mem_Icc hf0 hf1 hf_anti u).1
        (generator_mem_Icc hg0 hg1 hg_anti v).1)) hden_pos.le

/-! ### Section 3: Parameter Normalization, Boundary Maximum, and Sufficiency Theorem -/

/-- Rescaling invariance of `separateRatioFun`: normalizing `f` by `f 0 ≠ 0` and `g` by `g 0 ≠ 0`
while replacing `θ` by `f 0 * g 0 * θ` leaves `separateRatioFun` unchanged. -/
theorem separateRatioFun_rescale (θ : ℝ) {f g : ℝ → ℝ} (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) :
    separateRatioFun (f 0 * g 0 * θ) (fun u ↦ f u / f 0) (fun v ↦ g v / g 0) =
      separateRatioFun θ f g := by
  ext u v; simp only [separateRatioFun_apply]; congr 1; field_simp [hf0, hg0]

/-- `IsCopula` invariance under generator normalization `f / f 0`, `g / g 0` and parameter
rescaling `f 0 * g 0 * θ`. -/
theorem isCopula_separateRatioFun_rescale_iff (θ : ℝ) {f g : ℝ → ℝ}
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) :
    IsCopula (separateRatioFun (f 0 * g 0 * θ) (fun u ↦ f u / f 0) (fun v ↦ g v / g 0)) ↔
      IsCopula (separateRatioFun θ f g) := by
  rw [separateRatioFun_rescale θ hf0 hg0]

/-- Normalization properties of `u ↦ f u / f 0`: any strictly monotonic function `f` on `[0, 1]`
with `f 1 = 0` satisfies `f 0 ≠ 0`, and `u ↦ f u / f 0` maps `0 ↦ 1`, `1 ↦ 0`, and is strictly
decreasing on `[0, 1]`. -/
theorem normedGenerator_properties {f : ℝ → ℝ} (hf1 : f 1 = 0)
    (hf_mono : StrictMonoOn f (Set.Icc 0 1) ∨ StrictAntiOn f (Set.Icc 0 1)) :
    f 0 ≠ 0 ∧ (fun u ↦ f u / f 0) 0 = 1 ∧ (fun u ↦ f u / f 0) 1 = 0 ∧
      StrictAntiOn (fun u ↦ f u / f 0) (Set.Icc 0 1) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
  rcases hf_mono with hmono | hanti
  · have hf0_neg : f 0 < 0 := by simpa only [hf1] using hmono h0_mem h1_mem zero_lt_one
    refine ⟨hf0_neg.ne, div_self hf0_neg.ne, by simp [hf1], fun x hx y hy hxy ↦ ?_⟩
    simpa only [neg_div_neg_eq] using
      div_lt_div_of_pos_right (neg_lt_neg (hmono hx hy hxy)) (neg_pos.mpr hf0_neg)
  · have hf0_pos : 0 < f 0 := by simpa only [hf1] using hanti h0_mem h1_mem zero_lt_one
    exact ⟨hf0_pos.ne', div_self hf0_pos.ne', by simp [hf1],
      fun x hx y hy hxy ↦ div_lt_div_of_pos_right (hanti hx hy hxy) hf0_pos⟩

/-- Explicit reduction of `separateRatioBoundaryMax f g` to the maximum of the two one-dimensional
suprema $\sup_{u \in [0, 1]} (f(u) - u f'(u))$ and $\sup_{v \in [0, 1]} (g(v) - v g'(v))$ for
antitone $C^1$ generators with `f 0 = g 0 = 1` and `f 1 = g 1 = 0`. -/
theorem separateRatioBoundaryMax_eq_max {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : AntitoneOn f (Set.Icc 0 1)) (hg_anti : AntitoneOn g (Set.Icc 0 1)) :
    separateRatioBoundaryMax f g =
      max (sSup (Set.range (fun u : unitInterval ↦
            f u - (u : ℝ) * derivWithin f (Set.Icc 0 1) u)))
        (sSup (Set.range (fun v : unitInterval ↦
            g v - (v : ℝ) * derivWithin g (Set.Icc 0 1) v))) := by
  let φf : unitInterval → ℝ := fun u ↦ f u - (u : ℝ) * derivWithin f (Set.Icc 0 1) u
  let φg : unitInterval → ℝ := fun v ↦ g v - (v : ℝ) * derivWithin g (Set.Icc 0 1) v
  have hφf_bdd : BddAbove (Set.range φf) := (isCompact_range
    ((continuous_on_unitInterval_of_continuousOn hf_reg.continuousOn).sub
      (continuous_subtype_val.mul (continuous_derivWithin_on_unitInterval hf_reg)))).bddAbove
  have hφg_bdd : BddAbove (Set.range φg) := (isCompact_range
    ((continuous_on_unitInterval_of_continuousOn hg_reg.continuousOn).sub
      (continuous_subtype_val.mul (continuous_derivWithin_on_unitInterval hg_reg)))).bddAbove
  apply le_antisymm
  · rw [separateRatioBoundaryMax_le_iff hf_reg hg_reg]
    rintro ⟨u, v⟩ hp; rw [mem_unitSquareBoundary_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [separateRatioG_zero_left, hf0, one_mul]
      exact (le_csSup hφg_bdd ⟨v, rfl⟩).trans (le_max_right _ _)
    · rw [separateRatioG_one_left hf1]
      have hdf1_le :=
        derivWithin_Icc_nonpos_of_antitoneOn hf_anti (Set.right_mem_Icc.mpr zero_le_one)
      have hdgv_le := derivWithin_Icc_nonpos_of_antitoneOn hg_anti v.2
      have hgv_le_one : g v ≤ 1 := by
        rw [← hg0]; exact hg_anti (Set.left_mem_Icc.mpr zero_le_one) v.2 v.2.1
      have hsum_le : g v + (v : ℝ) * derivWithin g (Set.Icc 0 1) v ≤ 1 := by nlinarith [v.2.1]
      have hbound : -derivWithin f (Set.Icc 0 1) 1 *
          (g v + (v : ℝ) * derivWithin g (Set.Icc 0 1) v) ≤ φf 1 := by
        simp only [φf, Icc.coe_one, hf1]; nlinarith
      exact hbound.trans ((le_csSup hφf_bdd ⟨1, rfl⟩).trans (le_max_left _ _))
    · rw [separateRatioG_zero_right, hg0, mul_one]
      exact (le_csSup hφf_bdd ⟨u, rfl⟩).trans (le_max_left _ _)
    · rw [separateRatioG_one_right f hg1]
      have hdg1_le :=
        derivWithin_Icc_nonpos_of_antitoneOn hg_anti (Set.right_mem_Icc.mpr zero_le_one)
      have hdfu_le := derivWithin_Icc_nonpos_of_antitoneOn hf_anti u.2
      have hfu_le_one : f u ≤ 1 := by
        rw [← hf0]; exact hf_anti (Set.left_mem_Icc.mpr zero_le_one) u.2 u.2.1
      have hsum_le : f u + (u : ℝ) * derivWithin f (Set.Icc 0 1) u ≤ 1 := by nlinarith [u.2.1]
      have hbound : -derivWithin g (Set.Icc 0 1) 1 *
          (f u + (u : ℝ) * derivWithin f (Set.Icc 0 1) u) ≤ φg 1 := by
        simp only [φg, Icc.coe_one, hg1]; nlinarith
      exact hbound.trans ((le_csSup hφg_bdd ⟨1, rfl⟩).trans (le_max_right _ _))
  · refine max_le ((csSup_le_iff hφf_bdd (Set.range_nonempty _)).mpr ?_)
      ((csSup_le_iff hφg_bdd (Set.range_nonempty _)).mpr ?_)
    · rintro _ ⟨u, rfl⟩
      have hle := le_separateRatioBoundaryMax hf_reg hg_reg
        (p := (u, 0)) (Or.inr (Or.inr (Or.inl rfl)))
      rwa [separateRatioG_zero_right, hg0, mul_one] at hle
    · rintro _ ⟨v, rfl⟩
      have hle := le_separateRatioBoundaryMax hf_reg hg_reg (p := (0, v)) (Or.inl rfl)
      rwa [separateRatioG_zero_left, hf0, one_mul] at hle

/-- Under `0 ≤ f u`, `0 ≤ g v`, `f u * g v ≤ 1 - u * v`, and `θ ≤ 1`, the separate ratio-type
candidate `separateRatioFun θ f g u v` takes values in `[0, 1]`. -/
theorem separateRatioFun_mem_Icc_of_le_one_sub_mul {θ : ℝ} {f g : ℝ → ℝ}
    (hf_nonneg : ∀ u : unitInterval, 0 ≤ f u) (hg_nonneg : ∀ v : unitInterval, 0 ≤ g v)
    (hA3 : ∀ u v : unitInterval, f u * g v ≤ 1 - (u : ℝ) * v)
    (hθ : θ ≤ 1) (u v : unitInterval) :
    separateRatioFun θ f g u v ∈ Set.Icc (0 : ℝ) 1 := by
  have hθ_prod : θ * f u * g v ≤ 1 - (u : ℝ) * v := by
    have hm := mul_le_mul_of_nonneg_right hθ (mul_nonneg (hf_nonneg u) (hg_nonneg v))
    linarith [hA3 u v]
  have huv_le_den : (u : ℝ) * v ≤ 1 - θ * f u * g v := by linarith
  have huv_nonneg : 0 ≤ (u : ℝ) * v := mul_nonneg u.2.1 v.2.1
  rw [separateRatioFun_apply]
  refine ⟨div_nonneg huv_nonneg (huv_le_den.trans' huv_nonneg), ?_⟩
  rcases huv_nonneg.eq_or_lt with huv0 | huv_pos
  · rw [← huv0, zero_div]; exact zero_le_one
  · exact (div_le_one (huv_pos.trans_le huv_le_den)).mpr huv_le_den

/-- **Sufficiency theorem for separate ratio-type copulas**: if `f, g` are strictly decreasing
$C^1$ generators on `[0, 1]` satisfying `f 0 = g 0 = 1`, `f 1 = g 1 = 0`, and
`f u * g v ≤ 1 - u * v` on `[0, 1]²`, then `separateRatioFun θ f g` is a bivariate copula for every
`θ ∈ [1 / separateRatioAlphaMin f g, 1 / separateRatioAlphaMax f g]`. -/
theorem isCopula_separateRatioFun_of_mem_Icc {θ : ℝ} {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1))
    (hg_anti : StrictAntiOn g (Set.Icc 0 1))
    (hA3 : ∀ u v : unitInterval, f u * g v ≤ 1 - (u : ℝ) * v)
    (hθ : θ ∈ Set.Icc (1 / separateRatioAlphaMin f g) (1 / separateRatioAlphaMax f g)) :
    IsCopula (separateRatioFun θ f g) := by
  have hα₁_neg := separateRatioAlphaMin_lt_zero hf_reg hg_reg hf1 hg1 hf_anti hg_anti
  have hα₂_ge_one := one_le_separateRatioAlphaMax hf_reg hg_reg hf0 hg0
  have hα₂_pos : 0 < separateRatioAlphaMax f g := zero_lt_one.trans_le hα₂_ge_one
  have hθ_le_one : θ ≤ 1 := hθ.2.trans (div_le_one_of_le₀ hα₂_ge_one hα₂_pos.le)
  rw [isCopula_separateRatioFun_iff_ineq hf_reg hg_reg hf0 hg0 hf1 hg1 hf_anti hg_anti]
  intro u v
  have hfg_deriv_nonneg := mul_nonneg_of_nonpos_of_nonpos
    (derivWithin_Icc_nonpos_of_antitoneOn hf_anti.antitoneOn u.2)
    (derivWithin_Icc_nonpos_of_antitoneOn hg_anti.antitoneOn v.2)
  have hD_Icc := separateRatioFun_mem_Icc_of_le_one_sub_mul
    (fun x ↦ (generator_mem_Icc hf0 hf1 hf_anti x).1)
    (fun y ↦ (generator_mem_Icc hg0 hg1 hg_anti y).1) hA3 hθ_le_one u v
  have hdiff : separateRatioIneqLHS θ f g u v - (1 - θ * separateRatioG f g u v) =
      2 * θ * (separateRatioFun θ f g u v - (u : ℝ) * v) *
        (derivWithin f (Set.Icc 0 1) u * derivWithin g (Set.Icc 0 1) v) := by
    simp only [separateRatioIneqLHS_apply, separateRatioG_apply]; ring
  rcases lt_trichotomy θ 0 with hθ_neg | rfl | hθ_pos
  · have hD_le_uv : separateRatioFun θ f g u v ≤ (u : ℝ) * v := by
      rcases (mul_nonneg u.2.1 v.2.1).eq_or_lt with huv0 | huv_pos
      · rw [separateRatioFun_apply, ← huv0, zero_div]
      · have hfg_nonneg := mul_nonneg (generator_mem_Icc hf0 hf1 hf_anti u).1
          (generator_mem_Icc hg0 hg1 hg_anti v).1
        rw [separateRatioFun_apply]; exact div_le_self huv_pos.le (by nlinarith)
    have hstep1 : 1 - θ * separateRatioG f g u v ≤ separateRatioIneqLHS θ f g u v := by
      have hprod := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (neg_nonneg.mpr hθ_neg.le)) (sub_nonneg.mpr hD_le_uv)) hfg_deriv_nonneg
      linarith [hD_Icc.1]
    have hm := mul_le_mul_of_nonpos_right hθ.1 hα₁_neg.le
    rw [one_div_mul_cancel hα₁_neg.ne] at hm
    nlinarith [separateRatioAlphaMin_le hf_reg hg_reg u v]
  · simp [separateRatioIneqLHS_apply]
  · have hD_ge_uv : (u : ℝ) * v ≤ separateRatioFun θ f g u v := by
      rcases (mul_nonneg u.2.1 v.2.1).eq_or_lt with huv0 | huv_pos
      · rw [← huv0]; exact hD_Icc.1
      · have hfg_nonneg := mul_nonneg (generator_mem_Icc hf0 hf1 hf_anti u).1
          (generator_mem_Icc hg0 hg1 hg_anti v).1
        have hden_le_one : 1 - θ * f u * g v ≤ 1 := by nlinarith
        have hden_ge_uv : (u : ℝ) * v ≤ 1 - θ * f u * g v := by
          linarith [mul_le_mul_of_nonneg_right hθ_le_one hfg_nonneg, hA3 u v]
        rw [separateRatioFun_apply, le_div_iff₀ (huv_pos.trans_le hden_ge_uv)]
        nlinarith
    have hstep1 : 1 - θ * separateRatioG f g u v ≤ separateRatioIneqLHS θ f g u v := by
      have hprod := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hθ_pos.le)
        (sub_nonneg.mpr hD_ge_uv)) hfg_deriv_nonneg
      linarith
    have hm := mul_le_mul_of_nonneg_right hθ.2 hα₂_pos.le
    rw [one_div_mul_cancel hα₂_pos.ne'] at hm
    nlinarith [le_separateRatioAlphaMax hf_reg hg_reg u v]

/-- Bundled **separate ratio-type bivariate copula** constructed from
`isCopula_separateRatioFun_of_mem_Icc`. -/
def Copula.separateRatio (θ : ℝ) (f g : ℝ → ℝ)
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1))
    (hg_anti : StrictAntiOn g (Set.Icc 0 1))
    (hA3 : ∀ u v : unitInterval, f u * g v ≤ 1 - (u : ℝ) * v)
    (hθ : θ ∈ Set.Icc (1 / separateRatioAlphaMin f g) (1 / separateRatioAlphaMax f g)) :
    Copula :=
  Copula.ofIsCopula (separateRatioFun θ f g)
    (isCopula_separateRatioFun_of_mem_Icc hf_reg hg_reg hf0 hg0 hf1 hg1 hf_anti hg_anti hA3 hθ)

@[simp, grind =]
theorem Copula.separateRatio_apply (θ : ℝ) (f g : ℝ → ℝ)
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1))
    (hg_anti : StrictAntiOn g (Set.Icc 0 1))
    (hA3 : ∀ u v : unitInterval, f u * g v ≤ 1 - (u : ℝ) * v)
    (hθ : θ ∈ Set.Icc (1 / separateRatioAlphaMin f g) (1 / separateRatioAlphaMax f g))
    (u v : unitInterval) :
    Copula.separateRatio θ f g hf_reg hg_reg hf0 hg0 hf1 hg1 hf_anti hg_anti hA3 hθ u v =
      ((u : ℝ) * v) / (1 - θ * f u * g v) := by
  simp [Copula.separateRatio]

private lemma separateRatioG_div_const {f g : ℝ → ℝ} (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (u v : unitInterval) :
    separateRatioG (fun x ↦ f x / f 0) (fun y ↦ g y / g 0) u v =
      separateRatioG f g u v / (f 0 * g 0) := by
  simp only [separateRatioG_apply, derivWithin_div_const]
  field_simp [hf0, hg0]

/-- **Unnormalized sufficiency theorem for separate ratio-type copulas**: if `f, g` are $C^1$
functions on `[0, 1]` vanishing at `1`, each strictly monotonic (either strictly increasing or
strictly decreasing) on `[0, 1]`, satisfying `f u * g v / (f 0 * g 0) ≤ 1 - u * v` on `[0, 1]²`,
then `separateRatioFun θ f g` is a bivariate copula for every
`θ ∈ [1 / separateRatioAlphaMin f g, 1 / separateRatioAlphaMax f g]`. -/
theorem isCopula_separateRatioFun_of_mem_Icc_unnormalized {θ : ℝ} {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_mono : StrictMonoOn f (Set.Icc 0 1) ∨ StrictAntiOn f (Set.Icc 0 1))
    (hg_mono : StrictMonoOn g (Set.Icc 0 1) ∨ StrictAntiOn g (Set.Icc 0 1))
    (hA3 : ∀ u v : unitInterval, f u * g v / (f 0 * g 0) ≤ 1 - (u : ℝ) * v)
    (hθ : θ ∈ Set.Icc (1 / separateRatioAlphaMin f g) (1 / separateRatioAlphaMax f g)) :
    IsCopula (separateRatioFun θ f g) := by
  obtain ⟨hf0_ne, hfn0, hfn1, hfn_anti⟩ := normedGenerator_properties hf1 hf_mono
  obtain ⟨hg0_ne, hgn0, hgn1, hgn_anti⟩ := normedGenerator_properties hg1 hg_mono
  let fn : ℝ → ℝ := fun u ↦ f u / f 0
  let gn : ℝ → ℝ := fun v ↦ g v / g 0
  have hfn_reg : ContDiffOn ℝ 1 fn (Set.Icc 0 1) := hf_reg.div_const (f 0)
  have hgn_reg : ContDiffOn ℝ 1 gn (Set.Icc 0 1) := hg_reg.div_const (g 0)
  have hA3_n : ∀ u v : unitInterval, fn u * gn v ≤ 1 - (u : ℝ) * v := fun u v ↦ by
    rw [show fn u * gn v = f u * g v / (f 0 * g 0) from div_mul_div_comm _ _ _ _]; exact hA3 u v
  rw [← isCopula_separateRatioFun_rescale_iff θ hf0_ne hg0_ne]
  refine isCopula_separateRatioFun_of_mem_Icc hfn_reg hgn_reg hfn0 hgn0 hfn1 hgn1
    hfn_anti hgn_anti hA3_n ?_
  set c := f 0 * g 0
  have hc_ne : c ≠ 0 := mul_ne_zero hf0_ne hg0_ne
  have hG_rel : ∀ u v : unitInterval, separateRatioG f g u v = c * separateRatioG fn gn u v := by
    intro u v
    have hd : separateRatioG fn gn u v = separateRatioG f g u v / c :=
      separateRatioG_div_const hf0_ne hg0_ne u v
    rw [hd, mul_div_cancel₀ _ hc_ne]
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · have hα₁_eq : separateRatioAlphaMin f g = c * separateRatioAlphaMax fn gn := by
      refine le_antisymm ?_ ((le_separateRatioAlphaMin_iff hf_reg hg_reg).mpr fun u v ↦ by
        rw [hG_rel]; exact mul_le_mul_of_nonpos_left
          (le_separateRatioAlphaMax hfn_reg hgn_reg u v) hc_neg.le)
      obtain ⟨u, v, huv⟩ := exists_eq_separateRatioAlphaMax hfn_reg hgn_reg
      exact (separateRatioAlphaMin_le hf_reg hg_reg u v).trans_eq (by rw [hG_rel, huv])
    have hα₂_eq : separateRatioAlphaMax f g = c * separateRatioAlphaMin fn gn := by
      refine le_antisymm ((separateRatioAlphaMax_le_iff hf_reg hg_reg).mpr fun u v ↦ by
        rw [hG_rel]; exact mul_le_mul_of_nonpos_left
          (separateRatioAlphaMin_le hfn_reg hgn_reg u v) hc_neg.le) ?_
      obtain ⟨u, v, huv⟩ := exists_eq_separateRatioAlphaMin hfn_reg hgn_reg
      exact (le_separateRatioAlphaMax hf_reg hg_reg u v).trans_eq' (by rw [hG_rel, huv])
    refine ⟨?_, ?_⟩
    · have hm := mul_le_mul_of_nonpos_left (hα₂_eq ▸ hθ.2) hc_neg.le
      rwa [show c * (1 / (c * separateRatioAlphaMin fn gn)) = 1 / separateRatioAlphaMin fn gn
        by field_simp [hc_ne]] at hm
    · have hm := mul_le_mul_of_nonpos_left (hα₁_eq ▸ hθ.1) hc_neg.le
      rwa [show c * (1 / (c * separateRatioAlphaMax fn gn)) = 1 / separateRatioAlphaMax fn gn
        by field_simp [hc_ne]] at hm
  · have hα₁_eq : separateRatioAlphaMin f g = c * separateRatioAlphaMin fn gn := by
      refine le_antisymm ?_ ((le_separateRatioAlphaMin_iff hf_reg hg_reg).mpr fun u v ↦ by
        rw [hG_rel]; exact mul_le_mul_of_nonneg_left
          (separateRatioAlphaMin_le hfn_reg hgn_reg u v) hc_pos.le)
      obtain ⟨u, v, huv⟩ := exists_eq_separateRatioAlphaMin hfn_reg hgn_reg
      exact (separateRatioAlphaMin_le hf_reg hg_reg u v).trans_eq (by rw [hG_rel, huv])
    have hα₂_eq : separateRatioAlphaMax f g = c * separateRatioAlphaMax fn gn := by
      refine le_antisymm ((separateRatioAlphaMax_le_iff hf_reg hg_reg).mpr fun u v ↦ by
        rw [hG_rel]; exact mul_le_mul_of_nonneg_left
          (le_separateRatioAlphaMax hfn_reg hgn_reg u v) hc_pos.le) ?_
      obtain ⟨u, v, huv⟩ := exists_eq_separateRatioAlphaMax hfn_reg hgn_reg
      exact (le_separateRatioAlphaMax hf_reg hg_reg u v).trans_eq' (by rw [hG_rel, huv])
    refine ⟨?_, ?_⟩
    · have hm := mul_le_mul_of_nonneg_left (hα₁_eq ▸ hθ.1) hc_pos.le
      rwa [show c * (1 / (c * separateRatioAlphaMin fn gn)) = 1 / separateRatioAlphaMin fn gn
        by field_simp [hc_ne]] at hm
    · have hm := mul_le_mul_of_nonneg_left (hα₂_eq ▸ hθ.2) hc_pos.le
      rwa [show c * (1 / (c * separateRatioAlphaMax fn gn)) = 1 / separateRatioAlphaMax fn gn
        by field_simp [hc_ne]] at hm

end Papers.arxiv_2505_14058
