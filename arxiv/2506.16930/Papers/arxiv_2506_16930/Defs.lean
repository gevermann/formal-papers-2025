module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ariel Elperin and Aryeh Kontorovich,
"Bounded variation separates weak and strong average Lipschitz", arXiv:2506.16930 (v1),
https://arxiv.org/abs/2506.16930v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2506_16930/README.md.
-/

public import PaperLib.Analysis.Holder.AverageLipschitz
public import PaperLib.Probability.EmpiricalProcess.FatShattering
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Smoothness Functionals, Bounded Variation, and Function Classes on $[0, 1]$

This module formalizes the foundational definitions, preliminary identities, seminorm and
quasiseminorm properties, canonical step-function witnesses, and preliminary class containments from
Section 1 of Ariel Elperin and Aryeh Kontorovich, *"Bounded variation separates weak and strong
average Lipschitz"* (`arXiv:2506.16930v1`).

Working on the compact unit interval `I = Set.Icc (0 : ℝ) 1` equipped with the standard Euclidean
metric and uniform Lebesgue probability measure `(volume : Measure I)`, we specialize the metric
measure smoothness functionals of Ashlagi, Gottlieb, and Kontorovich and establish exact bridges to
all equations in the source text:

* Global difference-quotient local slope `localSlope` ($\Lambda_f(x)$), strong average
  smoothness `strongAvgSmoothness` ($\|f\|_{\mathrm{S}}$), weak average smoothness
  `weakAvgSmoothness` ($\|f\|_{\mathrm{W}}$), and global Lipschitz constant
  `lipschitzConst` ($\|f\|_{\mathrm{Lip}}$).
* Interval total variation `variationOnIcc` ($V_a^b(f)$) and unit-interval total
  variation `variation` ($V(f)$), together with exact equality against the supremum
  over anchored strictly increasing partitions $a = x_0 < x_1 < \dots < x_n \le b$.
* Integral representation $V(f) = \int_0^1 |f'(x)|\,\mathrm{d}x$ for continuous functions on
  $[0, 1]$ with integrable derivative on $(0, 1)$, comparison $V(f) \le \|f\|_{\mathrm{Lip}}$, and
  endpoint evaluation $V(f) = |f(0) - f(1)|$ for monotone and antitone functions.
* Scalar homogeneity, the strong triangle inequality, Hagelstein's factor-$2$ weak-$L^1$
  quasi-triangle inequality, and the probability-space sandwich
  $\|f\|_{\mathrm{W}} \le \|f\|_{\mathrm{S}} \le \|f\|_{\mathrm{Lip}}$.
* The function classes `lipschitzClass` ($\mathrm{Lip}$),
  `boundedVariationClass` ($\mathrm{BV}$),
  `strongAvgLipschitzClass` ($\overline{\mathrm{Lip}}^{\mathsf{s}}$), and
  `weakAvgLipschitzClass` ($\overline{\mathrm{Lip}}^{\mathsf{w}}$), smoothness balls
  `weakAvgSmoothnessBall` ($F_{\mathrm{W}}$) and
  `strongAvgSmoothnessBall` ($F_{\mathrm{S}}$), canonical step functions
  `stepHalf` and `stepHalfRight`, strict containments
  $\mathrm{Lip} \subsetneq \mathrm{BV}$ and
  $\mathrm{Lip} \subsetneq \overline{\mathrm{Lip}}^{\mathsf{s}} \subseteq
  \overline{\mathrm{Lip}}^{\mathsf{w}}$, and the injective tuple minimax-margin bridge for
  $\gamma$-fat-shattering dimension on $[0, 1]$.

## Main declarations

* `localSlope`, `localSlope_eq_iSup`,
  `lowerSemicontinuous_localSlope`, `measurable_localSlope`
* `strongAvgSmoothness`, `weakAvgSmoothness`,
  `weakAvgSmoothness_eq_iSup`, `lipschitzConst`,
  `lipschitzConst_eq_sInf`
* `variationOnIcc`, `variation`,
  `variationOnIcc_eq_iSup_strictMono`, `variation_eq_iSup_strictMono`,
  `variation_restrict_eq_eVariationOn_Icc`
* `variation_restrict_eq_integral_abs_deriv`,
  `variation_restrict_le_integral_abs_deriv`,
  `variation_le_lipschitzConst`, `variation_eq_of_monotone`,
  `variation_eq_of_antitone`
* `strongAvgSmoothness_smul`, `weakAvgSmoothness_smul`,
  `strongAvgSmoothness_add_le`, `weakAvgSmoothness_add_le`,
  `weakAvgSmoothness_le_strongAvgSmoothness`,
  `strongAvgSmoothness_le_lipschitzConst`
* `lipschitzClass`, `boundedVariationClass`,
  `strongAvgLipschitzClass`, `weakAvgLipschitzClass`,
  `weakAvgSmoothnessBall`, `strongAvgSmoothnessBall`
* `stepHalf`, `stepHalfRight`,
  `rightContinuous_stepHalfRight`,
  `lipschitzClass_ssubset_boundedVariationClass`,
  `lipschitzClass_ssubset_strongAvgLipschitzClass`,
  `supFatShatteringDim_eq_sSup_fin_unitInterval`

## Source correspondence

Corresponds to Section 1 of `Ariel-aa.tex` (`arXiv:2506.16930v1`):

* Lines 259–261 ($\|f\|_{\mathrm{Lip}}$): `lipschitzConst`,
  `lipschitzConst_def`, `lipschitzConst_eq_sInf`,
  `lipschitzConst_le_iff`, `lipschitzWith_iff_lipschitzConst_le`.
* Lines 262–267 ($V(f) = \int_0^1 |f'(x)|\,\mathrm{d}x$):
  `variation_restrict_eq_integral_abs_deriv_of_absolutelyContinuous`,
  `variation_restrict_eq_integral_abs_deriv`,
  `variation_restrict_le_integral_abs_deriv`.
* Line 269 ($V(f) \le \|f\|_{\mathrm{Lip}}$): `variation_le_lipschitzConst`.
* Line 272 ($V(f) = |f(0) - f(1)|$ for monotone $f$): `variation_eq_of_monotone`,
  `variation_eq_of_antitone`.
* `\label{eq:lamdef}` ($\Lambda_f(x)$): `localSlope`, `localSlope_def`,
  `localSlope_eq_iSup`, `edist_le_localSlope_mul_edist`,
  `localSlope_le_iff`, `lowerSemicontinuous_localSlope`,
  `measurable_localSlope`.
* `\label{eq:blas}` ($\|f\|_{\mathrm{S}} = \mathbb{E}[\Lambda_f(X)]$):
  `strongAvgSmoothness`, `strongAvgSmoothness_def`.
* `\label{eq:blaw}` ($\|f\|_{\mathrm{W}} = \mathbb{W}[\Lambda_f(X)]$):
  `weakAvgSmoothness`, `weakAvgSmoothness_def`,
  `weakAvgSmoothness_eq_iSup`, `weakAvgSmoothness_eq_iSup_gt`,
  `weakAvgSmoothness_le_iff`.
* `\label{eq:weakmean}` and lines 322–336 (homogeneity, strong triangle inequality, and Hagelstein's
  weak-$L_1$ inequality $\mathbb{W}[X + Y] \le 2(\mathbb{W}[X] + \mathbb{W}[Y])$ via
  `MeasureTheory.realWeakL1Norm_add_le` and `MeasureTheory.eWeakL1Norm_add_le`):
  `strongAvgSmoothness_smul`, `weakAvgSmoothness_smul`,
  `strongAvgSmoothness_add_le`, `weakAvgSmoothness_add_le`.
* `\label{eq:bvdef}` and `\label{eq:Vdef}` ($V_a^b(f)$ and $V(f)$):
  `variationOnIcc`, `variationOnIcc_def`,
  `variationOnIcc_eq_iSup_strictMono`, `variation`,
  `variation_def`, `variation_restrict_eq_eVariationOn_Icc`,
  `variation_eq_iSup_strictMono`.
* `\label{eq:lipdef}` ($\mathrm{Lip}$): `lipschitzClass`,
  `mem_lipschitzClass_iff`.
* `\label{eq:BV}` ($\mathrm{BV}$): `boundedVariationClass`,
  `mem_boundedVariationClass_iff`,
  `mem_boundedVariationClass_iff_boundedVariationOn`.
* `\label{eq:lipbv}` ($\mathrm{Lip} \subsetneq \mathrm{BV}$): `stepHalf`,
  `stepHalfRight`, `lipschitzClass_subset_boundedVariationClass`,
  `lipschitzClass_ssubset_boundedVariationClass`.
* `\label{eq:slipdef}` ($\overline{\mathrm{Lip}}^{\mathsf{s}}$):
  `strongAvgLipschitzClass`, `mem_strongAvgLipschitzClass_iff`.
* `\label{eq:wlipdef}` ($\overline{\mathrm{Lip}}^{\mathsf{w}}$):
  `weakAvgLipschitzClass`, `mem_weakAvgLipschitzClass_iff`.
* Line 373 and `\label{eq:lipsw}` ($\|f\|_{\mathrm{W}} \le \|f\|_{\mathrm{S}} \le
  \|f\|_{\mathrm{Lip}}$ and $\mathrm{Lip} \subseteq \overline{\mathrm{Lip}}^{\mathsf{s}} \subseteq
  \overline{\mathrm{Lip}}^{\mathsf{w}}$):
  `weakAvgSmoothness_le_strongAvgSmoothness`,
  `strongAvgSmoothness_le_lipschitzConst`,
  `lipschitzClass_subset_strongAvgLipschitzClass`,
  `strongAvgLipschitzClass_subset_weakAvgLipschitzClass`,
  `lipschitzClass_ssubset_strongAvgLipschitzClass`.
* `\label{eq:gamma-shatter}` ($\gamma$-fat-shattering dimension $\mathrm{fat}_\gamma(F)$) and balls
  $F_{\mathrm{W}}, F_{\mathrm{S}}$ in `\label{thm:averages-fat}`:
  `supFatShatteringDim_eq_sSup_fin_unitInterval`,
  `weakAvgSmoothnessBall`, `mem_weakAvgSmoothnessBall_iff`,
  `strongAvgSmoothnessBall`, `mem_strongAvgSmoothnessBall_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2506_16930

/-! ### 1. Local Slope, Strong and Weak Average Smoothness, and Global Lipschitz Constant -/

section SmoothnessFunctionals

/-- The global difference-quotient local slope $\Lambda_f(x) \in [0, \infty]$ of a function
$f : [0, 1] \to \mathbb{R}$ at $x \in [0, 1]$. -/
def localSlope (f : I → ℝ) (x : I) : ℝ≥0∞ :=
  PaperLib.Metric.globalLocalSlope f x

/-- Explicit equational unfolding of `unitInterval.localSlope`. -/
lemma localSlope_def (f : I → ℝ) (x : I) :
    localSlope f x = PaperLib.Metric.globalLocalSlope f x := rfl

/-- Exact real difference-quotient representation
$\Lambda_f(x) = \sup_{x' \in [0, 1] \setminus \{x\}} |f(x) - f(x')| / |x - x'|$. -/
theorem localSlope_eq_iSup (f : I → ℝ) (x : I) :
    localSlope f x =
      ⨆ x' ∈ ({x}ᶜ : Set I), ENNReal.ofReal (|f x - f x'| / |(x : ℝ) - (x' : ℝ)|) := by
  rw [localSlope_def, PaperLib.Metric.globalLocalSlope_real_eq_iSup]
  simp_rw [Subtype.dist_eq, Real.dist_eq]

/-- Every difference quotient `edist (f x) (f x') / edist x x'` is bounded above by
`localSlope f x`. -/
theorem edist_div_le_localSlope (f : I → ℝ) (x x' : I) :
    edist (f x) (f x') / edist x x' ≤ localSlope f x :=
  PaperLib.Metric.edist_div_le_globalLocalSlope f x x'

/-- Multiplicative difference bound `edist (f x) (f x') ≤ localSlope f x * edist x x'` on
`unitInterval`. -/
theorem edist_le_localSlope_mul_edist (f : I → ℝ) (x x' : I) :
    edist (f x) (f x') ≤ localSlope f x * edist x x' :=
  PaperLib.Metric.edist_le_globalLocalSlope_mul_edist f x x'

/-- Order characterization of `localSlope f x ≤ L` on `unitInterval`. -/
theorem localSlope_le_iff {f : I → ℝ} {x : I} {L : ℝ≥0∞} :
    localSlope f x ≤ L ↔ ∀ x' : I, edist (f x) (f x') ≤ L * edist x x' :=
  PaperLib.Metric.globalLocalSlope_le_iff

/-- Universal lower semicontinuity of `localSlope f : I → ℝ≥0∞` for every function
`f : I → ℝ` (with no continuity or measurability assumption on `f`). -/
theorem lowerSemicontinuous_localSlope (f : I → ℝ) :
    LowerSemicontinuous (localSlope f) :=
  PaperLib.Metric.lowerSemicontinuous_globalLocalSlope f

/-- Universal Borel measurability of `localSlope f : I → ℝ≥0∞` for every function `f : I → ℝ`. -/
@[fun_prop]
theorem measurable_localSlope (f : I → ℝ) :
    Measurable (localSlope f) :=
  PaperLib.Metric.measurable_globalLocalSlope f

@[simp] theorem localSlope_const (c : ℝ) (x : I) :
    localSlope (fun _ : I ↦ c) x = 0 :=
  PaperLib.Metric.globalLocalSlope_const c x

@[simp, grind =] theorem localSlope_zero (x : I) :
    localSlope (0 : I → ℝ) x = 0 :=
  PaperLib.Metric.globalLocalSlope_zero x

@[simp, grind =] theorem localSlope_neg (f : I → ℝ) (x : I) :
    localSlope (-f) x = localSlope f x :=
  PaperLib.Metric.globalLocalSlope_neg f x

@[simp] theorem localSlope_add_const (f : I → ℝ) (c : ℝ) (x : I) :
    localSlope (fun y ↦ f y + c) x = localSlope f x :=
  PaperLib.Metric.globalLocalSlope_add_const f c x

/-- Scalar homogeneity of `localSlope` on `I → ℝ`. -/
@[simp, grind =] theorem localSlope_const_smul (α : ℝ) (f : I → ℝ) (x : I) :
    localSlope (α • f) x = ENNReal.ofReal |α| * localSlope f x := by
  simpa only [localSlope_def, Real.eNorm_eq_ofReal_abs] using
    PaperLib.Metric.globalLocalSlope_const_smul α f x

/-- Pointwise triangle inequality for `localSlope` on `I → ℝ`. -/
theorem localSlope_add_le (f g : I → ℝ) (x : I) :
    localSlope (f + g) x ≤ localSlope f x + localSlope g x :=
  PaperLib.Metric.globalLocalSlope_add_le f g x

@[simp] theorem localSlope_coe (x : I) :
    localSlope (fun y : I ↦ (y : ℝ)) x = 1 :=
  PaperLib.Metric.globalLocalSlope_unitInterval_coe x

/-- The strong average smoothness $\|f\|_{\mathrm{S}} = \mathbb{E}[\Lambda_f(X)] \in [0, \infty]$
of $f : [0, 1] \to \mathbb{R}$ with respect to uniform Lebesgue measure on $[0, 1]$. -/
def strongAvgSmoothness (f : I → ℝ) : ℝ≥0∞ :=
  PaperLib.MeasureTheory.strongAvgLipschitz f (volume : Measure I)

/-- Explicit integral formula for `unitInterval.strongAvgSmoothness` in terms of
`unitInterval.localSlope`. -/
lemma strongAvgSmoothness_def (f : I → ℝ) :
    strongAvgSmoothness f = ∫⁻ x : I, localSlope f x ∂(volume : Measure I) := by
  change PaperLib.MeasureTheory.strongAvgLipschitz f (volume : Measure I) = _
  rw [PaperLib.MeasureTheory.strongAvgLipschitz_def]
  rfl

/-- The weak average smoothness
$\|f\|_{\mathrm{W}} = \mathbb{W}[\Lambda_f(X)] = \sup_{t > 0} t \, U(\{\Lambda_f \ge t\})$
of $f : [0, 1] \to \mathbb{R}$ with respect to uniform Lebesgue measure on $[0, 1]$. -/
def weakAvgSmoothness (f : I → ℝ) : ℝ≥0∞ :=
  PaperLib.MeasureTheory.weakAvgLipschitz f (volume : Measure I)

/-- Explicit equational unfolding of `unitInterval.weakAvgSmoothness` via the weak-$L^1$ tail
functional of `unitInterval.localSlope`. -/
lemma weakAvgSmoothness_def (f : I → ℝ) :
    weakAvgSmoothness f =
      PaperLib.MeasureTheory.eWeakL1Norm (localSlope f) (volume : Measure I) := by
  change PaperLib.MeasureTheory.weakAvgLipschitz f (volume : Measure I) = _
  rw [PaperLib.MeasureTheory.weakAvgLipschitz_def]
  rfl

/-- Exact closed-tail supremum representation
$\|f\|_{\mathrm{W}} = \sup_{t > 0} t \, U(\{x \in [0, 1] : \Lambda_f(x) \ge t\})$. -/
theorem weakAvgSmoothness_eq_iSup (f : I → ℝ) :
    weakAvgSmoothness f =
      ⨆ t ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal t * (volume : Measure I) {x : I | ENNReal.ofReal t ≤ localSlope f x} := by
  rw [weakAvgSmoothness_def, PaperLib.MeasureTheory.eWeakL1Norm_def]

/-- Equivalent open-tail supremum representation
$\|f\|_{\mathrm{W}} = \sup_{t > 0} t \, U(\{x \in [0, 1] : \Lambda_f(x) > t\})$. -/
theorem weakAvgSmoothness_eq_iSup_gt (f : I → ℝ) :
    weakAvgSmoothness f =
      ⨆ t ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal t * (volume : Measure I) {x : I | ENNReal.ofReal t < localSlope f x} := by
  rw [weakAvgSmoothness_def, PaperLib.MeasureTheory.eWeakL1Norm_eq_iSup_gt]

/-- Tail bound at any positive threshold $t > 0$ controlled by `weakAvgSmoothness f`. -/
theorem mul_volume_ge_le_weakAvgSmoothness (f : I → ℝ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * (volume : Measure I) {x : I | ENNReal.ofReal t ≤ localSlope f x} ≤
      weakAvgSmoothness f := by
  rw [weakAvgSmoothness_def]
  exact PaperLib.MeasureTheory.mul_measure_ge_le_eWeakL1Norm
    (localSlope f) (volume : Measure I) ht

/-- Order characterization of `weakAvgSmoothness f ≤ C` across all thresholds $t > 0$. -/
theorem weakAvgSmoothness_le_iff {f : I → ℝ} {C : ℝ≥0∞} :
    weakAvgSmoothness f ≤ C ↔
      ∀ t : ℝ, 0 < t →
        ENNReal.ofReal t *
          (volume : Measure I) {x : I | ENNReal.ofReal t ≤ localSlope f x} ≤ C := by
  rw [weakAvgSmoothness_def, PaperLib.MeasureTheory.eWeakL1Norm_le_iff]

/-- The extended global Lipschitz constant $\|f\|_{\mathrm{Lip}} \in [0, \infty]$ of a function
$f : [0, 1] \to \mathbb{R}$. -/
def lipschitzConst (f : I → ℝ) : ℝ≥0∞ :=
  PaperLib.Metric.eLipschitzSeminorm f

/-- Explicit supremum formula $\|f\|_{\mathrm{Lip}} = \sup_{x \in [0, 1]} \Lambda_f(x)$. -/
lemma lipschitzConst_def (f : I → ℝ) :
    lipschitzConst f = ⨆ x : I, localSlope f x := by
  change PaperLib.Metric.eLipschitzSeminorm f = _
  rw [PaperLib.Metric.eLipschitzSeminorm_def]
  rfl

/-- Pointwise bound $\Lambda_f(x) \le \|f\|_{\mathrm{Lip}}$ at every $x \in [0, 1]$. -/
theorem localSlope_le_lipschitzConst (f : I → ℝ) (x : I) :
    localSlope f x ≤ lipschitzConst f :=
  PaperLib.Metric.globalLocalSlope_le_eLipschitzSeminorm f x

/-- Order characterization of $\|f\|_{\mathrm{Lip}} \le L$ in terms of real absolute differences on
$[0, 1]$. -/
theorem lipschitzConst_le_iff {f : I → ℝ} {L : ℝ≥0∞} :
    lipschitzConst f ≤ L ↔
      ∀ x x' : I,
        ENNReal.ofReal |f x - f x'| ≤ L * ENNReal.ofReal |(x : ℝ) - (x' : ℝ)| := by
  change PaperLib.Metric.eLipschitzSeminorm f ≤ L ↔ _
  rw [PaperLib.Metric.eLipschitzSeminorm_le_iff]
  simp_rw [edist_dist, Subtype.dist_eq, Real.dist_eq]

/-- Infimum characterization: $\|f\|_{\mathrm{Lip}}$ is the smallest $L \in [0, \infty]$ for which
$|f(x) - f(x')| \le L |x - x'|$ holds for all $x, x' \in [0, 1]$. -/
theorem lipschitzConst_eq_sInf (f : I → ℝ) :
    lipschitzConst f =
      sInf {L : ℝ≥0∞ |
        ∀ x x' : I, ENNReal.ofReal |f x - f x'| ≤ L * ENNReal.ofReal |(x : ℝ) - (x' : ℝ)|} :=
  le_antisymm (le_sInf fun _ hL ↦ lipschitzConst_le_iff.mpr hL)
    (sInf_le (lipschitzConst_le_iff.mp le_rfl))

/-- Equivalence between `LipschitzWith K f` and `lipschitzConst f ≤ K` for finite
$K \in \mathbb{R}_{\ge 0}$. -/
theorem lipschitzWith_iff_lipschitzConst_le {f : I → ℝ} {K : ℝ≥0} :
    LipschitzWith K f ↔ lipschitzConst f ≤ K :=
  ⟨fun h ↦ PaperLib.Metric.eLipschitzSeminorm_le_of_lipschitzWith h,
    PaperLib.Metric.lipschitzWith_of_eLipschitzSeminorm_le⟩

@[simp] theorem lipschitzConst_const (c : ℝ) :
    lipschitzConst (fun _ : I ↦ c) = 0 :=
  PaperLib.Metric.eLipschitzSeminorm_const c

@[simp, grind =] theorem lipschitzConst_zero :
    lipschitzConst (0 : I → ℝ) = 0 :=
  PaperLib.Metric.eLipschitzSeminorm_zero

@[simp, grind =] theorem lipschitzConst_neg (f : I → ℝ) :
    lipschitzConst (-f) = lipschitzConst f :=
  PaperLib.Metric.eLipschitzSeminorm_neg f

@[simp] theorem lipschitzConst_add_const (f : I → ℝ) (c : ℝ) :
    lipschitzConst (fun x ↦ f x + c) = lipschitzConst f :=
  PaperLib.Metric.eLipschitzSeminorm_add_const f c

/-- Scalar homogeneity of `lipschitzConst` on `I → ℝ`. -/
@[simp, grind =] theorem lipschitzConst_smul (α : ℝ) (f : I → ℝ) :
    lipschitzConst (α • f) = ENNReal.ofReal |α| * lipschitzConst f := by
  change PaperLib.Metric.eLipschitzSeminorm (α • f) =
    ENNReal.ofReal |α| * PaperLib.Metric.eLipschitzSeminorm f
  simpa only [Real.eNorm_eq_ofReal_abs] using PaperLib.Metric.eLipschitzSeminorm_const_smul α f

/-- Triangle inequality for `lipschitzConst` on `I → ℝ`. -/
theorem lipschitzConst_add_le (f g : I → ℝ) :
    lipschitzConst (f + g) ≤ lipschitzConst f + lipschitzConst g :=
  PaperLib.Metric.eLipschitzSeminorm_add_le f g

@[simp] theorem lipschitzConst_coe :
    lipschitzConst (fun x : I ↦ (x : ℝ)) = 1 :=
  PaperLib.Metric.eLipschitzSeminorm_unitInterval_coe

end SmoothnessFunctionals

/-! ### 2. Total Variation and Anchored Strictly Increasing Partitions -/

section Variation

/-- The extended total variation $V_a^b(f) \in [0, \infty]$ of a function
$f : [a, b] \to \mathbb{R}$ on a closed interval $[a, b]$. -/
def variationOnIcc (a b : ℝ) (f : Set.Icc a b → ℝ) : ℝ≥0∞ :=
  eVariationOn f Set.univ

/-- Explicit equational unfolding of `variationOnIcc`. -/
lemma variationOnIcc_def (a b : ℝ) (f : Set.Icc a b → ℝ) :
    variationOnIcc a b f = eVariationOn f Set.univ := rfl

/-- The extended total variation $V(f) = V_0^1(f) \in [0, \infty]$ of a function
$f : [0, 1] \to \mathbb{R}$. -/
def variation (f : I → ℝ) : ℝ≥0∞ :=
  eVariationOn f Set.univ

/-- Explicit equational unfolding of `variation`. -/
lemma variation_def (f : I → ℝ) :
    variation f = eVariationOn f Set.univ := rfl

/-- Restricting an ambient function $g : \mathbb{R} \to \mathbb{R}$ to $[a, b]$ identifies
`variationOnIcc a b` with `eVariationOn g (Set.Icc a b)`. -/
theorem variationOnIcc_restrict_eq_eVariationOn_Icc (a b : ℝ) (g : ℝ → ℝ) :
    variationOnIcc a b (Set.domRestrict (Set.Icc a b) g) = eVariationOn g (Set.Icc a b) := by
  rw [variationOnIcc_def]
  have hcomp : Set.domRestrict (Set.Icc a b) g = g ∘ (Subtype.val : Set.Icc a b → ℝ) := rfl
  rw [hcomp, eVariationOn.comp_eq_of_monotoneOn g Subtype.val (fun _ _ _ _ h ↦ h),
    Subtype.coe_image_univ]

/-- Restricting an ambient function $g : \mathbb{R} \to \mathbb{R}$ to $I = [0, 1]$ identifies
`variation (Set.domRestrict I g)` with `eVariationOn g I`. -/
theorem variation_restrict_eq_eVariationOn_Icc (g : ℝ → ℝ) :
    variation (Set.domRestrict I g) = eVariationOn g I :=
  variationOnIcc_restrict_eq_eVariationOn_Icc 0 1 g

/-- Exact anchored strictly increasing partition formula on $[a, b]$ ($a \le b$):
$V_a^b(f) = \sup_{a = x_0 < x_1 < \dots < x_n \le b} \sum_{i=1}^n |f(x_i) - f(x_{i-1})|$. -/
theorem variationOnIcc_eq_iSup_strictMono {a b : ℝ} (hab : a ≤ b) (f : Set.Icc a b → ℝ) :
    variationOnIcc a b f =
      ⨆ (n : ℕ) (x : Fin (n + 1) → Set.Icc a b)
        (_ : x 0 = ⟨a, Set.left_mem_Icc.mpr hab⟩ ∧ StrictMono x),
        ∑ i : Fin n, ENNReal.ofReal |f (x i.succ) - f (x i.castSucc)| := by
  let a₀ : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab⟩
  refine le_antisymm ?_ ?_
  · rw [variationOnIcc_def, eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le ?_
    rintro ⟨n, u, hu_strict, _⟩
    have ha₀_le : a₀ ≤ u 0 := (u 0).2.1
    rcases ha₀_le.eq_or_lt with h0eq | h0lt
    · let x : Fin (n + 1) → Set.Icc a b := fun i ↦ u i.val
      have hx0 : x 0 = a₀ := h0eq.symm
      have hx_strict : StrictMono x := fun i j hij ↦
        hu_strict (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij
      have hsum : (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) =
          ∑ i : Fin n, ENNReal.ofReal |f (x i.succ) - f (x i.castSucc)| := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [x, Fin.val_succ, Fin.val_castSucc, edist_dist, Real.dist_eq]
      rw [hsum]
      exact le_iSup_of_le n (le_iSup_of_le x (le_iSup_of_le ⟨hx0, hx_strict⟩ le_rfl))
    · let x : Fin (n + 1 + 1) → Set.Icc a b := Fin.cons a₀ (fun i : Fin (n + 1) ↦ u i.val)
      have hx0 : x 0 = a₀ := rfl
      have hx_strict : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        refine Fin.cases ?_ (fun k ↦ ?_) i
        · simpa [x] using h0lt
        · simpa [x] using hu_strict (Nat.le_of_lt_succ (Nat.lt_succ_of_lt k.isLt))
            (Nat.le_of_lt_succ k.succ.isLt) (Nat.lt_succ_self k.val)
      have hsum : (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) ≤
          ∑ i : Fin (n + 1), ENNReal.ofReal |f (x i.succ) - f (x i.castSucc)| := by
        rw [Fin.sum_univ_succ, ← Fin.sum_univ_eq_sum_range]
        have htail : (∑ i : Fin n, edist (f (u (i.val + 1))) (f (u i.val))) =
            ∑ i : Fin n, ENNReal.ofReal |f (x i.succ.succ) - f (x i.succ.castSucc)| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [x, Fin.cons_succ, Fin.castSucc_succ, Fin.val_succ, Fin.val_castSucc,
            edist_dist, Real.dist_eq]
        rw [htail]
        exact le_add_self
      exact hsum.trans
        (le_iSup_of_le (n + 1) (le_iSup_of_le x (le_iSup_of_le ⟨hx0, hx_strict⟩ le_rfl)))
  · rw [variationOnIcc_def]
    refine iSup_le fun n ↦ iSup_le fun x ↦ iSup_le fun ⟨_, hx_strict⟩ ↦ ?_
    let u : ℕ → Set.Icc a b := fun k ↦ x ⟨min k n, by omega⟩
    have hu : Monotone u := fun k l hkl ↦
      hx_strict.monotone (Fin.mk_le_mk.mpr (min_le_min_right n hkl))
    have hsum : (∑ i : Fin n, ENNReal.ofReal |f (x i.succ) - f (x i.castSucc)|) =
        ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hu0 : u i.val = x i.castSucc := by
        dsimp [u]; congr 1; ext; exact Nat.min_eq_left (Nat.le_of_lt i.isLt)
      have hu1 : u (i.val + 1) = x i.succ := by
        dsimp [u]; congr 1; ext; exact Nat.min_eq_left (Nat.succ_le_of_lt i.isLt)
      rw [hu0, hu1, edist_dist, Real.dist_eq]
    rw [hsum]
    exact eVariationOn.sum_le hu (fun _ ↦ Set.mem_univ _)

/-- Exact anchored strictly increasing partition formula on $I = [0, 1]$:
$V(f) = \sup_{0 = x_0 < x_1 < \dots < x_n \le 1} \sum_{i=1}^n |f(x_i) - f(x_{i-1})|$. -/
theorem variation_eq_iSup_strictMono (f : I → ℝ) :
    variation f =
      ⨆ (n : ℕ) (x : Fin (n + 1) → I) (_ : x 0 = 0 ∧ StrictMono x),
        ∑ i : Fin n, ENNReal.ofReal |f (x i.succ) - f (x i.castSucc)| :=
  variationOnIcc_eq_iSup_strictMono zero_le_one f

@[simp] theorem variation_const (c : ℝ) :
    variation (fun _ : I ↦ c) = 0 := by
  rw [variation_def]
  exact eVariationOn.constant_on (by simp [Set.Subsingleton])

@[simp, grind =] theorem variation_zero :
    variation (0 : I → ℝ) = 0 :=
  variation_const 0

@[simp, grind =] theorem variation_neg (f : I → ℝ) :
    variation (-f) = variation f := by
  rw [variation_def, variation_def, eVariationOn.neg]

@[simp] theorem variation_add_const (f : I → ℝ) (c : ℝ) :
    variation (fun x ↦ f x + c) = variation f := by
  rw [variation_def, variation_def]
  exact eVariationOn.comp_eq_of_edist_eq (g := fun y : ℝ ↦ y + c)
    (fun _ _ _ _ ↦ edist_add_right _ _ _)

/-- Scalar homogeneity of `variation` on `I → ℝ`. -/
@[simp, grind =] theorem variation_smul (α : ℝ) (f : I → ℝ) :
    variation (α • f) = ENNReal.ofReal |α| * variation f := by
  rw [variation_def, variation_def]
  change (⨆ p : ℕ × { u : ℕ → I // Monotone u ∧ ∀ i, u i ∈ (Set.univ : Set I) },
      ∑ i ∈ Finset.range p.1, edist ((α • f) (p.2.1 (i + 1))) ((α • f) (p.2.1 i))) =
    ENNReal.ofReal |α| *
      ⨆ p : ℕ × { u : ℕ → I // Monotone u ∧ ∀ i, u i ∈ (Set.univ : Set I) },
        ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i))
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun p ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, edist_smul₀, ENNReal.smul_def, smul_eq_mul,
    ← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal_abs]

/-- Triangle inequality for `variation` on `I → ℝ`. -/
theorem variation_add_le (f g : I → ℝ) :
    variation (f + g) ≤ variation f + variation g :=
  eVariationOn.add_le

@[simp] theorem variation_coe :
    variation (fun x : I ↦ (x : ℝ)) = 1 :=
  TauCeti.eVariationOn_subtypeVal_unitInterval

end Variation

/-! ### 3. Section 1 Preliminary Identities, Seminorm Calculus, and Inequality Sandwich -/

section PreliminaryIdentities

/-- For any function $g : \mathbb{R} \to \mathbb{R}$ absolutely continuous on $[0, 1]$, the total
variation of $g|_{[0, 1]}$ equals $\int_0^1 |\mathrm{deriv}\, g(x)|\,\mathrm{d}x$. -/
theorem variation_restrict_eq_integral_abs_deriv_of_absolutelyContinuous {g : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g 0 1) :
    variation (Set.domRestrict I g) = ENNReal.ofReal (∫ x in (0 : ℝ)..1, |deriv g x|) := by
  have hbv : eVariationOn g (uIcc 0 1) ≠ ⊤ := hg.boundedVariationOn
  have hint := hg.integral_norm_deriv_eq_eVariationOn_toReal zero_le_one
  simp only [Real.norm_eq_abs] at hint
  rw [variation_restrict_eq_eVariationOn_Icc, hint, uIcc_of_le zero_le_one]
  rw [uIcc_of_le zero_le_one] at hbv
  exact (ENNReal.ofReal_toReal hbv).symm

/-- **Derivative-integral formula for total variation**: if $g : \mathbb{R} \to \mathbb{R}$ is
continuous on $[0, 1]$, has derivative $g'(x)$ at every interior point $x \in (0, 1)$, and $g'$ is
Lebesgue integrable on $[0, 1]$, then
$V(g|_{[0, 1]}) = \int_0^1 |g'(x)|\,\mathrm{d}x$. -/
theorem variation_restrict_eq_integral_abs_deriv {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g I)
    (hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'_int : IntegrableOn g' I volume) :
    variation (Set.domRestrict I g) = ENNReal.ofReal (∫ x in (0 : ℝ)..1, |g' x|) := by
  have hint_ivl : IntervalIntegrable g' volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hg'_int.mono_set Set.Ioc_subset_Icc_self)
  have hac : AbsolutelyContinuousOnInterval g 0 1 := by
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := ∅) ?_ countable_empty ?_ hint_ivl
    · rwa [uIcc_of_le zero_le_one]
    · intro t ht
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one, Set.sdiff_empty] at ht
      exact hg_deriv t ht
  rw [variation_restrict_eq_integral_abs_deriv_of_absolutelyContinuous hac]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne (1 : ℝ)] with x hx1 hx
  rw [uIoc_of_le zero_le_one, Set.mem_Ioc] at hx
  have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  rw [(hg_deriv x hx_ioo).deriv]

/-- Upper bound $V(g|_{[0, 1]}) \le \int_0^1 |g'(x)|\,\mathrm{d}x$ for continuous functions on
$[0, 1]$ with an integrable derivative on $(0, 1)$. -/
theorem variation_restrict_le_integral_abs_deriv {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g I)
    (hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'_int : IntegrableOn g' I volume) :
    variation (Set.domRestrict I g) ≤ ENNReal.ofReal (∫ x in (0 : ℝ)..1, |g' x|) :=
  (variation_restrict_eq_integral_abs_deriv hg_cont hg_deriv hg'_int).le

/-- Total variation is bounded above by the global Lipschitz constant:
$V(f) \le \|f\|_{\mathrm{Lip}}$ for every $f : [0, 1] \to \mathbb{R}$. -/
theorem variation_le_lipschitzConst (f : I → ℝ) :
    variation f ≤ lipschitzConst f := by
  rcases eq_or_ne (lipschitzConst f) ⊤ with htop | hfin
  · rw [htop]
    exact le_top
  · let K : ℝ≥0 := (lipschitzConst f).toNNReal
    have hK : (K : ℝ≥0∞) = lipschitzConst f := ENNReal.coe_toNNReal hfin
    have hlip : LipschitzWith K f :=
      lipschitzWith_iff_lipschitzConst_le.mpr (by rw [hK])
    rw [variation_def, ← hK]
    exact hlip.eVariationOn_unitInterval_le

/-- For any monotone (non-decreasing) function $f : [0, 1] \to \mathbb{R}$,
$V(f) = |f(0) - f(1)|$. -/
theorem variation_eq_of_monotone {f : I → ℝ} (hf : Monotone f) :
    variation f = ENNReal.ofReal |f 0 - f 1| := by
  have huniv : (Set.univ : Set I) ∩ Set.Icc (0 : I) 1 = Set.univ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, x.2.1, x.2.2⟩⟩
  have hvar := (hf.monotoneOn Set.univ).eVariationOn_eq (Set.mem_univ (0 : I))
    (Set.mem_univ (1 : I))
  rw [huniv] at hvar
  rw [variation_def, hvar, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (hf (zero_le_one : (0 : I) ≤ 1)))]

/-- For any antitone (non-increasing) function $f : [0, 1] \to \mathbb{R}$,
$V(f) = |f(0) - f(1)|$. -/
theorem variation_eq_of_antitone {f : I → ℝ} (hf : Antitone f) :
    variation f = ENNReal.ofReal |f 0 - f 1| := by
  have hneg : Monotone (-f) := fun _ _ hxy ↦ neg_le_neg (hf hxy)
  rw [← variation_neg, variation_eq_of_monotone hneg]
  simp only [Pi.neg_apply, neg_sub_neg, abs_sub_comm]

@[simp] theorem strongAvgSmoothness_const (c : ℝ) :
    strongAvgSmoothness (fun _ : I ↦ c) = 0 :=
  PaperLib.MeasureTheory.strongAvgLipschitz_const c (volume : Measure I)

@[simp, grind =] theorem strongAvgSmoothness_zero :
    strongAvgSmoothness (0 : I → ℝ) = 0 :=
  strongAvgSmoothness_const 0

@[simp] theorem weakAvgSmoothness_const (c : ℝ) :
    weakAvgSmoothness (fun _ : I ↦ c) = 0 :=
  PaperLib.MeasureTheory.weakAvgLipschitz_const c (volume : Measure I)

@[simp, grind =] theorem weakAvgSmoothness_zero :
    weakAvgSmoothness (0 : I → ℝ) = 0 :=
  weakAvgSmoothness_const 0

@[simp, grind =] theorem strongAvgSmoothness_neg (f : I → ℝ) :
    strongAvgSmoothness (-f) = strongAvgSmoothness f :=
  PaperLib.MeasureTheory.strongAvgLipschitz_neg f (volume : Measure I)

@[simp, grind =] theorem weakAvgSmoothness_neg (f : I → ℝ) :
    weakAvgSmoothness (-f) = weakAvgSmoothness f :=
  PaperLib.MeasureTheory.weakAvgLipschitz_neg f (volume : Measure I)

@[simp] theorem strongAvgSmoothness_add_const (f : I → ℝ) (c : ℝ) :
    strongAvgSmoothness (fun x ↦ f x + c) = strongAvgSmoothness f :=
  PaperLib.MeasureTheory.strongAvgLipschitz_add_const f c (volume : Measure I)

@[simp] theorem weakAvgSmoothness_add_const (f : I → ℝ) (c : ℝ) :
    weakAvgSmoothness (fun x ↦ f x + c) = weakAvgSmoothness f :=
  PaperLib.MeasureTheory.weakAvgLipschitz_add_const f c (volume : Measure I)

/-- Scalar homogeneity $\|\alpha f\|_{\mathrm{S}} = |\alpha| \cdot \|f\|_{\mathrm{S}}$ for all
$\alpha \in \mathbb{R}$ and $f : [0, 1] \to \mathbb{R}$. -/
@[simp, grind =] theorem strongAvgSmoothness_smul (α : ℝ) (f : I → ℝ) :
    strongAvgSmoothness (α • f) = ENNReal.ofReal |α| * strongAvgSmoothness f := by
  change PaperLib.MeasureTheory.strongAvgLipschitz (α • f) (volume : Measure I) =
    ENNReal.ofReal |α| * PaperLib.MeasureTheory.strongAvgLipschitz f (volume : Measure I)
  simpa only [Real.eNorm_eq_ofReal_abs] using
    PaperLib.MeasureTheory.strongAvgLipschitz_const_smul α f (volume : Measure I)

/-- Scalar homogeneity $\|\alpha f\|_{\mathrm{W}} = |\alpha| \cdot \|f\|_{\mathrm{W}}$ for all
$\alpha \in \mathbb{R}$ and $f : [0, 1] \to \mathbb{R}$. -/
@[simp, grind =] theorem weakAvgSmoothness_smul (α : ℝ) (f : I → ℝ) :
    weakAvgSmoothness (α • f) = ENNReal.ofReal |α| * weakAvgSmoothness f := by
  change PaperLib.MeasureTheory.weakAvgLipschitz (α • f) (volume : Measure I) =
    ENNReal.ofReal |α| * PaperLib.MeasureTheory.weakAvgLipschitz f (volume : Measure I)
  simpa only [Real.eNorm_eq_ofReal_abs] using
    PaperLib.MeasureTheory.weakAvgLipschitz_const_smul α f (volume : Measure I)

/-- Unconditional strong triangle inequality
$\|f + g\|_{\mathrm{S}} \le \|f\|_{\mathrm{S}} + \|g\|_{\mathrm{S}}$ on $[0, 1]$. -/
theorem strongAvgSmoothness_add_le (f g : I → ℝ) :
    strongAvgSmoothness (f + g) ≤ strongAvgSmoothness f + strongAvgSmoothness g :=
  PaperLib.MeasureTheory.strongAvgLipschitz_add_le f g (volume : Measure I)

/-- Weak-$L^1$ quasi-triangle inequality
$\|f + g\|_{\mathrm{W}} \le 2 (\|f\|_{\mathrm{W}} + \|g\|_{\mathrm{W}})$ on $[0, 1]$, inherited from
Hagelstein's weak-$L^1$ bound. -/
theorem weakAvgSmoothness_add_le (f g : I → ℝ) :
    weakAvgSmoothness (f + g) ≤ 2 * (weakAvgSmoothness f + weakAvgSmoothness g) :=
  PaperLib.MeasureTheory.weakAvgLipschitz_add_le f g (volume : Measure I)

/-- Markov bound $\|f\|_{\mathrm{W}} \le \|f\|_{\mathrm{S}}$ on $[0, 1]$. -/
theorem weakAvgSmoothness_le_strongAvgSmoothness (f : I → ℝ) :
    weakAvgSmoothness f ≤ strongAvgSmoothness f :=
  PaperLib.MeasureTheory.weakAvgLipschitz_le_strongAvgLipschitz f (volume : Measure I)

/-- Expectation-by-supremum bound $\|f\|_{\mathrm{S}} \le \|f\|_{\mathrm{Lip}}$ on $[0, 1]$. -/
theorem strongAvgSmoothness_le_lipschitzConst (f : I → ℝ) :
    strongAvgSmoothness f ≤ lipschitzConst f :=
  PaperLib.MeasureTheory.strongAvgLipschitz_le_eLipschitzSeminorm f (volume : Measure I)

@[simp] theorem strongAvgSmoothness_coe :
    strongAvgSmoothness (fun x : I ↦ (x : ℝ)) = 1 :=
  PaperLib.MeasureTheory.strongAvgLipschitz_unitInterval_coe

@[simp] theorem weakAvgSmoothness_coe :
    weakAvgSmoothness (fun x : I ↦ (x : ℝ)) = 1 :=
  PaperLib.MeasureTheory.weakAvgLipschitz_unitInterval_coe

end PreliminaryIdentities

/-! ### 4. Function Classes, Smoothness Balls, Step Functions, and Preliminary Containments -/

section ClassesAndWitnesses

/-- The class $\mathrm{Lip} = \{f : [0, 1] \to \mathbb{R} \mid \|f\|_{\mathrm{Lip}} < \infty\}$ of
globally Lipschitz real-valued functions on $[0, 1]$. -/
def lipschitzClass : Set (I → ℝ) :=
  {f | lipschitzConst f < ⊤}

lemma lipschitzClass_def :
    lipschitzClass = {f : I → ℝ | lipschitzConst f < ⊤} := rfl

@[simp, grind =] theorem mem_lipschitzClass_iff {f : I → ℝ} :
    f ∈ lipschitzClass ↔ lipschitzConst f < ⊤ := Iff.rfl

/-- Membership in `lipschitzClass` coincides with `Metric.IsLipschitz`. -/
theorem mem_lipschitzClass_iff_isLipschitz {f : I → ℝ} :
    f ∈ lipschitzClass ↔ Metric.IsLipschitz f :=
  PaperLib.Metric.eLipschitzSeminorm_lt_top_iff_isLipschitz

/-- The class $\mathrm{BV} = \{f : [0, 1] \to \mathbb{R} \mid V(f) < \infty\}$ of functions of
bounded variation on $[0, 1]$. -/
def boundedVariationClass : Set (I → ℝ) :=
  {f | variation f < ⊤}

lemma boundedVariationClass_def :
    boundedVariationClass = {f : I → ℝ | variation f < ⊤} := rfl

@[simp, grind =] theorem mem_boundedVariationClass_iff {f : I → ℝ} :
    f ∈ boundedVariationClass ↔ variation f < ⊤ := Iff.rfl

/-- Membership in `boundedVariationClass` coincides with `BoundedVariationOn f Set.univ`. -/
theorem mem_boundedVariationClass_iff_boundedVariationOn {f : I → ℝ} :
    f ∈ boundedVariationClass ↔ BoundedVariationOn f Set.univ := by
  rw [mem_boundedVariationClass_iff, variation_def, BoundedVariationOn, lt_top_iff_ne_top]

/-- The strong average smoothness class
$\overline{\mathrm{Lip}}^{\mathsf{s}} = \{f : [0, 1] \to \mathbb{R} \mid
\|f\|_{\mathrm{S}} < \infty\}$. -/
def strongAvgLipschitzClass : Set (I → ℝ) :=
  {f | strongAvgSmoothness f < ⊤}

lemma strongAvgLipschitzClass_def :
    strongAvgLipschitzClass = {f : I → ℝ | strongAvgSmoothness f < ⊤} := rfl

@[simp, grind =] theorem mem_strongAvgLipschitzClass_iff {f : I → ℝ} :
    f ∈ strongAvgLipschitzClass ↔ strongAvgSmoothness f < ⊤ := Iff.rfl

/-- The weak average smoothness class
$\overline{\mathrm{Lip}}^{\mathsf{w}} = \{f : [0, 1] \to \mathbb{R} \mid
\|f\|_{\mathrm{W}} < \infty\}$. -/
def weakAvgLipschitzClass : Set (I → ℝ) :=
  {f | weakAvgSmoothness f < ⊤}

lemma weakAvgLipschitzClass_def :
    weakAvgLipschitzClass = {f : I → ℝ | weakAvgSmoothness f < ⊤} := rfl

@[simp, grind =] theorem mem_weakAvgLipschitzClass_iff {f : I → ℝ} :
    f ∈ weakAvgLipschitzClass ↔ weakAvgSmoothness f < ⊤ := Iff.rfl

/-- The weak average smoothness ball
$F_{\mathrm{W}}(L) = \{f : [0, 1] \to \mathbb{R} \mid \|f\|_{\mathrm{W}} \le L\}$. -/
def weakAvgSmoothnessBall (L : ℝ) : Set (I → ℝ) :=
  {f | weakAvgSmoothness f ≤ ENNReal.ofReal L}

lemma weakAvgSmoothnessBall_def (L : ℝ) :
    weakAvgSmoothnessBall L = {f : I → ℝ | weakAvgSmoothness f ≤ ENNReal.ofReal L} := rfl

@[simp, grind =] theorem mem_weakAvgSmoothnessBall_iff {L : ℝ} {f : I → ℝ} :
    f ∈ weakAvgSmoothnessBall L ↔ weakAvgSmoothness f ≤ ENNReal.ofReal L := Iff.rfl

/-- The strong average smoothness ball
$F_{\mathrm{S}}(L) = \{f : [0, 1] \to \mathbb{R} \mid \|f\|_{\mathrm{S}} \le L\}$. -/
def strongAvgSmoothnessBall (L : ℝ) : Set (I → ℝ) :=
  {f | strongAvgSmoothness f ≤ ENNReal.ofReal L}

lemma strongAvgSmoothnessBall_def (L : ℝ) :
    strongAvgSmoothnessBall L = {f : I → ℝ | strongAvgSmoothness f ≤ ENNReal.ofReal L} := rfl

@[simp, grind =] theorem mem_strongAvgSmoothnessBall_iff {L : ℝ} {f : I → ℝ} :
    f ∈ strongAvgSmoothnessBall L ↔ strongAvgSmoothness f ≤ ENNReal.ofReal L := Iff.rfl

/-- The canonical indicator step function $\mathbf{1}_{[x > 1/2]}$ on $[0, 1]$. -/
def stepHalf (x : I) : ℝ :=
  if (1 / 2 : ℝ) < (x : ℝ) then 1 else 0

lemma stepHalf_def (x : I) :
    stepHalf x = if (1 / 2 : ℝ) < (x : ℝ) then 1 else 0 := rfl

@[simp] theorem stepHalf_zero : stepHalf 0 = 0 := by
  norm_num [stepHalf_def]

@[simp] theorem stepHalf_one : stepHalf 1 = 1 := by
  norm_num [stepHalf_def]

theorem stepHalf_of_le {x : I} (hx : (x : ℝ) ≤ 1 / 2) : stepHalf x = 0 := by
  rw [stepHalf_def]; split_ifs <;> linarith

theorem stepHalf_of_gt {x : I} (hx : (1 / 2 : ℝ) < (x : ℝ)) : stepHalf x = 1 := by
  rw [stepHalf_def]; split_ifs; linarith

/-- The right-continuous indicator step function $\mathbf{1}_{[x \ge 1/2]}$ on $[0, 1]$. -/
def stepHalfRight (x : I) : ℝ :=
  if (1 / 2 : ℝ) ≤ (x : ℝ) then 1 else 0

lemma stepHalfRight_def (x : I) :
    stepHalfRight x = if (1 / 2 : ℝ) ≤ (x : ℝ) then 1 else 0 := rfl

@[simp] theorem stepHalfRight_zero : stepHalfRight 0 = 0 := by
  norm_num [stepHalfRight_def]

@[simp] theorem stepHalfRight_one : stepHalfRight 1 = 1 := by
  norm_num [stepHalfRight_def]

theorem stepHalfRight_of_lt {x : I} (hx : (x : ℝ) < 1 / 2) : stepHalfRight x = 0 := by
  rw [stepHalfRight_def]; split_ifs <;> linarith

theorem stepHalfRight_of_ge {x : I} (hx : (1 / 2 : ℝ) ≤ (x : ℝ)) : stepHalfRight x = 1 := by
  rw [stepHalfRight_def]; split_ifs; linarith

/-- `stepHalf` is monotone non-decreasing on $[0, 1]$. -/
theorem monotone_stepHalf : Monotone stepHalf := by
  intro x y hxy
  rw [stepHalf_def, stepHalf_def]
  split_ifs with hx hy
  · exact le_rfl
  · exact (hy (hx.trans_le (Subtype.coe_le_coe.mpr hxy))).elim
  · exact zero_le_one
  · exact le_rfl

/-- `stepHalfRight` is monotone non-decreasing on $[0, 1]$. -/
theorem monotone_stepHalfRight : Monotone stepHalfRight := by
  intro x y hxy
  rw [stepHalfRight_def, stepHalfRight_def]
  split_ifs with hx hy
  · exact le_rfl
  · exact (hy (hx.trans (Subtype.coe_le_coe.mpr hxy))).elim
  · exact zero_le_one
  · exact le_rfl

/-- `stepHalfRight` is right-continuous at every point $x \in [0, 1]$. -/
theorem rightContinuous_stepHalfRight :
    ∀ x : I, ContinuousWithinAt stepHalfRight (Set.Ici x) x := by
  intro x
  rcases le_or_gt (1 / 2 : ℝ) (x : ℝ) with hx | hx
  · refine continuousWithinAt_const.congr (fun y hy ↦ ?_) (stepHalfRight_of_ge hx)
    exact stepHalfRight_of_ge (hx.trans (Subtype.coe_le_coe.mpr hy))
  · let mid : I := ⟨1 / 2, by constructor <;> norm_num⟩
    have hmem : Set.Iio mid ∈ 𝓝 x := Iio_mem_nhds (Subtype.mk_lt_mk.mpr hx)
    have hcont : ContinuousAt stepHalfRight x :=
      continuousAt_const.congr (Filter.eventuallyEq_of_mem hmem fun y hy ↦
        (stepHalfRight_of_lt (Subtype.mk_lt_mk.mp hy)).symm)
    exact hcont.continuousWithinAt

/-- The indicator step function `stepHalf` has total variation $1$. -/
@[simp] theorem variation_stepHalf : variation stepHalf = 1 := by
  rw [variation_eq_of_monotone monotone_stepHalf, stepHalf_zero, stepHalf_one]
  norm_num

/-- The right-continuous step function `stepHalfRight` has total variation $1$. -/
@[simp] theorem variation_stepHalfRight : variation stepHalfRight = 1 := by
  rw [variation_eq_of_monotone monotone_stepHalfRight, stepHalfRight_zero, stepHalfRight_one]
  norm_num

/-- The indicator step function `stepHalf` has infinite global Lipschitz constant. -/
@[simp] theorem lipschitzConst_stepHalf : lipschitzConst stepHalf = ⊤ := by
  let mid : I := ⟨1 / 2, by constructor <;> norm_num⟩
  suffices hslope : localSlope stepHalf mid = ⊤ from
    top_unique (hslope.symm.trans_le (localSlope_le_lipschitzConst stepHalf mid))
  rw [eq_top_iff, ← ENNReal.iSup_natCast]
  refine iSup_le fun n ↦ ?_
  let m : ℝ := 2 * ((n : ℝ) + 1)
  have hm_pos : 0 < m := by positivity
  have hm_ge_two : (2 : ℝ) ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hinv_le : 1 / m ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hm_ge_two
  let y : I := ⟨1 / 2 + 1 / m, ⟨by positivity, by linarith⟩⟩
  have hmid_val : stepHalf mid = 0 := stepHalf_of_le le_rfl
  have hy_val : stepHalf y = 1 := stepHalf_of_gt (by dsimp [y]; linarith [one_div_pos.mpr hm_pos])
  have hdist : dist mid y = 1 / m := by
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp [mid, y]
    rw [show (1 / 2 : ℝ) - (1 / 2 + 1 / m) = -(1 / m) by ring, abs_neg,
      abs_of_pos (one_div_pos.mpr hm_pos)]
  have hnum : edist (stepHalf mid) (stepHalf y) = 1 := by
    rw [edist_dist, Real.dist_eq, hmid_val, hy_val]
    norm_num
  have hquot : edist (stepHalf mid) (stepHalf y) / edist mid y = ENNReal.ofReal m := by
    rw [hnum, edist_dist, hdist, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_div_of_pos (one_div_pos.mpr hm_pos)]
    congr 1
    field_simp
  have hcast : (n : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    have hle : (n : ℝ) ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hle
  exact (hcast.trans_eq hquot.symm).trans (edist_div_le_localSlope stepHalf mid y)

/-- Inclusion $\mathrm{Lip} \subseteq \mathrm{BV}$ on $[0, 1]$. -/
theorem lipschitzClass_subset_boundedVariationClass :
    lipschitzClass ⊆ boundedVariationClass :=
  fun f hf ↦ (variation_le_lipschitzConst f).trans_lt hf

/-- Strict containment $\mathrm{Lip} \subsetneq \mathrm{BV}$ on $[0, 1]$, witnessed by
`stepHalf`. -/
theorem lipschitzClass_ssubset_boundedVariationClass :
    lipschitzClass ⊂ boundedVariationClass := by
  refine ⟨lipschitzClass_subset_boundedVariationClass, fun hsub ↦ ?_⟩
  have hbv : stepHalf ∈ boundedVariationClass := by simp
  have hnlip : stepHalf ∉ lipschitzClass := by simp
  exact hnlip (hsub hbv)

/-- Inclusion $\mathrm{Lip} \subseteq \overline{\mathrm{Lip}}^{\mathsf{s}}$ on $[0, 1]$. -/
theorem lipschitzClass_subset_strongAvgLipschitzClass :
    lipschitzClass ⊆ strongAvgLipschitzClass :=
  fun f hf ↦ (strongAvgSmoothness_le_lipschitzConst f).trans_lt hf

/-- Inclusion $\overline{\mathrm{Lip}}^{\mathsf{s}} \subseteq \overline{\mathrm{Lip}}^{\mathsf{w}}$
on $[0, 1]$. -/
theorem strongAvgLipschitzClass_subset_weakAvgLipschitzClass :
    strongAvgLipschitzClass ⊆ weakAvgLipschitzClass :=
  fun f hf ↦ (weakAvgSmoothness_le_strongAvgSmoothness f).trans_lt hf

/-- Strict containment $\mathrm{Lip} \subsetneq \overline{\mathrm{Lip}}^{\mathsf{s}}$ on $[0, 1]$,
witnessed by $x \mapsto \sqrt{x}$. -/
theorem lipschitzClass_ssubset_strongAvgLipschitzClass :
    lipschitzClass ⊂ strongAvgLipschitzClass := by
  refine ⟨lipschitzClass_subset_strongAvgLipschitzClass, fun hsub ↦ ?_⟩
  let f : I → ℝ := fun x ↦ Real.sqrt (x : ℝ)
  have hs : f ∈ strongAvgLipschitzClass := by
    rw [mem_strongAvgLipschitzClass_iff]
    exact PaperLib.MeasureTheory.strongAvgLipschitz_unitInterval_sqrt_lt_top
  have hnlip : f ∉ lipschitzClass := by
    rw [mem_lipschitzClass_iff]
    change ¬ PaperLib.Metric.eLipschitzSeminorm f < ⊤
    simp [f]
  exact hnlip (hsub hs)

end ClassesAndWitnesses

/-! ### 5. Fat-Shattering Dimension Minimax-Margin Bridge on `[0, 1]` -/

section FatShatteringBridge

private lemma injective_of_minimax_margin_ge {m : ℕ} {F : Set (I → ℝ)} {γ : ℝ} (hγ : 0 < γ)
    {x : Fin m → I}
    (hx : (γ : EReal) ≤ ⨆ r : Fin m → ℝ, ⨅ y : Fin m → ℤˣ, ⨆ f ∈ F, ⨅ i : Fin m,
      (((y i : ℤ) : ℝ) * (f (x i) - r i) : EReal)) :
    Function.Injective x := by
  have hlt : ((γ / 2 : ℝ) : EReal) <
      ⨆ r : Fin m → ℝ, ⨅ y : Fin m → ℤˣ, ⨆ f ∈ F, ⨅ i : Fin m,
        (((y i : ℤ) : ℝ) * (f (x i) - r i) : EReal) :=
    (EReal.coe_lt_coe_iff.mpr (half_lt_self hγ)).trans_le hx
  rw [lt_iSup_iff] at hlt
  obtain ⟨r, hr⟩ := hlt
  have hrealize : ∀ y : Fin m → ℤˣ, ∃ f ∈ F, ∀ i : Fin m,
      γ / 2 ≤ ((y i : ℤ) : ℝ) * (f (x i) - r i) := fun y ↦ by
    have hy := hr.trans_le (iInf_le _ y)
    rw [lt_iSup_iff] at hy
    obtain ⟨f, hf⟩ := hy
    rw [lt_iSup_iff] at hf
    obtain ⟨hf_mem, hfx⟩ := hf
    exact ⟨f, hf_mem, fun i ↦ (EReal.coe_lt_coe_iff.mp (hfx.trans_le (iInf_le _ i))).le⟩
  have haux {i j : Fin m} (hne : i ≠ j) (hxij : x i = x j) (hrij : r i ≤ r j) : False := by
    obtain ⟨f, _, hfx⟩ := hrealize (fun k ↦ if k = i then -1 else 1)
    have hi := hfx i
    have hj := hfx j
    simp only [↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
      one_mul, hne.symm] at hi hj
    rw [hxij] at hi
    linarith
  intro i j hxij
  by_contra hne
  exact (le_total (r i) (r j)).elim (haux hne hxij) (haux (Ne.symm hne) hxij.symm)

/-- For $\gamma > 0$ and any function class $F \subseteq ([0, 1] \to \mathbb{R})$,
`ProbabilityTheory.supFatShatteringDim γ F` equals the supremum of $m \in \mathbb{N}$ admitting an
injective $m$-tuple $x_1, \dots, x_m \in [0, 1]$ with minimax shattering margin
$\sup_{r \in \mathbb{R}^m} \min_{y \in \{-1, 1\}^m} \sup_{f \in F}
\min_{i \in [m]} y_i (f(x_i) - r_i) \ge \gamma$. -/
theorem supFatShatteringDim_eq_sSup_fin_unitInterval {F : Set (I → ℝ)} {γ : ℝ} (hγ : 0 < γ) :
    ProbabilityTheory.supFatShatteringDim γ F =
      sSup ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ |
        ∃ x : Fin m → I, Function.Injective x ∧
          (γ : EReal) ≤ ⨆ r : Fin m → ℝ, ⨅ y : Fin m → ℤˣ, ⨆ f ∈ F, ⨅ i : Fin m,
            (((y i : ℤ) : ℝ) * (f (x i) - r i) : EReal)}) := by
  rw [ProbabilityTheory.supFatShatteringDim_eq_sSup_fin hγ]
  congr 2
  ext m
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, injective_of_minimax_margin_ge hγ hx, hx⟩,
    fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩

end FatShatteringBridge

end Papers.arxiv_2506_16930
