module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław M. S. Halkiewicz, "Compatibility
   and Exclusivity of Loss Functions under Statistical Optimality", arXiv:2507.12447v5,
   https://arxiv.org/abs/2507.12447. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.MarginLoss
public import Papers.arxiv_2507_12447.Setup
public import Papers.arxiv_2507_12447.Exclusivity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Margin Losses and Score-Level Exclusivity

Section 3.2 (`\label{subsec:margin}`, Assumption 2 `\label{ass:richness}`, Theorem 2
`\label{thm:margin}`, the logistic family, and the constant-$\eta$ richness counterexample,
lines 238–277) of Halkiewicz (`arXiv:2507.12447v5`,
`metrika-manuscript.tex`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): binary labels $Y \in \{-1, +1\}$, margin losses
$L_\phi(y, t) = \phi(yt)$, conditional margin risk $C_\eta(t) = \eta \phi(t) + (1 - \eta)\phi(-t)$,
equivalence of posterior Bayes optimality (`posteriorBayesOptimality`) and a.e. minimization of
$C_{\eta(x)}$ (`scoreBayesOptimality`), regular margin losses (`IsRegularMarginLoss`, convex $C^1$
strictly decreasing without strict convexity) with margin invariant $H_\phi(t) =
\phi'(-t)/\phi'(t)$,
Assumption 2 (`IsRichClassProb`), Theorem 2 (`thm_margin_invariants`), the logistic family
(`logisticLoss`), the unconditional witness on `volume.restrict (Set.Ioo (0 : ℝ) 1)`, and the
constant-$\eta \equiv 1/2$ counterexample.
-/

public section

open MeasureTheory Set Filter Topology PaperLib
open scoped ENNReal

namespace Papers.arxiv_2507_12447

/-! ### Binary labels, margin losses, and score-level posterior Bayes optimality -/

/-- Binary classification labels $Y \in \{-1, +1\}$ (`\label{subsec:margin}`). -/
inductive BinaryLabel : Type
  /-- Negative binary label $-1$. -/
  | neg
  /-- Positive binary label $+1$. -/
  | pos
  deriving DecidableEq, Repr

instance instMeasurableSpaceBinaryLabel : MeasurableSpace BinaryLabel := ⊤
instance instDiscreteMeasurableSpaceBinaryLabel : DiscreteMeasurableSpace BinaryLabel :=
  ⟨fun _ ↦ trivial⟩

/-- Numeric sign embedding $\{-1, +1\} \subset \mathbb{R}$ of a binary label. -/
def BinaryLabel.toSign : BinaryLabel → ℝ
  | .neg => -1
  | .pos => 1

@[simp] theorem BinaryLabel.toSign_neg : BinaryLabel.neg.toSign = -1 := by
  unfold BinaryLabel.toSign; rfl
@[simp] theorem BinaryLabel.toSign_pos : BinaryLabel.pos.toSign = 1 := by
  unfold BinaryLabel.toSign; rfl

/-- Hard classifier $\mathrm{sign}(f(x)) \in \{-1, +1\}$ induced by a score rule $f$. -/
noncomputable def signClassifier {𝒳 : Type*} (f : 𝒳 → ℝ) (x : 𝒳) : BinaryLabel :=
  if 0 ≤ f x then .pos else .neg
theorem signClassifier_def {𝒳 : Type*} (f : 𝒳 → ℝ) (x : 𝒳) :
    signClassifier f x = if 0 ≤ f x then .pos else .neg := by unfold signClassifier; rfl

/-- Margin loss $L_\phi(y, t) = \phi(y t)$ as a `Loss BinaryLabel ℝ` (`\label{subsec:margin}`). -/
def marginLoss (φ : ℝ → ℝ) (hc : Continuous φ) (hnn : ∀ t : ℝ, 0 ≤ φ t) :
    Loss BinaryLabel ℝ where
  toFun y t := φ (y.toSign * t)
  measurable_toFun :=
    hc.measurable.comp
      (((Measurable.of_discrete (f := BinaryLabel.toSign)).comp measurable_fst).mul measurable_snd)
  nonneg y t := hnn (y.toSign * t)
  continuous_snd _ := hc.comp (continuous_const.mul continuous_id)

@[simp] theorem marginLoss_apply (φ : ℝ → ℝ) (hc : Continuous φ) (hnn : ∀ t : ℝ, 0 ≤ φ t)
    (y : BinaryLabel) (t : ℝ) : marginLoss φ hc hnn y t = φ (y.toSign * t) := by
  unfold marginLoss; rfl
theorem marginLoss_pos (φ : ℝ → ℝ) (hc : Continuous φ) (hnn : ∀ t : ℝ, 0 ≤ φ t) (t : ℝ) :
    marginLoss φ hc hnn .pos t = φ t := by simp
theorem marginLoss_neg (φ : ℝ → ℝ) (hc : Continuous φ) (hnn : ∀ t : ℝ, 0 ≤ φ t) (t : ℝ) :
    marginLoss φ hc hnn .neg t = φ (-t) := by simp

/-- Conditional margin risk $C_\eta(t) := \eta \phi(t) + (1 - \eta)\phi(-t)$
(`\label{subsec:margin}`). -/
abbrev condMarginRisk (φ : ℝ → ℝ) (η t : ℝ) : ℝ :=
  Statistics.binaryConditionalRisk φ η t
theorem condMarginRisk_def (φ : ℝ → ℝ) (η t : ℝ) :
    condMarginRisk φ η t = η * φ t + (1 - η) * φ (-t) :=
  Statistics.binaryConditionalRisk_def φ η t
theorem condMarginRisk_smul (c : ℝ) (φ : ℝ → ℝ) (η t : ℝ) :
    condMarginRisk (fun u ↦ c * φ u) η t = c * condMarginRisk φ η t := by
  simp only [condMarginRisk_def]; ring

theorem condMarginRisk_nonneg {φ : ℝ → ℝ} (hnn : ∀ u : ℝ, 0 ≤ φ u)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (t : ℝ) : 0 ≤ condMarginRisk φ η t := by
  rw [condMarginRisk_def]
  exact add_nonneg (mul_nonneg hη₀ (hnn t)) (mul_nonneg (sub_nonneg.mpr hη₁) (hnn (-t)))

/-- Posterior label distribution $\Pi_x = \eta(x)\,\delta_{+1} + (1 - \eta(x))\,\delta_{-1}$. -/
noncomputable def binaryPosterior {𝒳 : Type*} (η : 𝒳 → ℝ) (x : 𝒳) : Measure BinaryLabel :=
  ENNReal.ofReal (η x) • Measure.dirac .pos + ENNReal.ofReal (1 - η x) • Measure.dirac .neg
theorem binaryPosterior_def {𝒳 : Type*} (η : 𝒳 → ℝ) (x : 𝒳) :
    binaryPosterior η x =
      ENNReal.ofReal (η x) • Measure.dirac .pos +
        ENNReal.ofReal (1 - η x) • Measure.dirac .neg := by unfold binaryPosterior; rfl

theorem isProbabilityMeasure_binaryPosterior {𝒳 : Type*} {η : 𝒳 → ℝ} {x : 𝒳}
    (hη₀ : 0 ≤ η x) (hη₁ : η x ≤ 1) : IsProbabilityMeasure (binaryPosterior η x) := by
  refine ⟨?_⟩
  rw [binaryPosterior_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hη₀ (sub_nonneg.mpr hη₁), add_sub_cancel, ENNReal.ofReal_one]

theorem posteriorRisk_binaryPosterior {𝒳 : Type*} (η : 𝒳 → ℝ) (L : Loss BinaryLabel ℝ)
    {x : 𝒳} (hη₀ : 0 ≤ η x) (hη₁ : η x ≤ 1) (t : ℝ) :
    posteriorRisk (binaryPosterior η) L x t =
      ENNReal.ofReal (η x * L .pos t + (1 - η x) * L .neg t) := by
  have hm : Measurable (fun y : BinaryLabel ↦ ENNReal.ofReal (L y t)) := Measurable.of_discrete
  rw [posteriorRisk_def, binaryPosterior_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' .pos hm, lintegral_dirac' .neg hm, smul_eq_mul,
    smul_eq_mul, ← ENNReal.ofReal_mul hη₀, ← ENNReal.ofReal_mul (sub_nonneg.mpr hη₁),
    ← ENNReal.ofReal_add (mul_nonneg hη₀ (L.nonneg .pos t))
      (mul_nonneg (sub_nonneg.mpr hη₁) (L.nonneg .neg t))]

theorem posteriorRisk_binaryPosterior_marginLoss {𝒳 : Type*} (η : 𝒳 → ℝ)
    {φ : ℝ → ℝ} (hc : Continuous φ) (hnn : ∀ u : ℝ, 0 ≤ φ u)
    {x : 𝒳} (hη₀ : 0 ≤ η x) (hη₁ : η x ≤ 1) (t : ℝ) :
    posteriorRisk (binaryPosterior η) (marginLoss φ hc hnn) x t =
      ENNReal.ofReal (condMarginRisk φ (η x) t) := by
  rw [posteriorRisk_binaryPosterior η _ hη₀ hη₁ t, marginLoss_pos, marginLoss_neg,
    condMarginRisk_def]

/-- Score-level posterior Bayes optimality operator $\mathcal{O}_{\mathrm{score}}$ on binary losses
and $P_X$-a.e. measurable score rules (`\label{thm:margin}`). -/
noncomputable def scoreBayesOptimality {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (η : 𝒳 → ℝ) :
    OptimalityOperator (Loss BinaryLabel ℝ) (DecisionRuleAE P_X ℝ) :=
  posteriorBayesOptimality P_X (binaryPosterior η) Set.univ
theorem scoreBayesOptimality_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (η : 𝒳 → ℝ) :
    scoreBayesOptimality P_X η = posteriorBayesOptimality P_X (binaryPosterior η) Set.univ := by
  unfold scoreBayesOptimality; rfl

/-- On a margin loss $L_\phi$ with $\eta(X) \in (0, 1)$ $P_X$-a.e., membership in
`scoreBayesOptimality P_X η (marginLoss φ hc hnn)` is equivalent to a.e. minimization of
$C_{\eta(x)}$ (`\label{thm:margin}`). -/
theorem toAE_mem_scoreBayesOptimality_marginLoss_iff {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P_X : Measure 𝒳} {η : 𝒳 → ℝ} (hη : ∀ᵐ x ∂P_X, η x ∈ Set.Ioo (0 : ℝ) 1)
    {φ : ℝ → ℝ} (hc : Continuous φ) (hnn : ∀ u : ℝ, 0 ≤ φ u) (f : DecisionRule 𝒳 ℝ) :
    f.toAE P_X ∈ scoreBayesOptimality P_X η (marginLoss φ hc hnn) ↔
      ∀ᵐ x ∂P_X, IsMinOn (condMarginRisk φ (η x)) Set.univ (f x) := by
  rw [scoreBayesOptimality_def, toAE_mem_posteriorBayesOptimality_iff]
  simp only [Set.mem_univ, true_and]
  refine ⟨fun hmin ↦ ?_, fun hmin ↦ ?_⟩
  · filter_upwards [hη, hmin] with x hx hminx t _
    have hle := hminx t
    rwa [posteriorRisk_binaryPosterior_marginLoss η hc hnn hx.1.le hx.2.le,
      posteriorRisk_binaryPosterior_marginLoss η hc hnn hx.1.le hx.2.le,
      ENNReal.ofReal_le_ofReal_iff (condMarginRisk_nonneg hnn hx.1.le hx.2.le t)] at hle
  · filter_upwards [hη, hmin] with x hx hminx t
    rw [posteriorRisk_binaryPosterior_marginLoss η hc hnn hx.1.le hx.2.le,
      posteriorRisk_binaryPosterior_marginLoss η hc hnn hx.1.le hx.2.le]
    exact ENNReal.ofReal_le_ofReal (hminx (Set.mem_univ t))

/-- Exact identification of `posteriorBayesOptimality P_X (binaryPosterior η) Set.univ` on
`marginLoss φ` with a.e. minimizers of $C_{\eta(x)}$ (`\label{thm:margin}`). -/
theorem scoreBayesOptimality_marginLoss_eq {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P_X : Measure 𝒳} {η : 𝒳 → ℝ} (hη : ∀ᵐ x ∂P_X, η x ∈ Set.Ioo (0 : ℝ) 1)
    {φ : ℝ → ℝ} (hc : Continuous φ) (hnn : ∀ u : ℝ, 0 ≤ φ u) :
    scoreBayesOptimality P_X η (marginLoss φ hc hnn) =
      {d | ∃ f : DecisionRule 𝒳 ℝ, f.toAE P_X = d ∧
        ∀ᵐ x ∂P_X, IsMinOn (condMarginRisk φ (η x)) Set.univ (f x)} := by
  ext d
  induction d using DecisionRuleAE.inductionOn with
  | _ f =>
    rw [toAE_mem_scoreBayesOptimality_marginLoss_iff hη hc hnn f]
    refine ⟨fun h ↦ ⟨f, rfl, h⟩, fun ⟨g, hEq, hmin⟩ ↦ ?_⟩
    filter_upwards [DecisionRule.toAE_eq_iff.mp hEq, hmin] with x hx hminx; rwa [← hx]

/-! ### Regular margin losses and margin invariant (`\label{subsec:margin}`) -/

/-- The margin invariant $H_\phi(t) := \phi'(-t) / \phi'(t)$ (`\label{subsec:margin}`). -/
noncomputable def marginInvariant (φ : ℝ → ℝ) (t : ℝ) : ℝ := deriv φ (-t) / deriv φ t
theorem marginInvariant_def (φ : ℝ → ℝ) (t : ℝ) :
    marginInvariant φ t = deriv φ (-t) / deriv φ t := by unfold marginInvariant; rfl

/-- Regular margin loss predicate (`\label{subsec:margin}`, lines 244–248): $\phi : \mathbb{R} \to
[0, \infty)$ is convex, $C^1$, and strictly decreasing, and $H_\phi(t) = \phi'(-t)/\phi'(t)$ is a
strictly increasing bijection $\mathbb{R} \to (0, \infty)$. -/
def IsRegularMarginLoss (φ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ φ t) ∧ ConvexOn ℝ Set.univ φ ∧ ContDiff ℝ 1 φ ∧ StrictAnti φ ∧
    StrictMono (marginInvariant φ) ∧ Set.BijOn (marginInvariant φ) Set.univ (Set.Ioi (0 : ℝ))
theorem isRegularMarginLoss_def (φ : ℝ → ℝ) :
    IsRegularMarginLoss φ ↔
      (∀ t : ℝ, 0 ≤ φ t) ∧ ConvexOn ℝ Set.univ φ ∧ ContDiff ℝ 1 φ ∧ StrictAnti φ ∧
        StrictMono (marginInvariant φ) ∧
          Set.BijOn (marginInvariant φ) Set.univ (Set.Ioi (0 : ℝ)) := by
  unfold IsRegularMarginLoss; rfl
theorem isRegularMarginLoss_iff {φ : ℝ → ℝ} :
    IsRegularMarginLoss φ ↔
      (∀ t : ℝ, 0 ≤ φ t) ∧ ConvexOn ℝ Set.univ φ ∧ ContDiff ℝ 1 φ ∧ StrictAnti φ ∧
        StrictMono (marginInvariant φ) ∧
          Set.BijOn (marginInvariant φ) Set.univ (Set.Ioi (0 : ℝ)) := by
  unfold IsRegularMarginLoss; rfl

namespace IsRegularMarginLoss

variable {φ : ℝ → ℝ} (hφ : IsRegularMarginLoss φ)
include hφ

theorem nonneg (t : ℝ) : 0 ≤ φ t := (isRegularMarginLoss_iff.mp hφ).1 t
theorem convexOn : ConvexOn ℝ Set.univ φ := (isRegularMarginLoss_iff.mp hφ).2.1
theorem contDiff : ContDiff ℝ 1 φ := (isRegularMarginLoss_iff.mp hφ).2.2.1
theorem strictAnti : StrictAnti φ := (isRegularMarginLoss_iff.mp hφ).2.2.2.1
theorem strictMono_marginInvariant : StrictMono (marginInvariant φ) :=
  (isRegularMarginLoss_iff.mp hφ).2.2.2.2.1
theorem bijOn_marginInvariant : Set.BijOn (marginInvariant φ) Set.univ (Set.Ioi (0 : ℝ)) :=
  (isRegularMarginLoss_iff.mp hφ).2.2.2.2.2
theorem differentiable : Differentiable ℝ φ := hφ.contDiff.differentiable (by decide)
theorem continuous : Continuous φ := hφ.contDiff.continuous
theorem continuous_deriv : Continuous (deriv φ) := hφ.contDiff.continuous_deriv_one

/-- Every regular margin loss satisfies $\phi'(t) < 0$ everywhere: by convexity,
$\phi'(t) \le \phi(t + 1) - \phi(t) < 0$ (`\label{subsec:margin}`, line 248). -/
theorem deriv_neg (t : ℝ) : deriv φ t < 0 := by
  have hle : deriv φ t ≤ slope φ t (t + 1) :=
    hφ.convexOn.le_slope_of_hasDerivAt (Set.mem_univ t) (Set.mem_univ (t + 1)) (by linarith)
      (hφ.differentiable t).hasDerivAt
  rw [slope_def_field, show (t + 1) - t = 1 by ring, div_one] at hle
  linarith [hφ.strictAnti (show t < t + 1 by linarith)]

theorem deriv_ne_zero (t : ℝ) : deriv φ t ≠ 0 := (hφ.deriv_neg t).ne
theorem marginInvariant_pos (t : ℝ) : 0 < marginInvariant φ t :=
  hφ.bijOn_marginInvariant.mapsTo (Set.mem_univ t)

theorem continuous_marginInvariant : Continuous (marginInvariant φ) := by
  rw [show marginInvariant φ = fun t ↦ deriv φ (-t) / deriv φ t from
    funext (marginInvariant_def φ)]
  exact (hφ.continuous_deriv.comp continuous_neg).div hφ.continuous_deriv hφ.deriv_ne_zero

/-- Positive scaling preserves the margin invariant $H_{c\phi} = H_\phi$
(`\label{subsec:margin}`). -/
theorem marginInvariant_smulPos {c : ℝ} (hc : 0 < c) :
    marginInvariant (fun t ↦ c * φ t) = marginInvariant φ := by
  ext t
  rw [marginInvariant_def, marginInvariant_def,
    deriv_const_mul c (hφ.differentiable (-t)), deriv_const_mul c (hφ.differentiable t)]
  exact mul_div_mul_left _ _ hc.ne'

/-- Positive scalar multiples preserve regularity of a margin loss. -/
theorem smulPos {c : ℝ} (hc : 0 < c) : IsRegularMarginLoss (fun t ↦ c * φ t) := by
  have hconv : ConvexOn ℝ Set.univ (fun t ↦ c * φ t) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      calc c * φ (a • x + b • y)
          ≤ c * (a • φ x + b • φ y) :=
            mul_le_mul_of_nonneg_left (hφ.convexOn.2 trivial trivial ha hb hab) hc.le
        _ = a • (c * φ x) + b • (c * φ y) := by simp only [smul_eq_mul]; ring⟩
  refine isRegularMarginLoss_iff.mpr ⟨fun t ↦ mul_nonneg hc.le (hφ.nonneg t), hconv,
    contDiff_const.mul hφ.contDiff, fun _ _ hxy ↦ mul_lt_mul_of_pos_left (hφ.strictAnti hxy) hc,
    ?_, ?_⟩
  · rw [hφ.marginInvariant_smulPos hc]; exact hφ.strictMono_marginInvariant
  · rw [hφ.marginInvariant_smulPos hc]; exact hφ.bijOn_marginInvariant

end IsRegularMarginLoss

/-! ### First-order condition and unique Bayes score (`\label{eq:margin-foc}`) -/

/-- Exact derivative of $C_\eta(t) = \eta \phi(t) + (1 - \eta)\phi(-t)$
(`\label{eq:margin-foc}`). -/
theorem hasDerivAt_condMarginRisk {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (η t : ℝ) :
    HasDerivAt (condMarginRisk φ η) (η * deriv φ t - (1 - η) * deriv φ (-t)) t := by
  rw [show condMarginRisk φ η = fun u ↦ η * φ u + (1 - η) * φ (-u) from
    funext (condMarginRisk_def φ η)]
  have h1 := (hφ t).hasDerivAt.const_mul η
  have h2 := ((hφ (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).const_mul (1 - η)
  exact (h1.add h2).congr_deriv (by ring)

theorem deriv_condMarginRisk {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (η t : ℝ) :
    deriv (condMarginRisk φ η) t = η * deriv φ t - (1 - η) * deriv φ (-t) :=
  (hasDerivAt_condMarginRisk hφ η t).deriv

section RegularMinimization

variable {φ : ℝ → ℝ} (hφ : IsRegularMarginLoss φ)
include hφ

/-- Factorization $C_\eta'(t) = (-\phi'(t))\bigl((1 - \eta) H_\phi(t) - \eta\bigr)$. -/
theorem deriv_condMarginRisk_eq_mul (η t : ℝ) :
    deriv (condMarginRisk φ η) t = (-deriv φ t) * ((1 - η) * marginInvariant φ t - η) := by
  rw [deriv_condMarginRisk hφ.differentiable η t, marginInvariant_def]
  have hd : deriv φ t ≠ 0 := hφ.deriv_ne_zero t
  field_simp [hd]; ring

theorem existsUnique_marginInvariant_eq {r : ℝ} (hr : 0 < r) :
    ∃! t : ℝ, marginInvariant φ t = r := by
  obtain ⟨t, -, ht⟩ := hφ.bijOn_marginInvariant.surjOn hr
  exact ⟨t, ht, fun t' ht' ↦ hφ.strictMono_marginInvariant.injective (ht'.trans ht.symm)⟩

/-- Strict global optimality of the root $t^*$ of $H_\phi(t^*) = \eta / (1 - \eta)$ for $C_\eta$
($\eta \in (0, 1)$), proved directly from the sign of $C_\eta'$ without strict convexity
(`\label{eq:margin-foc}`, line 254). -/
theorem condMarginRisk_lt_of_marginInvariant_eq {η tStar t : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (htStar : marginInvariant φ tStar = η / (1 - η)) (hne : t ≠ tStar) :
    condMarginRisk φ η tStar < condMarginRisk φ η t := by
  have hcont : Continuous (condMarginRisk φ η) := by
    rw [show condMarginRisk φ η = fun u ↦ η * φ u + (1 - η) * φ (-u) from
      funext (condMarginRisk_def φ η)]
    exact (continuous_const.mul hφ.continuous).add
      (continuous_const.mul (hφ.continuous.comp continuous_neg))
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine (strictAntiOn_of_deriv_neg (convex_Iic tStar) hcont.continuousOn fun u hu ↦ ?_)
      hlt.le le_rfl hlt
    rw [interior_Iic] at hu; rw [deriv_condMarginRisk_eq_mul hφ η u]
    exact mul_neg_of_pos_of_neg (neg_pos.mpr (hφ.deriv_neg u))
      (by linarith [(lt_div_iff₀' h1η).mp (htStar ▸ hφ.strictMono_marginInvariant hu)])
  · refine (strictMonoOn_of_deriv_pos (convex_Ici tStar) hcont.continuousOn fun u hu ↦ ?_)
      le_rfl hgt.le hgt
    rw [interior_Ici] at hu; rw [deriv_condMarginRisk_eq_mul hφ η u]
    exact mul_pos (neg_pos.mpr (hφ.deriv_neg u))
      (by linarith [(div_lt_iff₀' h1η).mp (htStar ▸ hφ.strictMono_marginInvariant hu)])

/-- Characterization of minimizers of $C_\eta$ by $H_\phi(t) = \eta / (1 - \eta)$
(`\label{eq:margin-foc}`). -/
theorem isMinOn_condMarginRisk_iff_marginInvariant {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    IsMinOn (condMarginRisk φ η) Set.univ t ↔ marginInvariant φ t = η / (1 - η) := by
  obtain ⟨tStar, htStar, _⟩ :=
    existsUnique_marginInvariant_eq hφ (div_pos hη.1 (sub_pos.mpr hη.2))
  refine ⟨fun hmin ↦ ?_, fun ht y _ ↦ ?_⟩
  · by_contra hne
    exact not_lt_of_ge (hmin (Set.mem_univ tStar))
      (condMarginRisk_lt_of_marginInvariant_eq hφ hη htStar (fun heq ↦ hne (heq ▸ htStar)))
  · by_cases hy : y = t
    · rw [hy]; exact le_rfl
    · exact (condMarginRisk_lt_of_marginInvariant_eq hφ hη ht hy).le

/-- Equivalent stationarity characterization $\eta \phi'(t) = (1 - \eta) \phi'(-t)$
(`\label{subsec:margin}`, line 248). -/
theorem isMinOn_condMarginRisk_iff_foc {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    IsMinOn (condMarginRisk φ η) Set.univ t ↔ η * deriv φ t = (1 - η) * deriv φ (-t) := by
  rw [isMinOn_condMarginRisk_iff_marginInvariant hφ hη t, marginInvariant_def,
    div_eq_div_iff (hφ.deriv_ne_zero t) (sub_pos.mpr hη.2).ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Existence and uniqueness of the minimizer of $C_\eta$ for every regular margin loss $\phi$ and
$\eta \in (0, 1)$ (`\label{subsec:margin}`, line 254). -/
theorem existsUnique_isMinOn_condMarginRisk {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! t : ℝ, IsMinOn (condMarginRisk φ η) Set.univ t := by
  obtain ⟨tStar, htStar, huniq⟩ :=
    existsUnique_marginInvariant_eq hφ (div_pos hη.1 (sub_pos.mpr hη.2))
  exact ⟨tStar, (isMinOn_condMarginRisk_iff_marginInvariant hφ hη tStar).mpr htStar,
    fun t ht ↦ huniq t ((isMinOn_condMarginRisk_iff_marginInvariant hφ hη t).mp ht)⟩

end RegularMinimization

/-- Inverse margin invariant $H_\phi^{-1} : (0, \infty) \to \mathbb{R}$ (extended by `0` on
$(-\infty, 0]$), yielding the Bayes score $H_\phi^{-1}(\eta / (1 - \eta))$
(`\label{subsec:margin}`). -/
noncomputable def bayesScoreFn (φ : ℝ → ℝ) (r : ℝ) : ℝ := by
  classical
  exact if h : IsRegularMarginLoss φ ∧ 0 < r then
    (existsUnique_marginInvariant_eq h.1 h.2).choose
  else 0

theorem bayesScoreFn_of_nonpos (φ : ℝ → ℝ) {r : ℝ} (hr : r ≤ 0) : bayesScoreFn φ r = 0 := by
  classical
  unfold bayesScoreFn; split_ifs with h
  · exact absurd h.2 (not_lt_of_ge hr)
  · rfl

section BayesScoreFnAPI

variable {φ : ℝ → ℝ} (hφ : IsRegularMarginLoss φ)
include hφ

theorem marginInvariant_bayesScoreFn {r : ℝ} (hr : 0 < r) :
    marginInvariant φ (bayesScoreFn φ r) = r := by
  classical
  unfold bayesScoreFn; split_ifs with h
  · exact (existsUnique_marginInvariant_eq h.1 h.2).choose_spec.1
  · exact absurd ⟨hφ, hr⟩ h

theorem bayesScoreFn_eq_iff {r : ℝ} (hr : 0 < r) {t : ℝ} :
    bayesScoreFn φ r = t ↔ marginInvariant φ t = r :=
  ⟨fun h ↦ h ▸ marginInvariant_bayesScoreFn hφ hr, fun ht ↦
    hφ.strictMono_marginInvariant.injective ((marginInvariant_bayesScoreFn hφ hr).trans ht.symm)⟩

theorem bayesScoreFn_marginInvariant (t : ℝ) : bayesScoreFn φ (marginInvariant φ t) = t :=
  (bayesScoreFn_eq_iff hφ (hφ.marginInvariant_pos t)).mpr rfl

theorem isMinOn_condMarginRisk_bayesScoreFn {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    IsMinOn (condMarginRisk φ η) Set.univ (bayesScoreFn φ (η / (1 - η))) :=
  (isMinOn_condMarginRisk_iff_marginInvariant hφ hη _).mpr
    (marginInvariant_bayesScoreFn hφ (div_pos hη.1 (sub_pos.mpr hη.2)))

/-- Continuity of $H_\phi^{-1}$ on $(0, \infty)$ (`\label{thm:margin}`, line 268). -/
theorem continuousOn_bayesScoreFn : ContinuousOn (bayesScoreFn φ) (Set.Ioi (0 : ℝ)) := by
  intro r₀ hr₀
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  set t₀ := bayesScoreFn φ r₀
  set a := marginInvariant φ (t₀ - ε); set b := marginInvariant φ (t₀ + ε)
  have ha : a < r₀ := by
    rw [← marginInvariant_bayesScoreFn hφ hr₀]; exact hφ.strictMono_marginInvariant (by linarith)
  have hb : r₀ < b := by
    rw [← marginInvariant_bayesScoreFn hφ hr₀]; exact hφ.strictMono_marginInvariant (by linarith)
  refine ⟨min (r₀ - a) (b - r₀), lt_min (sub_pos.mpr ha) (sub_pos.mpr hb), fun r hr hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hr_a : a < r := by linarith [(abs_lt.mp hdist).1, min_le_left (r₀ - a) (b - r₀)]
  have hr_b : r < b := by linarith [(abs_lt.mp hdist).2, min_le_right (r₀ - a) (b - r₀)]
  have hlo : t₀ - ε < bayesScoreFn φ r :=
    hφ.strictMono_marginInvariant.lt_iff_lt.mp (by rwa [marginInvariant_bayesScoreFn hφ hr])
  have hhi : bayesScoreFn φ r < t₀ + ε :=
    hφ.strictMono_marginInvariant.lt_iff_lt.mp (by rwa [marginInvariant_bayesScoreFn hφ hr])
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Borel measurability of $H_\phi^{-1}$ on $\mathbb{R}$ (`\label{thm:margin}`, line 268). -/
theorem measurable_bayesScoreFn : Measurable (bayesScoreFn φ) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hsplit : bayesScoreFn φ ⁻¹' U =
      (Set.Ioi (0 : ℝ) ∩ bayesScoreFn φ ⁻¹' U) ∪ (Set.Iic (0 : ℝ) ∩ bayesScoreFn φ ⁻¹' U) := by
    ext r; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic]
    rcases lt_or_ge 0 r with hr | hr <;> simp [hr, not_le.mpr, not_lt.mpr]
  rw [hsplit]
  refine MeasurableSet.union (by simpa only [Set.inter_comm] using
      (continuousOn_bayesScoreFn hφ).isOpen_inter_preimage isOpen_Ioi hU : IsOpen _).measurableSet
    ?_
  by_cases h0 : (0 : ℝ) ∈ U
  · have hEq : Set.Iic (0 : ℝ) ∩ bayesScoreFn φ ⁻¹' U = Set.Iic (0 : ℝ) := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, and_iff_left_iff_imp]
      intro hr; rwa [bayesScoreFn_of_nonpos φ hr]
    rw [hEq]; exact measurableSet_Iic
  · have hEq : Set.Iic (0 : ℝ) ∩ bayesScoreFn φ ⁻¹' U = ∅ := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hr; rwa [bayesScoreFn_of_nonpos φ hr]
    rw [hEq]; exact MeasurableSet.empty

end BayesScoreFnAPI

theorem bayesScoreFn_eq_of_marginInvariant_eq {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : IsRegularMarginLoss φ₁) (hφ₂ : IsRegularMarginLoss φ₂)
    (hEq : marginInvariant φ₁ = marginInvariant φ₂) : bayesScoreFn φ₁ = bayesScoreFn φ₂ := by
  ext r
  by_cases hr : 0 < r
  · rw [bayesScoreFn_eq_iff hφ₁ hr, hEq]; exact marginInvariant_bayesScoreFn hφ₂ hr
  · rw [bayesScoreFn_of_nonpos φ₁ (not_lt.mp hr), bayesScoreFn_of_nonpos φ₂ (not_lt.mp hr)]

/-- The measurable Bayes score rule $f_\phi^*(x) = H_\phi^{-1}(\eta(x) / (1 - \eta(x)))$
(`\label{thm:margin}`). -/
noncomputable def bayesScoreRule {𝒳 : Type*} [MeasurableSpace 𝒳]
    (φ : ℝ → ℝ) (hφ : IsRegularMarginLoss φ) (η : 𝒳 → ℝ) (hη : Measurable η) :
    DecisionRule 𝒳 ℝ where
  toFun x := bayesScoreFn φ (η x / (1 - η x))
  measurable_toFun := (measurable_bayesScoreFn hφ).comp (hη.div (measurable_const.sub hη))
@[simp] theorem bayesScoreRule_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (φ : ℝ → ℝ) (hφ : IsRegularMarginLoss φ) (η : 𝒳 → ℝ) (hη : Measurable η) (x : 𝒳) :
    bayesScoreRule φ hφ η hη x = bayesScoreFn φ (η x / (1 - η x)) := by
  unfold bayesScoreRule; rfl

/-! ### Regular margin loss space, Assumption 2, and Theorem 2 (`\label{ass:richness}`,
`\label{thm:margin}`) -/

/-- The space $\mathscr{L}_{\mathrm{m}}$ of regular margin losses as a subset of
`Loss BinaryLabel ℝ` (`\label{subsec:margin}`, line 248). -/
def RegularMarginLossSpace : Set (Loss BinaryLabel ℝ) :=
  {L | IsRegularMarginLoss (fun t ↦ L .pos t) ∧ ∀ t : ℝ, L .neg t = L .pos (-t)}
theorem mem_regularMarginLossSpace_iff {L : Loss BinaryLabel ℝ} :
    L ∈ RegularMarginLossSpace ↔
      IsRegularMarginLoss (fun t ↦ L .pos t) ∧ ∀ t : ℝ, L .neg t = L .pos (-t) := by
  unfold RegularMarginLossSpace; rfl

theorem IsRegularMarginLoss.of_mem {L : Loss BinaryLabel ℝ} (hL : L ∈ RegularMarginLossSpace) :
    IsRegularMarginLoss (fun t ↦ L .pos t) := (mem_regularMarginLossSpace_iff.mp hL).1
theorem RegularMarginLossSpace.neg_eq {L : Loss BinaryLabel ℝ} (hL : L ∈ RegularMarginLossSpace)
    (t : ℝ) : L .neg t = L .pos (-t) := (mem_regularMarginLossSpace_iff.mp hL).2 t

theorem marginLoss_mem_regularMarginLossSpace {φ : ℝ → ℝ} (hφ : IsRegularMarginLoss φ) :
    marginLoss φ hφ.continuous hφ.nonneg ∈ RegularMarginLossSpace :=
  mem_regularMarginLossSpace_iff.mpr ⟨by simpa only [marginLoss_pos] using hφ, fun _ ↦ by simp⟩

theorem eq_marginLoss_of_mem_regularMarginLossSpace {L : Loss BinaryLabel ℝ}
    (hL : L ∈ RegularMarginLossSpace) :
    L = marginLoss (fun t ↦ L .pos t) (IsRegularMarginLoss.of_mem hL).continuous
      (IsRegularMarginLoss.of_mem hL).nonneg := by
  ext y t; cases y <;> simp [RegularMarginLossSpace.neg_eq hL t]

theorem smulPos_mem_regularMarginLossSpace {L : Loss BinaryLabel ℝ}
    (hL : L ∈ RegularMarginLossSpace) {c : ℝ} (hc : 0 < c) :
    L.smulPos c hc ∈ RegularMarginLossSpace :=
  mem_regularMarginLossSpace_iff.mpr
    ⟨by simpa only [Loss.smulPos_apply] using (IsRegularMarginLoss.of_mem hL).smulPos hc,
      fun t ↦ by simp [RegularMarginLossSpace.neg_eq hL t]⟩

/-- Margin invariant $H_\phi$ read directly from a `Loss BinaryLabel ℝ` via $t \mapsto L(+1, t)$. -/
noncomputable def lossMarginInvariant (L : Loss BinaryLabel ℝ) : ℝ → ℝ :=
  marginInvariant (fun t ↦ L .pos t)
theorem lossMarginInvariant_def (L : Loss BinaryLabel ℝ) :
    lossMarginInvariant L = marginInvariant (fun t ↦ L .pos t) := by unfold lossMarginInvariant; rfl
@[simp] theorem lossMarginInvariant_marginLoss (φ : ℝ → ℝ) (hc : Continuous φ)
    (hnn : ∀ t : ℝ, 0 ≤ φ t) :
    lossMarginInvariant (marginLoss φ hc hnn) = marginInvariant φ := by
  rw [lossMarginInvariant_def]; simp

/-- Margin equivalence class $\mathcal{L}_\lambda = \{L_\phi \in \mathscr{L}_{\mathrm{m}} :
H_\phi = \lambda\}$ (`\label{subsec:margin}`, line 248). -/
def MarginEquivClass (lam : ℝ → ℝ) : Set (Loss BinaryLabel ℝ) :=
  {L ∈ RegularMarginLossSpace | lossMarginInvariant L = lam}
theorem mem_marginEquivClass_iff {lam : ℝ → ℝ} {L : Loss BinaryLabel ℝ} :
    L ∈ MarginEquivClass lam ↔ L ∈ RegularMarginLossSpace ∧ lossMarginInvariant L = lam := by
  unfold MarginEquivClass; rfl

/-- Assumption 2 (Richness of the class probability, `\label{ass:richness}`): $\eta$ is measurable,
$\eta(X) \in (0, 1)$ $P_X$-a.s., and $P_X(\eta(X) \in (a, b)) > 0$ for every nonempty open interval
$(a, b) \subseteq (0, 1)$. -/
def IsRichClassProb {𝒳 : Type*} [MeasurableSpace 𝒳] (P_X : Measure 𝒳) (η : 𝒳 → ℝ) : Prop :=
  Measurable η ∧ (∀ᵐ x ∂P_X, η x ∈ Set.Ioo (0 : ℝ) 1) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < P_X (η ⁻¹' Set.Ioo a b)

section RichnessAndTheorem2

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳} {η : 𝒳 → ℝ}

theorem isRichClassProb_def (P_X : Measure 𝒳) (η : 𝒳 → ℝ) :
    IsRichClassProb P_X η ↔
      Measurable η ∧ (∀ᵐ x ∂P_X, η x ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < P_X (η ⁻¹' Set.Ioo a b) := by
  unfold IsRichClassProb; rfl
theorem isRichClassProb_iff :
    IsRichClassProb P_X η ↔
      Measurable η ∧ (∀ᵐ x ∂P_X, η x ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < P_X (η ⁻¹' Set.Ioo a b) := by
  unfold IsRichClassProb; rfl

theorem IsRichClassProb.measurable (h : IsRichClassProb P_X η) : Measurable η :=
  (isRichClassProb_iff.mp h).1
theorem IsRichClassProb.ae_mem_Ioo (h : IsRichClassProb P_X η) :
    ∀ᵐ x ∂P_X, η x ∈ Set.Ioo (0 : ℝ) 1 := (isRichClassProb_iff.mp h).2.1
theorem IsRichClassProb.pos_measure_Ioo (h : IsRichClassProb P_X η) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) : 0 < P_X (η ⁻¹' Set.Ioo a b) :=
  (isRichClassProb_iff.mp h).2.2 a b ha hab hb

/-- On $\mathscr{L}_{\mathrm{m}}$, whenever $\eta$ is measurable and $\eta(X) \in (0, 1)$
$P_X$-a.s., $\mathcal{O}_{\mathrm{score}}(L_\phi) = \{f_\phi^*\}$ (`\label{thm:margin}`). -/
theorem scoreBayesOptimality_eq_singleton_of_mem (hηm : Measurable η)
    (hη : ∀ᵐ x ∂P_X, η x ∈ Set.Ioo (0 : ℝ) 1)
    {L : Loss BinaryLabel ℝ} (hL : L ∈ RegularMarginLossSpace) :
    scoreBayesOptimality P_X η L =
      {(bayesScoreRule (fun t ↦ L .pos t) (IsRegularMarginLoss.of_mem hL) η hηm).toAE P_X} := by
  have hφ := IsRegularMarginLoss.of_mem hL
  ext d
  induction d using DecisionRuleAE.inductionOn with
  | _ f =>
    rw [show scoreBayesOptimality P_X η L =
        scoreBayesOptimality P_X η (marginLoss (fun t ↦ L .pos t) hφ.continuous hφ.nonneg) from
        congr_arg _ (eq_marginLoss_of_mem_regularMarginLossSpace hL),
      toAE_mem_scoreBayesOptimality_marginLoss_iff hη hφ.continuous hφ.nonneg f,
      Set.mem_singleton_iff, DecisionRule.toAE_eq_iff]
    refine ⟨fun hmin ↦ ?_, fun hae ↦ ?_⟩
    · filter_upwards [hη, hmin] with x hx hminx
      rw [bayesScoreRule_apply]
      exact ((bayesScoreFn_eq_iff hφ (div_pos hx.1 (sub_pos.mpr hx.2))).mpr
        ((isMinOn_condMarginRisk_iff_marginInvariant hφ hx (f x)).mp hminx)).symm
    · filter_upwards [hη, hae] with x hx hfx
      rw [hfx, bayesScoreRule_apply]; exact isMinOn_condMarginRisk_bayesScoreFn hφ hx

/-- Condition `(S)` for Theorem 2 (`\label{thm:margin}`): under Assumption 2 (`IsRichClassProb`),
regular margin losses with distinct margin invariants have disjoint optimal score sets. -/
theorem disjoint_scoreBayesOptimality_of_ne_marginInvariant (hRich : IsRichClassProb P_X η)
    {L₁ L₂ : Loss BinaryLabel ℝ} (hL₁ : L₁ ∈ RegularMarginLossSpace)
    (hL₂ : L₂ ∈ RegularMarginLossSpace)
    (hne : lossMarginInvariant L₁ ≠ lossMarginInvariant L₂) :
    Disjoint (scoreBayesOptimality P_X η L₁) (scoreBayesOptimality P_X η L₂) := by
  have hφ₁ := IsRegularMarginLoss.of_mem hL₁; have hφ₂ := IsRegularMarginLoss.of_mem hL₂
  rw [scoreBayesOptimality_eq_singleton_of_mem hRich.measurable hRich.ae_mem_Ioo hL₁,
    scoreBayesOptimality_eq_singleton_of_mem hRich.measurable hRich.ae_mem_Ioo hL₂,
    Set.disjoint_singleton]
  intro hEq
  have hae := DecisionRule.toAE_eq_iff.mp hEq
  set φ₁ : ℝ → ℝ := fun t ↦ L₁ .pos t; set φ₂ : ℝ → ℝ := fun t ↦ L₂ .pos t
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, marginInvariant φ₁ t₀ ≠ marginInvariant φ₂ t₀ := by
    by_contra! hall; exact hne (funext hall)
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_ne_fun hφ₁.continuous_marginInvariant hφ₂.continuous_marginInvariant) t₀ ht₀
  set r₁ := marginInvariant φ₁ (t₀ - δ / 2); set r₂ := marginInvariant φ₁ (t₀ + δ / 2)
  have hr₁ : 0 < r₁ := hφ₁.marginInvariant_pos _
  have hr₁₂ : r₁ < r₂ := hφ₁.strictMono_marginInvariant (by linarith)
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  set a := r₁ / (1 + r₁); set b := r₂ / (1 + r₂)
  have ha0 : 0 ≤ a := div_nonneg hr₁.le (by linarith)
  have hb1 : b ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hab : a < b := by rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hpos : 0 < P_X (η ⁻¹' Set.Ioo a b) := hRich.pos_measure_Ioo ha0 hab hb1
  have hsub : η ⁻¹' Set.Ioo a b ⊆
      {x : 𝒳 | bayesScoreFn φ₁ (η x / (1 - η x)) ≠ bayesScoreFn φ₂ (η x / (1 - η x))} := by
    intro x hx
    have h1η : 0 < 1 - η x := sub_pos.mpr (lt_of_lt_of_le hx.2 hb1)
    set r := η x / (1 - η x)
    have hr_pos : 0 < r := div_pos (lt_of_le_of_lt ha0 hx.1) h1η
    have hlow : r₁ < r := (lt_div_iff₀ h1η).mpr (by linarith [(div_lt_iff₀ (by linarith)).mp hx.1])
    have hhigh : r < r₂ := (div_lt_iff₀ h1η).mpr (by linarith [(lt_div_iff₀ (by linarith)).mp hx.2])
    set t := bayesScoreFn φ₁ r
    have hlo : t₀ - δ / 2 < t :=
      hφ₁.strictMono_marginInvariant.lt_iff_lt.mp (by rwa [marginInvariant_bayesScoreFn hφ₁ hr_pos])
    have hhi : t < t₀ + δ / 2 :=
      hφ₁.strictMono_marginInvariant.lt_iff_lt.mp (by rwa [marginInvariant_bayesScoreFn hφ₁ hr_pos])
    intro heq_t
    have ht_ball : t ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    refine hball ht_ball ?_
    have ht1 : marginInvariant φ₁ t = r := marginInvariant_bayesScoreFn hφ₁ hr_pos
    have ht2 : marginInvariant φ₂ t = r := by
      rw [show t = bayesScoreFn φ₂ r from heq_t]
      exact marginInvariant_bayesScoreFn hφ₂ hr_pos
    exact ht1.trans ht2.symm
  exact hpos.ne' (measure_mono_null hsub (by
    simpa [Filter.EventuallyEq, ae_iff, bayesScoreRule_apply] using hae))

/-- **Theorem 2 (Margin invariants at the score level, `\label{thm:margin}`)**: under Assumption 2
(`IsRichClassProb P_X η`), $\mathcal{O}_{\mathrm{score}}(L_\phi) = \{H_\phi^{-1} \circ (\eta /
(1 - \eta))\}$ on $\mathscr{L}_{\mathrm{m}}$, distinct margin invariants separate
$\mathcal{O}_{\mathrm{score}}$, and $\{\mathcal{L}_\lambda\}_{\lambda \in \Lambda}$ is a total
realizable exclusivity partition of $\mathscr{L}_{\mathrm{m}}$ consisting of the exact fibres of
$L \mapsto \mathcal{O}_{\mathrm{score}}(L)$. -/
theorem thm_margin_invariants (hRich : IsRichClassProb P_X η) :
    (∀ (L : Loss BinaryLabel ℝ) (hL : L ∈ RegularMarginLossSpace),
      scoreBayesOptimality P_X η L =
        {(bayesScoreRule (fun t ↦ L .pos t) (IsRegularMarginLoss.of_mem hL)
          η hRich.measurable).toAE P_X}) ∧
    (∀ L₁ ∈ RegularMarginLossSpace, ∀ L₂ ∈ RegularMarginLossSpace,
      lossMarginInvariant L₁ ≠ lossMarginInvariant L₂ →
        Disjoint (scoreBayesOptimality P_X η L₁) (scoreBayesOptimality P_X η L₂)) ∧
    IsTotalExclusivityPartition (scoreBayesOptimality P_X η) RegularMarginLossSpace
      (fun lam : lossMarginInvariant '' RegularMarginLossSpace ↦ MarginEquivClass lam.1) ∧
    IsRealizableExclusivityPartition (scoreBayesOptimality P_X η) RegularMarginLossSpace
      (fun lam : lossMarginInvariant '' RegularMarginLossSpace ↦ MarginEquivClass lam.1) ∧
    (∀ L₀ ∈ RegularMarginLossSpace,
      MarginEquivClass (lossMarginInvariant L₀) =
        {L ∈ RegularMarginLossSpace |
          scoreBayesOptimality P_X η L = scoreBayesOptimality P_X η L₀}) := by
  have hsing : ∀ (L : Loss BinaryLabel ℝ) (hL : L ∈ RegularMarginLossSpace),
      scoreBayesOptimality P_X η L =
        {(bayesScoreRule (fun t ↦ L .pos t) (IsRegularMarginLoss.of_mem hL)
          η hRich.measurable).toAE P_X} :=
    fun _ hL ↦ scoreBayesOptimality_eq_singleton_of_mem hRich.measurable hRich.ae_mem_Ioo hL
  have hS : ∀ L₁ ∈ RegularMarginLossSpace, ∀ L₂ ∈ RegularMarginLossSpace,
      lossMarginInvariant L₁ ≠ lossMarginInvariant L₂ →
        Disjoint (scoreBayesOptimality P_X η L₁) (scoreBayesOptimality P_X η L₂) :=
    fun _ hL₁ _ hL₂ hne ↦ disjoint_scoreBayesOptimality_of_ne_marginInvariant hRich hL₁ hL₂ hne
  have hpart : (fun lam : lossMarginInvariant '' RegularMarginLossSpace ↦ MarginEquivClass lam.1) =
      fun lam ↦ {L ∈ RegularMarginLossSpace | lossMarginInvariant L = lam.1} := by
    ext lam L; exact mem_marginEquivClass_iff
  have hconst : ∀ L₁ ∈ RegularMarginLossSpace, ∀ L₂ ∈ RegularMarginLossSpace,
      lossMarginInvariant L₁ = lossMarginInvariant L₂ →
        scoreBayesOptimality P_X η L₁ = scoreBayesOptimality P_X η L₂ := by
    intro L₁ hL₁ L₂ hL₂ hI
    rw [hsing L₁ hL₁, hsing L₂ hL₂]; congr 1; rw [DecisionRule.toAE_eq_iff]
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [bayesScoreRule_apply]
    exact congr_fun (bayesScoreFn_eq_of_marginInvariant_eq
      (IsRegularMarginLoss.of_mem hL₁) (IsRegularMarginLoss.of_mem hL₂) hI) _
  refine ⟨hsing, hS, ?_, ?_, fun L₀ hL₀ ↦ preimage_eq_fibre_of_invariant hS hconst
    (fun L hL ↦ by rw [hsing L hL]; exact Set.singleton_nonempty _) hL₀⟩
  · rw [hpart]; exact (isTotalExclusivityPartition_preimage_iff _ _ _).mpr hS
  · rw [hpart]
    exact (isRealizableExclusivityPartition_preimage_iff _ _ _).mpr
      ⟨hS, fun _ ⟨L, hL, hEq⟩ ↦ ⟨L, hL, hEq, by rw [hsing L hL]; exact Set.singleton_nonempty _⟩⟩

end RichnessAndTheorem2

/-! ### The logistic family (`\label{subsec:margin}`, lines 275–276) -/

/-- Logistic margin loss $\phi_\lambda(t) = \log(1 + e^{-\lambda t})$ ($\lambda > 0$). -/
noncomputable def logisticLoss (lam t : ℝ) : ℝ := Real.log (1 + Real.exp (-lam * t))
theorem logisticLoss_def (lam t : ℝ) :
    logisticLoss lam t = Real.log (1 + Real.exp (-lam * t)) := by unfold logisticLoss; rfl

theorem logisticLoss_nonneg (lam t : ℝ) : 0 ≤ logisticLoss lam t := by
  rw [logisticLoss_def]; exact Real.log_nonneg (by linarith [Real.exp_pos (-lam * t)])

theorem hasDerivAt_logisticLoss (lam t : ℝ) :
    HasDerivAt (logisticLoss lam)
      (-lam * Real.exp (-lam * t) / (1 + Real.exp (-lam * t))) t := by
  rw [show logisticLoss lam = fun u ↦ Real.log (1 + Real.exp (-lam * u)) from
    funext (logisticLoss_def lam)]
  have hlin : HasDerivAt (fun u : ℝ ↦ -lam * u) (-lam) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-lam)
  exact ((hlin.exp.const_add 1).log
    (by linarith [Real.exp_pos (-lam * t)] : (0 : ℝ) < _).ne').congr_deriv (by ring)

theorem deriv_logisticLoss (lam t : ℝ) :
    deriv (logisticLoss lam) t = -lam * Real.exp (-lam * t) / (1 + Real.exp (-lam * t)) :=
  (hasDerivAt_logisticLoss lam t).deriv

private lemma deriv_logisticLoss_eq (lam t : ℝ) :
    deriv (logisticLoss lam) t = -lam / (Real.exp (lam * t) + 1) := by
  rw [deriv_logisticLoss]
  have he : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by rw [← Real.exp_add]; simp
  rw [div_eq_div_iff (by linarith [Real.exp_pos (-lam * t)] : (0 : ℝ) < _).ne'
    (by linarith [Real.exp_pos (lam * t)] : (0 : ℝ) < _).ne']
  linear_combination -lam * he

/-- Margin invariant of the logistic loss: $H_{\phi_\lambda}(t) = e^{\lambda t}$
(`\label{subsec:margin}`, line 276). -/
theorem marginInvariant_logisticLoss {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    marginInvariant (logisticLoss lam) t = Real.exp (lam * t) := by
  rw [marginInvariant_def, deriv_logisticLoss, deriv_logisticLoss_eq,
    show -lam * (-t) = lam * t by ring]
  have hpos : (0 : ℝ) < Real.exp (lam * t) + 1 := by linarith [Real.exp_pos (lam * t)]
  have hpos' : (0 : ℝ) < 1 + Real.exp (lam * t) := by linarith [Real.exp_pos (lam * t)]
  field_simp [hlam, hpos.ne', hpos'.ne']; ring

/-- Every logistic margin loss $\phi_\lambda$ ($\lambda > 0$) is a regular margin loss. -/
theorem isRegularMarginLoss_logisticLoss {lam : ℝ} (hlam : 0 < lam) :
    IsRegularMarginLoss (logisticLoss lam) := by
  have hcd : ContDiff ℝ 1 (logisticLoss lam) := by
    rw [show logisticLoss lam = fun u ↦ Real.log (1 + Real.exp (-lam * u)) from
      funext (logisticLoss_def lam)]
    exact (contDiff_const.add ((contDiff_const.mul contDiff_id).exp)).log fun u ↦
      (by linarith [Real.exp_pos (-lam * id u)] : (0 : ℝ) < _).ne'
  have hmono_deriv : Monotone (deriv (logisticLoss lam)) := fun s t hst ↦ by
    rw [deriv_logisticLoss_eq, deriv_logisticLoss_eq]
    have hexp : Real.exp (lam * s) + 1 ≤ Real.exp (lam * t) + 1 := by
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hlam.le)]
    simpa only [neg_div] using neg_le_neg
      (div_le_div_of_nonneg_left hlam.le (by linarith [Real.exp_pos (lam * s)]) hexp)
  have hanti : StrictAnti (logisticLoss lam) := fun s t hst ↦ by
    rw [logisticLoss_def, logisticLoss_def]
    exact Real.log_lt_log (by linarith [Real.exp_pos (-lam * t)])
      (by linarith [Real.exp_lt_exp.mpr (by nlinarith : -lam * t < -lam * s)])
  have hinv : marginInvariant (logisticLoss lam) = fun t ↦ Real.exp (lam * t) :=
    funext (marginInvariant_logisticLoss hlam.ne')
  have hstrict : StrictMono (fun t : ℝ ↦ Real.exp (lam * t)) :=
    Real.exp_strictMono.comp (strictMono_mul_left_of_pos hlam)
  refine isRegularMarginLoss_iff.mpr ⟨logisticLoss_nonneg lam,
    hmono_deriv.convexOn_univ_of_deriv (hcd.differentiable (by decide)), hcd, hanti,
    hinv.symm ▸ hstrict, ?_⟩
  rw [hinv]
  refine ⟨fun t _ ↦ Real.exp_pos _, hstrict.injective.injOn, fun y hy ↦
    ⟨lam⁻¹ * Real.log y, Set.mem_univ _, ?_⟩⟩
  dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, Real.exp_log hy]

/-- The logistic margin loss $L_{\phi_\lambda} \in \mathscr{L}_{\mathrm{m}}$. -/
noncomputable def logisticMarginLoss (lam : ℝ) (hlam : 0 < lam) : Loss BinaryLabel ℝ :=
  marginLoss (logisticLoss lam) (isRegularMarginLoss_logisticLoss hlam).continuous
    (logisticLoss_nonneg lam)

theorem logisticMarginLoss_mem_regularMarginLossSpace {lam : ℝ} (hlam : 0 < lam) :
    logisticMarginLoss lam hlam ∈ RegularMarginLossSpace :=
  marginLoss_mem_regularMarginLossSpace (isRegularMarginLoss_logisticLoss hlam)

/-- Closed-form inverse margin invariant for the logistic family:
$H_{\phi_\lambda}^{-1}(r) = \lambda^{-1} \log r$ ($r > 0$), giving
$f_\lambda^*(\eta) = \lambda^{-1} \mathrm{logit}(\eta)$ (`\label{subsec:margin}`, line 276). -/
theorem bayesScoreFn_logisticLoss {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    bayesScoreFn (logisticLoss lam) r = lam⁻¹ * Real.log r := by
  rw [bayesScoreFn_eq_iff (isRegularMarginLoss_logisticLoss hlam) hr,
    marginInvariant_logisticLoss hlam.ne', ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul,
    Real.exp_log hr]

/-- Exact probability recovery for the logistic family:
$(1 + e^{-\lambda f_\lambda^*(\eta)})^{-1} = \eta$ (`\label{subsec:margin}`, line 276). -/
theorem logistic_prob_recovery {lam η : ℝ} (hlam : 0 < lam) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    (1 + Real.exp (-lam * bayesScoreFn (logisticLoss lam) (η / (1 - η))))⁻¹ = η := by
  have hr : 0 < η / (1 - η) := div_pos hη.1 (sub_pos.mpr hη.2)
  rw [bayesScoreFn_logisticLoss hlam hr,
    show -lam * (lam⁻¹ * Real.log (η / (1 - η))) = -Real.log (η / (1 - η)) by
      field_simp [hlam.ne'],
    Real.exp_neg, Real.exp_log hr, inv_div,
    show 1 + (1 - η) / η = 1 / η by field_simp [hη.1.ne']; ring, one_div, inv_inv]

/-- Sign agreement for the logistic family: $f_\lambda^*(\eta)$ has the sign of $\eta - 1/2$
independently of $\lambda > 0$ (`\label{subsec:margin}`, line 276). -/
theorem logistic_score_sign {lam η : ℝ} (hlam : 0 < lam) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    (0 < bayesScoreFn (logisticLoss lam) (η / (1 - η)) ↔ (1 / 2 : ℝ) < η) ∧
    (bayesScoreFn (logisticLoss lam) (η / (1 - η)) < 0 ↔ η < (1 / 2 : ℝ)) ∧
    (bayesScoreFn (logisticLoss lam) (η / (1 - η)) = 0 ↔ η = (1 / 2 : ℝ)) := by
  have hr : 0 < η / (1 - η) := div_pos hη.1 (sub_pos.mpr hη.2)
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2; have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
  rw [bayesScoreFn_logisticLoss hlam hr]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_left hinv, Real.log_pos_iff hr.le, one_lt_div h1η]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [show lam⁻¹ * Real.log (η / (1 - η)) < 0 ↔ Real.log (η / (1 - η)) < 0 from
      ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hinv h⟩,
      Real.log_neg_iff hr, div_lt_one h1η]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [mul_eq_zero, inv_eq_zero, or_iff_right hlam.ne', Real.log_eq_zero,
      or_iff_right hr.ne', or_iff_left (by linarith : η / (1 - η) ≠ -1), div_eq_one_iff_eq h1η.ne']
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Distinct logistic scale parameters $\lambda \neq \lambda'$ yield distinct margin invariants. -/
theorem marginInvariant_logisticLoss_ne {lam lam' : ℝ} (hlam : 0 < lam) (hlam' : 0 < lam')
    (hne : lam ≠ lam') :
    marginInvariant (logisticLoss lam) ≠ marginInvariant (logisticLoss lam') := by
  intro hEq
  have h1 := congr_fun hEq 1
  rw [marginInvariant_logisticLoss hlam.ne' 1, marginInvariant_logisticLoss hlam'.ne' 1,
    mul_one, mul_one] at h1
  exact hne (Real.exp_injective h1)

theorem disjoint_marginEquivClass_logisticLoss {lam lam' : ℝ} (hlam : 0 < lam) (hlam' : 0 < lam')
    (hne : lam ≠ lam') :
    Disjoint (MarginEquivClass (marginInvariant (logisticLoss lam)))
      (MarginEquivClass (marginInvariant (logisticLoss lam'))) :=
  Set.disjoint_left.mpr fun _ hL₁ hL₂ ↦
    marginInvariant_logisticLoss_ne hlam hlam' hne (hL₁.2.symm.trans hL₂.2)

/-! ### Unconditional witness and constant-$\eta$ counterexample (`\label{subsec:margin}`,
line 273) -/

theorem isProbabilityMeasure_volume_Ioo :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

/-- The uniform class probability $\eta = \mathrm{id}$ on $(0, 1)$ satisfies Assumption 2
(`IsRichClassProb`). -/
theorem isRichClassProb_volume_Ioo :
    IsRichClassProb (volume.restrict (Set.Ioo (0 : ℝ) 1)) id := by
  refine isRichClassProb_iff.mpr ⟨measurable_id, ae_restrict_mem measurableSet_Ioo,
    fun a b ha hab hb ↦ ?_⟩
  rw [Set.preimage_id, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo ha hb), Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- Unconditional witness for Assumption 2 and Theorem 2 on `volume.restrict (Set.Ioo (0 : ℝ) 1)`
with $\eta = \mathrm{id}$ and distinct logistic losses $\phi_1, \phi_2$. -/
theorem exists_margin_exclusivity_witness :
    ∃ (P_X : Measure ℝ) (η : ℝ → ℝ) (L₁ L₂ : Loss BinaryLabel ℝ),
      IsProbabilityMeasure P_X ∧ IsRichClassProb P_X η ∧
      L₁ ∈ RegularMarginLossSpace ∧ L₂ ∈ RegularMarginLossSpace ∧
      lossMarginInvariant L₁ ≠ lossMarginInvariant L₂ ∧
      Disjoint (scoreBayesOptimality P_X η L₁) (scoreBayesOptimality P_X η L₂) ∧
      IsTotalExclusivityPartition (scoreBayesOptimality P_X η) RegularMarginLossSpace
        (fun lam : lossMarginInvariant '' RegularMarginLossSpace ↦ MarginEquivClass lam.1) ∧
      IsRealizableExclusivityPartition (scoreBayesOptimality P_X η) RegularMarginLossSpace
        (fun lam : lossMarginInvariant '' RegularMarginLossSpace ↦ MarginEquivClass lam.1) := by
  let P_X : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let L₁ := logisticMarginLoss 1 zero_lt_one; let L₂ := logisticMarginLoss 2 two_pos
  have hThm := thm_margin_invariants isRichClassProb_volume_Ioo
  have hL₁ := logisticMarginLoss_mem_regularMarginLossSpace zero_lt_one
  have hL₂ := logisticMarginLoss_mem_regularMarginLossSpace two_pos
  have hne : lossMarginInvariant L₁ ≠ lossMarginInvariant L₂ := by
    simp only [L₁, L₂, logisticMarginLoss, lossMarginInvariant_marginLoss]
    exact marginInvariant_logisticLoss_ne zero_lt_one two_pos (by norm_num)
  exact ⟨P_X, id, L₁, L₂, isProbabilityMeasure_volume_Ioo, isRichClassProb_volume_Ioo,
    hL₁, hL₂, hne, hThm.2.1 L₁ hL₁ L₂ hL₂ hne, hThm.2.2.1, hThm.2.2.2.1⟩

/-- Constant-$\eta$ richness counterexample (`\label{subsec:margin}`, line 273): when
$\eta \equiv 1/2$, $\eta(X) \in (0, 1)$ everywhere, richness fails, every logistic loss
$\phi_\lambda$ ($\lambda > 0$) has unique optimal score $f \equiv 0$, distinct logistic classes
become compatible, and the invariant level sets fail to form an exclusivity partition. -/
theorem constant_eta_margin_collapse_counterexample {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) :
    let η : 𝒳 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    (∀ x : 𝒳, η x ∈ Set.Ioo (0 : ℝ) 1) ∧ ¬ IsRichClassProb P_X η ∧
    (∀ (lam : ℝ) (hlam : 0 < lam),
      scoreBayesOptimality P_X η (logisticMarginLoss lam hlam) =
        {(DecisionRule.const 𝒳 (0 : ℝ)).toAE P_X}) ∧
    IsCompatible (scoreBayesOptimality P_X η)
      (logisticMarginLoss 1 zero_lt_one) (logisticMarginLoss 2 two_pos) ∧
    lossMarginInvariant (logisticMarginLoss 1 zero_lt_one) ≠
      lossMarginInvariant (logisticMarginLoss 2 two_pos) ∧
    ¬ IsExclusivityPartition (scoreBayesOptimality P_X η) RegularMarginLossSpace
      (fun lam : lossMarginInvariant '' RegularMarginLossSpace ↦ MarginEquivClass lam.1) := by
  intro η
  have hη_mem : ∀ x : 𝒳, η x ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hnot_rich : ¬ IsRichClassProb P_X η := fun hR ↦ by
    have hpos := hR.pos_measure_Ioo (a := 0) (b := 1 / 4) le_rfl (by norm_num) (by norm_num)
    rw [show η ⁻¹' Set.Ioo (0 : ℝ) (1 / 4) = ∅ by ext x; simp [η]; norm_num, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  have hopt : ∀ (lam : ℝ) (hlam : 0 < lam),
      scoreBayesOptimality P_X η (logisticMarginLoss lam hlam) =
        {(DecisionRule.const 𝒳 (0 : ℝ)).toAE P_X} := by
    intro lam hlam
    rw [scoreBayesOptimality_eq_singleton_of_mem (P_X := P_X)
      (measurable_const (a := (1 / 2 : ℝ))) (Filter.Eventually.of_forall hη_mem)
      (logisticMarginLoss_mem_regularMarginLossSpace hlam)]
    congr 1; rw [DecisionRule.toAE_eq_iff]
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [bayesScoreRule_apply, DecisionRule.const_apply, logisticMarginLoss, marginLoss_pos]
    rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num,
      bayesScoreFn_logisticLoss hlam zero_lt_one, Real.log_one, mul_zero]
  have hcompat : IsCompatible (scoreBayesOptimality P_X η)
      (logisticMarginLoss 1 zero_lt_one) (logisticMarginLoss 2 two_pos) := by
    rw [isCompatible_iff, hopt 1 zero_lt_one, hopt 2 two_pos, Set.inter_self]
    exact Set.singleton_nonempty _
  have hne : lossMarginInvariant (logisticMarginLoss 1 zero_lt_one) ≠
      lossMarginInvariant (logisticMarginLoss 2 two_pos) := by
    simp only [logisticMarginLoss, lossMarginInvariant_marginLoss]
    exact marginInvariant_logisticLoss_ne zero_lt_one two_pos (by norm_num)
  refine ⟨hη_mem, hnot_rich, hopt, hcompat, hne, fun hPart ↦ ?_⟩
  have hL₁ := logisticMarginLoss_mem_regularMarginLossSpace zero_lt_one
  have hL₂ := logisticMarginLoss_mem_regularMarginLossSpace two_pos
  let lam₁ : lossMarginInvariant '' RegularMarginLossSpace := ⟨_, _, hL₁, rfl⟩
  let lam₂ : lossMarginInvariant '' RegularMarginLossSpace := ⟨_, _, hL₂, rfl⟩
  have hdisj := hPart.disjoint_opt (i := lam₁) (j := lam₂)
    (fun h ↦ hne (congr_arg Subtype.val h)) ⟨hL₁, rfl⟩ ⟨hL₂, rfl⟩
  obtain ⟨d, hd₁, hd₂⟩ := isCompatible_iff.mp hcompat
  exact Set.disjoint_left.mp hdisj hd₁ hd₂

end Papers.arxiv_2507_12447
