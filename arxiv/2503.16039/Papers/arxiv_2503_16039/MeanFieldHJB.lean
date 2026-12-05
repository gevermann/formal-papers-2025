module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import Papers.arxiv_2503_16039.MeanFieldTools

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mean-Field HJB Equation, Value Function, Strict Concavity, and Best Responses

Section 3.2 of arXiv:2503.16039v4 (Bank & Sedrakjan), part 2:

* Environment-parameterized and `π`-specialized mean-field HJB targets (`mfEnvHJBZeroTarget`,
  `mfEnvHJBJumpTarget`, `mfHJBZeroTarget`, `mfHJBJumpTarget`), finite exponent constant `mfMConst`
  (`\eqref{eq:M_mf}`, `main.tex` L996–1003), and value function `mfValueFn`
  (`\eqref{eq:value_fct_mf}`, `main.tex` L993).
* Joint continuity, integrability, boundedness, partial derivatives, and exact HJB PDE satisfaction
  (`mfHJB_eq_zero`, `\eqref{eq:HJB_MF}`, `main.tex` L978–985).
* Strict concavity, quadratic optimality gap, unique best response maps (`mfEnvBestResponse`,
  `mfBestResponse`), and parameter continuity via Berge's maximum theorem.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

private lemma zero_mfRestrict_null {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {S A : Set E} (hA : ν A = 0) : ν.restrict S A = 0 :=
  le_antisymm ((Measure.restrict_le_self A).trans_eq hA) bot_le

private lemma ae_mu_of_ae_nuc {Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    {lam : ℝ≥0} {νc : Measure Ec} {νi : Measure Ei} [IsProbabilityMeasure νi]
    {μ : Measure (Ec × Ei)} (hμ_null : ∀ {A : Set (Ec × Ei)}, (lam • νc.prod νi) A = 0 → μ A = 0)
    {P : Ec → Prop} (hP : ∀ᵐ ec ∂νc, P ec) : ∀ᵐ e ∂μ, P e.1 := by
  let B : Set Ec := toMeasurable νc {ec | ¬ P ec}
  have hprod0 : (lam • νc.prod νi) (B ×ˢ Set.univ) = 0 := by
    rw [show (lam • νc.prod νi) (B ×ˢ Set.univ) =
        (lam : ℝ≥0∞) * (νc.prod νi) (B ×ˢ Set.univ) from rfl,
      Measure.prod_prod, (measure_toMeasurable _).trans (ae_iff.mp hP), zero_mul, mul_zero]
  have hB0 : μ {e : Ec × Ei | e.1 ∈ B} = 0 :=
    (show {e : Ec × Ei | e.1 ∈ B} = B ×ˢ Set.univ by ext e; simp) ▸ hμ_null hprod0
  have hae : ∀ᵐ e ∂μ, e.1 ∉ B := by rw [ae_iff]; simpa only [not_not] using hB0
  exact hae.mono fun e he ↦ by_contra fun hn ↦ he (subset_toMeasurable νc _ hn)

private lemma zero_mfTypeKernel_null {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) {t : T} {z : ℝ} (hz : z ≠ 0)
    (hzpos : 0 < ν {e | (τ t).ζ e = z}) {A : Set (Ec × Ei)} (hA : ν A = 0) :
    mfTypeKernel ν τ hη hζ (t, z) A = 0 := by
  rw [mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hz hzpos, smul_apply, smul_eq_mul,
    zero_mfRestrict_null ν hA, mul_zero]

private lemma zero_mfTypeKernel_int {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) {t : T} {z : ℝ} (hz : z ≠ 0)
    (hzpos : 0 < ν {e | (τ t).ζ e = z}) {g : Ec × Ei → ℝ} (hg : Integrable g ν) :
    Integrable g (mfTypeKernel ν τ hη hζ (t, z)) := by
  rw [mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hz hzpos]
  exact hg.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hzpos.ne')

/-! ### 2. Mean-Field HJB Targets, Exponent Constant `M`, and Value Function -/

section MeanFieldHJBDefs

/-- Environment-parameterized zero-signal mean-field HJB target (`main.tex` L999–1000). -/
def mfEnvHJBZeroTarget {T Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (ν : Measure (Ec × Ei)) (τ : T → InvestorType (Ec × Ei)) (m0 : ℝ) (mc : Ec → ℝ)
    (t : T) (φ : ℝ) : ℝ :=
  ((τ t).κ - (τ t).r) * φ - (1 / 2 : ℝ) * (τ t).α * ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2) * φ ^ 2 -
    (τ t).θ * (1 - (τ t).α) * (τ t).σ₀ * φ * m0 +
    ∫ e in {e | (τ t).ζ e = 0},
      (relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mc e.1) -
        relUtilityReal (τ t).α (τ t).θ 1 1) ∂ν

theorem mfEnvHJBZeroTarget_def {T Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (ν : Measure (Ec × Ei)) (τ : T → InvestorType (Ec × Ei)) (m0 : ℝ) (mc : Ec → ℝ) (t : T) :
    mfEnvHJBZeroTarget ν τ m0 mc t = fun φ ↦
      ((τ t).κ - (τ t).r) * φ - (1 / 2 : ℝ) * (τ t).α * ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2) * φ ^ 2 -
        (τ t).θ * (1 - (τ t).α) * (τ t).σ₀ * φ * m0 +
        ∫ e in {e | (τ t).ζ e = 0},
          (relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mc e.1) -
            relUtilityReal (τ t).α (τ t).θ 1 1) ∂ν := by rfl

@[simp]
theorem mfEnvHJBZeroTarget_apply {T Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (ν : Measure (Ec × Ei)) (τ : T → InvestorType (Ec × Ei)) (m0 : ℝ) (mc : Ec → ℝ)
    (t : T) (φ : ℝ) :
    mfEnvHJBZeroTarget ν τ m0 mc t φ =
      ((τ t).κ - (τ t).r) * φ - (1 / 2 : ℝ) * (τ t).α * ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2) * φ ^ 2 -
        (τ t).θ * (1 - (τ t).α) * (τ t).σ₀ * φ * m0 +
        ∫ e in {e | (τ t).ζ e = 0},
          (relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mc e.1) -
            relUtilityReal (τ t).α (τ t).θ 1 1) ∂ν := by rfl

/-- Environment-parameterized nonzero-signal mean-field HJB target (`main.tex` L1001). -/
def mfEnvHJBJumpTarget {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (mc : Ec → ℝ) (t : T) (z φ : ℝ) : ℝ :=
  ∫ e, (relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mc e.1) -
      relUtilityReal (τ t).α (τ t).θ 1 1) ∂(mfTypeKernel ν τ hη hζ (t, z))

theorem mfEnvHJBJumpTarget_def {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (mc : Ec → ℝ) (t : T) (z : ℝ) :
    mfEnvHJBJumpTarget ν τ hη hζ mc t z = fun φ ↦
      ∫ e, (relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mc e.1) -
          relUtilityReal (τ t).α (τ t).θ 1 1) ∂(mfTypeKernel ν τ hη hζ (t, z)) := by rfl

@[simp]
theorem mfEnvHJBJumpTarget_apply {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (mc : Ec → ℝ) (t : T) (z φ : ℝ) :
    mfEnvHJBJumpTarget ν τ hη hζ mc t z φ =
      ∫ e, (relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mc e.1) -
          relUtilityReal (τ t).α (τ t).θ 1 1) ∂(mfTypeKernel ν τ hη hζ (t, z)) := by rfl

/-- `π`-specialized zero-signal mean-field HJB target (`main.tex` L999–1000). -/
def mfHJBZeroTarget {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei)) (π : T → ℝ → ℝ) (t : T) (φ : ℝ) : ℝ :=
  mfEnvHJBZeroTarget ν τ (mfMeanCommonVol 𝕋 τ π) (mfMeanJump 𝕋 νi τ π) t φ

theorem mfHJBZeroTarget_def {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei)) (π : T → ℝ → ℝ) (t : T) :
    mfHJBZeroTarget 𝕋 ν νi τ π t =
      mfEnvHJBZeroTarget ν τ (mfMeanCommonVol 𝕋 τ π) (mfMeanJump 𝕋 νi τ π) t := by rfl

@[simp]
theorem mfHJBZeroTarget_apply {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei)) (π : T → ℝ → ℝ) (t : T) (φ : ℝ) :
    mfHJBZeroTarget 𝕋 ν νi τ π t φ =
      mfEnvHJBZeroTarget ν τ (mfMeanCommonVol 𝕋 τ π) (mfMeanJump 𝕋 νi τ π) t φ := by rfl

/-- `π`-specialized nonzero-signal mean-field HJB target (`main.tex` L1001). -/
def mfHJBJumpTarget {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (π : T → ℝ → ℝ) (t : T) (z φ : ℝ) : ℝ :=
  mfEnvHJBJumpTarget ν τ hη hζ (mfMeanJump 𝕋 νi τ π) t z φ

theorem mfHJBJumpTarget_def {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (π : T → ℝ → ℝ) (t : T) (z : ℝ) :
    mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z =
      mfEnvHJBJumpTarget ν τ hη hζ (mfMeanJump 𝕋 νi τ π) t z := by rfl

@[simp]
theorem mfHJBJumpTarget_apply {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (π : T → ℝ → ℝ) (t : T) (z φ : ℝ) :
    mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z φ =
      mfEnvHJBJumpTarget ν τ hη hζ (mfMeanJump 𝕋 νi τ π) t z φ := by rfl

/-- Finite HJB exponent constant `M^t_π` (`\eqref{eq:M_mf}`, `main.tex` L996–1003). -/
def mfMConst {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (barPhi : T → ℝ → Set ℝ) (π : T → ℝ → ℝ) (t : T) : ℝ :=
  -(τ t).θ * mfMeanDrift 𝕋 τ π +
    (1 / 2 : ℝ) * (τ t).θ ^ 2 * (1 - (τ t).α) * (mfMeanCommonVol 𝕋 τ π) ^ 2 +
    sSup (mfHJBZeroTarget 𝕋 ν νi τ π t '' barPhi t 0) +
    ∫ z in ({0}ᶜ : Set ℝ),
      sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z) ∂(signalMeasure ν (τ t).ζ)

theorem mfMConst_def {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (barPhi : T → ℝ → Set ℝ) (π : T → ℝ → ℝ) (t : T) :
    mfMConst 𝕋 ν νi τ hη hζ barPhi π t =
      -(τ t).θ * mfMeanDrift 𝕋 τ π +
        (1 / 2 : ℝ) * (τ t).θ ^ 2 * (1 - (τ t).α) * (mfMeanCommonVol 𝕋 τ π) ^ 2 +
        sSup (mfHJBZeroTarget 𝕋 ν νi τ π t '' barPhi t 0) +
        ∫ z in ({0}ᶜ : Set ℝ),
          sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z)
            ∂(signalMeasure ν (τ t).ζ) := by rfl

/-- Representative investor value function `v^t(x, \bar{x}, T) = u_t(x, \bar{x})
e^{T (1 - α^t) (r^t + M^t_π)}` (`\eqref{eq:value_fct_mf}`, `main.tex` L993). -/
def mfValueFn {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (barPhi : T → ℝ → Set ℝ) (π : T → ℝ → ℝ) (t : T) (x xbar : ℝ) (T_hor : ℝ≥0) : ℝ :=
  relUtilityReal (τ t).α (τ t).θ x xbar *
    Real.exp ((T_hor : ℝ) * (1 - (τ t).α) * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t))

theorem mfValueFn_def {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (barPhi : T → ℝ → Set ℝ) (π : T → ℝ → ℝ) (t : T) :
    mfValueFn 𝕋 ν νi τ hη hζ barPhi π t = fun x xbar (T_hor : ℝ≥0) ↦
      relUtilityReal (τ t).α (τ t).θ x xbar *
        Real.exp ((T_hor : ℝ) * (1 - (τ t).α) *
          ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)) := by rfl

@[simp]
theorem mfValueFn_apply {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (barPhi : T → ℝ → Set ℝ) (π : T → ℝ → ℝ) (t : T) (x xbar : ℝ) (T_hor : ℝ≥0) :
    mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x xbar T_hor = relUtilityReal (τ t).α (τ t).θ x xbar *
      Real.exp ((T_hor : ℝ) * (1 - (τ t).α) *
        ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)) := by rfl

theorem mfValueFn_zero_horizon {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (barPhi : T → ℝ → Set ℝ) (π : T → ℝ → ℝ) (t : T) (x xbar : ℝ) :
    mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x xbar 0 = relUtilityReal (τ t).α (τ t).θ x xbar := by
  simp [mfValueFn_apply]

/-- Boundary convention `lim_{ε ↓ 0} v^t(ε, \bar{x}, T) = u_t(0, \bar{x})`. -/
theorem tendsto_mfValueFn_zero_right {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (barPhi : T → ℝ → Set ℝ) (π : T → ℝ → ℝ) (t : T) {xbar : ℝ} (hxbar : 0 < xbar)
    (T_hor : ℝ≥0) :
    Tendsto (fun eps : ℝ ↦ (mfValueFn 𝕋 ν νi τ hη hζ barPhi π t eps xbar T_hor : EReal))
      (𝓝[>] 0) (𝓝 (relUtility (τ t).α (τ t).θ 0 xbar)) := by
  let α := (τ t).α; let θ := (τ t).θ
  let C : ℝ := xbar ^ (-θ * (1 - α)) * Real.exp ((T_hor : ℝ) * (1 - α) *
    ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t))
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hxbar _) (Real.exp_pos _)
  have heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (mfValueFn 𝕋 ν νi τ hη hζ barPhi π t eps xbar T_hor : EReal) =
        ((C / (1 - α)) * eps ^ (1 - α) : ℝ) := by
    refine eventually_mem_nhdsWithin.mono fun eps (heps : 0 < eps) ↦ ?_
    rw [mfValueFn_apply, relUtilityReal_apply,
      Real.mul_rpow heps.le (Real.rpow_pos_of_pos hxbar _).le, ← Real.rpow_mul hxbar.le]
    dsimp only [C, α, θ]; congr 1; ring
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  rcases lt_or_gt_of_ne (τ t).α_ne_one with hα | hα
  · rw [relUtility_zero_pos_of_lt_one hxbar hα]
    have hr : Tendsto (fun eps : ℝ ↦ eps ^ (1 - α)) (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuous_rpow_const (sub_pos.mpr hα).le).tendsto' 0 0
        (Real.zero_rpow (sub_pos.mpr hα).ne')).mono_left nhdsWithin_le_nhds
    exact EReal.tendsto_coe.mpr (by simpa using tendsto_const_nhds.mul hr)
  · rw [relUtility_zero_pos_of_one_lt hxbar hα, EReal.tendsto_nhds_bot_iff_real]
    intro M
    have hneg : C / (1 - α) < 0 := div_neg_of_pos_of_neg hC (sub_neg.mpr hα)
    have hlim : Tendsto (fun eps : ℝ ↦ eps ^ (1 - α)) (𝓝[>] 0) atTop :=
      ((tendsto_rpow_atTop (sub_pos.mpr hα)).comp tendsto_inv_nhdsGT_zero).congr'
        (eventually_mem_nhdsWithin.mono fun eps (heps : 0 < eps) ↦ by
          dsimp only [Function.comp_apply]
          rw [Real.inv_rpow heps.le, ← Real.rpow_neg heps.le, neg_sub])
    exact (tendsto_atBot.mp (Tendsto.const_mul_atTop_of_neg hneg hlim) (M - 1)).mono
      fun _ heps ↦ EReal.coe_lt_coe_iff.mpr (by linarith)

end MeanFieldHJBDefs

/-! ### 3. Joint Continuity, Integrability, and Mean-Field HJB Equation (`\eqref{eq:HJB_MF}`) -/

section ContinuityAndIntegrability

theorem mfTypeKernel_fiber_eq_one_of_pos {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) {t : T} {z : ℝ}
    (hz : z ≠ 0) (hpos : 0 < ν {e | (τ t).ζ e = z}) :
    mfTypeKernel ν τ hη hζ (t, z) {e | (τ t).ζ e = z} = 1 := by
  rw [mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hz hpos, smul_apply, smul_eq_mul,
    Measure.restrict_apply_self, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top ν _)]

private lemma mf_meanJump_env_props {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0} (hlam : 0 < lam)
    {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π) :
    ∃ (c_lo : ℝ) (f_c : Ec → ℝ), 0 < c_lo ∧ Measurable f_c ∧ (∀ ec, 1 ≤ f_c ec) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc) ∧
      AEMeasurable (mfMeanJump 𝕋 νi τ π) νc ∧
      ∀ᵐ ec ∂νc, c_lo ≤ mfMeanJump 𝕋 νi τ π ec ∧ mfMeanJump 𝕋 νi τ π ec ≤ f_c ec := by
  obtain ⟨c_lo, hc_lo, hlow⟩ := mf_tools_meanJump_lower hlam hadm haFin hbFin haInf hbInf
  obtain ⟨f_c, hf_m, hf_ge1, hf_int, hmaj⟩ :=
    mf_tools_meanJump_majorant hlam hadm haFin hbFin haInf hbInf
  exact ⟨c_lo, f_c, hc_lo, hf_m, hf_ge1, hf_int,
    (measurable_mfMeanJump 𝕋 νi τ hη hζ ((isSignalDrivenMFStrategy_iff _ π).mp hπ).1).aemeasurable,
    (hlow π hπ).2.and (hmaj π hπ)⟩

private lemma aestronglyMeasurable_relUtility_sub {Ec Ei : Type*} [MeasurableSpace Ec]
    [MeasurableSpace Ei] {μ : Measure (Ec × Ei)} {α θ φ : ℝ} {η : Ec × Ei → ℝ}
    (hη : Measurable η) {mc : Ec → ℝ} (hmc : AEMeasurable mc (μ.map Prod.fst)) :
    AEStronglyMeasurable (fun e ↦ relUtilityReal α θ (1 + φ * η e) (mc e.1) -
      relUtilityReal α θ 1 1) μ := by
  let f := hmc.mk mc
  have hae : (fun e : Ec × Ei ↦ mc e.1) =ᵐ[μ] fun e ↦ f e.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hmc.ae_eq_mk
  have hm_f : Measurable (fun e : Ec × Ei ↦ relUtilityReal α θ (1 + φ * η e) (f e.1) -
      relUtilityReal α θ 1 1) := by
    simp only [relUtilityReal_apply]
    exact (((((measurable_const.add (measurable_const.mul hη)).mul
      ((hmc.measurable_mk.comp measurable_fst).pow_const _)).pow_const _).div_const _).sub
      measurable_const)
  exact hm_f.stronglyMeasurable.aestronglyMeasurable.congr
    (hae.symm.mono fun e he ↦ congrArg
      (fun r ↦ relUtilityReal α θ (1 + φ * η e) r - relUtilityReal α θ 1 1) he)

private lemma aemeasurable_fst_of_null {Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    {lam : ℝ≥0} {νc : Measure Ec} {νi : Measure Ei} [IsProbabilityMeasure νi]
    {μ : Measure (Ec × Ei)} (hμ_null : ∀ {A : Set (Ec × Ei)}, (lam • νc.prod νi) A = 0 → μ A = 0)
    {mc : Ec → ℝ} (hmc : AEMeasurable mc νc) : AEMeasurable mc (μ.map Prod.fst) := by
  let f := hmc.mk mc
  let B : Set Ec := toMeasurable νc {ec | mc ec ≠ f ec}
  have hB0 : (lam • νc.prod νi) (Prod.fst ⁻¹' B) = 0 := by
    rw [show (Prod.fst ⁻¹' B : Set (Ec × Ei)) = B ×ˢ Set.univ by ext e; simp,
      show (lam • νc.prod νi) (B ×ˢ Set.univ) =
        (lam : ℝ≥0∞) * (νc.prod νi) (B ×ˢ Set.univ) from rfl,
      Measure.prod_prod, (measure_toMeasurable _).trans (ae_iff.mp hmc.ae_eq_mk),
      zero_mul, mul_zero]
  have hae : ∀ᵐ ec ∂(μ.map Prod.fst), ec ∉ B := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using
      (Measure.map_apply measurable_fst (measurableSet_toMeasurable νc _)).trans (hμ_null hB0)
  exact ⟨f, hmc.measurable_mk,
    hae.mono fun ec hec ↦ by_contra fun hne ↦ hec (subset_toMeasurable νc _ hne)⟩

private lemma continuousOn_mfEnv_jump_integral {T Ec Ei X : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei]
    [StandardBorelSpace Ei] [Nonempty Ei] [TopologicalSpace X] [FirstCountableTopology X]
    {𝕋 : Measure T} {lam : ℝ≥0} {νc : Measure Ec} [IsFiniteMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    {c_lo : ℝ} (hc_lo : 0 < c_lo) {f_c : Ec → ℝ} {t : T} {z : ℝ} {μ : Measure (Ec × Ei)}
    (hμ_null : ∀ {A : Set (Ec × Ei)}, (lam • νc.prod νi) A = 0 → μ A = 0)
    (hμ_ae : ∀ᵐ e ∂μ, ∀ φ ∈ mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z,
      0 < 1 + φ * (τ t).η e)
    {g : Ec × Ei → ℝ} (hg_int : Integrable g μ)
    (hg_ub : ∀ mc : Ec → ℝ, (∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) →
      ∀ᵐ e ∂μ, ∀ φ ∈ mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z,
        ‖relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mc e.1) -
          relUtilityReal (τ t).α (τ t).θ 1 1‖ ≤ g e)
    {S_X : Set X} {mc_fn : X → Ec → ℝ}
    (hmc_meas : ∀ x ∈ S_X, AEMeasurable (mc_fn x) (μ.map Prod.fst))
    (hmc_cont : ∀ᵐ ec ∂νc, ContinuousOn (fun x ↦ mc_fn x ec) S_X)
    (hmc_bdd : ∀ᵐ ec ∂νc, ∀ x ∈ S_X, c_lo ≤ mc_fn x ec ∧ mc_fn x ec ≤ f_c ec) :
    let barPhi := mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf
    ContinuousOn (fun p : X × ℝ ↦ ∫ e, (relUtilityReal (τ t).α (τ t).θ
        (1 + p.2 * (τ t).η e) (mc_fn p.1 e.1) - relUtilityReal (τ t).α (τ t).θ 1 1) ∂μ)
      (S_X ×ˢ barPhi t z) := by
  refine continuousOn_of_dominated (μ := μ) ?_ ?_ hg_int ?_
  · rintro ⟨x, φ⟩ ⟨hx, _⟩
    exact aestronglyMeasurable_relUtility_sub (τ t).η_meas (hmc_meas x hx)
  · rintro ⟨x, φ⟩ ⟨hx, hφ⟩
    exact (hg_ub (mc_fn x) (hmc_bdd.mono fun ec hec ↦ hec x hx)).mono fun e he ↦ he φ hφ
  · filter_upwards [hμ_ae, ae_mu_of_ae_nuc hμ_null hmc_cont,
      ae_mu_of_ae_nuc hμ_null hmc_bdd] with e he_pos he_cont he_bdd
    have hmc_pos : ∀ p ∈ S_X ×ˢ mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z,
        0 < mc_fn p.1 e.1 := fun p hp ↦ hc_lo.trans_le (he_bdd p.1 hp.1).1
    have h_a : ContinuousOn (fun p : X × ℝ ↦ 1 + p.2 * (τ t).η e)
        (S_X ×ˢ mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z) :=
      continuousOn_const.add (continuousOn_snd.mul continuousOn_const)
    have h_b : ContinuousOn (fun p : X × ℝ ↦ mc_fn p.1 e.1)
        (S_X ×ˢ mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z) :=
      he_cont.comp continuousOn_fst fun _ hp ↦ hp.1
    simp only [relUtilityReal_apply]
    refine (ContinuousOn.div_const (ContinuousOn.rpow_const
      (h_a.mul (h_b.rpow_const fun p hp ↦ Or.inl (hmc_pos p hp).ne'))
      fun p hp ↦ Or.inl (mul_pos (he_pos p.2 hp.2)
        (Real.rpow_pos_of_pos (hmc_pos p hp) _)).ne') _).sub continuousOn_const

/-- Joint continuity of the environment-parameterized zero-signal HJB target on
`S_X ×ˢ barPhi t 0`. -/
theorem continuousOn_mfEnvHJBZeroTarget {T Ec Ei X : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei]
    [StandardBorelSpace Ei] [Nonempty Ei] [TopologicalSpace X] [FirstCountableTopology X]
    {𝕋 : Measure T} {lam : ℝ≥0} {νc : Measure Ec} [IsFiniteMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {M c₀ : ℝ} (hc₀ : 0 < c₀) {t : T}
    (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) {f_c : Ec → ℝ} (hf_m : Measurable f_c)
    (hf_ge1 : ∀ ec, 1 ≤ f_c ec) (hf_int : ∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc)
    {S_X : Set X} {m0_fn : X → ℝ} (hm0_cont : ContinuousOn m0_fn S_X) {mc_fn : X → Ec → ℝ}
    (hmc_meas : ∀ x ∈ S_X, AEMeasurable (mc_fn x) νc)
    (hmc_cont : ∀ᵐ ec ∂νc, ContinuousOn (fun x ↦ mc_fn x ec) S_X)
    (hmc_bdd : ∀ᵐ ec ∂νc, ∀ x ∈ S_X, c_lo ≤ mc_fn x ec ∧ mc_fn x ec ≤ f_c ec) :
    let barPhi := mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf
    ContinuousOn (fun p : X × ℝ ↦ mfEnvHJBZeroTarget (lam • νc.prod νi) τ (m0_fn p.1)
      (mc_fn p.1) t p.2) (S_X ×ˢ barPhi t 0) := by
  let ν := lam • νc.prod νi
  obtain ⟨g, _, hg_int, hg_env⟩ := mf_env_utility_majorant (𝕋 := 𝕋) hc₀ ht
    haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
  obtain ⟨δ₀, hδ₀_pos, _, hδ₀_zero, _⟩ :=
    mfBarPhi_jump_lower_bound (𝕋 := 𝕋) (ν := ν) (τ := τ) (hη := hη) (hζ := hζ)
      haFin hbFin haInf hbInf t
  have h_int := continuousOn_mfEnv_jump_integral (𝕋 := 𝕋) (lam := lam) (νc := νc) (νi := νi)
    (hη := hη) (hζ := hζ) (aFin := aFin) (bFin := bFin) (aInf := aInf) (bInf := bInf)
    hc_lo (t := t) (z := 0) (μ := ν.restrict {e | (τ t).ζ e = 0})
    (fun hA ↦ zero_mfRestrict_null ν hA) (hδ₀_zero.mono fun _ h φ hφ ↦ hδ₀_pos.trans_le (h φ hφ))
    hg_int.integrableOn (fun mc hmc ↦ (hg_env mc hmc).1.mono fun _ h φ hφ ↦ (h φ hφ).2.2.2)
    (fun x hx ↦ aemeasurable_fst_of_null (fun hA ↦ zero_mfRestrict_null ν hA) (hmc_meas x hx))
    hmc_cont hmc_bdd
  have h_poly : ContinuousOn (fun p : X × ℝ ↦ ((τ t).κ - (τ t).r) * p.2 -
      (1 / 2 : ℝ) * (τ t).α * ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2) * p.2 ^ 2 -
      (τ t).θ * (1 - (τ t).α) * (τ t).σ₀ * p.2 * m0_fn p.1)
      (S_X ×ˢ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t 0) :=
    ((continuousOn_const.mul continuousOn_snd).sub
      (continuousOn_const.mul (continuousOn_snd.pow 2))).sub
      ((continuousOn_const.mul continuousOn_snd).mul (hm0_cont.comp continuousOn_fst fun _ h ↦ h.1))
  exact (h_poly.add h_int).congr fun p _ ↦ by
    simp only [mfEnvHJBZeroTarget_apply, Pi.add_apply]; rfl

/-- Slice continuity of `mfEnvHJBZeroTarget` on `barPhi t 0`. -/
theorem continuousOn_mfEnvHJBZeroTarget_slice {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei]
    [StandardBorelSpace Ei] [Nonempty Ei] {𝕋 : Measure T} {lam : ℝ≥0} {νc : Measure Ec}
    [IsFiniteMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {M c₀ : ℝ} (hc₀ : 0 < c₀) {t : T}
    (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) {f_c : Ec → ℝ} (hf_m : Measurable f_c)
    (hf_ge1 : ∀ ec, 1 ≤ f_c ec) (hf_int : ∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc)
    (m0 : ℝ) {mc : Ec → ℝ} (hmc_m : AEMeasurable mc νc)
    (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) :
    ContinuousOn (mfEnvHJBZeroTarget (lam • νc.prod νi) τ m0 mc t)
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0) :=
  (continuousOn_mfEnvHJBZeroTarget hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
    (X := Unit) (S_X := Set.univ) (m0_fn := fun _ ↦ m0) continuousOn_const (mc_fn := fun _ ↦ mc)
    (fun _ _ ↦ hmc_m) (ae_of_all _ fun _ ↦ continuousOn_const)
    (hmc_bdd.mono fun _ h _ _ ↦ h)).comp ((continuous_const (y := ())).prodMk
    continuous_id).continuousOn fun _ hφ ↦ ⟨trivial, hφ⟩

/-- Joint continuity of the environment-parameterized nonzero-signal HJB target on
`S_X ×ˢ barPhi t z` at any active nonzero atom `z`. -/
theorem continuousOn_mfEnvHJBJumpTarget {T Ec Ei X : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei]
    [StandardBorelSpace Ei] [Nonempty Ei] [TopologicalSpace X] [FirstCountableTopology X]
    {𝕋 : Measure T} {lam : ℝ≥0} {νc : Measure Ec} [IsFiniteMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {M c₀ : ℝ} (hc₀ : 0 < c₀) {t : T}
    (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) {f_c : Ec → ℝ} (hf_m : Measurable f_c)
    (hf_ge1 : ∀ ec, 1 ≤ f_c ec) (hf_int : ∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc)
    {z : ℝ} (hz : z ≠ 0) (hzpos : 0 < (lam • νc.prod νi) {e | (τ t).ζ e = z})
    {S_X : Set X} {mc_fn : X → Ec → ℝ} (hmc_meas : ∀ x ∈ S_X, AEMeasurable (mc_fn x) νc)
    (hmc_cont : ∀ᵐ ec ∂νc, ContinuousOn (fun x ↦ mc_fn x ec) S_X)
    (hmc_bdd : ∀ᵐ ec ∂νc, ∀ x ∈ S_X, c_lo ≤ mc_fn x ec ∧ mc_fn x ec ≤ f_c ec) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    ContinuousOn (fun p : X × ℝ ↦ mfEnvHJBJumpTarget ν τ hη hζ (mc_fn p.1) t z p.2)
      (S_X ×ˢ barPhi t z) := by
  let ν := lam • νc.prod νi
  obtain ⟨g, _, hg_int, hg_env⟩ := mf_env_utility_majorant (𝕋 := 𝕋) hc₀ ht
    haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
  obtain ⟨δ₀, hδ₀_pos, _, _, hδ₀_nz⟩ :=
    mfBarPhi_jump_lower_bound (𝕋 := 𝕋) (ν := ν) (τ := τ) (hη := hη) (hζ := hζ)
      haFin hbFin haInf hbInf t
  simpa only [mfEnvHJBJumpTarget_def] using continuousOn_mfEnv_jump_integral (𝕋 := 𝕋) (lam := lam)
    (νc := νc) (νi := νi) (hη := hη) (hζ := hζ) (aFin := aFin) (bFin := bFin) (aInf := aInf)
    (bInf := bInf) hc_lo (t := t) (z := z) (μ := mfTypeKernel ν τ hη hζ (t, z))
    (fun hA ↦ zero_mfTypeKernel_null ν τ hη hζ hz hzpos hA)
    ((hδ₀_nz z hz hzpos).mono fun _ h φ hφ ↦ hδ₀_pos.trans_le (h φ hφ))
    (zero_mfTypeKernel_int ν τ hη hζ hz hzpos hg_int)
    (fun mc hmc ↦ (hg_env mc hmc).2 z hz hzpos |>.mono fun _ h φ hφ ↦ (h φ hφ).2.2.2)
    (fun x hx ↦ aemeasurable_fst_of_null
      (fun hA ↦ zero_mfTypeKernel_null ν τ hη hζ hz hzpos hA) (hmc_meas x hx))
    hmc_cont hmc_bdd

/-- Slice continuity of `mfEnvHJBJumpTarget` at an active nonzero atom `z`. -/
theorem continuousOn_mfEnvHJBJumpTarget_slice {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei]
    [StandardBorelSpace Ei] [Nonempty Ei] {𝕋 : Measure T} {lam : ℝ≥0} {νc : Measure Ec}
    [IsFiniteMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {M c₀ : ℝ} (hc₀ : 0 < c₀) {t : T}
    (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) {f_c : Ec → ℝ} (hf_m : Measurable f_c)
    (hf_ge1 : ∀ ec, 1 ≤ f_c ec) (hf_int : ∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc)
    {z : ℝ} (hz : z ≠ 0) (hzpos : 0 < (lam • νc.prod νi) {e | (τ t).ζ e = z})
    {mc : Ec → ℝ} (hmc_m : AEMeasurable mc νc)
    (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) :
    ContinuousOn (mfEnvHJBJumpTarget (lam • νc.prod νi) τ hη hζ mc t z)
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z) :=
  (continuousOn_mfEnvHJBJumpTarget hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
    hz hzpos (X := Unit) (S_X := Set.univ) (mc_fn := fun _ ↦ mc) (fun _ _ ↦ hmc_m)
    (ae_of_all _ fun _ ↦ continuousOn_const) (hmc_bdd.mono fun _ h _ _ ↦ h)).comp
    ((continuous_const (y := ())).prodMk continuous_id).continuousOn fun _ hφ ↦ ⟨trivial, hφ⟩

theorem integrable_mfEnvUtility_sub_zero {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei]
    [StandardBorelSpace Ei] [Nonempty Ei] {𝕋 : Measure T} {lam : ℝ≥0} {νc : Measure Ec}
    [IsFiniteMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {M c₀ : ℝ} (hc₀ : 0 < c₀) {t : T}
    (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) {f_c : Ec → ℝ} (hf_m : Measurable f_c)
    (hf_ge1 : ∀ ec, 1 ≤ f_c ec) (hf_int : ∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc)
    {mc : Ec → ℝ} (hmc_m : AEMeasurable mc νc) (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec)
    {φ : ℝ} (hφ : φ ∈ mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0) :
    Integrable (fun e ↦ relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mc e.1) -
        relUtilityReal (τ t).α (τ t).θ 1 1)
      ((lam • νc.prod νi).restrict {e | (τ t).ζ e = 0}) ∧
      ∀ᵐ e ∂((lam • νc.prod νi).restrict {e | (τ t).ζ e = 0}),
        0 < 1 + φ * (τ t).η e ∧ 0 < mc e.1 := by
  let ν := lam • νc.prod νi
  obtain ⟨g, _, hg_int, hg_env⟩ := mf_env_utility_majorant (𝕋 := 𝕋) hc₀ ht
    haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
  have hae := (hg_env mc hmc_bdd).1
  have hm := aestronglyMeasurable_relUtility_sub (μ := ν.restrict {e | (τ t).ζ e = 0})
    (α := (τ t).α) (θ := (τ t).θ) (φ := φ) (τ t).η_meas
    (aemeasurable_fst_of_null (fun hA ↦ zero_mfRestrict_null ν hA) hmc_m)
  exact ⟨hg_int.integrableOn.mono' hm (hae.mono fun _ h ↦ (h φ hφ).2.2.2),
    hae.mono fun _ h ↦ ⟨(h φ hφ).1, (h φ hφ).2.1⟩⟩

theorem integrable_mfEnvUtility_sub_jump {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei]
    [StandardBorelSpace Ei] [Nonempty Ei] {𝕋 : Measure T} {lam : ℝ≥0} {νc : Measure Ec}
    [IsFiniteMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {M c₀ : ℝ} (hc₀ : 0 < c₀) {t : T}
    (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) {f_c : Ec → ℝ} (hf_m : Measurable f_c)
    (hf_ge1 : ∀ ec, 1 ≤ f_c ec) (hf_int : ∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc)
    {z : ℝ} (hz : z ≠ 0) (hzpos : 0 < (lam • νc.prod νi) {e | (τ t).ζ e = z})
    {mc : Ec → ℝ} (hmc_m : AEMeasurable mc νc) (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec)
    {φ : ℝ} (hφ : φ ∈ mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z) :
    Integrable (fun e ↦ relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mc e.1) -
        relUtilityReal (τ t).α (τ t).θ 1 1)
      (mfTypeKernel (lam • νc.prod νi) τ hη hζ (t, z)) ∧
      ∀ᵐ e ∂(mfTypeKernel (lam • νc.prod νi) τ hη hζ (t, z)),
        0 < 1 + φ * (τ t).η e ∧ 0 < mc e.1 := by
  let ν := lam • νc.prod νi
  obtain ⟨g, _, hg_int, hg_env⟩ := mf_env_utility_majorant (𝕋 := 𝕋) hc₀ ht
    haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
  have hae := (hg_env mc hmc_bdd).2 z hz hzpos
  have hm := aestronglyMeasurable_relUtility_sub (μ := mfTypeKernel ν τ hη hζ (t, z))
    (α := (τ t).α) (θ := (τ t).θ) (φ := φ) (τ t).η_meas
    (aemeasurable_fst_of_null (fun hA ↦ zero_mfTypeKernel_null ν τ hη hζ hz hzpos hA) hmc_m)
  exact ⟨(zero_mfTypeKernel_int ν τ hη hζ hz hzpos hg_int).mono' hm
    (hae.mono fun _ h ↦ (h φ hφ).2.2.2), hae.mono fun _ h ↦ ⟨(h φ hφ).1, (h φ hφ).2.1⟩⟩

theorem bddAbove_mfEnvHJBZeroTarget {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] {𝕋 : Measure T} {lam : ℝ≥0} {νc : Measure Ec} [IsFiniteMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {M c₀ : ℝ} (hc₀ : 0 < c₀) {t : T}
    (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) {f_c : Ec → ℝ} (hf_m : Measurable f_c)
    (hf_ge1 : ∀ ec, 1 ≤ f_c ec) (hf_int : ∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc)
    (m0 : ℝ) {mc : Ec → ℝ} (hmc_m : AEMeasurable mc νc)
    (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) :
    BddAbove (mfEnvHJBZeroTarget (lam • νc.prod νi) τ m0 mc t ''
      mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0) := by
  have hbar := mfBarPhi_eq_Icc 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0
  exact hbar ▸ isCompact_Icc.bddAbove_image (hbar ▸
    continuousOn_mfEnvHJBZeroTarget_slice hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
      m0 hmc_m hmc_bdd)

theorem bddAbove_mfEnvHJBJumpTarget {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] {𝕋 : Measure T} {lam : ℝ≥0} {νc : Measure Ec} [IsFiniteMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {M c₀ : ℝ} (hc₀ : 0 < c₀) {t : T}
    (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) {f_c : Ec → ℝ} (hf_m : Measurable f_c)
    (hf_ge1 : ∀ ec, 1 ≤ f_c ec) (hf_int : ∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc)
    {z : ℝ} (hz : z ≠ 0) (hzpos : 0 < (lam • νc.prod νi) {e | (τ t).ζ e = z})
    {mc : Ec → ℝ} (hmc_m : AEMeasurable mc νc)
    (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) :
    BddAbove (mfEnvHJBJumpTarget (lam • νc.prod νi) τ hη hζ mc t z ''
      mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z) := by
  have hbar := mfBarPhi_eq_Icc 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z
  exact hbar ▸ isCompact_Icc.bddAbove_image (hbar ▸
    continuousOn_mfEnvHJBJumpTarget_slice hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
      hz hzpos hmc_m hmc_bdd)

theorem bddAbove_mfHJBZeroTarget {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0} (hlam : 0 < lam)
    {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {M c₀ : ℝ} (hc₀ : 0 < c₀)
    {t : T} (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π) :
    BddAbove (mfHJBZeroTarget 𝕋 (lam • νc.prod νi) νi τ π t ''
      mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0) := by
  obtain ⟨c_lo, f_c, hc_lo, hf_m, hf_ge1, hf_int, hmc_m, hmc_bdd⟩ :=
    mf_meanJump_env_props hlam hadm haFin hbFin haInf hbInf hπ
  exact bddAbove_mfEnvHJBZeroTarget hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
    _ hmc_m hmc_bdd

theorem bddAbove_mfHJBJumpTarget {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0} (hlam : 0 < lam)
    {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {M c₀ : ℝ} (hc₀ : 0 < c₀)
    {t : T} (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {z : ℝ} (hz : z ≠ 0)
    (hzpos : 0 < (lam • νc.prod νi) {e | (τ t).ζ e = z}) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π) :
    BddAbove (mfHJBJumpTarget 𝕋 (lam • νc.prod νi) νi τ hη hζ π t z ''
      mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z) := by
  obtain ⟨c_lo, f_c, hc_lo, hf_m, hf_ge1, hf_int, hmc_m, hmc_bdd⟩ :=
    mf_meanJump_env_props hlam hadm haFin hbFin haInf hbInf hπ
  exact bddAbove_mfEnvHJBJumpTarget hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
    hz hzpos hmc_m hmc_bdd

end ContinuityAndIntegrability

end Papers.arxiv_2503_16039

end
