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

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Papers.arxiv_2503_16039.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.Support
import Papers.arxiv_2503_16039.MeyerMarket
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Mean-Field Type Space, Standing Assumptions, and Weakly Measurable Portfolio Intervals

Section 3.1 of arXiv:2503.16039v4 (Bank & Sedrakjan):
measurable type parameterizations on `(T, 𝕋)`, conditional mark kernels `mfTypeKernel`,
essential jump bounds `mfEtaUnder`/`mfEtaOver`, standing type-distribution assumptions
`IsAdmissibleMFTypeDist` (`Assumption 3.1`, `main.tex` L717–738), compact
admissible strategy intervals `mfBarPhi`, and Effros weak measurability (`Lemma 3.2`, `main.tex`
L753–775).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

open scoped Papers.arxiv_2503_16039

/-! ### 1. Measurable Type-Space Parameterizations and Conditional Mark Kernels -/

/-- Joint measurability of an investor-type parameterization `τ : T → InvestorType E`
(`Section 3.1`, `main.tex` L639–647, L662–663). -/
def IsMeasurableTypeParam {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    (τ : T → InvestorType E) : Prop :=
  Measurable (fun t ↦ (τ t).x₀) ∧ Measurable (fun t ↦ (τ t).r) ∧
  Measurable (fun t ↦ (τ t).κ) ∧ Measurable (fun t ↦ (τ t).σ) ∧
  Measurable (fun t ↦ (τ t).σ₀) ∧ Measurable (fun t ↦ (τ t).α) ∧
  Measurable (fun t ↦ (τ t).θ) ∧
  Measurable (Function.uncurry (fun t ↦ (τ t).η)) ∧
  Measurable (Function.uncurry (fun t ↦ (τ t).ζ))

@[simp]
theorem isMeasurableTypeParam_iff {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    {τ : T → InvestorType E} :
    IsMeasurableTypeParam τ ↔
      Measurable (fun t ↦ (τ t).x₀) ∧ Measurable (fun t ↦ (τ t).r) ∧
      Measurable (fun t ↦ (τ t).κ) ∧ Measurable (fun t ↦ (τ t).σ) ∧
      Measurable (fun t ↦ (τ t).σ₀) ∧ Measurable (fun t ↦ (τ t).α) ∧
      Measurable (fun t ↦ (τ t).θ) ∧
      Measurable (Function.uncurry (fun t ↦ (τ t).η)) ∧
      Measurable (Function.uncurry (fun t ↦ (τ t).ζ)) := Iff.rfl

theorem IsMeasurableTypeParam.measurable_x₀ {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    {τ : T → InvestorType E} (h : IsMeasurableTypeParam τ) : Measurable (fun t ↦ (τ t).x₀) :=
  h.1

theorem IsMeasurableTypeParam.measurable_r {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    {τ : T → InvestorType E} (h : IsMeasurableTypeParam τ) : Measurable (fun t ↦ (τ t).r) :=
  h.2.1

theorem IsMeasurableTypeParam.measurable_κ {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    {τ : T → InvestorType E} (h : IsMeasurableTypeParam τ) : Measurable (fun t ↦ (τ t).κ) :=
  h.2.2.1

theorem IsMeasurableTypeParam.measurable_σ {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    {τ : T → InvestorType E} (h : IsMeasurableTypeParam τ) : Measurable (fun t ↦ (τ t).σ) :=
  h.2.2.2.1

theorem IsMeasurableTypeParam.measurable_σ₀ {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    {τ : T → InvestorType E} (h : IsMeasurableTypeParam τ) : Measurable (fun t ↦ (τ t).σ₀) :=
  h.2.2.2.2.1

theorem IsMeasurableTypeParam.measurable_α {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    {τ : T → InvestorType E} (h : IsMeasurableTypeParam τ) : Measurable (fun t ↦ (τ t).α) :=
  h.2.2.2.2.2.1

theorem IsMeasurableTypeParam.measurable_θ {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    {τ : T → InvestorType E} (h : IsMeasurableTypeParam τ) : Measurable (fun t ↦ (τ t).θ) :=
  h.2.2.2.2.2.2.1

theorem IsMeasurableTypeParam.measurable_η {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    {τ : T → InvestorType E} (h : IsMeasurableTypeParam τ) :
    Measurable (Function.uncurry (fun t ↦ (τ t).η)) :=
  h.2.2.2.2.2.2.2.1

theorem IsMeasurableTypeParam.measurable_ζ {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    {τ : T → InvestorType E} (h : IsMeasurableTypeParam τ) :
    Measurable (Function.uncurry (fun t ↦ (τ t).ζ)) :=
  h.2.2.2.2.2.2.2.2

/-- Type-indexed conditional mark disintegration kernel `K^t(z, ·)` on `(T × ℝ)` into mark space
`E` (`\eqref{eq:disintegration_mf}`, `main.tex` L672–675). -/
def mfTypeKernel {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] (τ : T → InvestorType E)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) : Kernel (T × ℝ) E :=
  paramSignalKernel ν (fun t ↦ (τ t).η) (fun t ↦ (τ t).ζ) hη hζ

theorem mfTypeKernel_def {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) :
    mfTypeKernel ν τ hη hζ = paramSignalKernel ν (fun t ↦ (τ t).η) (fun t ↦ (τ t).ζ) hη hζ := by
  rfl

/-- Every fiber measure of `mfTypeKernel` is a probability measure (`IsMarkovKernel`). -/
scoped instance instIsMarkovKernelMfTypeKernel {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) :
    IsMarkovKernel (mfTypeKernel ν τ hη hζ) :=
  ⟨fun p ↦ by
    rw [mfTypeKernel_def]
    exact isProbabilityMeasure_paramSignalKernel ν _ _ hη hζ p⟩

/-- On any nonzero signal atom `z ≠ 0` with `0 < ν {e | (τ t).ζ e = z}`, `mfTypeKernel` equals
the normalized restriction `(ν {e | (τ t).ζ e = z})⁻¹ • ν.restrict {e | (τ t).ζ e = z}`. -/
theorem mfTypeKernel_of_ne_zero_of_pos {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) {t : T} {z : ℝ}
    (hz : z ≠ 0) (hpos : 0 < ν {e | (τ t).ζ e = z}) :
    mfTypeKernel ν τ hη hζ (t, z) =
      (ν {e | (τ t).ζ e = z})⁻¹ • ν.restrict {e | (τ t).ζ e = z} := by
  rw [mfTypeKernel_def]
  exact paramSignalKernel_eq_atom_of_pos ν (fun t ↦ (τ t).η) (fun t ↦ (τ t).ζ) hη hζ hz hpos

/-- Type-dependent lower essential jump bound `\underline{η}^t(z)` (`main.tex` L677–679). -/
def mfEtaUnder {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] (τ : T → InvestorType E)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (t : T) (z : ℝ) : EReal :=
  etaUnder ν (τ t).η (τ t).ζ (fun z' ↦ mfTypeKernel ν τ hη hζ (t, z')) z

/-- Type-dependent upper essential jump bound `\overline{η}^t(z)` (`main.tex` L678–680). -/
def mfEtaOver {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] (τ : T → InvestorType E)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (t : T) (z : ℝ) : EReal :=
  etaOver ν (τ t).η (τ t).ζ (fun z' ↦ mfTypeKernel ν τ hη hζ (t, z')) z

theorem mfEtaUnder_def {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (t : T) (z : ℝ) :
    mfEtaUnder ν τ hη hζ t z =
      etaUnder ν (τ t).η (τ t).ζ (fun z' ↦ mfTypeKernel ν τ hη hζ (t, z')) z := by
  rfl

theorem mfEtaOver_def {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (t : T) (z : ℝ) :
    mfEtaOver ν τ hη hζ t z =
      etaOver ν (τ t).η (τ t).ζ (fun z' ↦ mfTypeKernel ν τ hη hζ (t, z')) z := by
  rfl

@[simp]
theorem mfEtaUnder_zero {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (t : T) :
    mfEtaUnder ν τ hη hζ t 0 =
      jumpEssInf (ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0}) (τ t).η := by
  rw [mfEtaUnder_def, etaUnder_zero]

@[simp]
theorem mfEtaOver_zero {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (t : T) :
    mfEtaOver ν τ hη hζ t 0 =
      jumpEssSup (ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0}) (τ t).η := by
  rw [mfEtaOver_def, etaOver_zero]

@[simp]
theorem mfEtaUnder_of_ne_zero {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (t : T) {z : ℝ} (hz : z ≠ 0) :
    mfEtaUnder ν τ hη hζ t z = jumpEssInf (mfTypeKernel ν τ hη hζ (t, z)) (τ t).η := by
  rw [mfEtaUnder_def, etaUnder_of_ne_zero _ _ _ _ hz]

@[simp]
theorem mfEtaOver_of_ne_zero {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (t : T) {z : ℝ} (hz : z ≠ 0) :
    mfEtaOver ν τ hη hζ t z = jumpEssSup (mfTypeKernel ν τ hη hζ (t, z)) (τ t).η := by
  rw [mfEtaOver_def, etaOver_of_ne_zero _ _ _ _ hz]

/-- Type-dependent wealth-nonnegativity portfolio interval `Φ^t(z)` (`main.tex` L690–699). -/
def mfAdmissiblePosRange {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (t : T) (z : ℝ) : Set ℝ :=
  admissiblePosRange ν (τ t).η (τ t).ζ (fun z' ↦ mfTypeKernel ν τ hη hζ (t, z')) z

theorem mfAdmissiblePosRange_def {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (t : T) (z : ℝ) :
    mfAdmissiblePosRange ν τ hη hζ t z =
      admissiblePosRange ν (τ t).η (τ t).ζ (fun z' ↦ mfTypeKernel ν τ hη hζ (t, z')) z := by
  rfl

/-- Representative investor's lifted signal process `Z_s(t₀, ω) = Z^{t₀}_s(ω)` on `T × Ω`
(`main.tex` L667–669). -/
def mfSignalProcess {T Ω E : Type*} [MeasurableSpace E] (N : Ω → Measure (ℝ≥0 × E))
    (τ : T → InvestorType E) (s : ℝ≥0) (p : T × Ω) : ℝ :=
  signalProcess N (τ p.1).ζ s p.2

@[simp]
theorem mfSignalProcess_apply {T Ω E : Type*} [MeasurableSpace E] (N : Ω → Measure (ℝ≥0 × E))
    (τ : T → InvestorType E) (s : ℝ≥0) (p : T × Ω) :
    mfSignalProcess N τ s p = signalProcess N (τ p.1).ζ s p.2 := by rfl

/-! ### 2. Standing Mean-Field Type-Distribution Assumptions (`Assumption assumption:T`) -/

/-- A measure `𝕋` on `T` has finite essential support if it is concentrated on a finite subset
`S : Finset T` (`𝕋 (S : Set T)ᶜ = 0`). -/
def HasFiniteMeasureSupport {T : Type*} {_ : MeasurableSpace T} (𝕋 : Measure T) : Prop :=
  ∃ S : Finset T, 𝕋 (S : Set T)ᶜ = 0

@[simp]
theorem hasFiniteMeasureSupport_iff {T : Type*} [MeasurableSpace T] {𝕋 : Measure T} :
    HasFiniteMeasureSupport 𝕋 ↔ ∃ S : Finset T, 𝕋 (S : Set T)ᶜ = 0 := Iff.rfl

/-- On a second-countable `T₁` space, `HasFiniteMeasureSupport 𝕋` is equivalent to finiteness of
the topological measure support `(𝕋.support).Finite` (`|supp 𝕋| < ∞`). -/
theorem hasFiniteMeasureSupport_iff_support_finite {T : Type*} [TopologicalSpace T]
    [SecondCountableTopology T] [T1Space T] [MeasurableSpace T] (𝕋 : Measure T) :
    HasFiniteMeasureSupport 𝕋 ↔ 𝕋.support.Finite := by
  constructor
  · rintro ⟨S, hS⟩
    exact S.finite_toSet.subset
      (Measure.support_subset_of_isClosed S.finite_toSet.isClosed (ae_iff.mpr hS))
  · intro hfin; refine ⟨hfin.toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]; exact ae_iff.mp Measure.support_mem_ae

/-- Standing mean-field type-distribution assumption `Assumption assumption:T` (`(T₁)`–`(T₆)`,
`main.tex` L703–724). -/
def IsAdmissibleMFTypeDist {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (𝕋 : Measure T) (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) : Prop :=
  (∀ᵐ t ∂𝕋, NonnegJumpCond ν (τ t).η) ∧
  (∀ᵐ t ∂𝕋, ∀ z ∈ Set.range (τ t).ζ \ {0},
    mfEtaUnder ν τ hη hζ t z < 0 ∧ 0 < mfEtaOver ν τ hη hζ t z) ∧
  (∀ᵐ t ∂𝕋, (Set.range (τ t).ζ).Finite) ∧
  ((∃ M : ℝ, ∀ᵐ t ∂𝕋, |(τ t).r| + |(τ t).κ| + (τ t).σ + (τ t).σ₀ + (τ t).α ≤ M) ∧
    Integrable (fun t ↦ Real.log (τ t).x₀) 𝕋) ∧
  (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᵐ t ∂𝕋, ∀ z : ℝ,
    (c₀ : EReal) ≤ mfEtaOver ν τ hη hζ t z ∧
      mfEtaUnder ν τ hη hζ t z ≤ ((-c₀ : ℝ) : EReal)) ∧
  ((HasFiniteMeasureSupport 𝕋 →
      ∃ S : Finset T, 𝕋 (S : Set T)ᶜ = 0 ∧
        ∀ t ∈ S, ∀ p : ℝ, 0 < p → Integrable (fun e ↦ (1 + (τ t).η e) ^ p) ν) ∧
    (¬ HasFiniteMeasureSupport 𝕋 →
      ∃ M_η : ℝ, ∀ᵐ q ∂(𝕋.prod ν), (τ q.1).η q.2 ≤ M_η))

theorem isAdmissibleMFTypeDist_iff {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (𝕋 : Measure T) (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) :
    IsAdmissibleMFTypeDist 𝕋 ν τ hη hζ ↔
      (∀ᵐ t ∂𝕋, NonnegJumpCond ν (τ t).η) ∧
      (∀ᵐ t ∂𝕋, ∀ z ∈ Set.range (τ t).ζ \ {0},
        mfEtaUnder ν τ hη hζ t z < 0 ∧ 0 < mfEtaOver ν τ hη hζ t z) ∧
      (∀ᵐ t ∂𝕋, (Set.range (τ t).ζ).Finite) ∧
      ((∃ M : ℝ, ∀ᵐ t ∂𝕋, |(τ t).r| + |(τ t).κ| + (τ t).σ + (τ t).σ₀ + (τ t).α ≤ M) ∧
        Integrable (fun t ↦ Real.log (τ t).x₀) 𝕋) ∧
      (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᵐ t ∂𝕋, ∀ z : ℝ,
        (c₀ : EReal) ≤ mfEtaOver ν τ hη hζ t z ∧
          mfEtaUnder ν τ hη hζ t z ≤ ((-c₀ : ℝ) : EReal)) ∧
      ((HasFiniteMeasureSupport 𝕋 →
          ∃ S : Finset T, 𝕋 (S : Set T)ᶜ = 0 ∧
            ∀ t ∈ S, ∀ p : ℝ, 0 < p → Integrable (fun e ↦ (1 + (τ t).η e) ^ p) ν) ∧
        (¬ HasFiniteMeasureSupport 𝕋 →
          ∃ M_η : ℝ, ∀ᵐ q ∂(𝕋.prod ν), (τ q.1).η q.2 ≤ M_η)) :=
  Iff.rfl

/-- Pointwise no-arbitrage jump bounds on `Set.range ζ \ {0}` for a finite-range measurable signal
`ζ` imply the `(signalMeasure ν ζ).restrict {0}ᶜ`-almost-everywhere `NoArbitrageJumpCond`. -/
theorem noArbitrageJumpCond_of_forall_range {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {η ζ : E → ℝ} {K : ℝ → Measure E} (hζ : Measurable ζ) (hfin : (Set.range ζ).Finite)
    (hna : ∀ z ∈ Set.range ζ \ {0}, etaUnder ν η ζ K z < 0 ∧ 0 < etaOver ν η ζ K z) :
    NoArbitrageJumpCond ν η ζ K := by
  rw [noArbitrageJumpCond_iff, ae_restrict_iff' (measurableSet_singleton 0).compl]
  have hnull : signalMeasure ν ζ (Set.range ζ)ᶜ = 0 := by
    rw [signalMeasure_apply ν hζ.aemeasurable hfin.isClosed.measurableSet.compl]; simp
  exact (ae_iff.mpr hnull).mono fun z hz hne ↦ hna z ⟨hz, hne⟩

/-- Under `IsAdmissibleMFTypeDist`, `NoArbitrageJumpCond` holds for `𝕋`-almost every type `t`. -/
theorem IsAdmissibleMFTypeDist.ae_noArbitrageJumpCond {T E : Type*} [MeasurableSpace T]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {𝕋 : Measure T} {ν : Measure E}
    [IsFiniteMeasure ν] {τ : T → InvestorType E}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (h : IsAdmissibleMFTypeDist 𝕋 ν τ hη hζ) :
    ∀ᵐ t ∂𝕋, NoArbitrageJumpCond ν (τ t).η (τ t).ζ (fun z' ↦ mfTypeKernel ν τ hη hζ (t, z')) := by
  filter_upwards [h.2.1, h.2.2.1] with t hna hfin
  exact noArbitrageJumpCond_of_forall_range ν (τ t).ζ_meas hfin hna

/-! ### 3. Compact Admissible Intervals `mfBarPhi` and Weak Measurability -/

/-- Type-dependent compact admissible portfolio interval `\bar{Φ}^t(z)` for measurable margins
`a, b : T → ℝ` (`main.tex` L730–732). -/
def mfBarPhiFinite {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] (τ : T → InvestorType E)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (a b : T → ℝ) (t : T) (z : ℝ) : Set ℝ :=
  Set.Icc (-(1 - a t) * erealInvReal (mfEtaOver ν τ hη hζ t z))
    (-(1 - b t) * erealInvReal (mfEtaUnder ν τ hη hζ t z))

theorem mfBarPhiFinite_def {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (a b : T → ℝ) (t : T) (z : ℝ) :
    mfBarPhiFinite ν τ hη hζ a b t z =
      Set.Icc (-(1 - a t) * erealInvReal (mfEtaOver ν τ hη hζ t z))
        (-(1 - b t) * erealInvReal (mfEtaUnder ν τ hη hζ t z)) := by
  rfl

/-- Type-dependent compact admissible portfolio interval `\bar{Φ}^t(z)` for constant margins
`a, b ∈ (0, 1]` (`\eqref{eq:positionboundsTinfty}`, `main.tex` L734–736). -/
def mfBarPhiInfinite {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] (τ : T → InvestorType E)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (a b : ℝ) (t : T) (z : ℝ) : Set ℝ :=
  Set.Icc (-(1 - a) * erealInvReal (mfEtaOver ν τ hη hζ t z))
    (-(1 - b) * erealInvReal (mfEtaUnder ν τ hη hζ t z))

theorem mfBarPhiInfinite_def {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (a b : ℝ) (t : T) (z : ℝ) :
    mfBarPhiInfinite ν τ hη hζ a b t z =
      Set.Icc (-(1 - a) * erealInvReal (mfEtaOver ν τ hη hζ t z))
        (-(1 - b) * erealInvReal (mfEtaUnder ν τ hη hζ t z)) := by
  rfl

/-- Unified type-dependent compact admissible portfolio correspondence `\bar{Φ}^t(z)`
(`main.tex` L729–736). -/
def mfBarPhi {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (𝕋 : Measure T) (ν : Measure E) [IsFiniteMeasure ν] (τ : T → InvestorType E)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (aFin bFin : T → ℝ) (aInf bInf : ℝ) (t : T) (z : ℝ) : Set ℝ := by
  classical
  exact if HasFiniteMeasureSupport 𝕋 then mfBarPhiFinite ν τ hη hζ aFin bFin t z
    else mfBarPhiInfinite ν τ hη hζ aInf bInf t z

theorem mfBarPhi_of_hasFiniteMeasureSupport {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {𝕋 : Measure T} (hfin : HasFiniteMeasureSupport 𝕋)
    (ν : Measure E) [IsFiniteMeasure ν] (τ : T → InvestorType E)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (aFin bFin : T → ℝ) (aInf bInf : ℝ) :
    mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf = mfBarPhiFinite ν τ hη hζ aFin bFin := by
  ext t z; dsimp [mfBarPhi]; rw [ite_eq_left hfin]

theorem mfBarPhi_of_not_hasFiniteMeasureSupport {T E : Type*} [MeasurableSpace T]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {𝕋 : Measure T}
    (hinf : ¬ HasFiniteMeasureSupport 𝕋) (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (aFin bFin : T → ℝ) (aInf bInf : ℝ) :
    mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf = mfBarPhiInfinite ν τ hη hζ aInf bInf := by
  ext t z; dsimp [mfBarPhi]; rw [ite_eq_right hinf]

/-- Fiberwise essential supremum `a ↦ jumpEssSup (κ a) (f a)` is measurable into `EReal`. -/
theorem measurable_jumpEssSup_kernel {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    (κ : Kernel α E) (hκ : ∀ a, IsFiniteMeasure (κ a)) {f : α → E → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a ↦ jumpEssSup (κ a) (f a)) := by
  refine measurable_of_Iic fun x ↦ ?_; induction x using EReal.rec with
  | bot =>
    have heq : (fun a ↦ jumpEssSup (κ a) (f a)) ⁻¹' Set.Iic ⊥ = {a | κ a Set.univ = 0} := by
      ext a
      change jumpEssSup (κ a) (f a) ≤ ⊥ ↔ κ a Set.univ = 0
      rw [jumpEssSup_def]
      refine ⟨fun hle ↦ ?_, fun h0 ↦ by rw [Measure.measure_univ_eq_zero.mp h0]; simp⟩
      have hbot : ∀ᵐ _ ∂(κ a), False :=
        ((ae_le_essSup (f := fun e ↦ (f a e : EReal))).mono fun _ he ↦ he.trans hle).mono
          fun e he ↦ not_lt_of_ge he (EReal.bot_lt_coe (f a e))
      rw [ae_iff] at hbot; simpa using hbot
    rw [heq]; exact Kernel.measurable_coe κ MeasurableSet.univ (measurableSet_singleton 0)
  | coe c =>
    have heq : (fun a ↦ jumpEssSup (κ a) (f a)) ⁻¹' Set.Iic (c : EReal) =
        {a | κ a (Prod.mk a ⁻¹' {q : α × E | c < f q.1 q.2}) = 0} := by
      ext a
      change jumpEssSup (κ a) (f a) ≤ (c : EReal) ↔
        κ a (Prod.mk a ⁻¹' {q : α × E | c < f q.1 q.2}) = 0
      rw [jumpEssSup_def]
      refine ⟨fun hle ↦ ?_, fun hnull ↦ essSup_le_of_ae_le (c : EReal) ?_⟩
      · have hae : ∀ᵐ e ∂(κ a), (f a e : EReal) ≤ (c : EReal) :=
          (ae_le_essSup (f := fun e ↦ (f a e : EReal))).mono fun _ he ↦ he.trans hle
        rw [ae_iff] at hae
        simpa only [Set.preimage_ofPred_eq, EReal.coe_le_coe_iff, not_le] using hae
      · change ∀ᵐ e ∂(κ a), (f a e : EReal) ≤ (c : EReal)
        rw [ae_iff]
        simpa only [Set.preimage_ofPred_eq, EReal.coe_le_coe_iff, not_le] using hnull
    rw [heq]; exact Kernel.measurable_kernel_prodMk_left_of_finite
      (measurableSet_lt measurable_const hf) hκ (measurableSet_singleton 0)
  | top =>
    have heq : (fun a ↦ jumpEssSup (κ a) (f a)) ⁻¹' Set.Iic ⊤ = Set.univ := by ext a; simp
    rw [heq]; exact MeasurableSet.univ

/-- Fiberwise essential infimum `a ↦ jumpEssInf (κ a) (f a)` is measurable into `EReal`. -/
theorem measurable_jumpEssInf_kernel {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    (κ : Kernel α E) (hκ : ∀ a, IsFiniteMeasure (κ a)) {f : α → E → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a ↦ jumpEssInf (κ a) (f a)) := by
  refine measurable_of_Iio fun x ↦ ?_
  have hcompl : (fun a ↦ jumpEssInf (κ a) (f a)) ⁻¹' Set.Iio x =
      {a | x ≤ jumpEssInf (κ a) (f a)}ᶜ := by ext a; simp [not_le]
  rw [hcompl]; refine MeasurableSet.compl ?_; induction x using EReal.rec with
  | bot =>
    have heq : {a : α | ⊥ ≤ jumpEssInf (κ a) (f a)} = Set.univ := by ext a; simp
    rw [heq]; exact MeasurableSet.univ
  | coe c =>
    have heq : {a : α | (c : EReal) ≤ jumpEssInf (κ a) (f a)} =
        {a | κ a (Prod.mk a ⁻¹' {q : α × E | f q.1 q.2 < c}) = 0} := by
      ext a
      change (c : EReal) ≤ jumpEssInf (κ a) (f a) ↔
        κ a (Prod.mk a ⁻¹' {q : α × E | f q.1 q.2 < c}) = 0
      rw [jumpEssInf_def]
      refine ⟨fun hle ↦ ?_, fun hnull ↦ le_essInf_of_ae_le (c : EReal) ?_⟩
      · have hae : ∀ᵐ e ∂(κ a), (c : EReal) ≤ (f a e : EReal) :=
          (ae_essInf_le (f := fun e ↦ (f a e : EReal))).mono fun _ he ↦ hle.trans he
        rw [ae_iff] at hae
        simpa only [Set.preimage_ofPred_eq, EReal.coe_le_coe_iff, not_le] using hae
      · change ∀ᵐ e ∂(κ a), (c : EReal) ≤ (f a e : EReal)
        rw [ae_iff]
        simpa only [Set.preimage_ofPred_eq, EReal.coe_le_coe_iff, not_le] using hnull
    rw [heq]; exact Kernel.measurable_kernel_prodMk_left_of_finite
      (measurableSet_lt hf measurable_const) hκ (measurableSet_singleton 0)
  | top =>
    have heq : {a : α | ⊤ ≤ jumpEssInf (κ a) (f a)} = {a | κ a Set.univ = 0} := by
      ext a
      change ⊤ ≤ jumpEssInf (κ a) (f a) ↔ κ a Set.univ = 0
      rw [jumpEssInf_def]
      refine ⟨fun hle ↦ ?_, fun h0 ↦ by rw [Measure.measure_univ_eq_zero.mp h0]; simp⟩
      have hbot : ∀ᵐ _ ∂(κ a), False :=
        ((ae_essInf_le (f := fun e ↦ (f a e : EReal))).mono fun _ he ↦ hle.trans he).mono
          fun e he ↦ not_lt_of_ge he (EReal.coe_lt_top (f a e))
      rw [ae_iff] at hbot; simpa using hbot
    rw [heq]; exact Kernel.measurable_coe κ MeasurableSet.univ (measurableSet_singleton 0)

private def unsignaledJumpKernel {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] (τ : T → InvestorType E)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) : Kernel T E where
  toFun t := ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0}
  measurable' := by
    rw [Measure.measurable_measure]; intro A hA
    have hS : MeasurableSet {q : T × E | (τ q.1).ζ q.2 = 0 ∧ (τ q.1).η q.2 ≠ 0 ∧ q.2 ∈ A} :=
      (hζ (measurableSet_singleton 0)).inter
        ((hη (measurableSet_singleton 0).compl).inter (hA.preimage measurable_snd))
    have heq : (fun t : T ↦ (ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0}) A) =
        fun t : T ↦ ∫⁻ e : E,
          ({q : T × E | (τ q.1).ζ q.2 = 0 ∧ (τ q.1).η q.2 ≠ 0 ∧ q.2 ∈ A}.indicator
            (fun _ ↦ 1)) (t, e) ∂ν := by
      ext t
      have hm_t : MeasurableSet {e : E | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0} :=
        ((τ t).ζ_meas (measurableSet_singleton 0)).inter
          ((τ t).η_meas (measurableSet_singleton 0).compl)
      rw [Measure.restrict_apply hA, ← lintegral_indicator_one (hA.inter hm_t)]
      congr 1; ext e
      by_cases h1 : (τ t).ζ e = 0 <;> by_cases h2 : (τ t).η e ≠ 0 <;> by_cases h3 : e ∈ A <;>
        simp [h1, h2, h3]
    rw [heq]; exact (measurable_const.indicator hS).lintegral_prod_right'

/-- Joint measurability of `(t, z) ↦ mfEtaOver ν τ hη hζ t z` on `T × ℝ`. -/
theorem measurable_uncurry_mfEtaOver {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) :
    Measurable (Function.uncurry (mfEtaOver ν τ hη hζ)) := by
  have hm0 := measurable_jumpEssSup_kernel (unsignaledJumpKernel ν τ hη hζ)
    (fun _ ↦ by dsimp [unsignaledJumpKernel]; infer_instance) hη
  have hm_z_fn : Measurable (Function.uncurry (fun p : T × ℝ ↦ (τ p.1).η)) :=
    hη.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hmz := measurable_jumpEssSup_kernel (mfTypeKernel ν τ hη hζ) (fun _ ↦ inferInstance) hm_z_fn
  have heq : Function.uncurry (mfEtaOver ν τ hη hζ) = fun p : T × ℝ ↦
      if p.2 = 0 then jumpEssSup (ν.restrict {e | (τ p.1).ζ e = 0 ∧ (τ p.1).η e ≠ 0}) (τ p.1).η
      else jumpEssSup (mfTypeKernel ν τ hη hζ p) (τ p.1).η := by
    ext ⟨t, z⟩; simp [mfEtaOver, etaOver_def]
  rw [heq]
  exact Measurable.ite (measurable_snd (measurableSet_singleton 0)) (hm0.comp measurable_fst) hmz

/-- Joint measurability of `(t, z) ↦ mfEtaUnder ν τ hη hζ t z` on `T × ℝ`. -/
theorem measurable_uncurry_mfEtaUnder {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) :
    Measurable (Function.uncurry (mfEtaUnder ν τ hη hζ)) := by
  have hm0 := measurable_jumpEssInf_kernel (unsignaledJumpKernel ν τ hη hζ)
    (fun _ ↦ by dsimp [unsignaledJumpKernel]; infer_instance) hη
  have hm_z_fn : Measurable (Function.uncurry (fun p : T × ℝ ↦ (τ p.1).η)) :=
    hη.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hmz := measurable_jumpEssInf_kernel (mfTypeKernel ν τ hη hζ) (fun _ ↦ inferInstance) hm_z_fn
  have heq : Function.uncurry (mfEtaUnder ν τ hη hζ) = fun p : T × ℝ ↦
      if p.2 = 0 then jumpEssInf (ν.restrict {e | (τ p.1).ζ e = 0 ∧ (τ p.1).η e ≠ 0}) (τ p.1).η
      else jumpEssInf (mfTypeKernel ν τ hη hζ p) (τ p.1).η := by
    ext ⟨t, z⟩; simp [mfEtaUnder, etaUnder_def]
  rw [heq]
  exact Measurable.ite (measurable_snd (measurableSet_singleton 0)) (hm0.comp measurable_fst) hmz

/-- Measurability of `t ↦ mfEtaOver ν τ hη hζ t z` for fixed `z : ℝ` (`main.tex` L750, L752). -/
theorem measurable_mfEtaOver {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (z : ℝ) :
    Measurable (fun t ↦ mfEtaOver ν τ hη hζ t z) :=
  (measurable_uncurry_mfEtaOver ν τ hη hζ).comp (measurable_id.prodMk measurable_const)

/-- Measurability of `t ↦ mfEtaUnder ν τ hη hζ t z` for fixed `z : ℝ` (`main.tex` L749, L751). -/
theorem measurable_mfEtaUnder {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (z : ℝ) :
    Measurable (fun t ↦ mfEtaUnder ν τ hη hζ t z) :=
  (measurable_uncurry_mfEtaUnder ν τ hη hζ).comp (measurable_id.prodMk measurable_const)

/-- Borel measurability of `erealInvReal : EReal → ℝ`. -/
theorem measurable_erealInvReal : Measurable erealInvReal := by
  have hm_toReal : Measurable EReal.toReal := by
    refine measurable_of_Iic fun c ↦ ?_
    have heq : EReal.toReal ⁻¹' Set.Iic c =
        (Set.Ioo (⊥ : EReal) ⊤ ∩ Set.Iic (c : EReal)) ∪
          (if (0 : ℝ) ≤ c then ({⊤, ⊥} : Set EReal) else ∅) := by
      ext x; induction x using EReal.rec with
      | bot => by_cases hc : (0 : ℝ) ≤ c <;> simp [hc]
      | coe r => by_cases hc : (0 : ℝ) ≤ c <;>
          simp [hc, EReal.bot_lt_coe, EReal.coe_lt_top, EReal.coe_ne_top, EReal.coe_ne_bot]
      | top => by_cases hc : (0 : ℝ) ≤ c <;> simp [hc]
    rw [heq]
    have h1 : MeasurableSet (Set.Ioo (⊥ : EReal) ⊤ ∩ Set.Iic (c : EReal)) :=
      measurableSet_Ioo.inter measurableSet_Iic
    by_cases hc : (0 : ℝ) ≤ c
    · rw [ite_eq_left hc]; exact h1.union ((measurableSet_singleton ⊥).insert ⊤)
    · rw [ite_eq_right hc]; simpa only [Set.union_empty] using h1
  have hset : MeasurableSet {x : EReal | x = ⊤ ∨ x = ⊥} :=
    (measurableSet_singleton ⊤).union (measurableSet_singleton ⊥)
  have heq : erealInvReal = fun x : EReal ↦
      if x ∈ ({x : EReal | x = ⊤ ∨ x = ⊥}) then (0 : ℝ) else x.toReal⁻¹ := by
    ext x; simp [erealInvReal_def]
  rw [heq]; exact Measurable.ite hset measurable_const hm_toReal.inv

/-- For measurable `l, u : T → ℝ`, `t ↦ Set.Icc (l t) (u t)` is Effros measurable. -/
theorem isEffrosMeasurable_Icc {T : Type*} [MeasurableSpace T] {l u : T → ℝ}
    (hl : Measurable l) (hu : Measurable u) :
    IsEffrosMeasurable (fun t ↦ Set.Icc (l t) (u t)) := by
  rw [isEffrosMeasurable_iff]; intro U hU
  have heq : SetValuedMap.preimage (fun t ↦ Set.Icc (l t) (u t)) U =
      ({t | l t ≤ u t} ∩ l ⁻¹' U) ∪ ({t | l t ≤ u t} ∩ u ⁻¹' U) ∪
        ⋃ (q : ℚ) (_ : (q : ℝ) ∈ U), {t | l t < (q : ℝ)} ∩ {t | (q : ℝ) < u t} := by
    ext t; simp only [SetValuedMap.mem_preimage_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨x, ⟨hlx, hxu⟩, hxU⟩
      rcases eq_or_lt_of_le hlx with rfl | hlt_l
      · exact Or.inl (Or.inl ⟨hxu, hxU⟩)
      · rcases eq_or_lt_of_le hxu with rfl | hlt_u
        · exact Or.inl (Or.inr ⟨hlt_l.le, hxU⟩)
        · obtain ⟨q, hq⟩ :=
            Rat.denseRange_cast.exists_mem_open (isOpen_Ioo.inter hU) ⟨x, ⟨hlt_l, hlt_u⟩, hxU⟩
          exact Or.inr ⟨q, hq.2, hq.1.1, hq.1.2⟩
    · rintro ((⟨hle, hlU⟩ | ⟨hle, huU⟩) | ⟨q, hqU, hlt_l, hlt_u⟩)
      · exact ⟨l t, ⟨le_rfl, hle⟩, hlU⟩
      · exact ⟨u t, ⟨hle, le_rfl⟩, huU⟩
      · exact ⟨(q : ℝ), ⟨hlt_l.le, hlt_u.le⟩, hqU⟩
  rw [heq]; have hle : MeasurableSet {t | l t ≤ u t} := measurableSet_le hl hu
  exact (((hle.inter (hl hU.measurableSet)).union (hle.inter (hu hU.measurableSet))).union
    (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      (measurableSet_lt hl measurable_const).inter (measurableSet_lt measurable_const hu)))

/-- Effros weak measurability of `t ↦ mfBarPhiFinite ν τ hη hζ a b t z`
(`Lemma lemma:weak_mb_Phi`, `main.tex` L739–761). -/
theorem isEffrosMeasurable_mfBarPhiFinite {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    {a b : T → ℝ} (ha : Measurable a) (hb : Measurable b) (z : ℝ) :
    IsEffrosMeasurable (fun t ↦ mfBarPhiFinite ν τ hη hζ a b t z) :=
  isEffrosMeasurable_Icc
    (((measurable_const.sub ha).neg).mul
      (measurable_erealInvReal.comp (measurable_mfEtaOver ν τ hη hζ z)))
    (((measurable_const.sub hb).neg).mul
      (measurable_erealInvReal.comp (measurable_mfEtaUnder ν τ hη hζ z)))

/-- Effros weak measurability of `t ↦ mfBarPhiInfinite ν τ hη hζ a b t z`
(`Lemma lemma:weak_mb_Phi`, `main.tex` L739–761). -/
theorem isEffrosMeasurable_mfBarPhiInfinite {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (a b : ℝ) (z : ℝ) :
    IsEffrosMeasurable (fun t ↦ mfBarPhiInfinite ν τ hη hζ a b t z) :=
  isEffrosMeasurable_mfBarPhiFinite ν τ hη hζ measurable_const measurable_const z

/-- **Weak measurability of type-dependent admissible intervals (`Lemma lemma:weak_mb_Phi`,
`main.tex` L739–761)**: for every signal `z : ℝ`, `t ↦ mfBarPhi ... t z` is Effros measurable. -/
theorem isEffrosMeasurable_mfBarPhi {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (𝕋 : Measure T) (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    {aFin bFin : T → ℝ} (haFin : Measurable aFin) (hbFin : Measurable bFin)
    (aInf bInf : ℝ) (z : ℝ) :
    IsEffrosMeasurable (fun t ↦ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t z) := by
  by_cases hfin : HasFiniteMeasureSupport 𝕋
  · rw [mfBarPhi_of_hasFiniteMeasureSupport hfin]
    exact isEffrosMeasurable_mfBarPhiFinite ν τ hη hζ haFin hbFin z
  · rw [mfBarPhi_of_not_hasFiniteMeasureSupport hfin]
    exact isEffrosMeasurable_mfBarPhiInfinite ν τ hη hζ aInf bInf z

end Papers.arxiv_2503_16039

end
