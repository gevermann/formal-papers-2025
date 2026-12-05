module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messoud Efendiev, Vitali Vougalter, "On the
   well-posedness of a certain model with the bi-Laplacian appearing in the Mathematical
   Biology", arXiv:2503.06811, https://arxiv.org/abs/2503.06811. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.06811/README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Sobolev.FourierPlancherel
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spatial Sobolev Space `H⁴(ℝ)` and Fourier Characterization

This module formalizes the whole-line fourth-order Hilbert Sobolev space `H⁴(ℝ)` used in
Efendiev and Vougalter (`arXiv:2503.06811`, Section 1):

* `SpaceH4`: abbreviation for `TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 4`.
* `h4ValueLpL`, `h4ValueLp`, `h4FourthDerivLpL`, `h4FourthDerivLp`: continuous real-linear
  projections onto `L²(ℝ; ℝ)` extracting the function value and fourth weak spatial derivative.
* `h4Norm`: Hilbert norm `‖ϕ‖_{H⁴(ℝ)} = √(‖ϕ‖_{L²(ℝ)}² + ‖d⁴ϕ/dx⁴‖_{L²(ℝ)}²)`, together with
  norm properties, equivalence with the `TauCeti.Wkp` Banach norm, and the Plancherel weight
  identity `∫ p, (1 + p^8) ‖Φ_B(ϕ)(p)‖² = ‖ϕ‖_{H⁴(ℝ)}²`.
* `bochnerFourier_h4FourthDerivLp_ae`: fourth-order Fourier multiplier law
  `Φ_B(d⁴ϕ/dx⁴)(p) = p⁴ Φ_B(ϕ)(p)` almost everywhere.
* `h4OfContDiff` and `h4OfFourier`: constructors assembling `SpaceH4` elements from smooth
  functions with `L²` derivatives up to order `4` and from Hermitian-symmetric `L²` Fourier
  profiles with `p⁴ û(p) ∈ L²(ℝ)`.

## Main declarations

* `Papers.«arxiv-2503.06811».SpaceH4`
* `Papers.«arxiv-2503.06811».h4ValueLpL`, `Papers.«arxiv-2503.06811».h4ValueLp`
* `Papers.«arxiv-2503.06811».h4FourthDerivLpL`, `Papers.«arxiv-2503.06811».h4FourthDerivLp`
* `Papers.«arxiv-2503.06811».h4Norm`, `Papers.«arxiv-2503.06811».h4Norm_sq`
* `Papers.«arxiv-2503.06811».bochnerFourier_h4FourthDerivLp_ae`
* `Papers.«arxiv-2503.06811».h4OfContDiff`, `Papers.«arxiv-2503.06811».h4OfFourier`

## Source correspondence

* `main.tex` (Section 1, lines 249–262):
  * `\label{ss}`: `SpaceH4`, `h4ValueLp`, `h4FourthDerivLp`, `h4OfContDiff`, `h4OfFourier`
  * `\label{n}`: `h4Norm`, `h4Norm_sq`, `integral_one_add_pow_eight_mul_norm_sq_bochnerFourier`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace Papers.arxiv_2503_06811

/-! ### Spatial Sobolev space `H⁴(ℝ)` -/

private lemma restrict_top_real_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- Isometric identification between `L²(⊤ : Opens ℝ)` and `L²(ℝ)`. -/
abbrev castTopL2ₗᵢ :
    MeasureTheory.Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) ≃ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (by rw [Opens.coe_top, Measure.restrict_univ])

/-- Continuous linear identification between `L²(⊤ : Opens ℝ)` and `L²(ℝ)`. -/
abbrev castTopL2 :
    MeasureTheory.Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  castTopL2ₗᵢ.toLinearIsometry.toContinuousLinearMap

private lemma innerSL_apply_eq_of_real (L : ℝ →L[ℝ] ℝ) : innerSL ℝ (L 1) = L := by
  ext
  simp

private lemma norm_apply_one_eq {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (L : ℝ →L[ℝ] M) : ‖L 1‖ = ‖L‖ := by
  refine le_antisymm (by simpa only [norm_one, mul_one] using L.le_opNorm 1)
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  have hx : L x = x • L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul x (1 : ℝ)
  rw [hx, norm_smul, Real.norm_eq_abs, mul_comm]

/-- Evaluate a one-dimensional iterated gradient `TauCeti.IteratedGradient ℝ m` on `(1, ..., 1)`. -/
@[expose] def evalOne : (m : ℕ) → TauCeti.IteratedGradient ℝ m →L[ℝ] ℝ
  | 0 => ContinuousLinearMap.id ℝ ℝ
  | m + 1 =>
      (evalOne m).comp (ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient ℝ m) (1 : ℝ))

/-- Inverse embedding `ℝ →L[ℝ] TauCeti.IteratedGradient ℝ m` via `toSpanSingleton ℝ`. -/
@[expose] def evalOneInv : (m : ℕ) → ℝ →L[ℝ] TauCeti.IteratedGradient ℝ m
  | 0 => ContinuousLinearMap.id ℝ ℝ
  | m + 1 =>
      (ContinuousLinearMap.smulRightL ℝ ℝ (TauCeti.IteratedGradient ℝ m)
        (ContinuousLinearMap.id ℝ ℝ)).comp (evalOneInv m)

private lemma evalOneInv_succ_apply (m : ℕ) (c h : ℝ) :
    evalOneInv (m + 1) c h = h • evalOneInv m c := by
  rw [evalOneInv, ContinuousLinearMap.comp_apply]
  rfl

private lemma norm_evalOne (m : ℕ) (A : TauCeti.IteratedGradient ℝ m) :
    ‖evalOne m A‖ = ‖A‖ := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [evalOne, comp_apply]
      exact (ih (A 1)).trans (norm_apply_one_eq A)

private lemma evalOne_succ_apply (m : ℕ) (A : TauCeti.IteratedGradient ℝ (m + 1)) (h : ℝ) :
    evalOne m (A h) = innerSL ℝ (evalOne (m + 1) A) h := by
  have hlin : A h = h • A 1 := by
    simpa only [smul_eq_mul, mul_one] using A.map_smul h (1 : ℝ)
  rw [hlin, map_smul, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
  rfl

/-- The whole-line fourth-order Hilbert Sobolev space `H⁴(ℝ) = W^{4,2}(ℝ)`. -/
abbrev SpaceH4 : Type :=
  TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 4

/-- Continuous real-linear projection extracting the `L²(ℝ; ℝ)` function value of `ϕ : SpaceH4`. -/
def h4ValueLpL : SpaceH4 →L[ℝ] MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  castTopL2.comp (TauCeti.Wkp.valueL 4)

/-- Definitional unfolding of `h4ValueLpL`. -/
theorem h4ValueLpL_def (ϕ : SpaceH4) :
    h4ValueLpL ϕ = castTopL2 (TauCeti.Wkp.value 4 ϕ) := by
  unfold h4ValueLpL
  rw [comp_apply, TauCeti.Wkp.valueL_apply]

/-- The `L²(ℝ; ℝ)` function value of `ϕ : SpaceH4`. -/
def h4ValueLp (ϕ : SpaceH4) : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  h4ValueLpL ϕ

/-- Definitional unfolding of `h4ValueLp`. -/
theorem h4ValueLp_def (ϕ : SpaceH4) : h4ValueLp ϕ = h4ValueLpL ϕ := by unfold h4ValueLp; rfl

/-- Evaluation of `h4ValueLpL` yields `h4ValueLp`. -/
@[grind =] theorem h4ValueLpL_apply (ϕ : SpaceH4) : h4ValueLpL ϕ = h4ValueLp ϕ := by
  unfold h4ValueLp; rfl

/-- Pointwise evaluation formula for `h4ValueLp ϕ`. -/
@[grind =] theorem coeFn_h4ValueLp (ϕ : SpaceH4) (x : ℝ) :
    h4ValueLp ϕ x = TauCeti.Wkp.value 4 ϕ x := by
  rw [h4ValueLp_def, h4ValueLpL_def]
  exact TauCeti.coeFn_castLpₗᵢ restrict_top_real_eq (TauCeti.Wkp.value 4 ϕ) x

/-- The `L²(ℝ; ℝ)` norm of `h4ValueLp ϕ` equals `‖TauCeti.Wkp.value 4 ϕ‖`. -/
@[grind =] theorem norm_h4ValueLp (ϕ : SpaceH4) :
    ‖h4ValueLp ϕ‖ = ‖TauCeti.Wkp.value 4 ϕ‖ := by
  rw [h4ValueLp_def, h4ValueLpL_def]; exact castTopL2ₗᵢ.norm_map _

@[simp, grind =] theorem h4ValueLp_zero : h4ValueLp 0 = 0 := map_zero h4ValueLpL
/-- Additivity of `h4ValueLp` on `SpaceH4`. -/
@[grind =] theorem h4ValueLp_add (ϕ ψ : SpaceH4) :
    h4ValueLp (ϕ + ψ) = h4ValueLp ϕ + h4ValueLp ψ := map_add h4ValueLpL ϕ ψ
/-- Negation compatibility of `h4ValueLp` on `SpaceH4`. -/
@[grind =] theorem h4ValueLp_neg (ϕ : SpaceH4) : h4ValueLp (-ϕ) = -h4ValueLp ϕ :=
  map_neg h4ValueLpL ϕ
/-- Subtraction compatibility of `h4ValueLp` on `SpaceH4`. -/
@[grind =] theorem h4ValueLp_sub (ϕ ψ : SpaceH4) :
    h4ValueLp (ϕ - ψ) = h4ValueLp ϕ - h4ValueLp ψ := map_sub h4ValueLpL ϕ ψ
/-- Scalar-multiplication compatibility of `h4ValueLp` on `SpaceH4`. -/
@[grind =] theorem h4ValueLp_smul (c : ℝ) (ϕ : SpaceH4) :
    h4ValueLp (c • ϕ) = c • h4ValueLp ϕ := map_smul h4ValueLpL c ϕ

/-- Continuous real-linear projection extracting the fourth weak derivative `d⁴ϕ/dx⁴ ∈ L²(ℝ; ℝ)`
of `ϕ : SpaceH4` by evaluating `TauCeti.Wkp.iteratedGradient 3 ϕ` on `(1, 1, 1)`. -/
def h4FourthDerivLpL : SpaceH4 →L[ℝ] MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  castTopL2.comp (((evalOne 3).compLpL 2
    ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))).comp
    (TauCeti.Wkp.iteratedGradientL 3))

/-- Definitional unfolding of `h4FourthDerivLpL`. -/
theorem h4FourthDerivLpL_def (ϕ : SpaceH4) :
    h4FourthDerivLpL ϕ =
      castTopL2 (((evalOne 3).compLpL 2
        ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
        (TauCeti.Wkp.iteratedGradient 3 ϕ)) := by
  unfold h4FourthDerivLpL; rw [comp_apply, comp_apply, TauCeti.Wkp.iteratedGradientL_apply]

/-- The fourth weak derivative `d⁴ϕ/dx⁴ ∈ L²(ℝ; ℝ)` of `ϕ : SpaceH4`. -/
def h4FourthDerivLp (ϕ : SpaceH4) : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  h4FourthDerivLpL ϕ

/-- Definitional unfolding of `h4FourthDerivLp`. -/
theorem h4FourthDerivLp_def (ϕ : SpaceH4) : h4FourthDerivLp ϕ = h4FourthDerivLpL ϕ := by
  unfold h4FourthDerivLp; rfl

/-- Evaluation of `h4FourthDerivLpL` yields `h4FourthDerivLp`. -/
@[grind =] theorem h4FourthDerivLpL_apply (ϕ : SpaceH4) : h4FourthDerivLpL ϕ = h4FourthDerivLp ϕ :=
  by unfold h4FourthDerivLp; rfl

/-- Almost-everywhere evaluation formula for `h4FourthDerivLp ϕ` in terms of
`TauCeti.Wkp.iteratedGradient 3 ϕ`. -/
theorem h4FourthDerivLp_ae (ϕ : SpaceH4) :
    (h4FourthDerivLp ϕ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ TauCeti.Wkp.iteratedGradient 3 ϕ x 1 1 1 := by
  have hcoe := ((evalOne 3).coeFn_compLpL (TauCeti.Wkp.iteratedGradient 3 ϕ)).filter_mono
    (ae_mono restrict_top_real_eq.ge)
  filter_upwards [hcoe] with x hx
  rw [h4FourthDerivLp_def, h4FourthDerivLpL_def]
  exact (TauCeti.coeFn_castLpₗᵢ restrict_top_real_eq _ x).trans hx

/-- The `L²(ℝ; ℝ)` norm of `h4FourthDerivLp ϕ` equals `‖TauCeti.Wkp.iteratedGradient 3 ϕ‖`. -/
@[grind =]
theorem norm_h4FourthDerivLp (ϕ : SpaceH4) :
    ‖h4FourthDerivLp ϕ‖ = ‖TauCeti.Wkp.iteratedGradient 3 ϕ‖ := by
  have hcast : ‖h4FourthDerivLp ϕ‖ =
      ‖((evalOne 3).compLpL 2
        ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
        (TauCeti.Wkp.iteratedGradient 3 ϕ)‖ := by
    rw [h4FourthDerivLp_def, h4FourthDerivLpL_def]
    exact castTopL2ₗᵢ.norm_map _
  rw [hcast, MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (MeasureTheory.Lp.aestronglyMeasurable _)
    (MeasureTheory.Lp.aestronglyMeasurable _) ?_
  filter_upwards [(evalOne 3).coeFn_compLpL (TauCeti.Wkp.iteratedGradient 3 ϕ)] with x hx
  rw [hx, norm_evalOne]

@[simp, grind =] theorem h4FourthDerivLp_zero : h4FourthDerivLp 0 = 0 := map_zero h4FourthDerivLpL
/-- Additivity of `h4FourthDerivLp` on `SpaceH4`. -/
@[grind =] theorem h4FourthDerivLp_add (ϕ ψ : SpaceH4) :
    h4FourthDerivLp (ϕ + ψ) = h4FourthDerivLp ϕ + h4FourthDerivLp ψ := map_add h4FourthDerivLpL ϕ ψ
/-- Negation compatibility of `h4FourthDerivLp` on `SpaceH4`. -/
@[grind =] theorem h4FourthDerivLp_neg (ϕ : SpaceH4) :
    h4FourthDerivLp (-ϕ) = -h4FourthDerivLp ϕ := map_neg h4FourthDerivLpL ϕ
/-- Subtraction compatibility of `h4FourthDerivLp` on `SpaceH4`. -/
@[grind =] theorem h4FourthDerivLp_sub (ϕ ψ : SpaceH4) :
    h4FourthDerivLp (ϕ - ψ) = h4FourthDerivLp ϕ - h4FourthDerivLp ψ := map_sub h4FourthDerivLpL ϕ ψ
/-- Scalar-multiplication compatibility of `h4FourthDerivLp` on `SpaceH4`. -/
@[grind =] theorem h4FourthDerivLp_smul (c : ℝ) (ϕ : SpaceH4) :
    h4FourthDerivLp (c • ϕ) = c • h4FourthDerivLp ϕ := map_smul h4FourthDerivLpL c ϕ

/-- Hilbert norm on `H⁴(ℝ)`: `‖ϕ‖_{H⁴(ℝ)} = √(‖ϕ‖_{L²(ℝ)}² + ‖d⁴ϕ/dx⁴‖_{L²(ℝ)}²)`. -/
def h4Norm (ϕ : SpaceH4) : ℝ :=
  Real.sqrt (‖h4ValueLp ϕ‖ ^ 2 + ‖h4FourthDerivLp ϕ‖ ^ 2)

/-- Definitional unfolding of `h4Norm`. -/
theorem h4Norm_def (ϕ : SpaceH4) :
    h4Norm ϕ = Real.sqrt (‖h4ValueLp ϕ‖ ^ 2 + ‖h4FourthDerivLp ϕ‖ ^ 2) := by
  unfold h4Norm
  rfl

/-- Nonnegativity of `h4Norm`. -/
theorem h4Norm_nonneg (ϕ : SpaceH4) : 0 ≤ h4Norm ϕ := by
  rw [h4Norm_def]
  exact Real.sqrt_nonneg _

/-- Squared `H⁴(ℝ)` norm identity:
`‖ϕ‖_{H⁴(ℝ)}² = ‖ϕ‖_{L²(ℝ)}² + ‖d⁴ϕ/dx⁴‖_{L²(ℝ)}²`. -/
theorem h4Norm_sq (ϕ : SpaceH4) :
    h4Norm ϕ ^ 2 = ‖h4ValueLp ϕ‖ ^ 2 + ‖h4FourthDerivLp ϕ‖ ^ 2 := by
  rw [h4Norm_def]
  exact Real.sq_sqrt (by positivity)

/-- The `L²(ℝ)` value norm is bounded above by `h4Norm`. -/
theorem norm_h4ValueLp_le_h4Norm (ϕ : SpaceH4) :
    ‖h4ValueLp ϕ‖ ≤ h4Norm ϕ := by
  rw [h4Norm_def]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖h4FourthDerivLp ϕ‖])

/-- The `L²(ℝ)` fourth-derivative norm is bounded above by `h4Norm`. -/
theorem norm_h4FourthDerivLp_le_h4Norm (ϕ : SpaceH4) :
    ‖h4FourthDerivLp ϕ‖ ≤ h4Norm ϕ := by
  rw [h4Norm_def]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖h4ValueLp ϕ‖])

/-- Vanishing of `h4Norm` on the zero element. -/
@[simp, grind =]
theorem h4Norm_zero : h4Norm 0 = 0 := by
  simp [h4Norm_def]

/-- Negation invariance of `h4Norm`. -/
@[grind =]
theorem h4Norm_neg (ϕ : SpaceH4) : h4Norm (-ϕ) = h4Norm ϕ := by
  rw [h4Norm_def, h4Norm_def, h4ValueLp_neg, h4FourthDerivLp_neg, norm_neg, norm_neg]

/-- Positive homogeneity of `h4Norm`. -/
theorem h4Norm_smul (c : ℝ) (ϕ : SpaceH4) : h4Norm (c • ϕ) = |c| * h4Norm ϕ := by
  rw [h4Norm_def, h4Norm_def, h4ValueLp_smul, h4FourthDerivLp_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg |c|),
    Real.sqrt_sq (abs_nonneg c)]

/-- Triangle inequality for `h4Norm`. -/
theorem h4Norm_add_le (ϕ ψ : SpaceH4) : h4Norm (ϕ + ψ) ≤ h4Norm ϕ + h4Norm ψ := by
  have h1 : ‖h4ValueLp (ϕ + ψ)‖ ≤ ‖h4ValueLp ϕ‖ + ‖h4ValueLp ψ‖ := by
    rw [h4ValueLp_add]; exact norm_add_le _ _
  have h2 : ‖h4FourthDerivLp (ϕ + ψ)‖ ≤ ‖h4FourthDerivLp ϕ‖ + ‖h4FourthDerivLp ψ‖ := by
    rw [h4FourthDerivLp_add]; exact norm_add_le _ _
  have hsq : h4Norm (ϕ + ψ) ^ 2 ≤ (h4Norm ϕ + h4Norm ψ) ^ 2 := by
    rw [h4Norm_sq, add_sq, h4Norm_sq, h4Norm_sq]
    have h1sq : ‖h4ValueLp (ϕ + ψ)‖ ^ 2 ≤ (‖h4ValueLp ϕ‖ + ‖h4ValueLp ψ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2sq : ‖h4FourthDerivLp (ϕ + ψ)‖ ^ 2 ≤
        (‖h4FourthDerivLp ϕ‖ + ‖h4FourthDerivLp ψ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hcs : ‖h4ValueLp ϕ‖ * ‖h4ValueLp ψ‖ + ‖h4FourthDerivLp ϕ‖ * ‖h4FourthDerivLp ψ‖ ≤
        h4Norm ϕ * h4Norm ψ := by
      have hnonneg : 0 ≤ h4Norm ϕ * h4Norm ψ := mul_nonneg (h4Norm_nonneg ϕ) (h4Norm_nonneg ψ)
      have hsq' : (‖h4ValueLp ϕ‖ * ‖h4ValueLp ψ‖ +
          ‖h4FourthDerivLp ϕ‖ * ‖h4FourthDerivLp ψ‖) ^ 2 ≤ (h4Norm ϕ * h4Norm ψ) ^ 2 := by
        rw [mul_pow, h4Norm_sq, h4Norm_sq]
        nlinarith [sq_nonneg (‖h4ValueLp ϕ‖ * ‖h4FourthDerivLp ψ‖ -
          ‖h4FourthDerivLp ϕ‖ * ‖h4ValueLp ψ‖)]
      nlinarith [mul_nonneg (norm_nonneg (h4ValueLp ϕ)) (norm_nonneg (h4ValueLp ψ)),
        mul_nonneg (norm_nonneg (h4FourthDerivLp ϕ)) (norm_nonneg (h4FourthDerivLp ψ))]
    linarith
  nlinarith [h4Norm_nonneg (ϕ + ψ), h4Norm_nonneg ϕ, h4Norm_nonneg ψ]

/-- Intermediate `H¹(ℝ)` element extracted from adjacent weak derivatives in `W^{m+2, 2}(ℝ)`. -/
private def wkpSuccDerivToH1 (m : ℕ) (u : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)) :
    TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
  let v := ((evalOne m).compLpL 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (TauCeti.Wkp.iteratedGradient m (TauCeti.Wkp.lowerOrder (m + 1) u))
  let g := ((evalOne (m + 1)).compLpL 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (TauCeti.Wkp.iteratedGradient (m + 1) u)
  TauCeti.W1p.mk v g <| by
    have hw := (TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient m u).clm_comp (evalOne m)
    refine (hw.congr_ae ?_).congr_ae_deriv ?_
    · exact ((evalOne m).coeFn_compLpL _).symm
    · filter_upwards [(evalOne (m + 1)).coeFn_compLpL (TauCeti.Wkp.iteratedGradient (m + 1) u)]
        with x hx
      ext
      rw [hx, comp_apply, evalOne_succ_apply]

/-- Fourth-derivative Bochner–Fourier multiplier law on `H⁴(ℝ)`:
`Φ_B(d⁴ϕ/dx⁴)(p) = p⁴ Φ_B(ϕ)(p)` for almost every `p ∈ ℝ`. -/
theorem bochnerFourier_h4FourthDerivLp_ae (ϕ : SpaceH4) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
        ((Complex.ofRealCLM.compLpL 2 volume) (h4FourthDerivLp ϕ)) p =
      (p : ℂ) ^ 4 *
        MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
          ((Complex.ofRealCLM.compLpL 2 volume) (h4ValueLp ϕ)) p := by
  let u1 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
    TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 ϕ))
  let u2 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
    wkpSuccDerivToH1 0 (TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 ϕ))
  let u3 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
    wkpSuccDerivToH1 1 (TauCeti.Wkp.lowerOrder 3 ϕ)
  let u4 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
    wkpSuccDerivToH1 2 ϕ
  have h10 : TauCeti.W1p.toComplexLp u1 =
      (Complex.ofRealCLM.compLpL 2 volume) (h4ValueLp ϕ) := by
    apply MeasureTheory.Lp.ext
    filter_upwards [TauCeti.W1p.coeFn_toComplexLp_ae u1,
      Complex.ofRealCLM.coeFn_compLpL (h4ValueLp ϕ)] with x hx1 hx2
    rw [hx1, hx2, Complex.ofRealCLM_apply, coeFn_h4ValueLp, ← TauCeti.Wkp.value_one,
      ← TauCeti.Wkp.value_succ, ← TauCeti.Wkp.value_succ, ← TauCeti.Wkp.value_succ]
  have h21 : TauCeti.W1p.toComplexLp u2 = TauCeti.W1p.dirDerivComplexLp u1 (1 : ℝ) := by
    apply MeasureTheory.Lp.ext
    have hμ : (volume : Measure ℝ) ≤ (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) :=
      restrict_top_real_eq.ge
    have hv : TauCeti.W1p.value u2 =
        ((evalOne 0).compLpL 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
          (TauCeti.W1p.gradient u1) := by
      rw [← TauCeti.Wkp.iteratedGradient_zero]
      exact TauCeti.W1p.value_mk _ _ _
    have hc := ((evalOne 0).coeFn_compLpL (TauCeti.W1p.gradient u1)).filter_mono (ae_mono hμ)
    filter_upwards [TauCeti.W1p.coeFn_toComplexLp_ae u2,
      TauCeti.W1p.coeFn_dirDerivComplexLp_ae u1 (1 : ℝ), hc] with x hx1 hx2 hx3
    rw [hx1, hx2, hv, hx3, RCLike.inner_apply, conj_trivial, mul_one]
    rfl
  have h32 : TauCeti.W1p.toComplexLp u3 = TauCeti.W1p.dirDerivComplexLp u2 (1 : ℝ) := by
    apply MeasureTheory.Lp.ext
    have hv : TauCeti.W1p.value u3 =
        ((evalOne 1).compLpL 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
          (TauCeti.Wkp.iteratedGradient 1 (TauCeti.Wkp.lowerOrder 2
            (TauCeti.Wkp.lowerOrder 3 ϕ))) := TauCeti.W1p.value_mk _ _ _
    have hg : TauCeti.W1p.gradient u2 =
        ((evalOne 1).compLpL 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
          (TauCeti.Wkp.iteratedGradient 1 (TauCeti.Wkp.lowerOrder 2
            (TauCeti.Wkp.lowerOrder 3 ϕ))) := TauCeti.W1p.gradient_mk _ _ _
    filter_upwards [TauCeti.W1p.coeFn_toComplexLp_ae u3,
      TauCeti.W1p.coeFn_dirDerivComplexLp_ae u2 (1 : ℝ)] with x hx1 hx2
    rw [hx1, hx2, hv, hg, RCLike.inner_apply, conj_trivial, mul_one]
  have h43 : TauCeti.W1p.toComplexLp u4 = TauCeti.W1p.dirDerivComplexLp u3 (1 : ℝ) := by
    apply MeasureTheory.Lp.ext
    have hv : TauCeti.W1p.value u4 =
        ((evalOne 2).compLpL 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
          (TauCeti.Wkp.iteratedGradient 2 (TauCeti.Wkp.lowerOrder 3 ϕ)) :=
      TauCeti.W1p.value_mk _ _ _
    have hg : TauCeti.W1p.gradient u3 =
        ((evalOne 2).compLpL 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
          (TauCeti.Wkp.iteratedGradient 2 (TauCeti.Wkp.lowerOrder 3 ϕ)) :=
      TauCeti.W1p.gradient_mk _ _ _
    filter_upwards [TauCeti.W1p.coeFn_toComplexLp_ae u4,
      TauCeti.W1p.coeFn_dirDerivComplexLp_ae u3 (1 : ℝ)] with x hx1 hx2
    rw [hx1, hx2, hv, hg, RCLike.inner_apply, conj_trivial, mul_one]
  have h54 : (Complex.ofRealCLM.compLpL 2 volume) (h4FourthDerivLp ϕ) =
      TauCeti.W1p.dirDerivComplexLp u4 (1 : ℝ) := by
    apply MeasureTheory.Lp.ext
    have hg : TauCeti.W1p.gradient u4 =
        ((evalOne 3).compLpL 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
          (TauCeti.Wkp.iteratedGradient 3 ϕ) := TauCeti.W1p.gradient_mk _ _ _
    have hμ : (volume : Measure ℝ) ≤ (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) :=
      restrict_top_real_eq.ge
    have hc := ((evalOne 3).coeFn_compLpL (TauCeti.Wkp.iteratedGradient 3 ϕ)).filter_mono
      (ae_mono hμ)
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (h4FourthDerivLp ϕ),
      TauCeti.W1p.coeFn_dirDerivComplexLp_ae u4 (1 : ℝ), h4FourthDerivLp_ae ϕ, hc]
      with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, Complex.ofRealCLM_apply, hx3, hg, hx4, RCLike.inner_apply,
      conj_trivial, mul_one]
    rfl
  have hd1 := TauCeti.W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae u1 (1 : ℝ)
  have hd2 := TauCeti.W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae u2 (1 : ℝ)
  have hd3 := TauCeti.W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae u3 (1 : ℝ)
  have hd4 := TauCeti.W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae u4 (1 : ℝ)
  filter_upwards [hd1, hd2, hd3, hd4] with p hp1 hp2 hp3 hp4
  rw [h54, hp4, h43, hp3, h32, hp2, h21, hp1, h10]
  simp only [RCLike.inner_apply, conj_trivial, one_mul]
  have hI4 : (Complex.I * (p : ℂ)) * ((Complex.I * (p : ℂ)) *
      ((Complex.I * (p : ℂ)) * ((Complex.I * (p : ℂ)) *
        (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
          ((Complex.ofRealCLM.compLpL 2 volume) (h4ValueLp ϕ))) p))) =
      (Complex.I ^ 4) * (p : ℂ) ^ 4 *
        (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
          ((Complex.ofRealCLM.compLpL 2 volume) (h4ValueLp ϕ))) p := by ring
  rw [hI4]
  have hI4_one : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  rw [hI4_one, one_mul]

/-- The `H⁴(ℝ)` norm vanishes if and only if `ϕ = 0`. -/
theorem h4Norm_eq_zero_iff (ϕ : SpaceH4) : h4Norm ϕ = 0 ↔ ϕ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsq : ‖h4ValueLp ϕ‖ ^ 2 + ‖h4FourthDerivLp ϕ‖ ^ 2 = 0 := by
    rw [← h4Norm_sq, h, sq, zero_mul]
  have hval0 : h4ValueLp ϕ = 0 :=
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖h4ValueLp ϕ‖, sq_nonneg ‖h4FourthDerivLp ϕ‖])
  rw [h4ValueLp_def, h4ValueLpL_def] at hval0
  have hval4 : TauCeti.Wkp.value 4 ϕ = 0 :=
    castTopL2ₗᵢ.injective (hval0.trans (map_zero castTopL2ₗᵢ).symm)
  have hlow1 : TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 ϕ)) =
      (0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) := by
    refine TauCeti.W1p.ext_value ?_
    have hv1 : TauCeti.W1p.value
        (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 ϕ))) =
        TauCeti.Wkp.value 4 ϕ := by
      rw [← TauCeti.Wkp.value_one, ← TauCeti.Wkp.value_succ, ← TauCeti.Wkp.value_succ,
        ← TauCeti.Wkp.value_succ]
    have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    rw [hv1, hval4, hv0]
  have hz1 : TauCeti.Wkp.lowerOrder 1 (0 : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2) = 0 := by
    rw [← TauCeti.Wkp.lowerOrderL_apply]
    exact map_zero _
  have hlow2 : TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 ϕ) = 0 :=
    TauCeti.Wkp.ext_lowerOrder 1 (hlow1.trans hz1.symm)
  have hz2 : TauCeti.Wkp.lowerOrder 2 (0 : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 3) = 0 := by
    rw [← TauCeti.Wkp.lowerOrderL_apply]
    exact map_zero _
  have hlow3 : TauCeti.Wkp.lowerOrder 3 ϕ = 0 :=
    TauCeti.Wkp.ext_lowerOrder 2 (hlow2.trans hz2.symm)
  have hz3 : TauCeti.Wkp.lowerOrder 3 (0 : SpaceH4) = 0 := by
    rw [← TauCeti.Wkp.lowerOrderL_apply]
    exact map_zero _
  exact TauCeti.Wkp.ext_lowerOrder 3 (hlow3.trans hz3.symm)

/-- The `H⁴(ℝ)` norm is bounded above by the `TauCeti.Wkp` norm on `SpaceH4`. -/
theorem h4Norm_le_norm (ϕ : SpaceH4) : h4Norm ϕ ≤ ‖ϕ‖ := by
  have hsq : h4Norm ϕ ^ 2 ≤ ‖ϕ‖ ^ 2 := by
    rw [h4Norm_sq, norm_h4ValueLp, norm_h4FourthDerivLp]
    have hv' : ‖TauCeti.Wkp.value 4 ϕ‖ ≤ ‖TauCeti.Wkp.lowerOrder 3 ϕ‖ := by
      simpa only [TauCeti.Wkp.value_succ] using
        TauCeti.Wkp.norm_value_le (p := (2 : ℝ≥0∞)) 3 (TauCeti.Wkp.lowerOrder 3 ϕ)
    have h1 : ‖TauCeti.Wkp.value 4 ϕ‖ ^ 2 + ‖TauCeti.Wkp.iteratedGradient 3 ϕ‖ ^ 2 ≤
        ‖TauCeti.Wkp.lowerOrder 3 ϕ‖ ^ 2 + ‖TauCeti.Wkp.iteratedGradient 3 ϕ‖ ^ 2 := by
      nlinarith [norm_nonneg (TauCeti.Wkp.value 4 ϕ), norm_nonneg (TauCeti.Wkp.lowerOrder 3 ϕ)]
    rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 3 ϕ]
    exact h1
  nlinarith [h4Norm_nonneg ϕ, norm_nonneg ϕ]

/-- **Whole-line `H⁴(ℝ)` Plancherel identity**:
`∫ p, (1 + p^8) ‖Φ_B(ϕ)(p)‖² = ‖ϕ‖_{H⁴(ℝ)}²`. -/
theorem integral_one_add_pow_eight_mul_norm_sq_bochnerFourier (ϕ : SpaceH4) :
    ∫ p : ℝ, (1 + p ^ 8) *
      ‖MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
        ((Complex.ofRealCLM.compLpL 2 volume) (h4ValueLp ϕ)) p‖ ^ 2 =
      h4Norm ϕ ^ 2 := by
  let uC := (Complex.ofRealCLM.compLpL 2 volume) (h4ValueLp ϕ)
  let d4C := (Complex.ofRealCLM.compLpL 2 volume) (h4FourthDerivLp ϕ)
  let Φu := MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ uC
  let Φd4 := MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ d4C
  have hu_norm : ‖Φu‖ ^ 2 = ‖h4ValueLp ϕ‖ ^ 2 := by
    rw [MeasureTheory.Lp.norm_bochnerPlancherelEquiv,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (h4ValueLp ϕ)] with x hx
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
  have hd4_norm : ‖Φd4‖ ^ 2 = ‖h4FourthDerivLp ϕ‖ ^ 2 := by
    rw [MeasureTheory.Lp.norm_bochnerPlancherelEquiv,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (h4FourthDerivLp ϕ)] with x hx
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
  have h1 : Integrable (fun p : ℝ ↦ ‖Φu p‖ ^ 2) := (MeasureTheory.Lp.memLp Φu).norm.integrable_sq
  have h2 : Integrable (fun p : ℝ ↦ p ^ 8 * ‖Φu p‖ ^ 2) := by
    refine ((MeasureTheory.Lp.memLp Φd4).norm.integrable_sq).congr ?_
    filter_upwards [bochnerFourier_h4FourthDerivLp_ae ϕ] with p hp
    change ‖Φd4 p‖ ^ 2 = p ^ 8 * ‖Φu p‖ ^ 2
    rw [hp, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul,
      mul_comm 4 2, pow_mul, sq_abs, ← pow_mul]
  have hsplit : (fun p : ℝ ↦ (1 + p ^ 8) * ‖Φu p‖ ^ 2) =
      fun p : ℝ ↦ ‖Φu p‖ ^ 2 + p ^ 8 * ‖Φu p‖ ^ 2 := by ext p; ring
  have hint2 : ∫ p : ℝ, p ^ 8 * ‖Φu p‖ ^ 2 = ‖Φd4‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq Φd4]
    refine integral_congr_ae ?_
    filter_upwards [bochnerFourier_h4FourthDerivLp_ae ϕ] with p hp
    change p ^ 8 * ‖Φu p‖ ^ 2 = ‖Φd4 p‖ ^ 2
    rw [hp, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul,
      mul_comm 4 2, pow_mul, sq_abs, ← pow_mul]
  rw [hsplit, integral_add h1 h2, MeasureTheory.Lp.integral_norm_sq_eq_norm_sq Φu, hint2,
    hu_norm, hd4_norm, h4Norm_sq]

/-- Construct an element of `SpaceH4` from a `C⁴(ℝ; ℝ)` function whose classical derivatives
of orders `0` through `4` belong to `L²(ℝ; ℝ)`. -/
def h4OfContDiff (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f)
    (hmem : ∀ i ≤ 4, MemLp (iteratedDeriv i f) 2 (volume : Measure ℝ)) : SpaceH4 :=
  Classical.choose <| TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn 4 hf.contDiffOn fun i hi ↦ by
    rw [restrict_top_real_eq]
    refine (hmem i hi).congr_norm
      (hf.continuous_iteratedFDeriv (by exact_mod_cast hi)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    exact (norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ) (f := f) (n := i) (x := x)).symm

/-- Almost everywhere on `ℝ`, `h4ValueLp (h4OfContDiff f hf hmem)` agrees with `f`. -/
theorem coeFn_h4ValueLp_h4OfContDiff_ae (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f)
    (hmem : ∀ i ≤ 4, MemLp (iteratedDeriv i f) 2 (volume : Measure ℝ)) :
    (h4ValueLp (h4OfContDiff f hf hmem) : ℝ → ℝ) =ᵐ[volume] f := by
  have hspec := Classical.choose_spec
    (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn 4 hf.contDiffOn fun i hi ↦ by
      rw [restrict_top_real_eq]
      exact (hmem i hi).congr_norm
        (hf.continuous_iteratedFDeriv (by exact_mod_cast hi)).aestronglyMeasurable
        (.of_forall fun x ↦
          (norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ) (f := f) (n := i) (x := x)).symm))
  have hμ : (volume : Measure ℝ) ≤ (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) :=
    restrict_top_real_eq.ge
  filter_upwards [hspec.filter_mono (ae_mono hμ)] with x hx
  rw [coeFn_h4ValueLp]
  exact hx

private lemma evalOne_iteratedGradientChain (f : ℝ → ℝ) (m : ℕ) (hf : ContDiff ℝ (m + 1) f)
    (x : ℝ) :
    evalOne m (TauCeti.iteratedGradientChain f m x) = iteratedDeriv (m + 1) f x := by
  induction m generalizing x with
  | zero =>
      rw [TauCeti.iteratedGradientChain_zero, iteratedDeriv_one]
      simp only [evalOne, id_apply]
      have h1 : ⟪gradient f x, (1 : ℝ)⟫_ℝ = gradient f x := by
        simp [RCLike.inner_apply]
      rw [← h1, gradient, InnerProductSpace.toDual_symm_apply, deriv]
  | succ m ih =>
      rw [TauCeti.iteratedGradientChain_succ, iteratedDeriv_succ]
      have hcd : ContDiff ℝ 1 (TauCeti.iteratedGradientChain f m) :=
        contDiff_iff_contDiffAt.mpr fun y ↦
          TauCeti.contDiffAt_iteratedGradientChain (m := (1 : ℕ∞ω)) hf.contDiffAt m
            (by exact_mod_cast (by omega : 1 + m + 1 ≤ m + 1 + 1))
      have hdiff : DifferentiableAt ℝ (TauCeti.iteratedGradientChain f m) x :=
        hcd.differentiable one_ne_zero x
      have hfun : (fun y ↦ evalOne m (TauCeti.iteratedGradientChain f m y)) =
          iteratedDeriv (m + 1) f :=
        funext fun y ↦ ih (hf.of_le (by exact_mod_cast Nat.le_succ (m + 1))) y
      rw [← hfun]
      have hfd := ((evalOne m).hasFDerivAt.comp x hdiff.hasFDerivAt).hasDerivAt.deriv
      dsimp only [evalOne, comp_apply, apply_apply]
      exact hfd.symm

/-- Almost everywhere on `ℝ`, `h4FourthDerivLp (h4OfContDiff f hf hmem)` agrees with
`iteratedDeriv 4 f`. -/
theorem coeFn_h4FourthDerivLp_h4OfContDiff_ae (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f)
    (hmem : ∀ i ≤ 4, MemLp (iteratedDeriv i f) 2 (volume : Measure ℝ)) :
    (h4FourthDerivLp (h4OfContDiff f hf hmem) : ℝ → ℝ) =ᵐ[volume] iteratedDeriv 4 f := by
  have hμ : (volume : Measure ℝ) ≤ (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) :=
    restrict_top_real_eq.ge
  have hval : (TauCeti.Wkp.value 4 (h4OfContDiff f hf hmem) : ℝ → ℝ) =ᵐ[
      (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)] f := by
    filter_upwards [(coeFn_h4ValueLp_h4OfContDiff_ae f hf hmem).filter_mono
      (ae_mono restrict_top_real_eq.le)] with x hx
    rwa [← coeFn_h4ValueLp]
  have hgrad := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 3
    (h4OfContDiff f hf hmem) hf.contDiffOn hval
  filter_upwards [h4FourthDerivLp_ae (h4OfContDiff f hf hmem),
    hgrad.filter_mono (ae_mono hμ)] with x hx1 hx2
  rw [hx1, hx2]
  exact evalOne_iteratedGradientChain f 3 hf x

/-! ### Fourier synthesis constructor `h4OfFourier` -/

private def fourierDerivFun (uhat : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) (k : ℕ) :
    ℝ → ℂ :=
  fun p ↦ (Complex.I * (p : ℂ)) ^ k * uhat p

private lemma memLp_fourierDerivFun (uhat : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ))
    (h4 : MemLp (fun p : ℝ ↦ (p : ℂ) ^ 4 * uhat p) 2 (volume : Measure ℝ))
    {k : ℕ} (hk : k ≤ 4) :
    MemLp (fourierDerivFun uhat k) 2 (volume : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable (fourierDerivFun uhat k) (volume : Measure ℝ) :=
    (((continuous_const.mul Complex.continuous_ofReal).pow k).aestronglyMeasurable).mul
      (MeasureTheory.Lp.aestronglyMeasurable uhat)
  have hdom : MemLp (fun p : ℝ ↦ ‖uhat p‖ + ‖(p : ℂ) ^ 4 * uhat p‖) 2 (volume : Measure ℝ) :=
    (MeasureTheory.Lp.memLp uhat).norm.add h4.norm
  refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
  dsimp only [fourierDerivFun]
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hpow : |p| ^ k ≤ 1 + |p| ^ 4 := by
    by_cases hp1 : |p| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg p) hp1).trans (by linarith [pow_nonneg (abs_nonneg p) 4])
    · push Not at hp1
      exact (pow_le_pow_right₀ hp1.le hk).trans (by linarith)
  nlinarith [norm_nonneg (uhat p)]

private lemma hermitian_fourierDerivFun
    {uhat : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)}
    (hsym : ∀ᵐ p ∂(volume : Measure ℝ), uhat (-p) = starRingEnd ℂ (uhat p)) (k : ℕ) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      fourierDerivFun uhat k (-p) = starRingEnd ℂ (fourierDerivFun uhat k p) := by
  filter_upwards [hsym] with p hp
  dsimp only [fourierDerivFun]
  rw [hp, map_mul, map_pow]
  congr 2
  simp [Complex.conj_I, Complex.conj_ofReal]

private def conjLpReal :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) where
  toFun g := Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ) g
  map_add' f g := map_add _ f g
  map_smul' c g := map_smul _ c g
  norm_map' g := by
    dsimp only [LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (MeasureTheory.Lp.aestronglyMeasurable _)
      (MeasureTheory.Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL g] with x hx
    rw [hx, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.norm_conj]

private lemma coeFn_conjLpReal (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (conjLpReal g : ℝ → ℂ) =ᵐ[volume] fun x ↦ starRingEnd ℂ (g x) := by
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL g] with x hx
  change ((Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)) g) x = _
  rw [hx, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]

private lemma bochnerPlancherelEquivReal_symm_conj_reflect_schwartz (φ : 𝓢(ℝ, ℂ)) :
    (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm
      (conjLpReal (MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
        (φ.toLp 2))) =
    conjLpReal ((MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm (φ.toLp 2)) := by
  let ψ : ℝ → ℂ := fun p ↦ starRingEnd ℂ (φ (-p))
  have hψ_int : Integrable ψ volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp φ.integrable.comp_neg
  have hψ_mem : MemLp ψ 2 volume :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp'
      ((φ.memLp 2 volume).comp_measurePreserving (Measure.measurePreserving_neg volume))
  have harg : conjLpReal (MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
      (φ.toLp 2)) = hψ_mem.toLp ψ := by
    apply MeasureTheory.Lp.ext
    have hqmp : QuasiMeasurePreserving (fun p : ℝ ↦ (-1 : ℝ) • p) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
    filter_upwards [coeFn_conjLpReal _,
      MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (φ.toLp 2),
      hqmp.ae_eq_comp (φ.coeFn_toLp 2 volume), hψ_mem.coeFn_toLp] with p hp1 hp2 hp3 hp4
    dsimp only [Function.comp_apply] at hp3
    rw [hp1, hp2, hp3, hp4]
    dsimp only [ψ]
    simp only [abs_neg, abs_one, Real.one_rpow, one_smul, neg_smul]
  rw [harg]
  apply MeasureTheory.Lp.ext
  have hφ_toLp : φ.toLp 2 = (φ.memLp 2 volume).toLp (φ : ℝ → ℂ) :=
    MeasureTheory.Lp.ext ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
  filter_upwards [hψ_int.coeFn_bochnerPlancherelEquiv_symm_toLp hψ_mem, coeFn_conjLpReal _,
    (φ.integrable.coeFn_bochnerPlancherelEquiv_symm_toLp (φ.memLp 2 volume))] with x hx1 hx2 hx3
  rw [hx1, hx2, hφ_toLp, hx3, MeasureTheory.bochnerFourierInv_def,
    MeasureTheory.bochnerFourierInv_def]
  have hconj_int : starRingEnd ℂ
      (((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        ∫ p : ℝ, Complex.exp ((⟪p, x⟫_ℝ : ℂ) * Complex.I) • φ p) =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        ∫ p : ℝ, starRingEnd ℂ (Complex.exp ((⟪p, x⟫_ℝ : ℂ) * Complex.I) • φ p) := by
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal, ← Complex.real_smul]
    congr 1
    exact (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
      (by
        refine φ.integrable.norm.mono' (by fun_prop) (.of_forall fun p ↦ ?_)
        rw [smul_eq_mul, norm_mul, Complex.norm_exp]
        have hre : (((⟪p, x⟫_ℝ : ℂ) * Complex.I).re) = 0 := by simp [RCLike.inner_apply]
        rw [hre, Real.exp_zero, one_mul])).symm
  rw [hconj_int]
  congr 1
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only [ψ]
  rw [neg_neg, smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
  congr 2
  simp [RCLike.inner_apply, Complex.conj_I, Complex.conj_ofReal]

private lemma bochnerPlancherelEquivReal_symm_conj_reflect (g : MeasureTheory.Lp ℂ 2 volume) :
    (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm
      (conjLpReal (MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) g)) =
    conjLpReal ((MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm g) := by
  let P : MeasureTheory.Lp ℂ 2 volume → Prop := fun w ↦
    (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm
      (conjLpReal (MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) w)) =
    conjLpReal ((MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm w)
  refine DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) g
    (isClosed_eq
      ((MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm.continuous.comp
        (conjLpReal.continuous.comp
          (MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)).continuous))
      (conjLpReal.continuous.comp
        (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm.continuous))
    bochnerPlancherelEquivReal_symm_conj_reflect_schwartz

private lemma im_eq_zero_of_hermitian {g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)}
    (hsym : ∀ᵐ p ∂(volume : Measure ℝ), g (-p) = starRingEnd ℂ (g p)) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      (((MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm g) x).im = 0 := by
  have hfix : conjLpReal (MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) g) =
      g := by
    apply MeasureTheory.Lp.ext
    have hqmp : QuasiMeasurePreserving (fun p : ℝ ↦ (-1 : ℝ) • p) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
    filter_upwards [coeFn_conjLpReal _,
      MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) g,
      hqmp.ae_eq_comp hsym] with p hp1 hp2 hp3
    dsimp only [Function.comp_apply] at hp3
    rw [hp1, hp2]
    simp only [abs_neg, abs_one, Real.one_rpow, one_smul, neg_smul, neg_neg] at hp3 ⊢
    exact hp3.symm
  have hconj_eq : conjLpReal ((MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm g) =
      (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm g := by
    rw [← bochnerPlancherelEquivReal_symm_conj_reflect, hfix]
  have hae : (conjLpReal ((MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm g) : ℝ → ℂ) =ᵐ[
      volume] ((MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm g : ℝ → ℂ) := by
    rw [hconj_eq]
  filter_upwards [coeFn_conjLpReal ((MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm g), hae]
    with x hx1 hx2
  have hstar : starRingEnd ℂ (((MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm g) x) =
      ((MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm g) x := hx1.symm.trans hx2
  have him := congrArg Complex.im hstar
  simp only [Complex.conj_im] at him
  linarith

private lemma locallyIntegrableOn_top_castSymm
    (f : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    LocallyIntegrableOn (castTopL2ₗᵢ.symm f) ((⊤ : Opens ℝ) : Set ℝ) (volume : Measure ℝ) :=
  (((MeasureTheory.Lp.memLp (castTopL2ₗᵢ.symm f)).locallyIntegrable
    (by norm_num)).locallyIntegrableOn ((⊤ : Opens ℝ) : Set ℝ)).mono_measure
      restrict_top_real_eq.ge

private lemma hasWeakLineDerivOn_of_fourier_mul_I
    {f₀ f₁ : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)}
    (hmul : ∀ᵐ p ∂(volume : Measure ℝ),
      MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
        ((Complex.ofRealCLM.compLpL 2 volume) f₁) p =
      (Complex.I * (p : ℂ)) *
        MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
          ((Complex.ofRealCLM.compLpL 2 volume) f₀) p) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤
      (castTopL2ₗᵢ.symm f₀) (castTopL2ₗᵢ.symm f₁) (1 : ℝ) := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, locallyIntegrableOn_top_castSymm f₀,
    locallyIntegrableOn_top_castSymm f₁, fun φ ↦ ?_⟩
  let φS : 𝓢(ℝ, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hφS_eq : (φS : ℝ → ℝ) = φ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  let wφ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 := SchwartzMap.realToW1p φS
  have hinner : ⟪MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
        ((Complex.ofRealCLM.compLpL 2 volume) f₁),
      MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ (TauCeti.W1p.toComplexLp wφ)⟫_ℂ =
      ⟪(Complex.ofRealCLM.compLpL 2 volume) f₁, TauCeti.W1p.toComplexLp wφ⟫_ℂ :=
    MeasureTheory.Lp.inner_bochnerPlancherelEquiv _ _
  have hinner' : ⟪MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
        ((Complex.ofRealCLM.compLpL 2 volume) f₀),
      MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
        (TauCeti.W1p.dirDerivComplexLp wφ (1 : ℝ))⟫_ℂ =
      ⟪(Complex.ofRealCLM.compLpL 2 volume) f₀,
        TauCeti.W1p.dirDerivComplexLp wφ (1 : ℝ)⟫_ℂ :=
    MeasureTheory.Lp.inner_bochnerPlancherelEquiv _ _
  have hLHS : (⟪(Complex.ofRealCLM.compLpL 2 volume) f₁, TauCeti.W1p.toComplexLp wφ⟫_ℂ).re =
      ∫ x : ℝ, (φ : ℝ → ℝ) x • (castTopL2ₗᵢ.symm f₁) x := by
    rw [MeasureTheory.L2.inner_def, ← RCLike.re_to_complex,
      ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL f₁,
      SchwartzMap.toComplexLp_realToW1p_ae φS] with x hx1 hx2
    rw [hx1, hx2, Complex.ofRealCLM_apply, hφS_eq, RCLike.inner_apply, Complex.conj_ofReal,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    rw [smul_eq_mul]
    congr 1
    rw [TauCeti.castLpₗᵢ_symm]
    exact (TauCeti.coeFn_castLpₗᵢ _ f₁ x).symm
  have hRHS : (⟪(Complex.ofRealCLM.compLpL 2 volume) f₀,
        TauCeti.W1p.dirDerivComplexLp wφ (1 : ℝ)⟫_ℂ).re =
      ∫ x : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (castTopL2ₗᵢ.symm f₀) x := by
    rw [MeasureTheory.L2.inner_def, ← RCLike.re_to_complex,
      ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL f₀,
      TauCeti.W1p.coeFn_dirDerivComplexLp_ae wφ (1 : ℝ),
      SchwartzMap.coeFn_gradient_realToW1p_ae φS] with y hy1 hy2 hy3
    rw [hy1, hy2, hy3, Complex.ofRealCLM_apply, RCLike.inner_apply, Complex.conj_ofReal, hφS_eq,
      gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply,
      (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    change (fderiv ℝ (⇑φ) y) 1 * f₀ y = (fderiv ℝ (⇑φ) y) 1 • (castTopL2ₗᵢ.symm f₀) y
    rw [smul_eq_mul]
    congr 1
    rw [TauCeti.castLpₗᵢ_symm]
    exact (TauCeti.coeFn_castLpₗᵢ _ f₀ y).symm
  have hfreq : ⟪MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
        ((Complex.ofRealCLM.compLpL 2 volume) f₁),
      MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ (TauCeti.W1p.toComplexLp wφ)⟫_ℂ =
      -⟪MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
        ((Complex.ofRealCLM.compLpL 2 volume) f₀),
      MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
        (TauCeti.W1p.dirDerivComplexLp wφ (1 : ℝ))⟫_ℂ := by
    rw [MeasureTheory.Lp.inner_bochnerPlancherelEquiv,
      MeasureTheory.Lp.inner_bochnerPlancherelEquiv]
    rw [← MeasureTheory.Lp.inner_bochnerPlancherelEquiv
      ((Complex.ofRealCLM.compLpL 2 volume) f₁) (TauCeti.W1p.toComplexLp wφ),
      ← MeasureTheory.Lp.inner_bochnerPlancherelEquiv
      ((Complex.ofRealCLM.compLpL 2 volume) f₀) (TauCeti.W1p.dirDerivComplexLp wφ (1 : ℝ)),
      MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hmul, TauCeti.W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae wφ (1 : ℝ)]
      with p hp1 hp2
    rw [hp1, hp2]
    simp only [RCLike.inner_apply, conj_trivial, one_mul, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  have hre_eq := congrArg Complex.re (hinner.symm.trans (hfreq.trans (congrArg Neg.neg hinner')))
  rw [Complex.neg_re, hLHS, hRHS] at hre_eq
  linarith

private lemma hasWeakFDerivOn_evalOneInv (m : ℕ)
    {g₀ g₁ : MeasureTheory.Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (h : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ g₀ g₁ (1 : ℝ)) :
    TauCeti.HasWeakFDerivOn (volume : Measure ℝ) ⊤
      ((evalOneInv m).compLpL 2 _ g₀) ((evalOneInv (m + 1)).compLpL 2 _ g₁) := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hv : v • (1 : ℝ) = v := by simp
  have hsmul := h.smul_direction v
  rw [hv] at hsmul
  have hcomp := hsmul.clm_comp (evalOneInv m)
  refine (hcomp.congr_ae ?_).congr_ae_deriv ?_
  · exact ((evalOneInv m).coeFn_compLpL g₀).symm
  · filter_upwards [(evalOneInv (m + 1)).coeFn_compLpL g₁] with x hx
    rw [hx]
    exact map_smul (evalOneInv m) v (g₁ x)

private def h4OfFourierAux
    (uhat : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ))
    (h4 : MemLp (fun p : ℝ ↦ (p : ℂ) ^ 4 * uhat p) 2 (volume : Measure ℝ))
    (hsym : ∀ᵐ p ∂(volume : Measure ℝ), uhat (-p) = starRingEnd ℂ (uhat p)) :
    { ϕ : SpaceH4 //
      MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
        ((Complex.ofRealCLM.compLpL 2 volume) (h4ValueLp ϕ)) = uhat } := by
  let uk (k : ℕ) (hk : k ≤ 4) : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
    (memLp_fourierDerivFun uhat h4 hk).toLp (fourierDerivFun uhat k)
  let fk (k : ℕ) (hk : k ≤ 4) : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
    (Complex.reCLM.compLpL 2 volume)
      ((MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm (uk k hk))
  have hofReal (k : ℕ) (hk : k ≤ 4) :
      (Complex.ofRealCLM.compLpL 2 volume) (fk k hk) =
        (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm (uk k hk) := by
    apply MeasureTheory.Lp.ext
    have hsym_k : ∀ᵐ p ∂(volume : Measure ℝ), uk k hk (-p) = starRingEnd ℂ (uk k hk p) := by
      have hqmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      filter_upwards [(memLp_fourierDerivFun uhat h4 hk).coeFn_toLp,
        hqmp.quasiMeasurePreserving.ae_eq_comp (memLp_fourierDerivFun uhat h4 hk).coeFn_toLp,
        hermitian_fourierDerivFun hsym k] with p hp1 hp2 hp3
      dsimp only [Function.comp_apply] at hp2
      rw [hp2, hp3, hp1]
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (fk k hk),
      Complex.reCLM.coeFn_compLpL ((MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm (uk k hk)),
      im_eq_zero_of_hermitian hsym_k] with x hx1 hx2 him
    rw [hx1, hx2, Complex.ofRealCLM_apply, Complex.reCLM_apply]
    exact Complex.ext rfl him.symm
  have hfour (k : ℕ) (hk : k ≤ 4) :
      MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
        ((Complex.ofRealCLM.compLpL 2 volume) (fk k hk)) = uk k hk := by
    rw [hofReal k hk, LinearIsometryEquiv.apply_symm_apply]
  have hstep (k : ℕ) (hk : k + 1 ≤ 4) :
      TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤
        (castTopL2ₗᵢ.symm (fk k (by omega))) (castTopL2ₗᵢ.symm (fk (k + 1) hk)) (1 : ℝ) := by
    refine hasWeakLineDerivOn_of_fourier_mul_I ?_
    rw [hfour k (by omega), hfour (k + 1) hk]
    have h0 := (memLp_fourierDerivFun uhat h4 (by omega : k ≤ 4)).coeFn_toLp
    have h1 := (memLp_fourierDerivFun uhat h4 hk).coeFn_toLp
    filter_upwards [h0, h1] with p hp0 hp1
    have hmul_p : fourierDerivFun uhat (k + 1) p =
        (Complex.I * (p : ℂ)) * fourierDerivFun uhat k p := by
      simp only [fourierDerivFun, pow_succ', mul_assoc]
    exact hp1.trans (hmul_p.trans (congrArg (Complex.I * (p : ℂ) * ·) hp0.symm))
  have hw1 : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) ⊤
      (castTopL2ₗᵢ.symm (fk 0 (by omega)))
      (fun x ↦ innerSL ℝ ((castTopL2ₗᵢ.symm (fk 1 (by omega))) x)) := by
    have h0 := hasWeakFDerivOn_evalOneInv 0 (hstep 0 (by omega))
    refine (h0.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [(evalOneInv 0).coeFn_compLpL (castTopL2ₗᵢ.symm (fk 0 (by omega)))]
        with x hx
      rw [hx]; rfl
    · filter_upwards [(evalOneInv 1).coeFn_compLpL (castTopL2ₗᵢ.symm (fk 1 (by omega)))]
        with x hx
      rw [hx]
      apply ContinuousLinearMap.ext
      intro v
      rw [evalOneInv_succ_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
        evalOneInv, id_apply, smul_eq_mul, mul_comm]
  let w1 : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 (0 + 1) :=
    (TauCeti.W1p.mk (castTopL2ₗᵢ.symm (fk 0 (by omega))) (castTopL2ₗᵢ.symm (fk 1 (by omega))) hw1 :
      TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
  have hw2 : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) ⊤
      (TauCeti.Wkp.iteratedGradient 0 w1)
      ((evalOneInv 1).compLpL 2 _ (castTopL2ₗᵢ.symm (fk 2 (by omega)))) := by
    rw [TauCeti.Wkp.iteratedGradient_zero]
    have h1 := hasWeakFDerivOn_evalOneInv 0 (hstep 1 (by omega))
    refine (h1.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [(evalOneInv 0).coeFn_compLpL (castTopL2ₗᵢ.symm (fk 1 (by omega)))]
        with x hx
      rw [TauCeti.W1p.gradient_mk, hx]; rfl
    · exact Filter.EventuallyEq.rfl
  let w2 : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2 :=
    TauCeti.Wkp.mk 0 w1 ((evalOneInv 1).compLpL 2 _ (castTopL2ₗᵢ.symm (fk 2 (by omega)))) hw2
  have hw3 : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) ⊤
      (TauCeti.Wkp.iteratedGradient 1 w2)
      ((evalOneInv 2).compLpL 2 _ (castTopL2ₗᵢ.symm (fk 3 (by omega)))) := by
    rw [TauCeti.Wkp.iteratedGradient_mk]
    exact hasWeakFDerivOn_evalOneInv 1 (hstep 2 (by omega))
  let w3 : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 3 :=
    TauCeti.Wkp.mk 1 w2 ((evalOneInv 2).compLpL 2 _ (castTopL2ₗᵢ.symm (fk 3 (by omega)))) hw3
  have hw4 : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) ⊤
      (TauCeti.Wkp.iteratedGradient 2 w3)
      ((evalOneInv 3).compLpL 2 _ (castTopL2ₗᵢ.symm (fk 4 (by omega)))) := by
    rw [TauCeti.Wkp.iteratedGradient_mk]
    exact hasWeakFDerivOn_evalOneInv 2 (hstep 3 (by omega))
  let w4 : SpaceH4 :=
    TauCeti.Wkp.mk 2 w3 ((evalOneInv 3).compLpL 2 _ (castTopL2ₗᵢ.symm (fk 4 (by omega)))) hw4
  have hk0 : 0 ≤ 4 := by omega
  refine ⟨w4, ?_⟩
  have hval_w4 : h4ValueLp w4 = fk 0 hk0 := by
    rw [h4ValueLp_def, h4ValueLpL_def]
    have hv : TauCeti.Wkp.value 4 w4 = castTopL2ₗᵢ.symm (fk 0 hk0) := by
      dsimp only [w4, w3, w2]
      rw [TauCeti.Wkp.value_mk, TauCeti.Wkp.value_mk, TauCeti.Wkp.value_mk, TauCeti.Wkp.value_one]
      dsimp only [w1]
      exact TauCeti.W1p.value_mk _ _ _
    rw [hv]
    exact castTopL2ₗᵢ.apply_symm_apply _
  rw [hval_w4, hfour 0 hk0]
  apply MeasureTheory.Lp.ext
  filter_upwards [(memLp_fourierDerivFun uhat h4 hk0).coeFn_toLp] with p hp
  exact hp.trans (by simp [fourierDerivFun])

/-- Fourier synthesis constructor for `SpaceH4`: any `uhat ∈ L²(ℝ; ℂ)` satisfying
`p⁴ uhat(p) ∈ L²(ℝ; ℂ)` and Hermitian symmetry `uhat(-p) = conj(uhat(p))` a.e. is the
Bochner–Fourier transform of an element of `SpaceH4`. -/
def h4OfFourier (uhat : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ))
    (h4 : MemLp (fun p : ℝ ↦ (p : ℂ) ^ 4 * uhat p) 2 (volume : Measure ℝ))
    (hsym : ∀ᵐ p ∂(volume : Measure ℝ), uhat (-p) = starRingEnd ℂ (uhat p)) : SpaceH4 :=
  (h4OfFourierAux uhat h4 hsym).1

/-- The Bochner–Fourier transform of `h4OfFourier uhat h4 hsym` equals `uhat`. -/
theorem bochnerFourier_h4ValueLp_h4OfFourier
    (uhat : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ))
    (h4 : MemLp (fun p : ℝ ↦ (p : ℂ) ^ 4 * uhat p) 2 (volume : Measure ℝ))
    (hsym : ∀ᵐ p ∂(volume : Measure ℝ), uhat (-p) = starRingEnd ℂ (uhat p)) :
    MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
      ((Complex.ofRealCLM.compLpL 2 volume) (h4ValueLp (h4OfFourier uhat h4 hsym))) = uhat :=
  (h4OfFourierAux uhat h4 hsym).2

end Papers.arxiv_2503_06811
