module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Exponentially Weighted Tangential Sobolev Spaces and Normal-Tangential Bochner Spaces

This module formalizes under standard Lean axioms the exponentially weighted tangential Sobolev
spaces $H^s_\gamma(\mathbb{R}^2)$, $L^2_\gamma(\mathbb{R}^2)$, and their damped Fourier isometric
equivalence from Notation 2.3 of Binqiang Xie, Yueyang Feng, and Ying Zhang, *"The stability of
current vortex sheets with transverse magnetic field"*, `arXiv:2504.18303v1`.

Coordinates on `EuclideanSpace ℝ (Fin 2)` represent $(t, x_1)$ in tangential space-time and dual
angular frequencies $(\delta, \eta) = (\xi_0, \xi_1)$ in frequency space, with complex Laplace-time
frequency $\tau = \gamma + i\delta$ and anisotropic weight
$\Lambda(\tau, \eta) = (|\tau|^2 + \eta^2)^{1/2} = (\gamma^2 + \delta^2 + \eta^2)^{1/2}$.

## Main declarations

* `Papers.arxiv_2504_18303.freqWeightSq`, `Papers.arxiv_2504_18303.freqWeight`:
  squared frequency weight $\gamma^2 + \|\xi\|^2$ and frequency weight
  $\Lambda(\tau, \eta) = (\gamma^2 + \delta^2 + \eta^2)^{1/2}$ on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2504_18303.expTimeWeight`, `Papers.arxiv_2504_18303.expDampDist`:
  smooth exponential time multiplier $e^{c t}$ and continuous linear damping
  $u \mapsto e^{-\gamma t} u$ on classical distributions $\mathcal{D}'(\mathbb{R}^2, \mathbb{C})$.
* `Papers.arxiv_2504_18303.sobolevFourierHat`, `Papers.arxiv_2504_18303.sobolevGammaNorm`:
  angular-frequency Fourier representative $\hat{v}(\delta, \eta)$ on $H^s(\mathbb{R}^2)$ and the
  $\gamma$-weighted norm $\|v\|_{s,\gamma}$.
* `Papers.arxiv_2504_18303.WeightedSobolevSpace`, `Papers.arxiv_2504_18303.MemWeightedSobolev`,
  `Papers.arxiv_2504_18303.WeightedL2Space`:
  bundled Hilbert space $H^s_\gamma(\mathbb{R}^2)$, unbundled membership predicate, and
  $L^2_\gamma(\mathbb{R}^2) := H^0_\gamma(\mathbb{R}^2)$.
* `Papers.arxiv_2504_18303.weightedFourierIso`, `Papers.arxiv_2504_18303.ofDampedFourier`,
  `Papers.arxiv_2504_18303.weightedSobolevInclusion`:
  linear isometric equivalence
  $H^s_\gamma(\mathbb{R}^2) \simeq_{\ell i} L^2(\mathbb{R}^2; \mathbb{C})$, unique Fourier
  reconstruction, and continuous Sobolev order inclusion.

## Source correspondence

* `main.tex`, Section 2, Notation 2.3 (lines 717–732):
  * Frequency weight $\Lambda(\tau, \eta)$ and norm $\|\cdot\|_{s,\gamma}$ on $H^s(\mathbb{R}^2)$
    (lines 718–722): `freqWeightSq`, `freqWeight`, `sobolevFourierHat`, `sobolevGammaNorm`.
  * Weighted Sobolev space $H^s_\gamma(\mathbb{R}^2)$ and $L^2_\gamma(\mathbb{R}^2)$
    (lines 722–727): `expDampDist`, `WeightedSobolevSpace`, `MemWeightedSobolev`,
    `WeightedL2Space`, `weightedFourierIso`, `ofDampedFourier`, `weightedSobolevInclusion`
    (half-space Bochner spaces $L^2(\mathbb{R}^\pm; H^s_\gamma(\mathbb{R}^2))$ are developed in
    `HalfSpaceBochner.lean`).

## Formalization Notes

None. Note that line 718 writes "$s \in \mathbb{R}^2$" before correcting to "$s \in \mathbb{R}$" on
line 722, and line 720 writes "$\Lambda^2 := (\gamma^2 + \delta^2 + \eta^2)^{s/2}$" as shorthand
next to $\Lambda^{2s}(\tau, \eta)$ where lines 686, 1251, 1273, 1277, and 1283 confirm the standard
symbol $\Lambda(\tau, \eta) = (|\tau|^2 + \eta^2)^{1/2} = (\gamma^2 + \delta^2 + \eta^2)^{1/2}$
with real order $s \in \mathbb{R}$.
-/

public section

noncomputable section

open Complex Filter FourierTransform MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal SchwartzMap Topology

namespace Papers.arxiv_2504_18303

/-! ### 1. Tangential Frequency Weight $\Lambda(\tau, \eta)$ on `EuclideanSpace ℝ (Fin 2)` -/

private lemma norm_sq_fin2 (ξ : EuclideanSpace ℝ (Fin 2)) : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Squared tangential frequency weight $\gamma^2 + \|\xi\|^2 = \gamma^2 + \delta^2 + \eta^2$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def freqWeightSq (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ := γ ^ 2 + ‖ξ‖ ^ 2

/-- Definitional unfolding of `freqWeightSq`. -/
theorem freqWeightSq_def (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    freqWeightSq γ ξ = γ ^ 2 + ‖ξ‖ ^ 2 := by unfold freqWeightSq; rfl

/-- Coordinate formula $\gamma^2 + \xi_0^2 + \xi_1^2$ for `freqWeightSq`. -/
theorem freqWeightSq_eq_coords (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    freqWeightSq γ ξ = γ ^ 2 + ξ 0 ^ 2 + ξ 1 ^ 2 := by
  rw [freqWeightSq_def, norm_sq_fin2, ← add_assoc]

/-- Complex Laplace-frequency identity $|\gamma + i \xi_0|^2 + \xi_1^2 =
\mathrm{freqWeightSq}(\gamma, \xi)$ expressed via `Complex.normSq`. -/
theorem freqWeightSq_eq_normSq_add_sq (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    freqWeightSq γ ξ = Complex.normSq ((γ : ℂ) + Complex.I * (ξ 0 : ℂ)) + ξ 1 ^ 2 := by
  have hre : ((γ : ℂ) + Complex.I * (ξ 0 : ℂ)).re = γ := by simp
  have him : ((γ : ℂ) + Complex.I * (ξ 0 : ℂ)).im = ξ 0 := by simp
  rw [freqWeightSq_eq_coords, Complex.normSq_apply, hre, him]; ring

/-- Complex norm-squared form $\|\gamma + i \xi_0\|^2 + \xi_1^2 =
\mathrm{freqWeightSq}(\gamma, \xi)$. -/
theorem freqWeightSq_eq_complex_norm_sq_add_sq (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    freqWeightSq γ ξ = ‖(γ : ℂ) + Complex.I * (ξ 0 : ℂ)‖ ^ 2 + ξ 1 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, freqWeightSq_eq_normSq_add_sq]

@[simp, grind =] theorem freqWeightSq_zero_right (γ : ℝ) : freqWeightSq γ 0 = γ ^ 2 := by
  simp [freqWeightSq_def]

@[simp, grind =] theorem freqWeightSq_neg_left (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    freqWeightSq (-γ) ξ = freqWeightSq γ ξ := by simp [freqWeightSq_def]

@[simp, grind =] theorem freqWeightSq_neg_right (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    freqWeightSq γ (-ξ) = freqWeightSq γ ξ := by simp [freqWeightSq_def]

/-- `freqWeightSq γ ξ` is nonnegative for all `γ` and `ξ`. -/
theorem freqWeightSq_nonneg (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ freqWeightSq γ ξ := by rw [freqWeightSq_def]; positivity

/-- Lower bound `γ ^ 2 ≤ freqWeightSq γ ξ`. -/
theorem gamma_sq_le_freqWeightSq (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    γ ^ 2 ≤ freqWeightSq γ ξ := by rw [freqWeightSq_def]; linarith [sq_nonneg ‖ξ‖]

/-- Lower bound `‖ξ‖ ^ 2 ≤ freqWeightSq γ ξ`. -/
theorem norm_sq_le_freqWeightSq (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖ξ‖ ^ 2 ≤ freqWeightSq γ ξ := by rw [freqWeightSq_def]; linarith [sq_nonneg γ]

/-- Strict positivity `0 < freqWeightSq γ ξ` whenever `0 < γ`. -/
theorem freqWeightSq_pos {γ : ℝ} (hγ : 0 < γ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    0 < freqWeightSq γ ξ :=
  lt_of_lt_of_le (pow_pos hγ 2) (gamma_sq_le_freqWeightSq γ ξ)

/-- Uniform lower bound `1 ≤ freqWeightSq γ ξ` whenever `1 ≤ γ`. -/
theorem one_le_freqWeightSq {γ : ℝ} (hγ : 1 ≤ γ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ freqWeightSq γ ξ :=
  (show (1 : ℝ) ≤ γ ^ 2 by nlinarith).trans (gamma_sq_le_freqWeightSq γ ξ)

/-- Continuity of `freqWeightSq γ`. -/
@[fun_prop] theorem continuous_freqWeightSq (γ : ℝ) : Continuous (freqWeightSq γ) := by
  unfold freqWeightSq; fun_prop

/-- Tangential frequency weight $\Lambda(\tau, \eta) = (\gamma^2 + \|\xi\|^2)^{1/2}$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def freqWeight (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.sqrt (freqWeightSq γ ξ)

/-- Definitional unfolding of `freqWeight`. -/
theorem freqWeight_def (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    freqWeight γ ξ = Real.sqrt (freqWeightSq γ ξ) := by unfold freqWeight; rfl

@[simp, grind =] theorem sq_freqWeight (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    freqWeight γ ξ ^ 2 = freqWeightSq γ ξ := by
  rw [freqWeight_def]; exact Real.sq_sqrt (freqWeightSq_nonneg γ ξ)

@[simp, grind =] theorem freqWeight_zero_right (γ : ℝ) : freqWeight γ 0 = |γ| := by
  rw [freqWeight_def, freqWeightSq_zero_right, Real.sqrt_sq_eq_abs]

@[simp, grind =] theorem freqWeight_neg_left (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    freqWeight (-γ) ξ = freqWeight γ ξ := by simp [freqWeight_def]

@[simp, grind =] theorem freqWeight_neg_right (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    freqWeight γ (-ξ) = freqWeight γ ξ := by simp [freqWeight_def]

/-- `freqWeight γ ξ` is always nonnegative. -/
theorem freqWeight_nonneg (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ freqWeight γ ξ := by rw [freqWeight_def]; exact Real.sqrt_nonneg _

/-- Lower bound `|γ| ≤ freqWeight γ ξ`. -/
theorem abs_gamma_le_freqWeight (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    |γ| ≤ freqWeight γ ξ := by
  rw [← Real.sqrt_sq_eq_abs, freqWeight_def]; exact Real.sqrt_le_sqrt (gamma_sq_le_freqWeightSq γ ξ)

/-- Lower bound `γ ≤ freqWeight γ ξ`. -/
theorem gamma_le_freqWeight (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : γ ≤ freqWeight γ ξ :=
  (le_abs_self γ).trans (abs_gamma_le_freqWeight γ ξ)

/-- Lower bound `‖ξ‖ ≤ freqWeight γ ξ`. -/
theorem norm_le_freqWeight (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ‖ξ‖ ≤ freqWeight γ ξ := by
  rw [← Real.sqrt_sq (norm_nonneg ξ), freqWeight_def]
  exact Real.sqrt_le_sqrt (norm_sq_le_freqWeightSq γ ξ)

/-- Strict positivity `0 < freqWeight γ ξ` whenever `0 < γ`. -/
theorem freqWeight_pos {γ : ℝ} (hγ : 0 < γ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    0 < freqWeight γ ξ := by rw [freqWeight_def]; exact Real.sqrt_pos.mpr (freqWeightSq_pos hγ ξ)

/-- Uniform lower bound `1 ≤ freqWeight γ ξ` whenever `1 ≤ γ`. -/
theorem one_le_freqWeight {γ : ℝ} (hγ : 1 ≤ γ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ freqWeight γ ξ := hγ.trans (gamma_le_freqWeight γ ξ)

/-- Even real-power identity `(freqWeight γ ξ) ^ (2 * s) = (freqWeightSq γ ξ) ^ s`. -/
theorem freqWeight_rpow_two_mul (s γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    freqWeight γ ξ ^ (2 * s) = freqWeightSq γ ξ ^ s := by
  rw [Real.rpow_mul (freqWeight_nonneg γ ξ), Real.rpow_two, sq_freqWeight]

/-- Square of `(freqWeight γ ξ) ^ s` equals `(freqWeight γ ξ) ^ (2 * s)`. -/
theorem sq_freqWeight_rpow (s γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (freqWeight γ ξ ^ s) ^ 2 = freqWeight γ ξ ^ (2 * s) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (freqWeight_nonneg γ ξ)]; congr 1; ring

/-- Addition law for real powers of `freqWeight γ ξ` when `0 < γ`. -/
theorem freqWeight_rpow_add {γ : ℝ} (hγ : 0 < γ) (s₁ s₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    freqWeight γ ξ ^ (s₁ + s₂) = freqWeight γ ξ ^ s₁ * freqWeight γ ξ ^ s₂ :=
  Real.rpow_add (freqWeight_pos hγ ξ) s₁ s₂

/-- Continuity of `freqWeight γ`. -/
@[fun_prop] theorem continuous_freqWeight (γ : ℝ) : Continuous (freqWeight γ) := by
  unfold freqWeight; exact Real.continuous_sqrt.comp (continuous_freqWeightSq γ)

/-- Continuity of `ξ ↦ freqWeight γ ξ ^ s` when `0 < γ`. -/
@[fun_prop] theorem continuous_freqWeight_rpow {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ freqWeight γ ξ ^ s :=
  (continuous_freqWeight γ).rpow_const fun ξ ↦ Or.inl (freqWeight_pos hγ ξ).ne'

/-- Measurability of `ξ ↦ freqWeight γ ξ ^ s` when `0 < γ`. -/
@[fun_prop] theorem measurable_freqWeight_rpow {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin 2) ↦ freqWeight γ ξ ^ s :=
  (continuous_freqWeight_rpow hγ s).measurable

/-- Helper promoting `1 ≤ γ` to `Fact (0 < γ)`. -/
theorem fact_pos_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) : Fact (0 < γ) := ⟨lt_of_lt_of_le zero_lt_one hγ⟩

scoped instance instFactPosOfFactOneLe (γ : ℝ) [h : Fact (1 ≤ γ)] : Fact (0 < γ) :=
  fact_pos_of_one_le h.out

/-! ### 2. Exponential Damping on $\mathcal{D}'(\mathbb{R}^2, \mathbb{C})$ &
Norm $\|\cdot\|_{s,\gamma}$ -/

/-- Smooth exponential time weight $z \mapsto e^{c z_0}$ on `EuclideanSpace ℝ (Fin 2)`. -/
def expTimeWeight (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (c * z 0)

/-- Definitional unfolding of `expTimeWeight`. -/
theorem expTimeWeight_def (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    expTimeWeight c z = Real.exp (c * z 0) := by unfold expTimeWeight; rfl

@[simp, grind =] theorem expTimeWeight_apply (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    expTimeWeight c z = Real.exp (c * z 0) := expTimeWeight_def c z

/-- Smoothness (`C^∞`) of `expTimeWeight c` on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop] theorem contDiff_expTimeWeight (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (expTimeWeight c) := by
  unfold expTimeWeight
  have hp : ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  exact Real.contDiff_exp.comp (contDiff_const.mul hp)

/-- Continuous linear exponential damping $u \mapsto e^{-\gamma t} u$ on classical distributions
$\mathcal{D}'(\mathbb{R}^2, \mathbb{C})$. -/
def expDampDist (γ : ℝ) :
    𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ) →L[ℝ]
      𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ) :=
  Distribution.smulLeftCLM (contDiff_expTimeWeight (-γ))

/-- Definitional unfolding of `expDampDist`. -/
theorem expDampDist_def (γ : ℝ) :
    expDampDist γ = Distribution.smulLeftCLM (contDiff_expTimeWeight (-γ)) := by
  unfold expDampDist; rfl

@[simp, grind =] theorem expDampDist_apply (γ : ℝ)
    (u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    expDampDist γ u φ = u (TestFunction.smulLeftCLM (contDiff_expTimeWeight (-γ)) φ) := by
  rw [expDampDist_def, Distribution.smulLeftCLM_apply]

/-- Damping by `0` is the identity on classical distributions. -/
@[simp, grind =] theorem expDampDist_zero (u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)) :
    expDampDist 0 u = u := by ext φ; rw [expDampDist_apply]; congr 1; ext z; simp

/-- Semigroup law `expDampDist γ₁ (expDampDist γ₂ u) = expDampDist (γ₁ + γ₂) u`. -/
theorem expDampDist_expDampDist (γ₁ γ₂ : ℝ)
    (u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)) :
    expDampDist γ₁ (expDampDist γ₂ u) = expDampDist (γ₁ + γ₂) u := by
  ext φ; simp only [expDampDist_apply]; congr 1; ext z
  simp only [TestFunction.smulLeftCLM_apply, expTimeWeight_apply, smul_eq_mul, ← mul_assoc,
    ← Real.exp_add]
  congr 2; ring

@[simp, grind =] theorem expDampDist_neg_apply (γ : ℝ)
    (u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)) :
    expDampDist (-γ) (expDampDist γ u) = u := by
  rw [expDampDist_expDampDist, neg_add_cancel, expDampDist_zero]

@[simp, grind =] theorem expDampDist_apply_neg (γ : ℝ)
    (u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)) :
    expDampDist γ (expDampDist (-γ) u) = u := by
  rw [expDampDist_expDampDist, add_neg_cancel, expDampDist_zero]

/-- Exponential damping `expDampDist γ` is injective for every `γ : ℝ`. -/
theorem expDampDist_injective (γ : ℝ) : Function.Injective (expDampDist γ) :=
  Function.LeftInverse.injective (expDampDist_neg_apply γ)

/-- `expDampDist γ` commutes with complex scalar multiplication. -/
@[simp, grind =] theorem expDampDist_smul_complex (γ : ℝ) (c : ℂ)
    (u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)) :
    expDampDist γ (c • u) = c • expDampDist γ u := by ext φ; simp

/-- Angular-frequency Fourier representative $\hat{v}(\delta, \eta)$ for an element
`v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2`, matching the unnormalized convention
$\hat{v}(\xi) = \iint_{\mathbb{R}^2} e^{-i \langle x, \xi\rangle} v(x)\,\mathrm{d}x$. -/
def sobolevFourierHat (s : ℝ)
    (v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2)
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (((2 * Real.pi) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ v.toLp :
      EuclideanSpace ℝ (Fin 2) → ℂ) ξ

/-- Definitional unfolding of `sobolevFourierHat`. -/
theorem sobolevFourierHat_def (s : ℝ)
    (v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    sobolevFourierHat s v ξ =
      (((2 * Real.pi) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
        (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ v.toLp :
          EuclideanSpace ℝ (Fin 2) → ℂ) ξ := by unfold sobolevFourierHat; rfl

/-- `sobolevFourierHat s v` is measurable on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop] theorem measurable_sobolevFourierHat (s : ℝ)
    (v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2) :
    Measurable (sobolevFourierHat s v) := by
  unfold sobolevFourierHat
  have h1 : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (((2 * Real.pi) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) := by
    refine Complex.continuous_ofReal.comp (continuous_const.mul ?_)
    have hbase : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 :=
      continuous_const.add ((continuous_norm.comp (continuous_const_smul _)).pow 2)
    refine hbase.rpow_const fun ξ ↦ Or.inl ?_
    have : 0 < 1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 := by positivity
    exact this.ne'
  exact h1.measurable.mul (AEEqFun.measurable _)

/-- `sobolevFourierHat s 0` vanishes almost everywhere. -/
theorem sobolevFourierHat_zero_ae (s : ℝ) : sobolevFourierHat s 0 =ᵐ[volume] 0 := by
  have h0 : (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ
      (0 : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2).toLp :
      EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume] 0 := by
    simpa using MeasureTheory.Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  filter_upwards [h0] with ξ hξ; rw [sobolevFourierHat_def, hξ, Pi.zero_apply, mul_zero]

/-- Almost-everywhere additivity of `sobolevFourierHat`. -/
theorem sobolevFourierHat_add_ae (s : ℝ)
    (v₁ v₂ : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2) :
    sobolevFourierHat s (v₁ + v₂) =ᵐ[volume] sobolevFourierHat s v₁ + sobolevFourierHat s v₂ := by
  have hadd : (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ
      (v₁ + v₂).toLp : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ v₁.toLp :
        EuclideanSpace ℝ (Fin 2) → ℂ) +
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ v₂.toLp :
        EuclideanSpace ℝ (Fin 2) → ℂ) := by
    rw [BesselPotentialSpace.toLp_add, map_add]; exact MeasureTheory.Lp.coeFn_add _ _
  filter_upwards [hadd] with ξ hξ
  simp only [sobolevFourierHat_def, Pi.add_apply] at hξ ⊢; rw [hξ, mul_add]

/-- Almost-everywhere complex-scalar homogeneity of `sobolevFourierHat`. -/
theorem sobolevFourierHat_smul_ae (s : ℝ) (c : ℂ)
    (v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2) :
    sobolevFourierHat s (c • v) =ᵐ[volume] c • sobolevFourierHat s v := by
  have hsmul : (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ
      (c • v).toLp : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      c • (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ v.toLp :
        EuclideanSpace ℝ (Fin 2) → ℂ) := by
    rw [BesselPotentialSpace.toLp_smul, map_smul]; exact MeasureTheory.Lp.coeFn_smul c _
  filter_upwards [hsmul] with ξ hξ
  simp only [sobolevFourierHat_def, Pi.smul_apply, smul_eq_mul] at hξ ⊢; rw [hξ]; ring

/-- Almost-everywhere injectivity: if `sobolevFourierHat s v₁ =ᵐ[volume] sobolevFourierHat s v₂`,
then `v₁ = v₂`. -/
theorem eq_of_sobolevFourierHat_ae_eq {s : ℝ}
    {v₁ v₂ : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2}
    (h : sobolevFourierHat s v₁ =ᵐ[volume] sobolevFourierHat s v₂) : v₁ = v₂ := by
  apply BesselPotentialSpace.injective_toLp (EuclideanSpace ℝ (Fin 2)) ℂ s 2
  apply (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ).injective
  apply MeasureTheory.Lp.ext
  filter_upwards [h] with ξ hξ; rw [sobolevFourierHat_def, sobolevFourierHat_def] at hξ
  have hne : (((2 * Real.pi) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos Real.two_pi_pos (by positivity)).ne'
  exact mul_left_cancel₀ hne hξ

/-- On Schwartz functions $\phi \in \mathcal{S}(\mathbb{R}^2, \mathbb{C})$, `sobolevFourierHat`
agrees almost everywhere with $2\pi \cdot \mathcal{F}_B \phi$. -/
theorem sobolevFourierHat_schwartz_ae_eq (s : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    sobolevFourierHat s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi : ℂ) * MeasureTheory.bochnerFourier (φ : _ → ℂ) ξ := by
  set ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.fourierMultiplierCLM ℂ
      (fun η : EuclideanSpace ℝ (Fin 2) ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φ
  have htoLp : (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ).toLp =
      (ψ.memLp 2 volume).toLp (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) := by
    rw [SchwartzMap.toLp_toBesselPotentialSpaceCLM]
    exact MeasureTheory.Lp.ext ((ψ.coeFn_toLp 2 volume).trans (ψ.memLp 2 volume).coeFn_toLp.symm)
  have hae := ψ.integrable.coeFn_bochnerPlancherelEquiv_toLp (ψ.memLp 2 volume)
  rw [← htoLp] at hae
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hw : (fun η : EuclideanSpace ℝ (Fin 2) ↦
      (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  filter_upwards [hae] with ξ hξ
  rw [sobolevFourierHat_def, hξ, MeasureTheory.bochnerFourier_eq_smul_fourier,
    MeasureTheory.bochnerFourier_eq_smul_fourier, hfin]
  have hfψ : 𝓕 (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) ((2 * Real.pi)⁻¹ • ξ) =
      (((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        𝓕 (φ : EuclideanSpace ℝ (Fin 2) → ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
    have h1 : 𝓕 ψ = SchwartzMap.smulLeftCLM ℂ
        (fun η : EuclideanSpace ℝ (Fin 2) ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 φ) := by
      dsimp only [ψ]
      rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    have h2 := congrFun (SchwartzMap.fourier_coe ψ).symm ((2 * Real.pi)⁻¹ • ξ)
    have h3 := congrFun (SchwartzMap.fourier_coe φ) ((2 * Real.pi)⁻¹ • ξ)
    rw [h2, h1, SchwartzMap.smulLeftCLM_apply_apply hw, h3, smul_eq_mul]
  rw [hfψ]; simp only [Complex.real_smul]
  have hrpow : (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) *
      (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (s / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]; ring_nf; exact Real.rpow_zero _
  calc (((2 * Real.pi) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ (-(2 : ℕ) / 2 : ℝ) : ℝ) : ℂ) *
          ((((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
            𝓕 (φ : EuclideanSpace ℝ (Fin 2) → ℂ) ((2 * Real.pi)⁻¹ • ξ)))
      = (((2 * Real.pi : ℝ) : ℂ) *
          (((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) *
            (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
          ((((2 * Real.pi) ^ (-(2 : ℕ) / 2 : ℝ) : ℝ) : ℂ) *
            𝓕 (φ : EuclideanSpace ℝ (Fin 2) → ℂ) ((2 * Real.pi)⁻¹ • ξ)) := by
        push_cast; ring
    _ = (2 * Real.pi : ℂ) *
          ((((2 * Real.pi) ^ (-(2 : ℕ) / 2 : ℝ) : ℝ) : ℂ) *
            𝓕 (φ : EuclideanSpace ℝ (Fin 2) → ℂ) ((2 * Real.pi)⁻¹ • ξ)) := by
        rw [hrpow]; push_cast; ring

/-- Explicit Fourier integral formula on Schwartz functions. -/
theorem sobolevFourierHat_schwartz_ae_eq_integral (s : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    sobolevFourierHat s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =ᵐ[volume]
      fun ξ ↦ ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * φ x := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  filter_upwards [sobolevFourierHat_schwartz_ae_eq s φ] with ξ hξ
  rw [hξ, MeasureTheory.bochnerFourier_def, hfin]
  have hpow : (2 * Real.pi) ^ (-(2 : ℕ) / 2 : ℝ) = (2 * Real.pi)⁻¹ := by
    have h1 : (-(2 : ℕ) / 2 : ℝ) = -1 := by norm_num
    rw [h1, Real.rpow_neg_one]
  rw [hpow]; simp only [Complex.real_smul, smul_eq_mul, ← mul_assoc]
  have hmul : (2 * Real.pi : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast; exact mul_inv_cancel₀ (by exact_mod_cast hpi)
  rw [hmul, one_mul]

private theorem sobolevFourierHat_ae_eq_of_le {s₁ s₂ : ℝ} (hs : s₂ ≤ s₁)
    (v₁ : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s₁ 2)
    (v₂ : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s₂ 2)
    (hd : v₁.toDistr = v₂.toDistr) :
    sobolevFourierHat s₁ v₁ =ᵐ[volume] sobolevFourierHat s₂ v₂ := by
  set E := EuclideanSpace ℝ (Fin 2)
  set w : E → ℂ := fun η ↦ (((1 + ‖η‖ ^ 2) ^ ((s₂ - s₁) / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  have hw_le (η : E) : ‖w η‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)
  set F₁ : Lp ℂ 2 (volume : Measure E) := 𝓕 v₁.toLp
  set F₂ : Lp ℂ 2 (volume : Measure E) := 𝓕 v₂.toLp
  have hmem : MemLp (fun η ↦ w η * F₁ η) 2 (volume : Measure E) :=
    (Lp.memLp F₁).of_le ((hw.1.continuous.aestronglyMeasurable).mul (Lp.aestronglyMeasurable F₁))
      (.of_forall fun η ↦ by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hw_le η))
  have hF₂_eq : F₂ = hmem.toLp (fun η ↦ w η * F₁ η) := by
    refine LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure E)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    have h1 : TemperedDistribution.smulLeftCLM ℂ
        (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s₁ / 2) : ℝ) : ℂ)) (𝓕 v₁.toDistr) = F₁ := by
      rw [← TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        v₁.bessel_toDistr_eq_toLp, Lp.fourier_toTemperedDistribution_eq]
    have h2 : TemperedDistribution.smulLeftCLM ℂ
        (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s₂ / 2) : ℝ) : ℂ)) (𝓕 v₁.toDistr) = F₂ := by
      rw [hd, ← TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        v₂.bessel_toDistr_eq_toLp, Lp.fourier_toTemperedDistribution_eq]
    have hweight : (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s₂ / 2) : ℝ) : ℂ)) =
        (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s₁ / 2) : ℝ) : ℂ)) * w := by
      ext η; simp only [w, Pi.mul_apply, ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖η‖ ^ 2)]; congr 2; ring
    rw [← h2, hweight, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      (g₁ := fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s₁ / 2) : ℝ) : ℂ)) (by fun_prop) hw, h1]
    ext φ; rw [Lp.smulLeftCLM_toTemperedDistribution_apply hw, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun η hη ↦ by simp [hη])
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hqmp : QuasiMeasurePreserving (fun ξ : E ↦ (2 * Real.pi)⁻¹ • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  have hdil₁ := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (E := E) (H := ℂ)
    (2 * Real.pi)⁻¹ hc F₁
  have hdil₂ := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (E := E) (H := ℂ)
    (2 * Real.pi)⁻¹ hc F₂
  have hrel : (F₂ : E → ℂ) =ᵐ[volume] fun η ↦ w η * F₁ η := hF₂_eq ▸ hmem.coeFn_toLp
  filter_upwards [hdil₁, hdil₂, hqmp.ae_eq_comp hrel] with ξ hξ₁ hξ₂ hξ₃
  dsimp only [Function.comp_apply] at hξ₃
  rw [sobolevFourierHat_def, sobolevFourierHat_def, MeasureTheory.Lp.bochnerPlancherelEquiv_def,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
  change (((2 * Real.pi) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s₁ / 2) : ℝ) : ℂ) *
      (MeasureTheory.Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ hc F₁) ξ =
    (((2 * Real.pi) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s₂ / 2) : ℝ) : ℂ) *
      (MeasureTheory.Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ hc F₂) ξ
  rw [hξ₁, hξ₂, hξ₃]; simp only [Complex.real_smul, w]
  have hexp : (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s₂ / 2) *
      (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ ((s₂ - s₁) / 2) =
      (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s₁ / 2) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  calc (((2 * Real.pi) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s₁ / 2) : ℝ) : ℂ) *
        (((|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * F₁ ((2 * Real.pi)⁻¹ • ξ))
      = (((2 * Real.pi) * ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s₂ / 2) *
          (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ ((s₂ - s₁) / 2)) : ℝ) : ℂ) *
          (((|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
            F₁ ((2 * Real.pi)⁻¹ • ξ)) := by rw [hexp]
    _ = (((2 * Real.pi) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s₂ / 2) : ℝ) : ℂ) *
          (((|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
            ((((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ ((s₂ - s₁) / 2) : ℝ) : ℂ) *
              F₁ ((2 * Real.pi)⁻¹ • ξ))) := by push_cast; ring

/-- **Consistency across Sobolev orders**: if $v_1 \in H^{s_1}(\mathbb{R}^2)$ and
$v_2 \in H^{s_2}(\mathbb{R}^2)$ represent the same tempered distribution, their angular-frequency
Fourier representatives agree almost everywhere. -/
theorem sobolevFourierHat_ae_eq_of_toDistr_eq {s₁ s₂ : ℝ}
    (v₁ : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s₁ 2)
    (v₂ : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s₂ 2)
    (hd : v₁.toDistr = v₂.toDistr) :
    sobolevFourierHat s₁ v₁ =ᵐ[volume] sobolevFourierHat s₂ v₂ := by
  rcases le_total s₂ s₁ with hs | hs
  · exact sobolevFourierHat_ae_eq_of_le hs v₁ v₂ hd
  · exact (sobolevFourierHat_ae_eq_of_le hs v₂ v₁ hd.symm).symm

/-- Parameter-dependent norm $\|v\|_{s,\gamma}$ on $H^s(\mathbb{R}^2)$ given by
$(2\pi)^{-1} \left(\int_{\mathbb{R}^2} \Lambda(\tau, \eta)^{2s}
|\hat{v}(\xi)|^2\,\mathrm{d}\xi\right)^{1/2}$. -/
def sobolevGammaNorm (s γ : ℝ)
    (v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 2),
    freqWeight γ ξ ^ (2 * s) * ‖sobolevFourierHat s v ξ‖ ^ 2)

/-- Definitional unfolding of `sobolevGammaNorm`. -/
theorem sobolevGammaNorm_def (s γ : ℝ)
    (v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2) :
    sobolevGammaNorm s γ v =
      (2 * Real.pi)⁻¹ * Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 2),
        freqWeight γ ξ ^ (2 * s) * ‖sobolevFourierHat s v ξ‖ ^ 2) := by
  unfold sobolevGammaNorm; rfl

/-- `sobolevGammaNorm s γ v` is nonnegative. -/
theorem sobolevGammaNorm_nonneg (s γ : ℝ)
    (v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2) :
    0 ≤ sobolevGammaNorm s γ v := by rw [sobolevGammaNorm_def]; positivity

/-- Exact squared-norm identity for `sobolevGammaNorm s γ v`. -/
theorem sobolevGammaNorm_sq (s γ : ℝ)
    (v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2) :
    sobolevGammaNorm s γ v ^ 2 =
      (2 * Real.pi)⁻¹ ^ 2 * ∫ ξ : EuclideanSpace ℝ (Fin 2),
        freqWeight γ ξ ^ (2 * s) * ‖sobolevFourierHat s v ξ‖ ^ 2 := by
  rw [sobolevGammaNorm_def, mul_pow, Real.sq_sqrt]
  refine integral_nonneg fun ξ ↦ ?_
  exact mul_nonneg (Real.rpow_nonneg (freqWeight_nonneg γ ξ) _) (sq_nonneg _)

/-! ### 3. Bundled Weighted Sobolev Space `WeightedSobolevSpace (s γ : ℝ)` ($H^s_\gamma$) -/

/-- Bundled exponentially weighted tangential Sobolev space $H^s_\gamma(\mathbb{R}^2)$: classical
distributions $u \in \mathcal{D}'(\mathbb{R}^2, \mathbb{C})$ whose damped distribution
$e^{-\gamma t} u$ belongs to the Bessel-potential space $H^s(\mathbb{R}^2)$. -/
structure WeightedSobolevSpace (s γ : ℝ) where
  /-- The underlying classical distribution $u \in \mathcal{D}'(\mathbb{R}^2, \mathbb{C})$. -/
  toDistr : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)
  /-- The damped Sobolev element $\tilde{u} = e^{-\gamma t} u \in H^s(\mathbb{R}^2)$. -/
  dampedSobolev : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2
  /-- Distributional compatibility $e^{-\gamma t} u = \mathrm{toDistr}(\tilde{u})$. -/
  damped_eq :
    expDampDist γ toDistr = TemperedDistribution.toDistributionLM dampedSobolev.toDistr

/-- Unbundled membership predicate $u \in H^s_\gamma(\mathbb{R}^2)$ on classical distributions. -/
def MemWeightedSobolev (s γ : ℝ)
    (u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)) : Prop :=
  ∃ v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2,
    expDampDist γ u = TemperedDistribution.toDistributionLM v.toDistr

/-- Definitional unfolding of `MemWeightedSobolev`. -/
theorem MemWeightedSobolev_def (s γ : ℝ)
    (u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)) :
    MemWeightedSobolev s γ u =
      ∃ v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2,
        expDampDist γ u = TemperedDistribution.toDistributionLM v.toDistr := by
  unfold MemWeightedSobolev; rfl

@[simp, grind =] theorem memWeightedSobolev_iff (s γ : ℝ)
    (u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)) :
    MemWeightedSobolev s γ u ↔
      ∃ v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2,
        expDampDist γ u = TemperedDistribution.toDistributionLM v.toDistr := by
  rw [MemWeightedSobolev_def]

/-- Specialization $L^2_\gamma(\mathbb{R}^2) := H^0_\gamma(\mathbb{R}^2)$. -/
abbrev WeightedL2Space (γ : ℝ) : Type := WeightedSobolevSpace 0 γ

/-- Definitional unfolding of `WeightedL2Space`. -/
theorem WeightedL2Space_def (γ : ℝ) : WeightedL2Space γ = WeightedSobolevSpace 0 γ := rfl

namespace WeightedSobolevSpace

variable {s γ : ℝ}

private theorem ext_parts {u₁ u₂ : WeightedSobolevSpace s γ}
    (h₁ : u₁.toDistr = u₂.toDistr) (h₂ : u₁.dampedSobolev = u₂.dampedSobolev) :
    u₁ = u₂ := by cases u₁; cases u₂; congr

/-- Two elements of `WeightedSobolevSpace s γ` are equal iff their underlying classical
distributions in $\mathcal{D}'(\mathbb{R}^2, \mathbb{C})$ are equal. -/
@[ext] theorem ext {u₁ u₂ : WeightedSobolevSpace s γ} (h : u₁.toDistr = u₂.toDistr) :
    u₁ = u₂ := by
  refine ext_parts h (BesselPotentialSpace.ext (TemperedDistribution.toDistributionLM_injective ?_))
  rw [← u₁.damped_eq, ← u₂.damped_eq, h]

/-- Two elements of `WeightedSobolevSpace s γ` are equal iff their damped Bessel-potential
elements $e^{-\gamma t} u \in H^s(\mathbb{R}^2)$ are equal. -/
theorem ext_dampedSobolev {u₁ u₂ : WeightedSobolevSpace s γ}
    (h : u₁.dampedSobolev = u₂.dampedSobolev) : u₁ = u₂ := by
  refine ext (expDampDist_injective γ ?_); rw [u₁.damped_eq, u₂.damped_eq, h]

theorem injective_toDistr (s γ : ℝ) :
    Function.Injective (WeightedSobolevSpace.toDistr (s := s) (γ := γ)) := fun _ _ ↦ ext

theorem injective_dampedSobolev (s γ : ℝ) :
    Function.Injective (WeightedSobolevSpace.dampedSobolev (s := s) (γ := γ)) :=
  fun _ _ ↦ ext_dampedSobolev

/-- Constructor lifting any $v \in H^s(\mathbb{R}^2)$ to
$u = e^{\gamma t} v \in H^s_\gamma(\mathbb{R}^2)$. -/
def ofDampedSobolev (γ : ℝ)
    (v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2) :
    WeightedSobolevSpace s γ where
  toDistr := expDampDist (-γ) (TemperedDistribution.toDistributionLM v.toDistr)
  dampedSobolev := v
  damped_eq := expDampDist_apply_neg γ _

/-- Definitional unfolding of `ofDampedSobolev`. -/
theorem ofDampedSobolev_def (γ : ℝ)
    (v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2) :
    ofDampedSobolev γ v =
      ⟨expDampDist (-γ) (TemperedDistribution.toDistributionLM v.toDistr), v,
        expDampDist_apply_neg γ _⟩ := by unfold ofDampedSobolev; rfl

@[simp, grind =] theorem ofDampedSobolev_dampedSobolev (γ : ℝ)
    (v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2) :
    (ofDampedSobolev γ v).dampedSobolev = v := by rw [ofDampedSobolev_def]

@[simp, grind =] theorem ofDampedSobolev_toDistr (γ : ℝ)
    (v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2) :
    (ofDampedSobolev γ v).toDistr =
      expDampDist (-γ) (TemperedDistribution.toDistributionLM v.toDistr) := by
  rw [ofDampedSobolev_def]

@[simp, grind =] theorem ofDampedSobolev_self (u : WeightedSobolevSpace s γ) :
    ofDampedSobolev γ u.dampedSobolev = u :=
  ext_dampedSobolev (ofDampedSobolev_dampedSobolev γ u.dampedSobolev)

/-- Every `u : WeightedSobolevSpace s γ` satisfies `MemWeightedSobolev s γ u.toDistr`. -/
theorem memWeightedSobolev_toDistr (u : WeightedSobolevSpace s γ) :
    MemWeightedSobolev s γ u.toDistr := ⟨u.dampedSobolev, u.damped_eq⟩

instance : Zero (WeightedSobolevSpace s γ) where
  zero := { toDistr := 0, dampedSobolev := 0, damped_eq := by simp }

@[simp, grind =] theorem toDistr_zero : (0 : WeightedSobolevSpace s γ).toDistr = 0 := rfl
@[simp, grind =] theorem dampedSobolev_zero :
    (0 : WeightedSobolevSpace s γ).dampedSobolev = 0 := rfl

instance : Add (WeightedSobolevSpace s γ) where
  add u₁ u₂ :=
    { toDistr := u₁.toDistr + u₂.toDistr
      dampedSobolev := u₁.dampedSobolev + u₂.dampedSobolev
      damped_eq := by simp [map_add, u₁.damped_eq, u₂.damped_eq] }

@[simp, grind =] theorem toDistr_add (u₁ u₂ : WeightedSobolevSpace s γ) :
    (u₁ + u₂).toDistr = u₁.toDistr + u₂.toDistr := rfl
@[simp, grind =] theorem dampedSobolev_add (u₁ u₂ : WeightedSobolevSpace s γ) :
    (u₁ + u₂).dampedSobolev = u₁.dampedSobolev + u₂.dampedSobolev := rfl

instance : Neg (WeightedSobolevSpace s γ) where
  neg u :=
    { toDistr := -u.toDistr, dampedSobolev := -u.dampedSobolev
      damped_eq := by simp [map_neg, u.damped_eq] }

@[simp, grind =] theorem toDistr_neg (u : WeightedSobolevSpace s γ) :
    (-u).toDistr = -u.toDistr := rfl
@[simp, grind =] theorem dampedSobolev_neg (u : WeightedSobolevSpace s γ) :
    (-u).dampedSobolev = -u.dampedSobolev := rfl

instance : Sub (WeightedSobolevSpace s γ) where
  sub u₁ u₂ :=
    { toDistr := u₁.toDistr - u₂.toDistr
      dampedSobolev := u₁.dampedSobolev - u₂.dampedSobolev
      damped_eq := by simp [map_sub, u₁.damped_eq, u₂.damped_eq] }

@[simp, grind =] theorem toDistr_sub (u₁ u₂ : WeightedSobolevSpace s γ) :
    (u₁ - u₂).toDistr = u₁.toDistr - u₂.toDistr := rfl
@[simp, grind =] theorem dampedSobolev_sub (u₁ u₂ : WeightedSobolevSpace s γ) :
    (u₁ - u₂).dampedSobolev = u₁.dampedSobolev - u₂.dampedSobolev := rfl

instance : SMul ℕ (WeightedSobolevSpace s γ) where
  smul n u :=
    { toDistr := n • u.toDistr, dampedSobolev := n • u.dampedSobolev
      damped_eq := by simp [map_nsmul, u.damped_eq] }

instance : SMul ℤ (WeightedSobolevSpace s γ) where
  smul n u :=
    { toDistr := n • u.toDistr, dampedSobolev := n • u.dampedSobolev
      damped_eq := by simp [map_zsmul, u.damped_eq] }

instance : SMul ℂ (WeightedSobolevSpace s γ) where
  smul c u :=
    { toDistr := c • u.toDistr, dampedSobolev := c • u.dampedSobolev
      damped_eq := by
        rw [expDampDist_smul_complex, u.damped_eq, BesselPotentialSpace.toDistr_smul, map_smul] }

@[simp, grind =] theorem toDistr_smul (c : ℂ) (u : WeightedSobolevSpace s γ) :
    (c • u).toDistr = c • u.toDistr := rfl
@[simp, grind =] theorem dampedSobolev_smul (c : ℂ) (u : WeightedSobolevSpace s γ) :
    (c • u).dampedSobolev = c • u.dampedSobolev := rfl

instance : AddCommGroup (WeightedSobolevSpace s γ) :=
  (injective_dampedSobolev s γ).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (WeightedSobolevSpace s γ) :=
  Function.Injective.module ℂ
    { toFun := dampedSobolev, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (injective_dampedSobolev s γ) (fun _ _ ↦ rfl)

/-- `ℂ`-linear equivalence between `WeightedSobolevSpace s γ` and `H^s(ℝ^2)` via
`u ↦ e^{-γ t} u`. -/
def dampedSobolevLinearEquiv (s γ : ℝ) :
    WeightedSobolevSpace s γ ≃ₗ[ℂ]
      BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2 where
  toFun := dampedSobolev
  invFun := ofDampedSobolev γ
  left_inv := ofDampedSobolev_self
  right_inv := ofDampedSobolev_dampedSobolev γ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end WeightedSobolevSpace

/-- Lift a distribution satisfying `MemWeightedSobolev s γ u` to `WeightedSobolevSpace s γ`. -/
def MemWeightedSobolev.toWeightedSobolevSpace {s γ : ℝ}
    {u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)}
    (hu : MemWeightedSobolev s γ u) : WeightedSobolevSpace s γ where
  toDistr := u
  dampedSobolev := hu.choose
  damped_eq := hu.choose_spec

@[simp, grind =] theorem MemWeightedSobolev.toWeightedSobolevSpace_toDistr {s γ : ℝ}
    {u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)}
    (hu : MemWeightedSobolev s γ u) : hu.toWeightedSobolevSpace.toDistr = u := by
  unfold MemWeightedSobolev.toWeightedSobolevSpace; rfl

/-- Every `hu : MemWeightedSobolev s γ u` lifts uniquely to `WeightedSobolevSpace s γ`. -/
theorem existsUnique_of_memWeightedSobolev {s γ : ℝ}
    {u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)}
    (hu : MemWeightedSobolev s γ u) : ∃! w : WeightedSobolevSpace s γ, w.toDistr = u :=
  ⟨hu.toWeightedSobolevSpace, hu.toWeightedSobolevSpace_toDistr,
    fun _ hw ↦ WeightedSobolevSpace.ext (hw.trans hu.toWeightedSobolevSpace_toDistr.symm)⟩

/-- Angular-frequency Fourier representative $\hat{\tilde{u}}(\delta, \eta)$ of the damped
distribution $\tilde{u} = e^{-\gamma t} u$ for `u : WeightedSobolevSpace s γ`. -/
def dampedFourier {s γ : ℝ} (u : WeightedSobolevSpace s γ) :
    EuclideanSpace ℝ (Fin 2) → ℂ := sobolevFourierHat s u.dampedSobolev

/-- Definitional unfolding of `dampedFourier`. -/
theorem dampedFourier_def {s γ : ℝ} (u : WeightedSobolevSpace s γ) :
    dampedFourier u = sobolevFourierHat s u.dampedSobolev := by unfold dampedFourier; rfl

@[simp, grind =] theorem dampedFourier_ofDampedSobolev {s γ : ℝ}
    (v : BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ s 2) :
    dampedFourier (WeightedSobolevSpace.ofDampedSobolev γ v) = sobolevFourierHat s v := by
  rw [dampedFourier_def, WeightedSobolevSpace.ofDampedSobolev_dampedSobolev]

/-- `dampedFourier u` is measurable on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop] theorem measurable_dampedFourier {s γ : ℝ} (u : WeightedSobolevSpace s γ) :
    Measurable (dampedFourier u) := by
  rw [dampedFourier_def]; exact measurable_sobolevFourierHat s u.dampedSobolev

/-- Almost-everywhere additivity of `dampedFourier`. -/
theorem dampedFourier_add_ae {s γ : ℝ} (u₁ u₂ : WeightedSobolevSpace s γ) :
    dampedFourier (u₁ + u₂) =ᵐ[volume] dampedFourier u₁ + dampedFourier u₂ := by
  simp only [dampedFourier_def, WeightedSobolevSpace.dampedSobolev_add]
  exact sobolevFourierHat_add_ae s u₁.dampedSobolev u₂.dampedSobolev

/-- Almost-everywhere complex-scalar homogeneity of `dampedFourier`. -/
theorem dampedFourier_smul_ae {s γ : ℝ} (c : ℂ) (u : WeightedSobolevSpace s γ) :
    dampedFourier (c • u) =ᵐ[volume] c • dampedFourier u := by
  simp only [dampedFourier_def, WeightedSobolevSpace.dampedSobolev_smul]
  exact sobolevFourierHat_smul_ae s c u.dampedSobolev

/-- Uniqueness by `dampedFourier`: if `dampedFourier u₁ =ᵐ[volume] dampedFourier u₂`, then
`u₁ = u₂`. -/
theorem eq_of_dampedFourier_ae_eq {s γ : ℝ} {u₁ u₂ : WeightedSobolevSpace s γ}
    (h : dampedFourier u₁ =ᵐ[volume] dampedFourier u₂) : u₁ = u₂ := by
  rw [dampedFourier_def, dampedFourier_def] at h
  exact WeightedSobolevSpace.ext_dampedSobolev (eq_of_sobolevFourierHat_ae_eq h)

/-! #### Equivalence of weights and Hilbert-space structure on `WeightedSobolevSpace s γ` -/

private def weightRatio (s γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (freqWeightSq γ ξ / (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2)) ^ (s / 2)

private lemma freqWeightSq_div_bessel_bounds (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    min (γ ^ 2) ((2 * Real.pi) ^ 2) ≤
        freqWeightSq γ ξ / (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ∧
      freqWeightSq γ ξ / (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ≤
        max (γ ^ 2) ((2 * Real.pi) ^ 2) := by
  have hden : 0 < 1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 := by positivity
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hsmul : ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hmul : (2 * Real.pi) ^ 2 * ((2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) = ‖ξ‖ ^ 2 := by
    field_simp [hpi]
  constructor
  · rw [le_div_iff₀ hden, freqWeightSq_def, hsmul]
    have h1 : min (γ ^ 2) ((2 * Real.pi) ^ 2) ≤ γ ^ 2 := min_le_left _ _
    have h2 : min (γ ^ 2) ((2 * Real.pi) ^ 2) ≤ (2 * Real.pi) ^ 2 := min_le_right _ _
    nlinarith [sq_nonneg ‖ξ‖, (show 0 ≤ (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2 by positivity)]
  · rw [div_le_iff₀ hden, freqWeightSq_def, hsmul]
    have h1 : γ ^ 2 ≤ max (γ ^ 2) ((2 * Real.pi) ^ 2) := le_max_left _ _
    have h2 : (2 * Real.pi) ^ 2 ≤ max (γ ^ 2) ((2 * Real.pi) ^ 2) := le_max_right _ _
    nlinarith [sq_nonneg ‖ξ‖, (show 0 ≤ (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2 by positivity)]

private lemma continuous_weightRatio {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    Continuous (weightRatio s γ) := by
  unfold weightRatio
  have hquot : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      freqWeightSq γ ξ / (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) := by
    refine (continuous_freqWeightSq γ).div ?_ fun ξ ↦ by positivity
    exact continuous_const.add ((continuous_norm.comp (continuous_const_smul _)).pow 2)
  refine hquot.rpow_const fun ξ ↦ Or.inl ?_
  exact (div_pos (freqWeightSq_pos hγ ξ) (by positivity)).ne'

private lemma bound_weightRatio {γ : ℝ} (hγ : 0 < γ) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    |weightRatio s γ ξ| ≤
      max (min (γ ^ 2) ((2 * Real.pi) ^ 2) ^ (s / 2))
        (max (γ ^ 2) ((2 * Real.pi) ^ 2) ^ (s / 2)) := by
  let a := min (γ ^ 2) ((2 * Real.pi) ^ 2)
  have ha : 0 < a := lt_min (pow_pos hγ 2) (pow_pos Real.two_pi_pos 2)
  obtain ⟨hlo, hhi⟩ := freqWeightSq_div_bessel_bounds γ ξ
  have hq_nonneg : 0 ≤ freqWeightSq γ ξ / (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) := le_trans ha.le hlo
  have hpos : 0 ≤ weightRatio s γ ξ := Real.rpow_nonneg hq_nonneg _
  rw [abs_of_nonneg hpos]; unfold weightRatio
  rcases le_or_gt 0 (s / 2) with hs | hs
  · exact (Real.rpow_le_rpow hq_nonneg hhi hs).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hlo hs.le).trans (le_max_left _ _)

private lemma weightRatio_mul_neg {γ : ℝ} (hγ : 0 < γ) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    weightRatio s γ ξ * weightRatio (-s) γ ξ = 1 := by
  unfold weightRatio
  have hpos : 0 < freqWeightSq γ ξ / (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) :=
    div_pos (freqWeightSq_pos hγ ξ) (by positivity)
  rw [← Real.rpow_add hpos]; have hexp : s / 2 + -s / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero]

private lemma weightRatio_eq_factors {γ : ℝ} (hγ : 0 < γ) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    weightRatio s γ ξ =
      ((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s) *
        ((2 * Real.pi) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2)) := by
  unfold weightRatio
  have hnum : 0 < freqWeightSq γ ξ := freqWeightSq_pos hγ ξ
  have hden : 0 < 1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 := by positivity
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hneg : -(s / 2) = -s / 2 := by ring
  rw [Real.div_rpow hnum.le hden.le, Real.rpow_div_two_eq_sqrt _ hnum.le, ← freqWeight_def,
    div_eq_mul_inv, ← Real.rpow_neg hden.le, hneg]
  field_simp [hpi]

private lemma memLp_mulWeightRatio (s γ : ℝ) (hγ : 0 < γ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    MemLp (fun ξ ↦ (weightRatio s γ ξ : ℂ) * g ξ) 2 volume :=
  (Lp.memLp g).of_le_mul
    (((Complex.continuous_ofReal.comp (continuous_weightRatio hγ s)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable g))
    (.of_forall fun ξ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (bound_weightRatio hγ s ξ) (norm_nonneg _))

private def mulWeightRatioLp (s γ : ℝ) (hγ : 0 < γ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (memLp_mulWeightRatio s γ hγ g).toLp (fun ξ ↦ (weightRatio s γ ξ : ℂ) * g ξ)

private lemma coeFn_mulWeightRatioLp (s γ : ℝ) (hγ : 0 < γ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    (mulWeightRatioLp s γ hγ g : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      fun ξ ↦ (weightRatio s γ ξ : ℂ) * g ξ :=
  (memLp_mulWeightRatio s γ hγ g).coeFn_toLp

/-- Underlying `ℂ`-linear equivalence between `WeightedSobolevSpace s γ` and
$L^2(\mathbb{R}^2; \mathbb{C})$ for `0 < γ`, sending $u$ to
$\xi \mapsto (2\pi)^{-1} \Lambda(\tau, \eta)^s \hat{\tilde{u}}(\xi)$. -/
def weightedFourierEquiv (s γ : ℝ) [hγ : Fact (0 < γ)] :
    WeightedSobolevSpace s γ ≃ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) where
  toFun u := mulWeightRatioLp s γ hγ.out
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ u.dampedSobolev.toLp)
  invFun H := WeightedSobolevSpace.ofDampedSobolev γ
    (BesselPotentialSpace.ofLp s
      ((MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ).symm
        (mulWeightRatioLp (-s) γ hγ.out H)))
  left_inv u := by
    apply WeightedSobolevSpace.ext_dampedSobolev
    rw [WeightedSobolevSpace.ofDampedSobolev_dampedSobolev]
    suffices h : ((MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ).symm
        (mulWeightRatioLp (-s) γ hγ.out
          (mulWeightRatioLp s γ hγ.out
            (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ
              u.dampedSobolev.toLp)))) = u.dampedSobolev.toLp by
      rw [h, BesselPotentialSpace.ofLp_toLp]
    rw [LinearIsometryEquiv.symm_apply_eq]; apply MeasureTheory.Lp.ext
    set G := MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ
      u.dampedSobolev.toLp
    filter_upwards [coeFn_mulWeightRatioLp (-s) γ hγ.out (mulWeightRatioLp s γ hγ.out G),
      coeFn_mulWeightRatioLp s γ hγ.out G] with ξ hξ₁ hξ₂
    rw [hξ₁, hξ₂, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (weightRatio (-s) γ ξ),
      weightRatio_mul_neg hγ.out s ξ, Complex.ofReal_one, one_mul]
  right_inv H := by
    simp only [WeightedSobolevSpace.ofDampedSobolev_dampedSobolev, BesselPotentialSpace.toLp_ofLp,
      LinearIsometryEquiv.apply_symm_apply]
    apply MeasureTheory.Lp.ext
    filter_upwards [coeFn_mulWeightRatioLp s γ hγ.out (mulWeightRatioLp (-s) γ hγ.out H),
      coeFn_mulWeightRatioLp (-s) γ hγ.out H] with ξ hξ₁ hξ₂
    rw [hξ₁, hξ₂, ← mul_assoc, ← Complex.ofReal_mul, weightRatio_mul_neg hγ.out s ξ,
      Complex.ofReal_one, one_mul]
  map_add' u₁ u₂ := by
    apply MeasureTheory.Lp.ext
    set B := MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ
    have hadd : (B (u₁ + u₂).dampedSobolev.toLp : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
        (B u₁.dampedSobolev.toLp : _ → ℂ) + (B u₂.dampedSobolev.toLp : _ → ℂ) := by
      rw [WeightedSobolevSpace.dampedSobolev_add, BesselPotentialSpace.toLp_add, map_add]
      exact MeasureTheory.Lp.coeFn_add _ _
    filter_upwards [coeFn_mulWeightRatioLp s γ hγ.out (B (u₁ + u₂).dampedSobolev.toLp),
      MeasureTheory.Lp.coeFn_add (mulWeightRatioLp s γ hγ.out (B u₁.dampedSobolev.toLp))
        (mulWeightRatioLp s γ hγ.out (B u₂.dampedSobolev.toLp)),
      coeFn_mulWeightRatioLp s γ hγ.out (B u₁.dampedSobolev.toLp),
      coeFn_mulWeightRatioLp s γ hγ.out (B u₂.dampedSobolev.toLp), hadd] with ξ h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅, Pi.add_apply, mul_add]
  map_smul' c u := by
    apply MeasureTheory.Lp.ext
    set B := MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ
    have hsmul : (B (c • u).dampedSobolev.toLp : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
        c • (B u.dampedSobolev.toLp : _ → ℂ) := by
      rw [WeightedSobolevSpace.dampedSobolev_smul, BesselPotentialSpace.toLp_smul, map_smul]
      exact MeasureTheory.Lp.coeFn_smul c _
    filter_upwards [coeFn_mulWeightRatioLp s γ hγ.out (B (c • u).dampedSobolev.toLp),
      MeasureTheory.Lp.coeFn_smul c (mulWeightRatioLp s γ hγ.out (B u.dampedSobolev.toLp)),
      coeFn_mulWeightRatioLp s γ hγ.out (B u.dampedSobolev.toLp), hsmul] with ξ h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃, h₄, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

/-- Almost-everywhere characterization of `weightedFourierEquiv s γ u`. -/
theorem coeFn_weightedFourierEquiv (s γ : ℝ) [hγ : Fact (0 < γ)]
    (u : WeightedSobolevSpace s γ) :
    (weightedFourierEquiv s γ u : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * dampedFourier u ξ := by
  unfold weightedFourierEquiv
  filter_upwards [coeFn_mulWeightRatioLp s γ hγ.out
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ u.dampedSobolev.toLp)]
    with ξ hξ
  change (mulWeightRatioLp s γ hγ.out
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ
      u.dampedSobolev.toLp) : EuclideanSpace ℝ (Fin 2) → ℂ) ξ = _
  rw [hξ, weightRatio_eq_factors hγ.out s ξ, dampedFourier_def, sobolevFourierHat_def]
  push_cast; ring

instance instNormedAddCommGroupWeightedSobolevSpace (s γ : ℝ) [Fact (0 < γ)] :
    NormedAddCommGroup (WeightedSobolevSpace s γ) :=
  NormedAddCommGroup.induced (WeightedSobolevSpace s γ)
    (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (weightedFourierEquiv s γ).toLinearMap (weightedFourierEquiv s γ).injective

private lemma norm_eq_weightedFourierEquiv {s γ : ℝ} [Fact (0 < γ)]
    (u : WeightedSobolevSpace s γ) : ‖u‖ = ‖weightedFourierEquiv s γ u‖ := rfl

instance instNormedSpaceWeightedSobolevSpace (s γ : ℝ) [Fact (0 < γ)] :
    NormedSpace ℂ (WeightedSobolevSpace s γ) where
  norm_smul_le c u := by
    rw [norm_eq_weightedFourierEquiv, norm_eq_weightedFourierEquiv, map_smul, norm_smul]

instance instInnerProductSpaceWeightedSobolevSpace (s γ : ℝ) [Fact (0 < γ)] :
    InnerProductSpace ℂ (WeightedSobolevSpace s γ) where
  inner u v := ⟪weightedFourierEquiv s γ u, weightedFourierEquiv s γ v⟫_ℂ
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (weightedFourierEquiv s γ u)
  conj_inner_symm u v := inner_conj_symm _ _
  add_left u v w := by simp [map_add, inner_add_left]
  smul_left u v c := by simp [map_smul, inner_smul_left]

/-- **Linear isometric equivalence** between `WeightedSobolevSpace s γ` ($H^s_\gamma(\mathbb{R}^2)$)
and $L^2(\mathbb{R}^2; \mathbb{C})$ sending $u$ to
$\xi \mapsto (2\pi)^{-1} \Lambda(\tau, \eta)^s \hat{\tilde{u}}(\xi)$. -/
def weightedFourierIso (s γ : ℝ) [Fact (0 < γ)] :
    WeightedSobolevSpace s γ ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) where
  __ := weightedFourierEquiv s γ
  norm_map' _ := rfl

/-- Definitional unfolding of `weightedFourierIso`. -/
theorem weightedFourierIso_def (s γ : ℝ) [Fact (0 < γ)] (u : WeightedSobolevSpace s γ) :
    weightedFourierIso s γ u = weightedFourierEquiv s γ u := by unfold weightedFourierIso; rfl

@[grind =] theorem norm_weightedFourierIso (s γ : ℝ) [Fact (0 < γ)]
    (u : WeightedSobolevSpace s γ) :
    ‖weightedFourierIso s γ u‖ = ‖u‖ := (weightedFourierIso s γ).norm_map u

@[grind =] theorem inner_weightedFourierIso (s γ : ℝ) [Fact (0 < γ)]
    (u v : WeightedSobolevSpace s γ) :
    ⟪weightedFourierIso s γ u, weightedFourierIso s γ v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (weightedFourierIso s γ).inner_map_map u v

/-- Almost-everywhere evaluation formula for `weightedFourierIso s γ u`. -/
theorem coeFn_weightedFourierIso (s γ : ℝ) [Fact (0 < γ)] (u : WeightedSobolevSpace s γ) :
    (weightedFourierIso s γ u : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * dampedFourier u ξ := by
  rw [weightedFourierIso_def]; exact coeFn_weightedFourierEquiv s γ u

/-- `MemLp` property of the weighted Fourier profile of `u : WeightedSobolevSpace s γ`. -/
theorem memLp_weighted_dampedFourier {s γ : ℝ} [Fact (0 < γ)] (u : WeightedSobolevSpace s γ) :
    MemLp (fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * dampedFourier u ξ)
      2 volume :=
  (Lp.memLp (weightedFourierIso s γ u)).ae_eq (coeFn_weightedFourierIso s γ u)

instance instCompleteSpaceWeightedSobolevSpace (s γ : ℝ) [Fact (0 < γ)] :
    CompleteSpace (WeightedSobolevSpace s γ) :=
  (weightedFourierIso s γ).toIsometryEquiv.completeSpace

instance instSecondCountableTopologyWeightedSobolevSpace (s γ : ℝ) [Fact (0 < γ)] :
    SecondCountableTopology (WeightedSobolevSpace s γ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨ENNReal.ofNat_ne_top⟩
  exact (weightedFourierIso s γ).toHomeomorph.secondCountableTopology

instance instMeasurableSpaceWeightedSobolevSpace (s γ : ℝ) [Fact (0 < γ)] :
    MeasurableSpace (WeightedSobolevSpace s γ) := borel (WeightedSobolevSpace s γ)

instance instBorelSpaceWeightedSobolevSpace (s γ : ℝ) [Fact (0 < γ)] :
    BorelSpace (WeightedSobolevSpace s γ) := ⟨rfl⟩

/-- Exact $L^2$-norm-squared identity for Bochner `Lp H 2 μ`. -/
theorem lp_two_norm_sq_eq_integral {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f : Lp H 2 μ) :
    ‖f‖ ^ 2 = ∫ a, ‖(f : α → H) a‖ ^ 2 ∂μ := by
  calc ‖f‖ ^ 2
      = RCLike.re ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
    _ = RCLike.re (∫ a, ⟪(f : α → H) a, (f : α → H) a⟫_ℂ ∂μ) := by rw [L2.inner_def]
    _ = ∫ a, RCLike.re ⟪(f : α → H) a, (f : α → H) a⟫_ℂ ∂μ :=
        (integral_re (L2.integrable_inner f f)).symm
    _ = ∫ a, ‖(f : α → H) a‖ ^ 2 ∂μ :=
        integral_congr_ae (.of_forall fun a ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f a))

/-- Integrability of $\xi \mapsto \Lambda(\tau, \eta)^{2s} \|\hat{\tilde{u}}(\xi)\|^2$ for every
`u : WeightedSobolevSpace s γ`. -/
theorem integrable_freqWeight_mul_norm_dampedFourier_sq {s γ : ℝ} [Fact (0 < γ)]
    (u : WeightedSobolevSpace s γ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      freqWeight γ ξ ^ (2 * s) * ‖dampedFourier u ξ‖ ^ 2) volume := by
  have hmem := memLp_weighted_dampedFourier u
  have hsq : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖(((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * dampedFourier u ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  refine (hsq.const_mul ((2 * Real.pi) ^ 2)).congr (.of_forall fun ξ ↦ ?_); dsimp only
  have hpos : 0 ≤ (2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (freqWeight_nonneg γ ξ) _)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos,
    mul_pow ((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s) ‖dampedFourier u ξ‖ 2,
    mul_pow (2 * Real.pi)⁻¹ (freqWeight γ ξ ^ s) 2,
    sq_freqWeight_rpow s γ ξ]; field_simp [hpi]

/-- **Exact Plancherel norm-squared formula** on `WeightedSobolevSpace s γ`. -/
theorem norm_sq_eq_integral_dampedFourier {s γ : ℝ} [Fact (0 < γ)]
    (u : WeightedSobolevSpace s γ) :
    ‖u‖ ^ 2 =
      (2 * Real.pi)⁻¹ ^ 2 *
        ∫ ξ : EuclideanSpace ℝ (Fin 2),
          freqWeight γ ξ ^ (2 * s) * ‖dampedFourier u ξ‖ ^ 2 := by
  rw [← norm_weightedFourierIso s γ u, lp_two_norm_sq_eq_integral, ← integral_const_mul]
  refine integral_congr_ae ((coeFn_weightedFourierIso s γ u).mono fun ξ hξ ↦ ?_); dsimp only
  have hpos : 0 ≤ (2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (freqWeight_nonneg γ ξ) _)
  rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos,
    mul_pow ((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s) ‖dampedFourier u ξ‖ 2,
    mul_pow (2 * Real.pi)⁻¹ (freqWeight γ ξ ^ s) 2,
    sq_freqWeight_rpow s γ ξ, mul_assoc]

/-- The Hilbert norm on `WeightedSobolevSpace s γ` coincides with
`sobolevGammaNorm s γ u.dampedSobolev` ($\|u\|_{H^s_\gamma} = \|e^{-\gamma t} u\|_{s,\gamma}$). -/
theorem norm_eq_sobolevGammaNorm {s γ : ℝ} [Fact (0 < γ)]
    (u : WeightedSobolevSpace s γ) : ‖u‖ = sobolevGammaNorm s γ u.dampedSobolev := by
  have hsq : ‖u‖ ^ 2 = sobolevGammaNorm s γ u.dampedSobolev ^ 2 := by
    rw [norm_sq_eq_integral_dampedFourier, sobolevGammaNorm_sq, dampedFourier_def]
  exact (sq_eq_sq₀ (norm_nonneg u) (sobolevGammaNorm_nonneg s γ u.dampedSobolev)).mp hsq

/-- **Fourier / Multiplier Reconstruction**: construct the element of `WeightedSobolevSpace s γ`
whose damped angular Fourier representative agrees almost everywhere with `F`. -/
def ofDampedFourier (s γ : ℝ) [Fact (0 < γ)]
    (F : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hF : MemLp (fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * F ξ) 2 volume) :
    WeightedSobolevSpace s γ :=
  (weightedFourierIso s γ).symm
    (hF.toLp (fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * F ξ))

/-- Definitional unfolding of `ofDampedFourier`. -/
theorem ofDampedFourier_def (s γ : ℝ) [Fact (0 < γ)]
    (F : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hF : MemLp (fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * F ξ) 2 volume) :
    ofDampedFourier s γ F hF =
      (weightedFourierIso s γ).symm
        (hF.toLp (fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * F ξ)) := by
  unfold ofDampedFourier; rfl

@[simp, grind =] theorem weightedFourierIso_ofDampedFourier (s γ : ℝ) [Fact (0 < γ)]
    (F : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hF : MemLp (fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * F ξ) 2 volume) :
    weightedFourierIso s γ (ofDampedFourier s γ F hF) =
      hF.toLp (fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * F ξ) := by
  rw [ofDampedFourier_def, LinearIsometryEquiv.apply_symm_apply]

/-- Almost-everywhere recovery `dampedFourier (ofDampedFourier s γ F hF) =ᵐ[volume] F`. -/
theorem dampedFourier_ofDampedFourier_ae (s γ : ℝ) [hγ : Fact (0 < γ)]
    (F : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hF : MemLp (fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * F ξ) 2 volume) :
    dampedFourier (ofDampedFourier s γ F hF) =ᵐ[volume] F := by
  have h1 := coeFn_weightedFourierIso s γ (ofDampedFourier s γ F hF)
  rw [weightedFourierIso_ofDampedFourier] at h1
  filter_upwards [h1, hF.coeFn_toLp] with ξ hξ₁ hξ₂
  rw [hξ₂] at hξ₁
  have hne : (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (by positivity) (Real.rpow_pos_of_pos (freqWeight_pos hγ.out ξ) s)).ne'
  exact mul_left_cancel₀ hne hξ₁.symm

/-- Norm-squared formula for `ofDampedFourier s γ F hF`. -/
theorem norm_sq_ofDampedFourier (s γ : ℝ) [Fact (0 < γ)]
    (F : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hF : MemLp (fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * F ξ) 2 volume) :
    ‖ofDampedFourier s γ F hF‖ ^ 2 =
      (2 * Real.pi)⁻¹ ^ 2 *
        ∫ ξ : EuclideanSpace ℝ (Fin 2), freqWeight γ ξ ^ (2 * s) * ‖F ξ‖ ^ 2 := by
  rw [norm_sq_eq_integral_dampedFourier]; congr 1
  exact integral_congr_ae ((dampedFourier_ofDampedFourier_ae s γ F hF).mono fun ξ hξ ↦ by
    dsimp only; rw [hξ])

/-- **Existence and uniqueness of Fourier reconstruction**: for every measurable profile `F` whose
$\Lambda^s$-weighted multiple lies in $L^2(\mathbb{R}^2)$, there exists a unique
`u : WeightedSobolevSpace s γ` with `dampedFourier u =ᵐ[volume] F`. -/
theorem existsUnique_dampedFourier_ae_eq (s γ : ℝ) [Fact (0 < γ)]
    (F : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hF : MemLp (fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * F ξ) 2 volume) :
    ∃! u : WeightedSobolevSpace s γ, dampedFourier u =ᵐ[volume] F :=
  ⟨ofDampedFourier s γ F hF, dampedFourier_ofDampedFourier_ae s γ F hF, fun _ hu ↦
    eq_of_dampedFourier_ae_eq (hu.trans (dampedFourier_ofDampedFourier_ae s γ F hF).symm)⟩

/-- Pointwise-in-frequency multiplier bound from `WeightedSobolevSpace s₁ γ` into
`WeightedSobolevSpace s₂ γ`. -/
theorem memLp_and_norm_ofDampedFourier_le_of_ae_bound {s₁ s₂ γ C : ℝ} [hγ : Fact (0 < γ)]
    (u : WeightedSobolevSpace s₁ γ)
    {F : EuclideanSpace ℝ (Fin 2) → ℂ} (hF_meas : AEStronglyMeasurable F volume)
    (hbound : ∀ᵐ ξ ∂volume,
      freqWeight γ ξ ^ s₂ * ‖F ξ‖ ≤ C * (freqWeight γ ξ ^ s₁ * ‖dampedFourier u ξ‖)) :
    ∃ hF : MemLp (fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s₂ : ℝ) : ℂ) * F ξ) 2 volume,
      ‖ofDampedFourier s₂ γ F hF‖ ≤ C * ‖u‖ := by
  have hmem₁ := memLp_weighted_dampedFourier u
  have hmeas₂ : AEStronglyMeasurable
      (fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s₂ : ℝ) : ℂ) * F ξ) volume :=
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_freqWeight_rpow hγ.out s₂))).aestronglyMeasurable).mul
      hF_meas
  have hpt : ∀ᵐ ξ ∂volume,
      ‖(((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s₂ : ℝ) : ℂ) * F ξ‖ ≤
        C * ‖(((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s₁ : ℝ) : ℂ) * dampedFourier u ξ‖ := by
    filter_upwards [hbound] with ξ hξ
    have hp₂ : 0 ≤ (2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s₂ :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (freqWeight_nonneg γ ξ) _)
    have hp₁ : 0 ≤ (2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s₁ :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (freqWeight_nonneg γ ξ) _)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp₂,
      Real.norm_of_nonneg hp₁]
    nlinarith [(show (0 : ℝ) < (2 * Real.pi)⁻¹ by positivity)]
  have hF : MemLp (fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s₂ : ℝ) : ℂ) * F ξ) 2 volume :=
    hmem₁.of_le_mul hmeas₂ hpt
  refine ⟨hF, ?_⟩
  rw [← norm_weightedFourierIso s₂ γ, weightedFourierIso_ofDampedFourier,
    ← norm_weightedFourierIso s₁ γ]
  refine MeasureTheory.Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hF.coeFn_toLp, coeFn_weightedFourierIso s₁ γ u, hpt] with ξ h₁ h₂ h₃
  rw [h₁, h₂]; exact h₃

/-- **Special case $s = 0$ ($L^2_\gamma(\mathbb{R}^2)$)**: the weighted norm $\|u\|_{H^0_\gamma}$
equals the $L^2(\mathbb{R}^2)$ norm $\|e^{-\gamma t} u\|_{L^2}$! -/
@[simp, grind =] theorem norm_weightedL2_eq_norm_toLp {γ : ℝ} [hγ : Fact (0 < γ)]
    (u : WeightedSobolevSpace 0 γ) : ‖u‖ = ‖u.dampedSobolev.toLp‖ := by
  let B := MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ
  have h1 : weightedFourierIso 0 γ u = B u.dampedSobolev.toLp := by
    rw [weightedFourierIso_def]; apply MeasureTheory.Lp.ext
    filter_upwards [coeFn_mulWeightRatioLp 0 γ hγ.out (B u.dampedSobolev.toLp)] with ξ hξ
    change (mulWeightRatioLp 0 γ hγ.out (B u.dampedSobolev.toLp) :
      EuclideanSpace ℝ (Fin 2) → ℂ) ξ = _
    rw [hξ]; simp [weightRatio]
  rw [← norm_weightedFourierIso 0 γ u, h1, MeasureTheory.Lp.norm_bochnerPlancherelEquiv]

private def weightedSobolevInclusionFun {s₁ s₂ γ : ℝ} (hs : s₂ ≤ s₁)
    (u : WeightedSobolevSpace s₁ γ) : WeightedSobolevSpace s₂ γ where
  toDistr := u.toDistr
  dampedSobolev := BesselPotentialSpace.inclusion hs u.dampedSobolev
  damped_eq := by rw [BesselPotentialSpace.toDistr_inclusion, u.damped_eq]

/-- Continuous Sobolev order inclusion `H^{s₁}_γ(ℝ²) →L[ℂ] H^{s₂}_γ(ℝ²)` for `s₂ ≤ s₁`. -/
def weightedSobolevInclusion {s₁ s₂ γ : ℝ} [hγ : Fact (0 < γ)] (hs : s₂ ≤ s₁) :
    WeightedSobolevSpace s₁ γ →L[ℂ] WeightedSobolevSpace s₂ γ :=
  LinearMap.mkContinuous
    { toFun := weightedSobolevInclusionFun hs
      map_add' _ _ := WeightedSobolevSpace.ext rfl
      map_smul' _ _ := WeightedSobolevSpace.ext rfl }
    (γ ^ (s₂ - s₁)) fun u ↦ by
      rw [← norm_weightedFourierIso s₂ γ, ← norm_weightedFourierIso s₁ γ]
      refine MeasureTheory.Lp.norm_le_mul_norm_of_ae_le_mul ?_
      have hd : dampedFourier (weightedSobolevInclusionFun hs u) =ᵐ[volume] dampedFourier u := by
        rw [dampedFourier_def, dampedFourier_def]
        exact sobolevFourierHat_ae_eq_of_toDistr_eq _ _
          (BesselPotentialSpace.toDistr_inclusion hs _)
      filter_upwards [coeFn_weightedFourierIso s₂ γ (weightedSobolevInclusionFun hs u),
        coeFn_weightedFourierIso s₁ γ u, hd] with ξ h₂ h₁ hdξ
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [h₂, h₁, hdξ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      have hp₂ : 0 ≤ (2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s₂ :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (freqWeight_nonneg γ ξ) _)
      have hp₁ : 0 ≤ (2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s₁ :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (freqWeight_nonneg γ ξ) _)
      rw [Real.norm_of_nonneg hp₂, Real.norm_of_nonneg hp₁]
      have hsplit : freqWeight γ ξ ^ s₂ = freqWeight γ ξ ^ (s₂ - s₁) * freqWeight γ ξ ^ s₁ := by
        rw [← freqWeight_rpow_add hγ.out]; congr 1; ring
      have hle : freqWeight γ ξ ^ (s₂ - s₁) ≤ γ ^ (s₂ - s₁) :=
        Real.rpow_le_rpow_of_nonpos hγ.out (gamma_le_freqWeight γ ξ) (by linarith)
      rw [hsplit]
      nlinarith [(show 0 ≤ (2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s₁ * ‖dampedFourier u ξ‖ by
        positivity)]

@[simp, grind =] theorem toDistr_weightedSobolevInclusion {s₁ s₂ γ : ℝ} [Fact (0 < γ)]
    (hs : s₂ ≤ s₁) (u : WeightedSobolevSpace s₁ γ) :
    (weightedSobolevInclusion hs u).toDistr = u.toDistr := by
  unfold weightedSobolevInclusion weightedSobolevInclusionFun; rfl

@[simp, grind =] theorem dampedSobolev_weightedSobolevInclusion {s₁ s₂ γ : ℝ} [Fact (0 < γ)]
    (hs : s₂ ≤ s₁) (u : WeightedSobolevSpace s₁ γ) :
    (weightedSobolevInclusion hs u).dampedSobolev =
      BesselPotentialSpace.inclusion hs u.dampedSobolev := by
  unfold weightedSobolevInclusion weightedSobolevInclusionFun; rfl

/-- `weightedSobolevInclusion` preserves `dampedFourier` almost everywhere. -/
theorem dampedFourier_weightedSobolevInclusion_ae {s₁ s₂ γ : ℝ} [Fact (0 < γ)] (hs : s₂ ≤ s₁)
    (u : WeightedSobolevSpace s₁ γ) :
    dampedFourier (weightedSobolevInclusion hs u) =ᵐ[volume] dampedFourier u := by
  rw [dampedFourier_def, dampedFourier_def, dampedSobolev_weightedSobolevInclusion]
  exact sobolevFourierHat_ae_eq_of_toDistr_eq _ _ (BesselPotentialSpace.toDistr_inclusion hs _)

/-- Norm contraction `‖weightedSobolevInclusion hs u‖ ≤ ‖u‖` whenever `1 ≤ γ` and `s₂ ≤ s₁`. -/
theorem norm_weightedSobolevInclusion_le_of_one_le {s₁ s₂ γ : ℝ} [hγ₀ : Fact (0 < γ)]
    (hγ : 1 ≤ γ) (hs : s₂ ≤ s₁) (u : WeightedSobolevSpace s₁ γ) :
    ‖weightedSobolevInclusion hs u‖ ≤ ‖u‖ := by
  have h1 : γ ^ (s₂ - s₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hγ (by linarith)
  have hop : ‖(weightedSobolevInclusion (γ := γ) hs :
      WeightedSobolevSpace s₁ γ →L[ℂ] WeightedSobolevSpace s₂ γ)‖ ≤ γ ^ (s₂ - s₁) := by
    unfold weightedSobolevInclusion
    exact LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg hγ₀.out.le _) _
  have h2 := (weightedSobolevInclusion hs).le_of_opNorm_le hop u
  nlinarith [norm_nonneg u]

/-! ### 4. Non-Vacuity Witness in `WeightedSobolevSpace s γ` -/

/-- Concrete nonzero bump Schwartz function on `EuclideanSpace ℝ (Fin 2)`. -/
def bumpSchwartzFin2 : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  (b.hasCompactSupport.toSchwartzMap b.contDiff).postcompCLM Complex.ofRealCLM

/-- Definitional unfolding of `bumpSchwartzFin2`. -/
theorem bumpSchwartzFin2_def :
    bumpSchwartzFin2 =
      let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
      (b.hasCompactSupport.toSchwartzMap b.contDiff).postcompCLM Complex.ofRealCLM := by
  unfold bumpSchwartzFin2; rfl

@[simp, grind =] theorem bumpSchwartzFin2_apply_zero : bumpSchwartzFin2 0 = 1 := by
  rw [bumpSchwartzFin2_def]
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  change Complex.ofRealCLM ((b.hasCompactSupport.toSchwartzMap b.contDiff) 0) = 1
  rw [HasCompactSupport.toSchwartzMap_toFun,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
  simp

/-- Concrete nonzero witness in `WeightedSobolevSpace s γ` constructed from `bumpSchwartzFin2`. -/
def weightedSobolevWitness (s γ : ℝ) : WeightedSobolevSpace s γ :=
  WeightedSobolevSpace.ofDampedSobolev γ
    (SchwartzMap.toBesselPotentialSpaceCLM s 2 bumpSchwartzFin2)

/-- Definitional unfolding of `weightedSobolevWitness`. -/
theorem weightedSobolevWitness_def (s γ : ℝ) :
    weightedSobolevWitness s γ =
      WeightedSobolevSpace.ofDampedSobolev γ
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 bumpSchwartzFin2) := by
  unfold weightedSobolevWitness; rfl

/-- `weightedSobolevWitness s γ` has strictly positive norm for every `s : ℝ` and `0 < γ`. -/
theorem norm_weightedSobolevWitness_pos (s γ : ℝ) [Fact (0 < γ)] :
    0 < ‖weightedSobolevWitness s γ‖ := by
  rw [norm_pos_iff]; intro hzero
  have hd : (SchwartzMap.toBesselPotentialSpaceCLM s 2 bumpSchwartzFin2).toDistr = 0 := by
    have h1 := congrArg WeightedSobolevSpace.dampedSobolev hzero
    simp only [weightedSobolevWitness_def, WeightedSobolevSpace.ofDampedSobolev_dampedSobolev,
      WeightedSobolevSpace.dampedSobolev_zero] at h1
    exact congrArg BesselPotentialSpace.toDistr h1
  rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM] at hd
  have hlp : bumpSchwartzFin2.toLp 2 =
      (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    refine LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (p := 2)) ?_
    simpa [Lp.toTemperedDistribution_toLp_eq] using hd
  have hae : (bumpSchwartzFin2 : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume] 0 :=
    (bumpSchwartzFin2.coeFn_toLp 2 volume).symm.trans
      (hlp ▸ Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
  have heq : (bumpSchwartzFin2 : EuclideanSpace ℝ (Fin 2) → ℂ) = 0 :=
    Measure.eq_of_ae_eq hae bumpSchwartzFin2.continuous continuous_const
  exact one_ne_zero (bumpSchwartzFin2_apply_zero ▸ congrFun heq 0)

end Papers.arxiv_2504_18303
