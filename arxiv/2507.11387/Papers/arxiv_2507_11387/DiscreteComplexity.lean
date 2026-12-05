module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2507_11387.Desiderata
public import Papers.arxiv_2507_11387.Divergences
public import Papers.arxiv_2507_11387.Whitening

import PaperLib.Statistics.Whitening.Procedures
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Covariance
import Papers.arxiv_2507_11387.EnergyFourier
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Moments.Covariance

/-!
# Discrete Evaluation Complexity of Divergences and Whitening

Weighted discrete probability distributions (`discreteProb`), first-order elementary arithmetic
expressions and multi-stage circuits (`RealExpr`, `Stage`, `Circuit`), quadratic `O(N²)`
evaluation complexity of energy distances (Section 7.1.3, `L2310–2312`), and staged matrix-whitening
evaluation and complexity preservation under Cholesky and ZCA-cor whitening (Section 8,
`L3025–3054`), under standard Lean axioms (see `FourierComparisons` and `ErrataCounterexamples`
for the Section 7.1.3 Fourier–energy comparison corollaries and counterexamples).

## Main declarations

- Discrete distributions & moments: `discreteProb`, `discreteProb_toMeasure`,
  `integral_discreteProb`, `hasRealMoment_discreteProb`, `probLinearMap_discreteProb`,
  `uniformSimplex`, `discreteProb_uniformSimplex`, `energyCrossIntegral_discreteProb`,
  `rawEnergyQuadForm_discreteProb`, `energyDiv_discreteProb`, `discreteMean`, `discreteCov`,
  `covMatrix_discreteProb_eq_discreteCov`, `matCholeskyOfCov`, `matZcaCorrOfCov`.
- Elementary arithmetic circuits: `RealExpr`, `RealExpr.eval`, `RealExpr.ops`, `RealExpr.sumFin`,
  `Stage`, `Circuit`, `Circuit.eval`, `Circuit.ops`, `Circuit.comp`.
- Divergence complexity (Section 5 & Section 7.1.3): `discretePairInputDim`, `discretePairEquiv`,
  `discretePairEncode`, `IsDivPolyComplex`, `rawEnergyQuadCircuit`, `energySqCircuit`,
  `energyDivCircuit`, `isDivPolyComplex_rawEnergyQuadForm`, `isDivPolyComplex_energySq`,
  `isDivPolyComplex_energyDiv`.
- Staged whitening complexity (Section 8): `covPairCircuit`, `applyWhitenCircuit`,
  `WhitenKind`, `ExtCircuit`, `stagedWhitenCircuit`, `IsExtDivPolyComplex`,
  `IsWhitenDivPolyComplex`, `isWhitenDivPolyComplex_max_one_of_isDivPolyComplex`,
  `isWhitenDivPolyComplex_of_isDivPolyComplex`, `isWhitenDivPolyComplex_energyDiv`,
  and 2D non-uniform witness `discrete2DWitnessPair` (see `FourierComparisons` for
  Section 7.1.3 Fourier–energy comparison corollaries and `ErrataCounterexamples` for the
  `0 ≤ p < 1` discrepancy in `L3049`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators Matrix

namespace Papers.arxiv_2507_11387

/-! ### Section 1: Weighted Discrete Distributions, Energy Forms, and Empirical Covariances -/

section DiscreteDistributions

/-- Weighted discrete probability distribution `∑ i, w_i δ_{x_i}` on `ℝⁿ` parametrized by
weights in Mathlib's `Convexity.StdSimplex ℝ (Fin N)`. -/
def discreteProb {N n : ℕ} (w : Convexity.StdSimplex ℝ (Fin N))
    (x : Fin N → EuclidVec n) : ProbMeasure n :=
  ⟨∑ i : Fin N, ENNReal.ofReal (w.weights i) • Measure.dirac (x i), ⟨by
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ w.weights_nonneg i),
      w.total_of_fintype, ENNReal.ofReal_one]⟩⟩

/-- Underlying measure of a weighted discrete distribution `discreteProb w x`. -/
@[simp, grind =]
theorem discreteProb_toMeasure {N n : ℕ} (w : Convexity.StdSimplex ℝ (Fin N))
    (x : Fin N → EuclidVec n) :
    (discreteProb w x : Measure (EuclidVec n)) =
      ∑ i : Fin N, ENNReal.ofReal (w.weights i) • Measure.dirac (x i) := by
  rfl

/-- Bochner integral against `discreteProb w x` equals the `w`-weighted sum over `x`. -/
theorem integral_discreteProb {N n : ℕ} (w : Convexity.StdSimplex ℝ (Fin N))
    (x : Fin N → EuclidVec n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : EuclidVec n → E) :
    ∫ z, f z ∂(discreteProb w x : Measure (EuclidVec n)) = ∑ i : Fin N, w.weights i • f (x i) := by
  rw [discreteProb_toMeasure, integral_finsetSum_measure (fun i _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (w.weights_nonneg i)]

/-- Every weighted discrete distribution `discreteProb w x` has finite `r`-th real moment. -/
theorem hasRealMoment_discreteProb {N n : ℕ} (r : ℝ) (_hr : 0 ≤ r)
    (w : Convexity.StdSimplex ℝ (Fin N)) (x : Fin N → EuclidVec n) :
    HasRealMoment r (discreteProb w x) := by
  rw [hasRealMoment_iff, discreteProb_toMeasure]
  exact integrable_finsetSum_measure.mpr fun i _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- The identity map is `L²`-integrable under every weighted discrete distribution. -/
theorem memLp_two_discreteProb {N n : ℕ} (w : Convexity.StdSimplex ℝ (Fin N))
    (x : Fin N → EuclidVec n) : MemLp id 2 (discreteProb w x : Measure (EuclidVec n)) := by
  have hm := (hasRealMoment_iff_hasFiniteMoment zero_lt_two).mp
    (hasRealMoment_discreteProb 2 (by norm_num) w x)
  rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hm
  exact hasFiniteMoment_iff_memLp_id.mp hm

/-- Uniform probability weights `(1/N, ..., 1/N)` on `Fin N` for `N ≥ 1`. -/
def uniformSimplex (N : ℕ) [NeZero N] : Convexity.StdSimplex ℝ (Fin N) where
  weights := Finsupp.equivFunOnFinite.symm fun _ : Fin N ↦ (N : ℝ)⁻¹
  nonneg _ := by change 0 ≤ (N : ℝ)⁻¹; positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [NeZero.ne N]

/-- Each entry of `uniformSimplex N` equals `(N : ℝ)⁻¹`. -/
@[simp]
theorem uniformSimplex_weights {N : ℕ} [NeZero N] (i : Fin N) :
    (uniformSimplex N).weights i = (N : ℝ)⁻¹ := by
  rfl

/-- Uniform weights recover `empiricalMeasureN x` from `discreteProb`. -/
theorem discreteProb_uniformSimplex {N n : ℕ} [NeZero N] (x : Fin N → EuclidVec n) :
    discreteProb (uniformSimplex N) x = empiricalMeasureN x := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [discreteProb_toMeasure, empiricalMeasureN_toMeasure, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [uniformSimplex_weights, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos N)),
    ENNReal.ofReal_natCast]

/-- Pushing forward `discreteProb w x` by `A` transforms its support points by `A`. -/
theorem probLinearMap_discreteProb {N n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Convexity.StdSimplex ℝ (Fin N)) (x : Fin N → EuclidVec n) :
    probLinearMap A (discreteProb w x) =
      discreteProb w (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (x i)) := by
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun s hs ↦ ?_
  rw [probLinearMap_toMeasure,
    Measure.map_apply (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable hs,
    discreteProb_toMeasure, discreteProb_toMeasure]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable hs),
    Measure.dirac_apply' _ hs]
  rfl

/-- Explicit double-sum formula for `energyCrossIntegral α` on two `discreteProb` measures. -/
theorem energyCrossIntegral_discreteProb {N M n : ℕ} (α : ℝ) (hα : 0 < α)
    (w₁ : Convexity.StdSimplex ℝ (Fin N)) (x : Fin N → EuclidVec n)
    (w₂ : Convexity.StdSimplex ℝ (Fin M)) (y : Fin M → EuclidVec n) :
    energyCrossIntegral α (discreteProb w₁ x) (discreteProb w₂ y) =
      ∑ i : Fin N, ∑ j : Fin M, w₁.weights i * w₂.weights j * ‖x i - y j‖ ^ α := by
  have hcont : Continuous (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ α) :=
    Continuous.rpow (continuous_norm.comp continuous_sub) continuous_const (fun _ ↦ Or.inr hα)
  have hint_y (u : EuclidVec n) :
      Integrable (fun v : EuclidVec n ↦ ‖u - v‖ ^ α)
        (discreteProb w₂ y : Measure (EuclidVec n)) := by
    rw [discreteProb_toMeasure w₂ y]
    exact integrable_finsetSum_measure.mpr fun j _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hint_prod :
      Integrable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ α)
        ((discreteProb w₁ x : Measure (EuclidVec n)).prod
          (discreteProb w₂ y : Measure (EuclidVec n))) := by
    have hm : AEStronglyMeasurable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ α)
        ((discreteProb w₁ x : Measure (EuclidVec n)).prod
          (discreteProb w₂ y : Measure (EuclidVec n))) :=
      hcont.aestronglyMeasurable
    rw [integrable_prod_iff hm]
    refine ⟨ae_of_all _ hint_y, ?_⟩
    rw [discreteProb_toMeasure w₁ x]
    exact integrable_finsetSum_measure.mpr fun i _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [energyCrossIntegral_def, integral_prod _ hint_prod, integral_discreteProb]
  simp_rw [integral_discreteProb, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Explicit double-sum expansion of `rawEnergyQuadForm α` for `discreteProb` pairs. -/
theorem rawEnergyQuadForm_discreteProb {N n : ℕ} (α : ℝ) (hα : 0 < α)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n) :
    rawEnergyQuadForm α (discreteProb w₁ x) (discreteProb w₂ y) =
      energySign α *
        (2 * (∑ i : Fin N, ∑ j : Fin N, w₁.weights i * w₂.weights j * ‖x i - y j‖ ^ α) -
          (∑ i : Fin N, ∑ j : Fin N, w₁.weights i * w₁.weights j * ‖x i - x j‖ ^ α) -
          (∑ i : Fin N, ∑ j : Fin N, w₂.weights i * w₂.weights j * ‖y i - y j‖ ^ α)) := by
  simp_rw [rawEnergyQuadForm_def, energyCrossIntegral_discreteProb α hα]

/-- Explicit double-sum formula for `energySq α` on `discreteProb` pairs. -/
theorem energySq_discreteProb {N n : ℕ} (α : ℝ) (hα : 0 < α)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n) :
    energySq α (discreteProb w₁ x) (discreteProb w₂ y) =
      max 0 (energySign α *
        (2 * (∑ i : Fin N, ∑ j : Fin N, w₁.weights i * w₂.weights j * ‖x i - y j‖ ^ α) -
          (∑ i : Fin N, ∑ j : Fin N, w₁.weights i * w₁.weights j * ‖x i - x j‖ ^ α) -
          (∑ i : Fin N, ∑ j : Fin N, w₂.weights i * w₂.weights j * ‖y i - y j‖ ^ α))) := by
  rw [energySq_def, max_comm, rawEnergyQuadForm_discreteProb α hα]

/-- Explicit double-sum formula for `energyDiv α` on `discreteProb` pairs. -/
theorem energyDiv_discreteProb {N n : ℕ} (α : ℝ) (hα : 0 < α)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n) :
    energyDiv α (discreteProb w₁ x) (discreteProb w₂ y) =
      √(max 0 (energySign α *
        (2 * (∑ i : Fin N, ∑ j : Fin N, w₁.weights i * w₂.weights j * ‖x i - y j‖ ^ α) -
          (∑ i : Fin N, ∑ j : Fin N, w₁.weights i * w₁.weights j * ‖x i - x j‖ ^ α) -
          (∑ i : Fin N, ∑ j : Fin N, w₂.weights i * w₂.weights j * ‖y i - y j‖ ^ α)))) := by
  rw [energyDiv_def, energySq_discreteProb α hα]

/-- Mean vector `∑ i, w_i x_i` of a weighted discrete distribution. -/
def discreteMean {N n : ℕ} (w : Convexity.StdSimplex ℝ (Fin N))
    (x : Fin N → EuclidVec n) : EuclidVec n :=
  ∑ i : Fin N, w.weights i • x i

/-- Coordinatewise formula for the weighted discrete mean vector `discreteMean w x`. -/
theorem discreteMean_apply {N n : ℕ} (w : Convexity.StdSimplex ℝ (Fin N))
    (x : Fin N → EuclidVec n) (a : Fin n) :
    discreteMean w x a = ∑ i : Fin N, w.weights i * x i a := by
  simp [discreteMean, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]

/-- Weighted empirical covariance matrix `∑ i, w_i (x_i - m)(x_i - m)ᵀ`. -/
def discreteCov {N n : ℕ} (w : Convexity.StdSimplex ℝ (Fin N))
    (x : Fin N → EuclidVec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ ∑ i : Fin N, w.weights i *
    ((x i a - discreteMean w x a) * (x i b - discreteMean w x b))

/-- Entrywise formula for the weighted empirical covariance matrix `discreteCov w x`. -/
theorem discreteCov_apply {N n : ℕ} (w : Convexity.StdSimplex ℝ (Fin N))
    (x : Fin N → EuclidVec n) (a b : Fin n) :
    discreteCov w x a b = ∑ i : Fin N, w.weights i *
      ((x i a - discreteMean w x a) * (x i b - discreteMean w x b)) := by
  rfl

/-- Expectation of the identity under `discreteProb w x` equals `discreteMean w x`. -/
theorem integral_id_discreteProb_eq_discreteMean {N n : ℕ} (w : Convexity.StdSimplex ℝ (Fin N))
    (x : Fin N → EuclidVec n) :
    ∫ z, z ∂(discreteProb w x : Measure (EuclidVec n)) = discreteMean w x :=
  integral_discreteProb w x id

/-- Measure-theoretic covariance matrix of `discreteProb w x` equals `discreteCov w x`. -/
theorem covMatrix_discreteProb_eq_discreteCov {N n : ℕ} (w : Convexity.StdSimplex ℝ (Fin N))
    (x : Fin N → EuclidVec n) :
    TauCeti.covMatrix (discreteProb w x : Measure (EuclidVec n)) = discreteCov w x := by
  have hmem := memLp_two_discreteProb w x
  have hc (a : Fin n) :
      MemLp (fun z : EuclidVec n ↦ z a) 2 (discreteProb w x : Measure (EuclidVec n)) := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj a)
  ext a b
  rw [TauCeti.covMatrix_apply, ProbabilityTheory.covariance_eq_sub (hc a) (hc b),
    discreteCov_apply]
  change (∫ z, z a * z b ∂(discreteProb w x : Measure (EuclidVec n))) -
      (∫ z, z a ∂(discreteProb w x : Measure (EuclidVec n))) *
        (∫ z, z b ∂(discreteProb w x : Measure (EuclidVec n))) = _
  rw [integral_discreteProb w x (fun z ↦ z a * z b), integral_discreteProb w x (fun z ↦ z a),
    integral_discreteProb w x (fun z ↦ z b)]
  simp only [smul_eq_mul, ← discreteMean_apply w x]
  let ma := discreteMean w x a
  let mb := discreteMean w x b
  have hexp : ∑ i : Fin N, w.weights i * ((x i a - ma) * (x i b - mb)) =
      (∑ i : Fin N, w.weights i * (x i a * x i b)) -
        ma * (∑ i : Fin N, w.weights i * x i b) -
        mb * (∑ i : Fin N, w.weights i * x i a) +
        (ma * mb) * (∑ i : Fin N, w.weights i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexp, w.total_of_fintype, ← discreteMean_apply w x a, ← discreteMean_apply w x b]
  change _ = (∑ i : Fin N, w.weights i * (x i a * x i b)) - ma * mb - mb * ma + ma * mb * 1
  ring

/-- Matrix-only Cholesky whitening map `Σ ↦ W^{Chol}(Σ)` on `n × n` covariance matrices. -/
def matCholeskyOfCov (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let _ := Classical.propDecidable (S.PosDef)
  if hn : n = 0 then 1
  else if hS : S.PosDef then let _ : NeZero n := ⟨hn⟩; Matrix.choleskyWhiten hS
  else 1

/-- Matrix-only ZCA-cor whitening map `Σ ↦ W^{ZCA-cor}(Σ)` on `n × n` covariance matrices. -/
def matZcaCorrOfCov (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.zcaCorrWhiten S

/-- Measure-based Cholesky whitening matrix on `discreteProb w x` matches `matCholeskyOfCov`. -/
theorem choleskyWhitenMat_discreteProb_eq {N n : ℕ} (w : Convexity.StdSimplex ℝ (Fin N))
    (x : Fin N → EuclidVec n) :
    choleskyWhitenMat (discreteProb w x) = matCholeskyOfCov n (discreteCov w x) := by
  have hmem := memLp_two_discreteProb w x
  have hcov : TauCeti.covMatrix (discreteProb w x : Measure (EuclidVec n)) = discreteCov w x :=
    covMatrix_discreteProb_eq_discreteCov w x
  by_cases hn : n = 0
  · subst hn; exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn⟩
    by_cases hpd : (discreteCov w x).PosDef
    · have hpd' : HasPosDefCov (discreteProb w x) := ⟨hmem, hcov ▸ hpd⟩
      rw [choleskyWhitenMat_eq_choleskyWhiten hpd', matCholeskyOfCov]
      dsimp only
      simp only [hn, ↓reduceDIte, hpd]
      congr 1
    · have hpd' : ¬ HasPosDefCov (discreteProb w x) := fun h ↦ hpd (hcov ▸ h.2)
      rw [choleskyWhitenMat_eq_one_of_not hpd', matCholeskyOfCov]
      dsimp only
      simp [hn, hpd]

/-- Measure-based ZCA-cor whitening matrix on `discreteProb w x` matches `matZcaCorrOfCov`. -/
theorem zcaCorrWhitenMat_discreteProb_eq {N n : ℕ} (w : Convexity.StdSimplex ℝ (Fin N))
    (x : Fin N → EuclidVec n) :
    zcaCorrWhitenMat (discreteProb w x) = matZcaCorrOfCov n (discreteCov w x) := by
  rw [zcaCorrWhitenMat_def, matZcaCorrOfCov, covMatrix_discreteProb_eq_discreteCov]

end DiscreteDistributions

/-! ### Section 2: Elementary Real Arithmetic Expressions and Multi-Stage Circuits -/

section Circuits

/-- First-order elementary real arithmetic expression over `k` input registers. -/
inductive RealExpr (k : ℕ) : Type
  | var (i : Fin k) : RealExpr k
  | const (c : ℝ) : RealExpr k
  | neg (e : RealExpr k) : RealExpr k
  | abs (e : RealExpr k) : RealExpr k
  | sqrt (e : RealExpr k) : RealExpr k
  | rpow (α : ℝ) (e : RealExpr k) : RealExpr k
  | max0 (e : RealExpr k) : RealExpr k
  | add (e₁ e₂ : RealExpr k) : RealExpr k
  | sub (e₁ e₂ : RealExpr k) : RealExpr k
  | mul (e₁ e₂ : RealExpr k) : RealExpr k
  | div (e₁ e₂ : RealExpr k) : RealExpr k

/-- Deterministic real evaluation of a `RealExpr`. -/
def RealExpr.eval {k : ℕ} : RealExpr k → (Fin k → ℝ) → ℝ
  | .var i, env => env i
  | .const c, _ => c
  | .neg e, env => -(e.eval env)
  | .abs e, env => |e.eval env|
  | .sqrt e, env => Real.sqrt (e.eval env)
  | .rpow α e, env => (e.eval env) ^ α
  | .max0 e, env => max 0 (e.eval env)
  | .add e₁ e₂, env => e₁.eval env + e₂.eval env
  | .sub e₁ e₂, env => e₁.eval env - e₂.eval env
  | .mul e₁ e₂, env => e₁.eval env * e₂.eval env
  | .div e₁ e₂, env => e₁.eval env / e₂.eval env

/-- Exact elementary arithmetic operation count of a `RealExpr`. -/
def RealExpr.ops {k : ℕ} : RealExpr k → ℕ
  | .var _ => 0
  | .const _ => 0
  | .neg e => 1 + e.ops
  | .abs e => 1 + e.ops
  | .sqrt e => 1 + e.ops
  | .rpow _ e => 1 + e.ops
  | .max0 e => 1 + e.ops
  | .add e₁ e₂ => 1 + e₁.ops + e₂.ops
  | .sub e₁ e₂ => 1 + e₁.ops + e₂.ops
  | .mul e₁ e₂ => 1 + e₁.ops + e₂.ops
  | .div e₁ e₂ => 1 + e₁.ops + e₂.ops

/-- Evaluation of a variable register expression `RealExpr.var i`. -/
theorem RealExpr.eval_var {k : ℕ} (i : Fin k) (env : Fin k → ℝ) :
    (RealExpr.var i).eval env = env i := by rfl
/-- Evaluation of a constant expression `RealExpr.const c`. -/
theorem RealExpr.eval_const {k : ℕ} (c : ℝ) (env : Fin k → ℝ) :
    (RealExpr.const c).eval env = c := by rfl
/-- Evaluation of unary negation `RealExpr.neg e`. -/
theorem RealExpr.eval_neg {k : ℕ} (e : RealExpr k) (env : Fin k → ℝ) :
    (RealExpr.neg e).eval env = -(e.eval env) := by rfl
/-- Evaluation of absolute value `RealExpr.abs e`. -/
theorem RealExpr.eval_abs {k : ℕ} (e : RealExpr k) (env : Fin k → ℝ) :
    (RealExpr.abs e).eval env = |e.eval env| := by rfl
/-- Evaluation of square root `RealExpr.sqrt e`. -/
theorem RealExpr.eval_sqrt {k : ℕ} (e : RealExpr k) (env : Fin k → ℝ) :
    (RealExpr.sqrt e).eval env = Real.sqrt (e.eval env) := by rfl
/-- Evaluation of real power `RealExpr.rpow α e`. -/
theorem RealExpr.eval_rpow {k : ℕ} (α : ℝ) (e : RealExpr k) (env : Fin k → ℝ) :
    (RealExpr.rpow α e).eval env = (e.eval env) ^ α := by rfl
/-- Evaluation of positive-part truncation `RealExpr.max0 e`. -/
theorem RealExpr.eval_max0 {k : ℕ} (e : RealExpr k) (env : Fin k → ℝ) :
    (RealExpr.max0 e).eval env = max 0 (e.eval env) := by rfl
/-- Evaluation of addition `RealExpr.add e₁ e₂`. -/
theorem RealExpr.eval_add {k : ℕ} (e₁ e₂ : RealExpr k) (env : Fin k → ℝ) :
    (RealExpr.add e₁ e₂).eval env = e₁.eval env + e₂.eval env := by rfl
/-- Evaluation of subtraction `RealExpr.sub e₁ e₂`. -/
theorem RealExpr.eval_sub {k : ℕ} (e₁ e₂ : RealExpr k) (env : Fin k → ℝ) :
    (RealExpr.sub e₁ e₂).eval env = e₁.eval env - e₂.eval env := by rfl
/-- Evaluation of multiplication `RealExpr.mul e₁ e₂`. -/
theorem RealExpr.eval_mul {k : ℕ} (e₁ e₂ : RealExpr k) (env : Fin k → ℝ) :
    (RealExpr.mul e₁ e₂).eval env = e₁.eval env * e₂.eval env := by rfl
/-- Evaluation of division `RealExpr.div e₁ e₂`. -/
theorem RealExpr.eval_div {k : ℕ} (e₁ e₂ : RealExpr k) (env : Fin k → ℝ) :
    (RealExpr.div e₁ e₂).eval env = e₁.eval env / e₂.eval env := by rfl

/-- Operation count of a variable lookup `RealExpr.var i` is zero. -/
theorem RealExpr.ops_var {k : ℕ} (i : Fin k) : (RealExpr.var i).ops = 0 := by rfl
/-- Operation count of a constant `RealExpr.const c` is zero. -/
theorem RealExpr.ops_const {k : ℕ} (c : ℝ) : (RealExpr.const (k := k) c).ops = 0 := by rfl
/-- Operation count of unary negation `RealExpr.neg e`. -/
theorem RealExpr.ops_neg {k : ℕ} (e : RealExpr k) : (RealExpr.neg e).ops = 1 + e.ops := by rfl
/-- Operation count of absolute value `RealExpr.abs e`. -/
theorem RealExpr.ops_abs {k : ℕ} (e : RealExpr k) : (RealExpr.abs e).ops = 1 + e.ops := by rfl
/-- Operation count of square root `RealExpr.sqrt e`. -/
theorem RealExpr.ops_sqrt {k : ℕ} (e : RealExpr k) : (RealExpr.sqrt e).ops = 1 + e.ops := by rfl
/-- Operation count of real power `RealExpr.rpow α e`. -/
theorem RealExpr.ops_rpow {k : ℕ} (α : ℝ) (e : RealExpr k) :
    (RealExpr.rpow α e).ops = 1 + e.ops := by rfl
/-- Operation count of positive-part truncation `RealExpr.max0 e`. -/
theorem RealExpr.ops_max0 {k : ℕ} (e : RealExpr k) : (RealExpr.max0 e).ops = 1 + e.ops := by rfl
/-- Operation count of addition `RealExpr.add e₁ e₂`. -/
theorem RealExpr.ops_add {k : ℕ} (e₁ e₂ : RealExpr k) :
    (RealExpr.add e₁ e₂).ops = 1 + e₁.ops + e₂.ops := by rfl
/-- Operation count of subtraction `RealExpr.sub e₁ e₂`. -/
theorem RealExpr.ops_sub {k : ℕ} (e₁ e₂ : RealExpr k) :
    (RealExpr.sub e₁ e₂).ops = 1 + e₁.ops + e₂.ops := by rfl
/-- Operation count of multiplication `RealExpr.mul e₁ e₂`. -/
theorem RealExpr.ops_mul {k : ℕ} (e₁ e₂ : RealExpr k) :
    (RealExpr.mul e₁ e₂).ops = 1 + e₁.ops + e₂.ops := by rfl
/-- Operation count of division `RealExpr.div e₁ e₂`. -/
theorem RealExpr.ops_div {k : ℕ} (e₁ e₂ : RealExpr k) :
    (RealExpr.div e₁ e₂).ops = 1 + e₁.ops + e₂.ops := by rfl

/-- Sum of `m` `RealExpr` terms built recursively. -/
def RealExpr.sumFin {k : ℕ} : ∀ {m : ℕ}, (Fin m → RealExpr k) → RealExpr k
  | 0, _ => .const 0
  | _ + 1, f => .add (f 0) (sumFin fun i ↦ f i.succ)

/-- Evaluating `RealExpr.sumFin f` equals the finite sum of evaluations of `f`. -/
@[simp]
theorem RealExpr.eval_sumFin {k : ℕ} :
    ∀ {m : ℕ} (f : Fin m → RealExpr k) (env : Fin k → ℝ),
      (sumFin f).eval env = ∑ i : Fin m, (f i).eval env
  | 0, _, _ => by simp [sumFin, eval]
  | _ + 1, f, env => by
    simp only [sumFin, eval, Fin.sum_univ_succ, eval_sumFin]

/-- Operation count of `RealExpr.sumFin f` equals `m` additions plus summand counts. -/
theorem RealExpr.ops_sumFin {k : ℕ} :
    ∀ {m : ℕ} (f : Fin m → RealExpr k), (sumFin f).ops = m + ∑ i : Fin m, (f i).ops
  | 0, _ => by simp [sumFin, ops]
  | _ + 1, f => by
    simp only [sumFin, ops, Fin.sum_univ_succ, ops_sumFin]
    omega

/-- A parallel layer (stage) computing `m` outputs from `k` registers. -/
abbrev Stage (k m : ℕ) : Type := Fin m → RealExpr k

/-- Evaluate a stage on an input register array. -/
def Stage.eval {k m : ℕ} (s : Stage k m) (env : Fin k → ℝ) : Fin m → ℝ :=
  fun j ↦ (s j).eval env

/-- Coordinatewise evaluation of a circuit stage `Stage.eval s env j`. -/
@[simp]
theorem Stage.eval_apply {k m : ℕ} (s : Stage k m) (env : Fin k → ℝ) (j : Fin m) :
    s.eval env j = (s j).eval env := by
  rfl

/-- Total elementary operations executed by a stage. -/
def Stage.ops {k m : ℕ} (s : Stage k m) : ℕ :=
  ∑ j : Fin m, (s j).ops

/-- Definitional expansion of `Stage.ops` as the sum of output expression counts. -/
theorem Stage.ops_def {k m : ℕ} (s : Stage k m) : s.ops = ∑ j : Fin m, (s j).ops := by
  rfl

/-- Multi-stage straight-line arithmetic circuit mapping `k` inputs to `m` outputs without
recomputing shared intermediate stages. -/
inductive Circuit : ℕ → ℕ → Type
  | nil {k : ℕ} : Circuit k k
  | cons {k m r : ℕ} (s : Stage k m) (c : Circuit m r) : Circuit k r

/-- Evaluate a multi-stage circuit sequentially from left to right. -/
def Circuit.eval : ∀ {k m : ℕ}, Circuit k m → (Fin k → ℝ) → (Fin m → ℝ)
  | _, _, .nil, env => env
  | _, _, .cons s c, env => c.eval (s.eval env)

/-- Total elementary operations across all stages of a circuit. -/
def Circuit.ops : ∀ {k m : ℕ}, Circuit k m → ℕ
  | _, _, .nil => 0
  | _, _, .cons s c => s.ops + c.ops

/-- Sequential composition of two compatible multi-stage circuits. -/
def Circuit.comp : ∀ {k m r : ℕ}, Circuit k m → Circuit m r → Circuit k r
  | _, _, _, .nil, c₂ => c₂
  | _, _, _, .cons s c₁, c₂ => .cons s (c₁.comp c₂)

/-- Sequential circuit composition `Circuit.comp` evaluates by function composition. -/
@[simp]
theorem Circuit.eval_comp :
    ∀ {k m r : ℕ} (c₁ : Circuit k m) (c₂ : Circuit m r) (env : Fin k → ℝ),
      (c₁.comp c₂).eval env = c₂.eval (c₁.eval env)
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons s c₁, c₂, env => by simp only [comp, eval, eval_comp]

/-- Operation count of `Circuit.comp c₁ c₂` is the sum of operation counts. -/
@[simp]
theorem Circuit.ops_comp :
    ∀ {k m r : ℕ} (c₁ : Circuit k m) (c₂ : Circuit m r),
      (c₁.comp c₂).ops = c₁.ops + c₂.ops
  | _, _, _, .nil, _ => by simp [comp, ops]
  | _, _, _, .cons s c₁, c₂ => by
    simp only [comp, ops, ops_comp]
    omega

/-- Wrap a single `RealExpr k` into a one-output circuit. -/
def Circuit.ofExpr {k : ℕ} (e : RealExpr k) : Circuit k 1 :=
  .cons (fun _ ↦ e) .nil

/-- Evaluating `Circuit.ofExpr e` at register `0` equals `e.eval env`. -/
@[simp]
theorem Circuit.eval_ofExpr {k : ℕ} (e : RealExpr k) (env : Fin k → ℝ) :
    (Circuit.ofExpr e).eval env 0 = e.eval env := by
  rfl

/-- Operation count of `Circuit.ofExpr e` equals `e.ops`. -/
@[simp]
theorem Circuit.ops_ofExpr {k : ℕ} (e : RealExpr k) : (Circuit.ofExpr e).ops = e.ops := by
  simp [Circuit.ofExpr, Circuit.ops, Stage.ops]

end Circuits

/-! ### Section 3: Discrete Pair Encoding, Complexity Definition, and `O(N²)` Energy Distance -/

section DiscreteEnergyComplexity

/-- Structured index set for a pair of weighted `N`-point distributions in `ℝⁿ`. -/
abbrev DiscretePairIdx (N n : ℕ) : Type :=
  Fin N ⊕ Fin N ⊕ (Fin N × Fin n) ⊕ (Fin N × Fin n)

/-- Register dimension of `DiscretePairIdx N n`. -/
def discretePairInputDim (N n : ℕ) : ℕ :=
  N + (N + (N * n + N * n))

/-- Canonical equivalence between `DiscretePairIdx N n` and `Fin (discretePairInputDim N n)`. -/
def discretePairEquiv (N n : ℕ) :
    DiscretePairIdx N n ≃ Fin (discretePairInputDim N n) :=
  ((Equiv.refl (Fin N)).sumCongr
    ((Equiv.refl (Fin N)).sumCongr (finProdFinEquiv.sumCongr finProdFinEquiv) |>.trans
      (Equiv.sumCongr (Equiv.refl (Fin N)) finSumFinEquiv) |>.trans finSumFinEquiv)).trans
    finSumFinEquiv

/-- Register index for weight `w₁[i]`. -/
def idxW₁ {N n : ℕ} (i : Fin N) : Fin (discretePairInputDim N n) :=
  discretePairEquiv N n (Sum.inl i)

/-- Register index for weight `w₂[i]`. -/
def idxW₂ {N n : ℕ} (i : Fin N) : Fin (discretePairInputDim N n) :=
  discretePairEquiv N n (Sum.inr (Sum.inl i))

/-- Register index for coordinate `(x i) a`. -/
def idxX {N n : ℕ} (i : Fin N) (a : Fin n) : Fin (discretePairInputDim N n) :=
  discretePairEquiv N n (Sum.inr (Sum.inr (Sum.inl (i, a))))

/-- Register index for coordinate `(y i) a`. -/
def idxY {N n : ℕ} (i : Fin N) (a : Fin n) : Fin (discretePairInputDim N n) :=
  discretePairEquiv N n (Sum.inr (Sum.inr (Sum.inr (i, a))))

private def discretePairDecodeFun {N n : ℕ} (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N))
    (x y : Fin N → EuclidVec n) : DiscretePairIdx N n → ℝ
  | Sum.inl i => w₁.weights i
  | Sum.inr (Sum.inl i) => w₂.weights i
  | Sum.inr (Sum.inr (Sum.inl (i, a))) => x i a
  | Sum.inr (Sum.inr (Sum.inr (i, a))) => y i a

/-- Flatten two `N`-point weighted discrete distributions in `ℝⁿ` into an input register array. -/
def discretePairEncode {N n : ℕ} (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N))
    (x y : Fin N → EuclidVec n) : Fin (discretePairInputDim N n) → ℝ :=
  discretePairDecodeFun w₁ w₂ x y ∘ (discretePairEquiv N n).symm

/-- Reading `discretePairEncode` at `idxW₁ i` returns the first weight `w₁.weights i`. -/
@[simp]
theorem discretePairEncode_idxW₁ {N n : ℕ} (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N))
    (x y : Fin N → EuclidVec n) (i : Fin N) :
    discretePairEncode w₁ w₂ x y (idxW₁ i) = w₁.weights i := by
  simp [discretePairEncode, idxW₁, discretePairDecodeFun]

/-- Reading `discretePairEncode` at `idxW₂ i` returns the second weight `w₂.weights i`. -/
@[simp]
theorem discretePairEncode_idxW₂ {N n : ℕ} (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N))
    (x y : Fin N → EuclidVec n) (i : Fin N) :
    discretePairEncode w₁ w₂ x y (idxW₂ i) = w₂.weights i := by
  simp [discretePairEncode, idxW₂, discretePairDecodeFun]

/-- Reading `discretePairEncode` at `idxX i a` returns the coordinate `x i a`. -/
@[simp]
theorem discretePairEncode_idxX {N n : ℕ} (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N))
    (x y : Fin N → EuclidVec n) (i : Fin N) (a : Fin n) :
    discretePairEncode w₁ w₂ x y (idxX i a) = x i a := by
  simp [discretePairEncode, idxX, discretePairDecodeFun]

/-- Reading `discretePairEncode` at `idxY i a` returns the coordinate `y i a`. -/
@[simp]
theorem discretePairEncode_idxY {N n : ℕ} (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N))
    (x y : Fin N → EuclidVec n) (i : Fin N) (a : Fin n) :
    discretePairEncode w₁ w₂ x y (idxY i a) = y i a := by
  simp [discretePairEncode, idxY, discretePairDecodeFun]

/-- Section 5 Definition (Complexity, `L1504–1506`): a divergence `D : ProbDiv n` is
`O(N^p)`-complex if there exists a family of elementary arithmetic circuits `prog N` (independent
of the specific input distributions) computing `D (discreteProb w₁ x) (discreteProb w₂ y)` in
at most `C * N ^ p` operations for all `N ≥ 1`. -/
def IsDivPolyComplex (n : ℕ) (p : ℝ) (D : ProbDiv n) : Prop :=
  ∃ prog : ∀ N : ℕ, Circuit (discretePairInputDim N n) 1,
    (∀ (N : ℕ) (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n),
      (prog N).eval (discretePairEncode w₁ w₂ x y) 0 = D (discreteProb w₁ x) (discreteProb w₂ y)) ∧
    HasPolyComplexity p (fun N ↦ ((prog N).ops : ℝ))

/-- Monotonicity of polynomial circuit complexity `IsDivPolyComplex` in exponent `p`. -/
theorem IsDivPolyComplex.mono {n : ℕ} {p q : ℝ} {D : ProbDiv n} (hpq : p ≤ q)
    (hD : IsDivPolyComplex n p D) : IsDivPolyComplex n q D := by
  rcases hD with ⟨prog, heval, hcomp⟩
  exact ⟨prog, heval, hcomp.mono hpq⟩

private def pairNormSqExpr {k N n : ℕ} (u v : Fin N → Fin n → Fin k) (i j : Fin N) :
    RealExpr k :=
  RealExpr.sumFin fun a : Fin n ↦
    .mul (.sub (.var (u i a)) (.var (v j a))) (.sub (.var (u i a)) (.var (v j a)))

private lemma eval_pairNormSqExpr {k N n : ℕ} (u v : Fin N → Fin n → Fin k)
    (env : Fin k → ℝ) (ux vx : Fin N → EuclidVec n)
    (hu : ∀ i a, env (u i a) = ux i a) (hv : ∀ j a, env (v j a) = vx j a) (i j : Fin N) :
    (pairNormSqExpr u v i j).eval env = ‖ux i - vx j‖ ^ 2 := by
  simp only [pairNormSqExpr, RealExpr.eval_sumFin, RealExpr.eval, hu, hv, EuclideanSpace.norm_sq_eq,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma ops_pairNormSqExpr {k N n : ℕ} (u v : Fin N → Fin n → Fin k) (i j : Fin N) :
    (pairNormSqExpr u v i j).ops = 4 * n := by
  simp only [pairNormSqExpr, RealExpr.ops_sumFin, RealExpr.ops, add_zero, Finset.sum_const,
    Finset.card_fin, smul_eq_mul]
  ring

private def pairNormRpowExpr {k N n : ℕ} (α : ℝ) (u v : Fin N → Fin n → Fin k) (i j : Fin N) :
    RealExpr k :=
  .rpow α (.sqrt (pairNormSqExpr u v i j))

private lemma eval_pairNormRpowExpr {k N n : ℕ} (α : ℝ) (u v : Fin N → Fin n → Fin k)
    (env : Fin k → ℝ) (ux vx : Fin N → EuclidVec n)
    (hu : ∀ i a, env (u i a) = ux i a) (hv : ∀ j a, env (v j a) = vx j a) (i j : Fin N) :
    (pairNormRpowExpr α u v i j).eval env = ‖ux i - vx j‖ ^ α := by
  simp [pairNormRpowExpr, RealExpr.eval, eval_pairNormSqExpr u v env ux vx hu hv,
    Real.sqrt_sq (norm_nonneg _)]

private lemma ops_pairNormRpowExpr {k N n : ℕ} (α : ℝ) (u v : Fin N → Fin n → Fin k)
    (i j : Fin N) : (pairNormRpowExpr α u v i j).ops = 4 * n + 2 := by
  simp only [pairNormRpowExpr, RealExpr.ops, ops_pairNormSqExpr]
  omega

private def discreteEnergyCrossExpr {k N n : ℕ} (α : ℝ) (wu wv : Fin N → Fin k)
    (u v : Fin N → Fin n → Fin k) : RealExpr k :=
  RealExpr.sumFin fun i : Fin N ↦
    RealExpr.sumFin fun j : Fin N ↦
      .mul (.mul (.var (wu i)) (.var (wv j))) (pairNormRpowExpr α u v i j)

private lemma eval_discreteEnergyCrossExpr {k N n : ℕ} (α : ℝ) (hα : 0 < α)
    (wu wv : Fin N → Fin k) (u v : Fin N → Fin n → Fin k) (env : Fin k → ℝ)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (ux vx : Fin N → EuclidVec n)
    (hw₁ : ∀ i, env (wu i) = w₁.weights i) (hw₂ : ∀ j, env (wv j) = w₂.weights j)
    (hu : ∀ i a, env (u i a) = ux i a) (hv : ∀ j a, env (v j a) = vx j a) :
    (discreteEnergyCrossExpr α wu wv u v).eval env =
      energyCrossIntegral α (discreteProb w₁ ux) (discreteProb w₂ vx) := by
  rw [energyCrossIntegral_discreteProb α hα]
  simp only [discreteEnergyCrossExpr, RealExpr.eval_sumFin, RealExpr.eval, hw₁, hw₂,
    eval_pairNormRpowExpr α u v env ux vx hu hv]

private lemma ops_discreteEnergyCrossExpr {k N n : ℕ} (α : ℝ)
    (wu wv : Fin N → Fin k) (u v : Fin N → Fin n → Fin k) :
    (discreteEnergyCrossExpr α wu wv u v).ops = N + N * N * (4 * n + 5) := by
  simp only [discreteEnergyCrossExpr, RealExpr.ops_sumFin, RealExpr.ops, ops_pairNormRpowExpr,
    add_zero, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

private def rawEnergyQuadExpr (α : ℝ) (N n : ℕ) :
    RealExpr (discretePairInputDim N n) :=
  .mul (.const (energySign α))
    (.sub
      (.sub
        (.mul (.const 2) (discreteEnergyCrossExpr α idxW₁ idxW₂ idxX idxY))
        (discreteEnergyCrossExpr α idxW₁ idxW₁ idxX idxX))
      (discreteEnergyCrossExpr α idxW₂ idxW₂ idxY idxY))

/-- Explicit quadratic-time arithmetic circuit evaluating `rawEnergyQuadForm α` on any pair of
`N`-point weighted discrete distributions in `ℝⁿ`. -/
def rawEnergyQuadCircuit (α : ℝ) (N n : ℕ) : Circuit (discretePairInputDim N n) 1 :=
  Circuit.ofExpr (rawEnergyQuadExpr α N n)

/-- Explicit quadratic-time arithmetic circuit evaluating `energySq α` on `discreteProb` pairs. -/
def energySqCircuit (α : ℝ) (N n : ℕ) : Circuit (discretePairInputDim N n) 1 :=
  Circuit.ofExpr (.max0 (rawEnergyQuadExpr α N n))

/-- Explicit quadratic-time arithmetic circuit evaluating `energyDiv α` on `discreteProb` pairs. -/
def energyDivCircuit (α : ℝ) (N n : ℕ) : Circuit (discretePairInputDim N n) 1 :=
  Circuit.ofExpr (.sqrt (.max0 (rawEnergyQuadExpr α N n)))

/-- Correctness of `rawEnergyQuadCircuit α N n` for `rawEnergyQuadForm α`. -/
theorem rawEnergyQuadCircuit_eval {N n : ℕ} (α : ℝ) (hα : 0 < α)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n) :
    (rawEnergyQuadCircuit α N n).eval (discretePairEncode w₁ w₂ x y) 0 =
      rawEnergyQuadForm α (discreteProb w₁ x) (discreteProb w₂ y) := by
  simp only [rawEnergyQuadCircuit, Circuit.eval_ofExpr, rawEnergyQuadExpr, RealExpr.eval,
    rawEnergyQuadForm_def]
  rw [eval_discreteEnergyCrossExpr α hα idxW₁ idxW₂ idxX idxY _ w₁ w₂ x y
      (fun _ ↦ discretePairEncode_idxW₁ _ _ _ _ _)
      (fun _ ↦ discretePairEncode_idxW₂ _ _ _ _ _)
      (fun _ _ ↦ discretePairEncode_idxX _ _ _ _ _ _)
      (fun _ _ ↦ discretePairEncode_idxY _ _ _ _ _ _),
    eval_discreteEnergyCrossExpr α hα idxW₁ idxW₁ idxX idxX _ w₁ w₁ x x
      (fun _ ↦ discretePairEncode_idxW₁ _ _ _ _ _)
      (fun _ ↦ discretePairEncode_idxW₁ _ _ _ _ _)
      (fun _ _ ↦ discretePairEncode_idxX _ _ _ _ _ _)
      (fun _ _ ↦ discretePairEncode_idxX _ _ _ _ _ _),
    eval_discreteEnergyCrossExpr α hα idxW₂ idxW₂ idxY idxY _ w₂ w₂ y y
      (fun _ ↦ discretePairEncode_idxW₂ _ _ _ _ _)
      (fun _ ↦ discretePairEncode_idxW₂ _ _ _ _ _)
      (fun _ _ ↦ discretePairEncode_idxY _ _ _ _ _ _)
      (fun _ _ ↦ discretePairEncode_idxY _ _ _ _ _ _)]

/-- Correctness of `energySqCircuit α N n` for `energySq α`. -/
theorem energySqCircuit_eval {N n : ℕ} (α : ℝ) (hα : 0 < α)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n) :
    (energySqCircuit α N n).eval (discretePairEncode w₁ w₂ x y) 0 =
      energySq α (discreteProb w₁ x) (discreteProb w₂ y) := by
  rw [energySq_def, max_comm, energySqCircuit, Circuit.eval_ofExpr, RealExpr.eval]
  exact congrArg (max 0) (rawEnergyQuadCircuit_eval α hα w₁ w₂ x y)

/-- Correctness of `energyDivCircuit α N n` for `energyDiv α`. -/
theorem energyDivCircuit_eval {N n : ℕ} (α : ℝ) (hα : 0 < α)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n) :
    (energyDivCircuit α N n).eval (discretePairEncode w₁ w₂ x y) 0 =
      energyDiv α (discreteProb w₁ x) (discreteProb w₂ y) := by
  rw [energyDiv_def, energyDivCircuit, Circuit.eval_ofExpr, RealExpr.eval]
  exact congrArg Real.sqrt (energySqCircuit_eval α hα w₁ w₂ x y)

/-- Exact `O(N²)` operation count of `rawEnergyQuadCircuit α N n`. -/
theorem rawEnergyQuadCircuit_ops (α : ℝ) (N n : ℕ) :
    (rawEnergyQuadCircuit α N n).ops = 4 + 3 * N + 3 * (4 * n + 5) * N * N := by
  simp only [rawEnergyQuadCircuit, Circuit.ops_ofExpr, rawEnergyQuadExpr, RealExpr.ops,
    ops_discreteEnergyCrossExpr]
  ring

/-- Exact `O(N²)` operation count of `energySqCircuit α N n`. -/
theorem energySqCircuit_ops (α : ℝ) (N n : ℕ) :
    (energySqCircuit α N n).ops = 5 + 3 * N + 3 * (4 * n + 5) * N * N := by
  simp only [energySqCircuit, Circuit.ops_ofExpr, RealExpr.ops]
  have h := rawEnergyQuadCircuit_ops α N n
  simp only [rawEnergyQuadCircuit, Circuit.ops_ofExpr] at h
  omega

/-- Exact `O(N²)` operation count of `energyDivCircuit α N n`. -/
theorem energyDivCircuit_ops (α : ℝ) (N n : ℕ) :
    (energyDivCircuit α N n).ops = 6 + 3 * N + 3 * (4 * n + 5) * N * N := by
  simp only [energyDivCircuit, Circuit.ops_ofExpr, RealExpr.ops]
  have h := rawEnergyQuadCircuit_ops α N n
  simp only [rawEnergyQuadCircuit, Circuit.ops_ofExpr] at h
  omega

private lemma hasPolyComplexity_two_quad_bound (a b c : ℕ) :
    HasPolyComplexity 2 (fun N : ℕ ↦ ((a + b * N + c * N * N : ℕ) : ℝ)) := by
  refine ⟨(a + b + c : ℝ), by positivity, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h1_sq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  rw [Real.rpow_two]
  push_cast
  nlinarith [show (0 : ℝ) ≤ a by positivity, show (0 : ℝ) ≤ b by positivity,
    show (0 : ℝ) ≤ c by positivity]

/-- Section 7.1.3 (`L2310–2312`): `rawEnergyQuadForm α` is `O(N²)`-complex for `α > 0`. -/
theorem isDivPolyComplex_rawEnergyQuadForm (n : ℕ) (α : ℝ) (hα : 0 < α) :
    IsDivPolyComplex n 2 (rawEnergyQuadForm α) :=
  ⟨fun N ↦ rawEnergyQuadCircuit α N n, fun _ ↦ rawEnergyQuadCircuit_eval α hα, by
    simpa only [rawEnergyQuadCircuit_ops] using
      hasPolyComplexity_two_quad_bound 4 3 (3 * (4 * n + 5))⟩

/-- Section 7.1.3 (`L2310–2312`): `energySq α` is `O(N²)`-complex for `α > 0`. -/
theorem isDivPolyComplex_energySq (n : ℕ) (α : ℝ) (hα : 0 < α) :
    IsDivPolyComplex n 2 (energySq α) :=
  ⟨fun N ↦ energySqCircuit α N n, fun _ ↦ energySqCircuit_eval α hα, by
    simpa only [energySqCircuit_ops] using
      hasPolyComplexity_two_quad_bound 5 3 (3 * (4 * n + 5))⟩

/-- Section 7.1.3 (`L2310–2312`): `energyDiv α` is `O(N²)`-complex for `α > 0`. -/
theorem isDivPolyComplex_energyDiv (n : ℕ) (α : ℝ) (hα : 0 < α) :
    IsDivPolyComplex n 2 (energyDiv α) :=
  ⟨fun N ↦ energyDivCircuit α N n, fun _ ↦ energyDivCircuit_eval α hα, by
    simpa only [energyDivCircuit_ops] using
      hasPolyComplexity_two_quad_bound 6 3 (3 * (4 * n + 5))⟩

end DiscreteEnergyComplexity

/-! ### Section 4: Staged Covariance, Whitening Application, and Complexity Preservation -/

section WhiteningComplexity

/-- Index type augmenting `DiscretePairIdx N n` with mean vectors `(m₁, m₂)`. -/
abbrev WithMeansIdx (N n : ℕ) : Type :=
  Fin n ⊕ Fin n ⊕ DiscretePairIdx N n

/-- Register dimension for `WithMeansIdx N n`. -/
def withMeansDim (N n : ℕ) : ℕ :=
  n + (n + discretePairInputDim N n)

/-- Canonical equivalence between `WithMeansIdx N n` and `Fin (withMeansDim N n)`. -/
def withMeansEquiv (N n : ℕ) : WithMeansIdx N n ≃ Fin (withMeansDim N n) :=
  ((Equiv.refl (Fin n)).sumCongr
    ((Equiv.refl (Fin n)).sumCongr (discretePairEquiv N n) |>.trans finSumFinEquiv)).trans
    finSumFinEquiv

/-- Index type carrying two `n × n` matrices `(M₁, M₂)` alongside `(w₁, x, w₂, y)`. -/
abbrev WithMatsIdx (N n : ℕ) : Type :=
  (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ DiscretePairIdx N n

/-- Register dimension for `WithMatsIdx N n`. -/
def withMatsDim (N n : ℕ) : ℕ :=
  n * n + (n * n + discretePairInputDim N n)

/-- Canonical equivalence between `WithMatsIdx N n` and `Fin (withMatsDim N n)`. -/
def withMatsEquiv (N n : ℕ) : WithMatsIdx N n ≃ Fin (withMatsDim N n) :=
  ((Equiv.refl (Fin n × Fin n)).sumCongr
    ((Equiv.refl (Fin n × Fin n)).sumCongr (discretePairEquiv N n) |>.trans
      (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin (discretePairInputDim N n)))) |>.trans
      finSumFinEquiv)).trans
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)

private def withMeansDecodeFun {N n : ℕ} (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N))
    (x y : Fin N → EuclidVec n) : WithMeansIdx N n → ℝ
  | Sum.inl a => discreteMean w₁ x a
  | Sum.inr (Sum.inl a) => discreteMean w₂ y a
  | Sum.inr (Sum.inr r) => discretePairDecodeFun w₁ w₂ x y r

/-- Encode empirical means alongside a discrete measure pair into `Fin (withMeansDim N n) → ℝ`. -/
def withMeansEncode {N n : ℕ} (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N))
    (x y : Fin N → EuclidVec n) : Fin (withMeansDim N n) → ℝ :=
  withMeansDecodeFun w₁ w₂ x y ∘ (withMeansEquiv N n).symm

private def withMatsDecodeFun {N n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n) :
    WithMatsIdx N n → ℝ
  | Sum.inl p => M₁ p.1 p.2
  | Sum.inr (Sum.inl p) => M₂ p.1 p.2
  | Sum.inr (Sum.inr r) => discretePairDecodeFun w₁ w₂ x y r

/-- Encode two `n × n` matrices `(M₁, M₂)` together with a discrete measure pair. -/
def withMatsEncode {N n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n) :
    Fin (withMatsDim N n) → ℝ :=
  withMatsDecodeFun M₁ M₂ w₁ w₂ x y ∘ (withMatsEquiv N n).symm

/-- Reading `withMatsEncode` at the first matrix block returns `M₁ a b`. -/
@[simp]
theorem withMatsEncode_mat₁ {N n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n) (a b : Fin n) :
    withMatsEncode M₁ M₂ w₁ w₂ x y (withMatsEquiv N n (Sum.inl (a, b))) = M₁ a b := by
  simp [withMatsEncode, withMatsDecodeFun]

/-- Reading `withMatsEncode` at the second matrix block returns `M₂ a b`. -/
@[simp]
theorem withMatsEncode_mat₂ {N n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n) (a b : Fin n) :
    withMatsEncode M₁ M₂ w₁ w₂ x y (withMatsEquiv N n (Sum.inr (Sum.inl (a, b)))) = M₂ a b := by
  simp [withMatsEncode, withMatsDecodeFun]

/-- Reading `withMatsEncode` at the pair block returns `discretePairEncode` at `r`. -/
@[simp]
theorem withMatsEncode_pair {N n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n)
    (r : DiscretePairIdx N n) :
    withMatsEncode M₁ M₂ w₁ w₂ x y (withMatsEquiv N n (Sum.inr (Sum.inr r))) =
      discretePairEncode w₁ w₂ x y (discretePairEquiv N n r) := by
  simp [withMatsEncode, withMatsDecodeFun, discretePairEncode]

private def meanStage (N n : ℕ) : Stage (discretePairInputDim N n) (withMeansDim N n) :=
  fun j ↦
    match (withMeansEquiv N n).symm j with
    | Sum.inl a => RealExpr.sumFin fun i : Fin N ↦ .mul (.var (idxW₁ i)) (.var (idxX i a))
    | Sum.inr (Sum.inl a) =>
        RealExpr.sumFin fun i : Fin N ↦ .mul (.var (idxW₂ i)) (.var (idxY i a))
    | Sum.inr (Sum.inr r) => .var (discretePairEquiv N n r)

private lemma meanStage_eval {N n : ℕ} (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N))
    (x y : Fin N → EuclidVec n) :
    (meanStage N n).eval (discretePairEncode w₁ w₂ x y) = withMeansEncode w₁ w₂ x y := by
  ext j
  rw [Stage.eval_apply, withMeansEncode, Function.comp_apply, meanStage]
  cases h : (withMeansEquiv N n).symm j with
  | inl a =>
    simp [withMeansDecodeFun, RealExpr.eval, discreteMean_apply]
  | inr rs =>
    cases rs with
    | inl a => simp [withMeansDecodeFun, RealExpr.eval, discreteMean_apply]
    | inr r => simp [withMeansDecodeFun, RealExpr.eval, discretePairEncode]

private lemma meanStage_ops (N n : ℕ) : (meanStage N n).ops = 4 * n * N := by
  rw [Stage.ops_def, ← Fintype.sum_equiv (withMeansEquiv N n) _ (fun j ↦ (meanStage N n j).ops)
    fun _ ↦ rfl]
  simp only [meanStage, Equiv.symm_apply_apply, Fintype.sum_sum_type, RealExpr.ops_sumFin,
    RealExpr.ops, Finset.sum_const, Finset.card_fin, smul_eq_mul, add_zero]
  ring

private def covStage (N n : ℕ) : Stage (withMeansDim N n) (withMatsDim N n) :=
  fun j ↦
    match (withMatsEquiv N n).symm j with
    | Sum.inl p =>
      let m₁a : RealExpr (withMeansDim N n) := .var (withMeansEquiv N n (Sum.inl p.1))
      let m₁b : RealExpr (withMeansDim N n) := .var (withMeansEquiv N n (Sum.inl p.2))
      RealExpr.sumFin fun i : Fin N ↦
        let wi : RealExpr (withMeansDim N n) :=
          .var (withMeansEquiv N n (Sum.inr (Sum.inr (Sum.inl i))))
        let xia : RealExpr (withMeansDim N n) :=
          .var (withMeansEquiv N n (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, p.1)))))))
        let xib : RealExpr (withMeansDim N n) :=
          .var (withMeansEquiv N n (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, p.2)))))))
        .mul wi (.mul (.sub xia m₁a) (.sub xib m₁b))
    | Sum.inr (Sum.inl p) =>
      let m₂a : RealExpr (withMeansDim N n) := .var (withMeansEquiv N n (Sum.inr (Sum.inl p.1)))
      let m₂b : RealExpr (withMeansDim N n) := .var (withMeansEquiv N n (Sum.inr (Sum.inl p.2)))
      RealExpr.sumFin fun i : Fin N ↦
        let wi : RealExpr (withMeansDim N n) :=
          .var (withMeansEquiv N n (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
        let yia : RealExpr (withMeansDim N n) :=
          .var (withMeansEquiv N n (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, p.1)))))))
        let yib : RealExpr (withMeansDim N n) :=
          .var (withMeansEquiv N n (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, p.2)))))))
        .mul wi (.mul (.sub yia m₂a) (.sub yib m₂b))
    | Sum.inr (Sum.inr r) => .var (withMeansEquiv N n (Sum.inr (Sum.inr r)))

private lemma covStage_eval {N n : ℕ} (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N))
    (x y : Fin N → EuclidVec n) :
    (covStage N n).eval (withMeansEncode w₁ w₂ x y) =
      withMatsEncode (discreteCov w₁ x) (discreteCov w₂ y) w₁ w₂ x y := by
  ext j
  rw [Stage.eval_apply, withMatsEncode, Function.comp_apply, covStage]
  cases h : (withMatsEquiv N n).symm j with
  | inl p =>
    simp [withMeansEncode, withMeansDecodeFun, withMatsDecodeFun, RealExpr.eval,
      discretePairDecodeFun, discreteCov_apply]
  | inr rs =>
    cases rs with
    | inl p =>
      simp [withMeansEncode, withMeansDecodeFun, withMatsDecodeFun, RealExpr.eval,
        discretePairDecodeFun, discreteCov_apply]
    | inr r => simp [withMeansEncode, withMeansDecodeFun, withMatsDecodeFun, RealExpr.eval]

private lemma covStage_ops (N n : ℕ) : (covStage N n).ops = 10 * (n * n) * N := by
  rw [Stage.ops_def, ← Fintype.sum_equiv (withMatsEquiv N n) _ (fun j ↦ (covStage N n j).ops)
    fun _ ↦ rfl]
  simp only [covStage, Equiv.symm_apply_apply, Fintype.sum_sum_type, RealExpr.ops_sumFin,
    RealExpr.ops, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul, mul_zero, add_zero]
  ring

/-- Two-stage arithmetic circuit computing `(discreteCov w₁ x, discreteCov w₂ y, w₁, x, w₂, y)`
from `(w₁, x, w₂, y)` in `O(N)` (`(4n + 10n²) N`) scalar operations. -/
def covPairCircuit (N n : ℕ) : Circuit (discretePairInputDim N n) (withMatsDim N n) :=
  .cons (meanStage N n) (.cons (covStage N n) .nil)

/-- Correctness of `covPairCircuit N n` for encoding empirical covariance matrices. -/
theorem covPairCircuit_eval {N n : ℕ} (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N))
    (x y : Fin N → EuclidVec n) :
    (covPairCircuit N n).eval (discretePairEncode w₁ w₂ x y) =
      withMatsEncode (discreteCov w₁ x) (discreteCov w₂ y) w₁ w₂ x y := by
  simp [covPairCircuit, Circuit.eval, meanStage_eval, covStage_eval]

/-- Exact `O(N)` operation count `(4n + 10n²) N` of `covPairCircuit N n`. -/
theorem covPairCircuit_ops (N n : ℕ) :
    (covPairCircuit N n).ops = (4 * n + 10 * (n * n)) * N := by
  simp only [covPairCircuit, Circuit.ops, meanStage_ops, covStage_ops]
  ring

private def applyWhitenStage (N n : ℕ) : Stage (withMatsDim N n) (discretePairInputDim N n) :=
  fun j ↦
    match (discretePairEquiv N n).symm j with
    | Sum.inl i => .var (withMatsEquiv N n (Sum.inr (Sum.inr (Sum.inl i))))
    | Sum.inr (Sum.inl i) => .var (withMatsEquiv N n (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    | Sum.inr (Sum.inr (Sum.inl (i, a))) =>
      RealExpr.sumFin fun b : Fin n ↦
        .mul
          (.var (withMatsEquiv N n (Sum.inl (a, b))))
          (.var (withMatsEquiv N n (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, b))))))))
    | Sum.inr (Sum.inr (Sum.inr (i, a))) =>
      RealExpr.sumFin fun b : Fin n ↦
        .mul
          (.var (withMatsEquiv N n (Sum.inr (Sum.inl (a, b)))))
          (.var (withMatsEquiv N n (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, b))))))))

/-- Single-stage arithmetic circuit transforming both support point sets by `(W₁, W₂)` in
`O(N)` (`4n² N`) scalar operations. -/
def applyWhitenCircuit (N n : ℕ) : Circuit (withMatsDim N n) (discretePairInputDim N n) :=
  .cons (applyWhitenStage N n) .nil

/-- Correctness of `applyWhitenCircuit N n` for applying `(W₁, W₂)` to point pairs. -/
theorem applyWhitenCircuit_eval {N n : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n) :
    (applyWhitenCircuit N n).eval (withMatsEncode W₁ W₂ w₁ w₂ x y) =
      discretePairEncode w₁ w₂
        (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) W₁ (x i))
        (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) W₂ (y i)) := by
  ext j
  simp only [applyWhitenCircuit, Circuit.eval, Stage.eval_apply, applyWhitenStage,
    discretePairEncode, Function.comp_apply]
  cases h : (discretePairEquiv N n).symm j with
  | inl i => simp [discretePairDecodeFun, withMatsEncode, withMatsDecodeFun, RealExpr.eval]
  | inr rs =>
    cases rs with
    | inl i => simp [discretePairDecodeFun, withMatsEncode, withMatsDecodeFun, RealExpr.eval]
    | inr ps =>
      cases ps with
      | inl p =>
        simp [discretePairDecodeFun, withMatsEncode, withMatsDecodeFun, RealExpr.eval,
          Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      | inr p =>
        simp [discretePairDecodeFun, withMatsEncode, withMatsDecodeFun, RealExpr.eval,
          Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Exact `O(N)` operation count `4n² N` of `applyWhitenCircuit N n`. -/
theorem applyWhitenCircuit_ops (N n : ℕ) : (applyWhitenCircuit N n).ops = 4 * (n * n) * N := by
  simp only [applyWhitenCircuit, Circuit.ops, add_zero, Stage.ops_def]
  rw [← Fintype.sum_equiv (discretePairEquiv N n) _ (fun j ↦ (applyWhitenStage N n j).ops)
    fun _ ↦ rfl]
  simp only [applyWhitenStage, Equiv.symm_apply_apply, Fintype.sum_sum_type, RealExpr.ops,
    Finset.sum_const_zero, add_zero, zero_add, RealExpr.ops_sumFin, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

/-- Closed primitive tag for the paper's two matrix-whitening procedures (`§8.2.3`). -/
inductive WhitenKind : Type
  | cholesky : WhitenKind
  | zcaCorr : WhitenKind

/-- Whitening process associated to a `WhitenKind` tag. -/
def WhitenKind.proc : WhitenKind → (n : ℕ) → WhiteningProc n
  | .cholesky, n => choleskyWhitenProc n
  | .zcaCorr, n => zcaCorrWhitenProc n

/-- Exact `n × n` covariance-to-whitening matrix map associated to `WhitenKind`. -/
def WhitenKind.matOp : WhitenKind → (n : ℕ) →
    Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ
  | .cholesky, n => matCholeskyOfCov n
  | .zcaCorr, n => matZcaCorrOfCov n

/-- Dimension-only `O(n³)` arithmetic operation count for `n × n` matrix whitening
(strictly positive for `n ≥ 1` and independent of sample size `N`). -/
def WhitenKind.matOps : WhitenKind → ℕ → ℕ
  | .cholesky, n => 2 * n ^ 3 + n ^ 2 + n
  | .zcaCorr, n => 4 * n ^ 3 + 3 * n ^ 2 + 2 * n

private lemma WhitenKind.matOp_discreteProb (k : WhitenKind) {N n : ℕ}
    (w : Convexity.StdSimplex ℝ (Fin N)) (x : Fin N → EuclidVec n) :
    k.proc n (discreteProb w x) =
      probLinearMap (k.matOp n (discreteCov w x)) (discreteProb w x) := by
  cases k with
  | cholesky =>
    rw [WhitenKind.proc, choleskyWhitenProc_apply, WhitenKind.matOp,
      choleskyWhitenMat_discreteProb_eq]
  | zcaCorr =>
    rw [WhitenKind.proc, zcaCorrWhitenProc_apply, WhitenKind.matOp,
      zcaCorrWhitenMat_discreteProb_eq]

private def applyWhitenMatOp (k : WhitenKind) (N n : ℕ)
    (env : Fin (withMatsDim N n) → ℝ) : Fin (withMatsDim N n) → ℝ := fun j ↦
  match (withMatsEquiv N n).symm j with
  | Sum.inl p =>
    k.matOp n (Matrix.of fun a b ↦ env (withMatsEquiv N n (Sum.inl (a, b)))) p.1 p.2
  | Sum.inr (Sum.inl p) =>
    k.matOp n (Matrix.of fun a b ↦
      env (withMatsEquiv N n (Sum.inr (Sum.inl (a, b))))) p.1 p.2
  | Sum.inr (Sum.inr _) => env j

private lemma applyWhitenMatOp_withMatsEncode (k : WhitenKind) {N n : ℕ}
    (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N))
    (x y : Fin N → EuclidVec n) :
    applyWhitenMatOp k N n (withMatsEncode S₁ S₂ w₁ w₂ x y) =
      withMatsEncode (k.matOp n S₁) (k.matOp n S₂) w₁ w₂ x y := by
  ext j; rw [applyWhitenMatOp]
  cases h : (withMatsEquiv N n).symm j with
  | inl p =>
    have hM : (Matrix.of fun a b ↦
        withMatsEncode S₁ S₂ w₁ w₂ x y (withMatsEquiv N n (Sum.inl (a, b)))) = S₁ := by
      ext a b; simp
    have hj : j = withMatsEquiv N n (Sum.inl p) := (Equiv.symm_apply_eq _).mp h
    dsimp only; rw [hM, hj, withMatsEncode_mat₁]
  | inr rs =>
    cases rs with
    | inl p =>
      have hM : (Matrix.of fun a b ↦ withMatsEncode S₁ S₂ w₁ w₂ x y
          (withMatsEquiv N n (Sum.inr (Sum.inl (a, b))))) = S₂ := by ext a b; simp
      have hj : j = withMatsEquiv N n (Sum.inr (Sum.inl p)) := (Equiv.symm_apply_eq _).mp h
      dsimp only; rw [hM, hj, withMatsEncode_mat₂]
    | inr r =>
      have hj : j = withMatsEquiv N n (Sum.inr (Sum.inr r)) := (Equiv.symm_apply_eq _).mp h
      dsimp only; rw [hj, withMatsEncode_pair, withMatsEncode_pair]

/-- Extended multi-stage computation circuit combining elementary arithmetic `Stage`s with closed
`O(n³)` covariance-matrix whitening primitives (`WhitenKind`) acting solely on matrix blocks. -/
inductive ExtCircuit : ℕ → ℕ → Type
  | nil {d : ℕ} : ExtCircuit d d
  | cons {d m r : ℕ} (s : Stage d m) (c : ExtCircuit m r) : ExtCircuit d r
  | whitenStep {d r : ℕ} (k : WhitenKind) (N n : ℕ)
      (c₁ : ExtCircuit d (withMatsDim N n)) (c₂ : ExtCircuit (withMatsDim N n) r) :
      ExtCircuit d r

/-- Evaluate an extended circuit sequentially from left to right. -/
def ExtCircuit.eval : ∀ {d r : ℕ}, ExtCircuit d r → (Fin d → ℝ) → (Fin r → ℝ)
  | _, _, .nil, env => env
  | _, _, .cons s c, env => c.eval (s.eval env)
  | _, _, .whitenStep k N n c₁ c₂, env => c₂.eval (applyWhitenMatOp k N n (c₁.eval env))

/-- Total operation count of an extended circuit (`Stage.ops` + `2 * k.matOps n` per whitening). -/
def ExtCircuit.ops : ∀ {d r : ℕ}, ExtCircuit d r → ℕ
  | _, _, .nil => 0
  | _, _, .cons s c => s.ops + c.ops
  | _, _, .whitenStep k _ n c₁ c₂ => c₁.ops + 2 * k.matOps n + c₂.ops

/-- Embed a pure arithmetic `Circuit` into `ExtCircuit` without extra operations. -/
def Circuit.toExt : ∀ {d r : ℕ}, Circuit d r → ExtCircuit d r
  | _, _, .nil => .nil
  | _, _, .cons s c => .cons s c.toExt

/-- Lifting a circuit via `Circuit.toExt` preserves evaluation semantics. -/
@[simp]
theorem Circuit.eval_toExt : ∀ {d r : ℕ} (c : Circuit d r) (env : Fin d → ℝ),
    c.toExt.eval env = c.eval env
  | _, _, .nil, _ => rfl
  | _, _, .cons s c, env => by simp only [toExt, ExtCircuit.eval, Circuit.eval, eval_toExt]

/-- Lifting a circuit via `Circuit.toExt` preserves operation count. -/
@[simp]
theorem Circuit.ops_toExt : ∀ {d r : ℕ} (c : Circuit d r), c.toExt.ops = c.ops
  | _, _, .nil => rfl
  | _, _, .cons s c => by simp only [toExt, ExtCircuit.ops, Circuit.ops, ops_toExt]

/-- Canonical staged whitening pipeline computing empirical covariances via `covPairCircuit`,
applying closed matrix whitening `k`, transforming points via `applyWhitenCircuit`, and evaluating
`innerProg`. -/
def stagedWhitenCircuit (k : WhitenKind) (N n : ℕ)
    (innerProg : Circuit (discretePairInputDim N n) 1) :
    ExtCircuit (discretePairInputDim N n) 1 :=
  .whitenStep k N n (covPairCircuit N n).toExt ((applyWhitenCircuit N n).comp innerProg).toExt

/-- Evaluation of `stagedWhitenCircuit k N n innerProg` passes whitened points to `innerProg`. -/
theorem stagedWhitenCircuit_eval (k : WhitenKind) {N n : ℕ}
    (innerProg : Circuit (discretePairInputDim N n) 1)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n) :
    (stagedWhitenCircuit k N n innerProg).eval (discretePairEncode w₁ w₂ x y) 0 =
      innerProg.eval (discretePairEncode w₁ w₂
        (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (k.matOp n (discreteCov w₁ x)) (x i))
        (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (k.matOp n (discreteCov w₂ y)) (y i))) 0 := by
  simp only [stagedWhitenCircuit, ExtCircuit.eval, Circuit.eval_toExt, covPairCircuit_eval,
    applyWhitenMatOp_withMatsEncode, Circuit.eval_comp, applyWhitenCircuit_eval]

/-- Total operation count of `stagedWhitenCircuit k N n innerProg`. -/
theorem stagedWhitenCircuit_ops (k : WhitenKind) (N n : ℕ)
    (innerProg : Circuit (discretePairInputDim N n) 1) :
    (stagedWhitenCircuit k N n innerProg).ops =
      (4 * n + 14 * (n * n)) * N + 2 * k.matOps n + innerProg.ops := by
  simp only [stagedWhitenCircuit, ExtCircuit.ops, Circuit.ops_toExt, Circuit.ops_comp,
    covPairCircuit_ops, applyWhitenCircuit_ops]
  ring

/-- `O(N^p)` complexity of a divergence in the closed extended circuit model `ExtCircuit`. -/
def IsExtDivPolyComplex (n : ℕ) (p : ℝ) (D : ProbDiv n) : Prop :=
  ∃ prog : ∀ N : ℕ, ExtCircuit (discretePairInputDim N n) 1,
    (∀ (N : ℕ) (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n),
      (prog N).eval (discretePairEncode w₁ w₂ x y) 0 =
        D (discreteProb w₁ x) (discreteProb w₂ y)) ∧
    HasPolyComplexity p (fun N ↦ ((prog N).ops : ℝ))

/-- `O(N^p)` complexity of `whitenedDiv D (k.proc n)` via the staged empirical-covariance and
matrix-whitening circuit pipeline `stagedWhitenCircuit k`. -/
def IsWhitenDivPolyComplex (k : WhitenKind) (n : ℕ) (p : ℝ) (D : ProbDiv n) : Prop :=
  ∃ innerProg : ∀ N : ℕ, Circuit (discretePairInputDim N n) 1,
    (∀ (N : ℕ) (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n),
      (stagedWhitenCircuit k N n (innerProg N)).eval (discretePairEncode w₁ w₂ x y) 0 =
        whitenedDiv D (k.proc n) (discreteProb w₁ x) (discreteProb w₂ y)) ∧
    HasPolyComplexity p (fun N ↦ ((stagedWhitenCircuit k N n (innerProg N)).ops : ℝ))

/-- Staged whitening complexity `IsWhitenDivPolyComplex` implies `IsExtDivPolyComplex`. -/
theorem IsWhitenDivPolyComplex.isExtDivPolyComplex {k : WhitenKind} {n : ℕ} {p : ℝ} {D : ProbDiv n}
    (h : IsWhitenDivPolyComplex k n p D) :
    IsExtDivPolyComplex n p (whitenedDiv D (k.proc n)) := by
  rcases h with ⟨innerProg, heval, hcomp⟩
  exact ⟨fun N ↦ stagedWhitenCircuit k N n (innerProg N), heval, hcomp⟩

/-- Repaired Section 8 Theorem (`L3041`, all `p ≥ 0`): empirical covariance computation and point
whitening introduce an `Θ(N)` pass alongside the `O(n³)` matrix whitening step, so an `O(N^p)`
divergence becomes `O(N^(max p 1))` under staged Cholesky or ZCA-cor whitening (which coincides
with `O(N^p)` for `p ≥ 1`, while failing for `0 ≤ p < 1`; see `ErrataCounterexamples`). -/
theorem isWhitenDivPolyComplex_max_one_of_isDivPolyComplex (k : WhitenKind) {n : ℕ} {p : ℝ}
    (hp : 0 ≤ p) {D : ProbDiv n} (hD : IsDivPolyComplex n p D) :
    IsWhitenDivPolyComplex k n (max p 1) D := by
  rcases hD with ⟨prog, heval, hcomp⟩
  refine ⟨prog, fun N w₁ w₂ x y ↦ ?_, ?_⟩
  · rw [stagedWhitenCircuit_eval, heval N w₁ w₂ _ _, ← probLinearMap_discreteProb,
      ← probLinearMap_discreteProb, ← k.matOp_discreteProb, ← k.matOp_discreteProb,
      whitenedDiv_apply]
  · have hrew : (fun N ↦ ((stagedWhitenCircuit k N n (prog N)).ops : ℝ)) =
        fun N ↦ (((prog N).ops : ℝ) + (2 * k.matOps n : ℕ)) +
          ((4 * n + 14 * (n * n) : ℕ) : ℝ) * N := by
      ext N; rw [stagedWhitenCircuit_ops]; push_cast; ring
    rw [hrew]
    exact ((hcomp.mono (le_max_left p 1)).add_const (le_trans hp (le_max_left p 1)) _).add_linear
      (le_max_right p 1) _

/-- Section 8 Theorem (`L3041`, `p ≥ 1`): staged Cholesky and ZCA-cor whitening preserve `O(N^p)`
complexity for every `1 ≤ p`. -/
theorem isWhitenDivPolyComplex_of_isDivPolyComplex (k : WhitenKind) {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {D : ProbDiv n} (hD : IsDivPolyComplex n p D) : IsWhitenDivPolyComplex k n p D := by
  simpa only [max_eq_left hp] using
    isWhitenDivPolyComplex_max_one_of_isDivPolyComplex k (zero_le_one.trans hp) hD

/-- Cholesky- and ZCA-cor-whitened energy distances (`α > 0`) retain `O(N²)` complexity. -/
theorem isWhitenDivPolyComplex_energyDiv (k : WhitenKind) (n : ℕ) (α : ℝ) (hα : 0 < α) :
    IsWhitenDivPolyComplex k n 2 (energyDiv α) :=
  isWhitenDivPolyComplex_of_isDivPolyComplex k (by norm_num) (isDivPolyComplex_energyDiv n α hα)

/-! #### Concrete 2D Non-Uniform Weighted Discrete Non-Vacuity Witness -/

/-- Non-uniform 3-point simplex weights `(1/6, 1/3, 1/2)`. -/
def nonUnifW1 : Convexity.StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 6, 1 / 3, 1 / 2]
  nonneg i := by fin_cases i <;> change (0 : ℝ) ≤ _ <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    norm_num

/-- Non-uniform 3-point simplex weights `(1/5, 3/10, 1/2)`. -/
def nonUnifW2 : Convexity.StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 5, 3 / 10, 1 / 2]
  nonneg i := by fin_cases i <;> change (0 : ℝ) ≤ _ <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    norm_num

/-- First non-collinear 3-point configuration in `ℝ²`: `(0,0), (6,0), (0,6)`. -/
def pts2D1 : Fin 3 → EuclidVec 2 :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![6, 0], WithLp.toLp 2 ![0, 6]]

/-- Second non-collinear 3-point configuration in `ℝ²`: `(1,1), (4,1), (1,5)`. -/
def pts2D2 : Fin 3 → EuclidVec 2 :=
  ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![4, 1], WithLp.toLp 2 ![1, 5]]

private lemma nonUnifW1_weights (i : Fin 3) :
    nonUnifW1.weights i = ![1 / 6, 1 / 3, 1 / 2] i := by
  simp [nonUnifW1]

private lemma nonUnifW2_weights (i : Fin 3) :
    nonUnifW2.weights i = ![1 / 5, 3 / 10, 1 / 2] i := by
  simp [nonUnifW2]

private lemma discreteCov_nonUnifW1_posDef : (discreteCov nonUnifW1 pts2D1).PosDef := by
  have hcov : discreteCov nonUnifW1 pts2D1 = Matrix.of ![![8, -6], ![-6, 9]] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [discreteCov_apply, discreteMean_apply, nonUnifW1_weights, pts2D1,
        Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val] <;>
      norm_num
  rw [hcov]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext a b; fin_cases a <;> fin_cases b <;> simp
  · intro v hv
    have hq : star v ⬝ᵥ Matrix.of ![![8, -6], ![-6, 9]] *ᵥ v =
        4 * v 0 ^ 2 + (2 * v 0 - 3 * v 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hq]
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      rw [h0]
      nlinarith [sq_pos_iff.mpr h1]
    · nlinarith [sq_pos_iff.mpr h0, sq_nonneg (2 * v 0 - 3 * v 1)]

private lemma discreteProb_ne_of_atom_lt {N n : ℕ}
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n)
    (i₀ : Fin N) (hx : ∀ i : Fin N, i ≠ i₀ → x i ≠ x i₀)
    (hpos : 0 < w₁.weights i₀) (hw : ∀ j : Fin N, w₁.weights i₀ < w₂.weights j) :
    discreteProb w₁ x ≠ discreteProb w₂ y := by
  intro heq
  have hμ : (discreteProb w₁ x : Measure (EuclidVec n)) {x i₀} =
      ENNReal.ofReal (w₁.weights i₀) := by
    rw [discreteProb_toMeasure]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (x i₀)), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply]
    rw [Finset.sum_eq_single i₀
      (fun i _ hi ↦ by simp [hx i hi]) (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
    simp
  have hν : (discreteProb w₂ y : Measure (EuclidVec n)) {x i₀} ≠
      ENNReal.ofReal (w₁.weights i₀) := by
    rw [discreteProb_toMeasure]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (x i₀)), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply]
    by_cases hex : ∃ j : Fin N, x i₀ = y j
    · obtain ⟨j, hj⟩ := hex
      have hterm : ENNReal.ofReal (w₂.weights j) ≤
          ∑ i : Fin N, ENNReal.ofReal (w₂.weights i) * (if y i = x i₀ then 1 else 0) := by
        have := Finset.single_le_sum
          (f := fun i : Fin N ↦ ENNReal.ofReal (w₂.weights i) * (if y i = x i₀ then 1 else 0))
          (fun _ _ ↦ bot_le) (Finset.mem_univ j)
        simpa [hj] using this
      have hlt : ENNReal.ofReal (w₁.weights i₀) < ENNReal.ofReal (w₂.weights j) :=
        ENNReal.ofReal_lt_ofReal_iff (lt_trans hpos (hw j)) |>.mpr (hw j)
      exact ne_of_gt (lt_of_lt_of_le hlt hterm)
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ ↦ by simp [(hex i).symm]]
      exact ne_of_lt (ENNReal.ofReal_pos.mpr hpos)
  exact hν (by rw [← heq, hμ])

/-- Concrete non-uniform 2D weighted discrete witness with strictly positive-definite covariance,
verifying `covMatrix_discreteProb_eq_discreteCov`, quadratic circuit evaluation for `energyDiv 1`,
staged Cholesky whitening evaluation, and strict positivity of both raw and whitened divergences. -/
theorem discrete2DWitnessPair :
    let μ := discreteProb nonUnifW1 pts2D1
    let ν := discreteProb nonUnifW2 pts2D2
    HasPosDefCov μ ∧
      TauCeti.covMatrix (μ : Measure (EuclidVec 2)) = discreteCov nonUnifW1 pts2D1 ∧
      (energyDivCircuit 1 3 2).eval (discretePairEncode nonUnifW1 nonUnifW2 pts2D1 pts2D2) 0 =
        energyDiv 1 μ ν ∧
      (stagedWhitenCircuit .cholesky 3 2 (energyDivCircuit 1 3 2)).eval
          (discretePairEncode nonUnifW1 nonUnifW2 pts2D1 pts2D2) 0 =
        whitenedDiv (energyDiv 1) (choleskyWhitenProc 2) μ ν ∧
      0 < energyDiv 1 μ ν ∧
      0 < whitenedDiv (energyDiv 1) (choleskyWhitenProc 2) μ ν := by
  intro μ ν
  have hcov : TauCeti.covMatrix (μ : Measure (EuclidVec 2)) = discreteCov nonUnifW1 pts2D1 :=
    covMatrix_discreteProb_eq_discreteCov nonUnifW1 pts2D1
  have hpd : HasPosDefCov μ := ⟨memLp_two_discreteProb nonUnifW1 pts2D1,
    hcov ▸ discreteCov_nonUnifW1_posDef⟩
  have hstaged :
      (stagedWhitenCircuit .cholesky 3 2 (energyDivCircuit 1 3 2)).eval
          (discretePairEncode nonUnifW1 nonUnifW2 pts2D1 pts2D2) 0 =
        whitenedDiv (energyDiv 1) (choleskyWhitenProc 2) μ ν := by
    rw [stagedWhitenCircuit_eval, energyDivCircuit_eval 1 zero_lt_one, ← probLinearMap_discreteProb,
      ← probLinearMap_discreteProb, WhitenKind.matOp, ← choleskyWhitenMat_discreteProb_eq,
      ← choleskyWhitenMat_discreteProb_eq, whitenedDiv_apply, choleskyWhitenProc_apply,
      choleskyWhitenProc_apply]
  refine ⟨hpd, hcov, energyDivCircuit_eval 1 zero_lt_one nonUnifW1 nonUnifW2 pts2D1 pts2D2,
    hstaged, ?_, ?_⟩
  · have hm1 := hasRealMoment_discreteProb 1 zero_le_one nonUnifW1 pts2D1
    have hm2 := hasRealMoment_discreteProb 1 zero_le_one nonUnifW2 pts2D2
    have hne : μ ≠ ν := by
      intro heq
      have hm := congrArg (fun ρ : ProbMeasure 2 ↦ (∫ z, z ∂(ρ : Measure (EuclidVec 2))) 0) heq
      dsimp only [μ, ν] at hm
      rw [integral_id_discreteProb_eq_discreteMean, integral_id_discreteProb_eq_discreteMean,
        discreteMean_apply, discreteMean_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hm
      simp only [nonUnifW1_weights, nonUnifW2_weights, pts2D1, pts2D2, Matrix.cons_val] at hm
      norm_num at hm
    have hnz : energyDiv 1 μ ν ≠ 0 :=
      mt ((isDivMetricOn_energyDiv_pos zero_lt_one one_lt_two).eq_zero_iff μ hm1 ν hm2).mp hne
    exact lt_of_le_of_ne (energyDiv_nonneg 1 μ ν) hnz.symm
  · let W₁ := choleskyWhitenMat μ
    let W₂ := choleskyWhitenMat ν
    let L₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) W₁
    let L₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) W₂
    have hW₁_spec :
        Matrix.IsWhiteningMatrix (TauCeti.covMatrix (μ : Measure (EuclidVec 2))) W₁ := by
      dsimp only [W₁]
      rw [choleskyWhitenMat_eq_choleskyWhiten hpd]
      exact hpd.2.choleskyWhiten_spec.1
    have hdet : W₁.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hW₁_spec
      simp only [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul,
        Matrix.det_one] at h1
      exact zero_ne_one h1
    have hL₁_inj : Function.Injective L₁ := by
      intro u v huv
      have hmul : W₁⁻¹ * W₁ = 1 := Matrix.nonsing_inv_mul W₁ (isUnit_iff_ne_zero.mpr hdet)
      have h2 := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) W₁⁻¹) huv
      have hcomp : Matrix.toEuclideanCLM (𝕜 := ℝ) W₁⁻¹ * L₁ = 1 := by
        dsimp only [L₁]
        rw [← map_mul, hmul, map_one]
      have hinv (z : EuclidVec 2) :
          Matrix.toEuclideanCLM (𝕜 := ℝ) W₁⁻¹ (L₁ z) = z := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hcomp,
          one_apply_eq_self]
      rwa [hinv u, hinv v] at h2
    have hμw_eq : choleskyWhitenProc 2 μ = discreteProb nonUnifW1 (fun i ↦ L₁ (pts2D1 i)) := by
      rw [choleskyWhitenProc_apply, probLinearMap_discreteProb]
    have hνw_eq : choleskyWhitenProc 2 ν = discreteProb nonUnifW2 (fun j ↦ L₂ (pts2D2 j)) := by
      rw [choleskyWhitenProc_apply, probLinearMap_discreteProb]
    have hm1 : HasRealMoment 1 (choleskyWhitenProc 2 μ) :=
      hμw_eq ▸ hasRealMoment_discreteProb 1 zero_le_one nonUnifW1 _
    have hm2 : HasRealMoment 1 (choleskyWhitenProc 2 ν) :=
      hνw_eq ▸ hasRealMoment_discreteProb 1 zero_le_one nonUnifW2 _
    have hne : choleskyWhitenProc 2 μ ≠ choleskyWhitenProc 2 ν := by
      rw [hμw_eq, hνw_eq]
      refine discreteProb_ne_of_atom_lt nonUnifW1 nonUnifW2 _ _ 0 (fun i hi h ↦ ?_) ?_ ?_
      · fin_cases i
        · exact hi rfl
        · have hp := congrArg (fun v : EuclidVec 2 ↦ v 0) (hL₁_inj h)
          simp [pts2D1] at hp
        · have hp := congrArg (fun v : EuclidVec 2 ↦ v 1) (hL₁_inj h)
          simp [pts2D1] at hp
      · rw [nonUnifW1_weights]; norm_num
      · intro j; rw [nonUnifW1_weights, nonUnifW2_weights]; fin_cases j <;> norm_num
    have hnz : energyDiv 1 (choleskyWhitenProc 2 μ) (choleskyWhitenProc 2 ν) ≠ 0 :=
      mt ((isDivMetricOn_energyDiv_pos zero_lt_one one_lt_two).eq_zero_iff _ hm1 _ hm2).mp hne
    rw [whitenedDiv_apply]
    exact lt_of_le_of_ne (energyDiv_nonneg 1 _ _) hnz.symm

end WhiteningComplexity

end Papers.arxiv_2507_11387
