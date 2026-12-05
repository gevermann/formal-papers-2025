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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Moments.Covariance
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.AEMeasurable
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Canonical Euclidean Probability Carriers and Moment Domains

Canonical `ℝⁿ` and `𝒫(ℝⁿ)` carriers, pushforward/scaling/convolution operations, finite
real and `Lᵖ` moment conditions, positive-definite and identity covariance domains, and
empirical probability measures for `arXiv:2507.11387v1`, under standard Lean axioms.

## Main declarations

- Carriers & operations: `EuclidVec`, `ProbMeasure`, `ProbDiv`, `probDirac`, `probMap`,
  `probLinearMap`, `probScale`, `IsPosDiag`, `probDiagScale`, `probConv`.
- Moments, covariance domains & empirical laws: `HasFiniteMoment`, `HasRealMoment`,
  `EqualMomentsUpTo`, `HasPosDefCov`, `ProbIdCov`, `empiricalMeasureN`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2507_11387

/-! ### Canonical Euclidean probability carriers and operations -/

section Carriers

/-- Canonical `n`-dimensional Euclidean space `ℝⁿ`. -/
abbrev EuclidVec (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Canonical space `𝒫(ℝⁿ)` of Borel probability measures on `ℝⁿ`. -/
abbrev ProbMeasure (n : ℕ) : Type := MeasureTheory.ProbabilityMeasure (EuclidVec n)

/-- Type of real-valued divergences on `𝒫(ℝⁿ)`. -/
abbrev ProbDiv (n : ℕ) : Type := ProbMeasure n → ProbMeasure n → ℝ

/-- Point mass (Dirac probability measure) at `x ∈ ℝⁿ`. -/
def probDirac {n : ℕ} (x : EuclidVec n) : ProbMeasure n := ⟨Measure.dirac x, inferInstance⟩

/-- Underlying measure of `probDirac x` is `Measure.dirac x`. -/
@[simp, grind =]
theorem probDirac_toMeasure {n : ℕ} (x : EuclidVec n) :
    (probDirac x : Measure (EuclidVec n)) = Measure.dirac x := by rfl

/-- Pushforward of a probability measure on `ℝⁿ` along an a.e.-measurable map. -/
def probMap {n : ℕ} (μ : ProbMeasure n) {f : EuclidVec n → EuclidVec n}
    (hf : AEMeasurable f (μ : Measure (EuclidVec n))) : ProbMeasure n :=
  ⟨(μ : Measure (EuclidVec n)).map f,
    (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance⟩

/-- Underlying measure of `probMap μ hf` is `(μ : Measure _).map f`. -/
@[simp, grind =]
theorem probMap_toMeasure {n : ℕ} (μ : ProbMeasure n) {f : EuclidVec n → EuclidVec n}
    (hf : AEMeasurable f (μ : Measure (EuclidVec n))) :
    (probMap μ hf : Measure (EuclidVec n)) = (μ : Measure (EuclidVec n)).map f := by rfl

/-- `probMap` agrees with `ProbabilityMeasure.map`. -/
theorem probMap_eq_probabilityMeasure_map {n : ℕ} (μ : ProbMeasure n)
    {f : EuclidVec n → EuclidVec n} (hf : AEMeasurable f (μ : Measure (EuclidVec n))) :
    probMap μ hf = ProbabilityMeasure.map μ f := by rfl

/-- Pushforward along the identity map leaves `μ` unchanged. -/
@[simp]
theorem probMap_id {n : ℕ} (μ : ProbMeasure n) : probMap μ aemeasurable_id = μ :=
  ProbabilityMeasure.toMeasure_injective (by simp)

/-- Pushforward of a probability measure on `ℝⁿ` by a matrix linear map `x ↦ A x`. -/
def probLinearMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ProbMeasure n) : ProbMeasure n :=
  probMap μ (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.aemeasurable

/-- Underlying measure of `probLinearMap A μ` is the pushforward by `toEuclideanCLM A`. -/
@[simp, grind =]
theorem probLinearMap_toMeasure {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ProbMeasure n) :
    (probLinearMap A μ : Measure (EuclidVec n)) =
      (μ : Measure (EuclidVec n)).map (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by rfl

/-- Pushforward by the identity matrix leaves `μ` unchanged. -/
@[simp]
theorem probLinearMap_one {n : ℕ} (μ : ProbMeasure n) :
    probLinearMap (1 : Matrix (Fin n) (Fin n) ℝ) μ = μ :=
  ProbabilityMeasure.toMeasure_injective (by simp)

/-- Matrix pushforward respects matrix multiplication. -/
theorem probLinearMap_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (μ : ProbMeasure n) :
    probLinearMap (A * B) μ = probLinearMap A (probLinearMap B μ) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [probLinearMap_toMeasure,
    Measure.map_map (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable
      (Matrix.toEuclideanCLM (𝕜 := ℝ) B).continuous.measurable]
  rw [map_mul, ContinuousLinearMap.mul_def]; rfl

/-- Scalar dilation pushforward `x ↦ c • x` on `𝒫(ℝⁿ)`. -/
def probScale {n : ℕ} (c : ℝ) (μ : ProbMeasure n) : ProbMeasure n :=
  probMap μ (continuous_const_smul c).aemeasurable

/-- Underlying measure of `probScale c μ` is the pushforward by `fun x ↦ c • x`. -/
@[simp, grind =]
theorem probScale_toMeasure {n : ℕ} (c : ℝ) (μ : ProbMeasure n) :
    (probScale c μ : Measure (EuclidVec n)) =
      (μ : Measure (EuclidVec n)).map (fun x ↦ c • x) := by rfl

/-- Unit scaling leaves `μ` unchanged. -/
@[simp]
theorem probScale_one {n : ℕ} (μ : ProbMeasure n) : probScale 1 μ = μ :=
  ProbabilityMeasure.toMeasure_injective (by simp [one_smul])

/-- Iterated scalar scaling multiplies the scale factors. -/
theorem probScale_mul {n : ℕ} (a b : ℝ) (μ : ProbMeasure n) :
    probScale a (probScale b μ) = probScale (a * b) μ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [probScale_toMeasure,
    Measure.map_map (continuous_const_smul a).measurable (continuous_const_smul b).measurable]
  congr 1; ext x; simp only [Function.comp_apply, mul_smul]

/-- Zero scaling collapses `μ` to the Dirac mass at `0`. -/
@[simp]
theorem probScale_zero {n : ℕ} (μ : ProbMeasure n) : probScale 0 μ = probDirac 0 :=
  ProbabilityMeasure.toMeasure_injective (by simp)

/-- Pushforward by a scalar multiple of the identity matrix equals `probScale`. -/
theorem probLinearMap_smul_one {n : ℕ} (c : ℝ) (μ : ProbMeasure n) :
    probLinearMap (c • (1 : Matrix (Fin n) (Fin n) ℝ)) μ = probScale c μ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [probLinearMap_toMeasure, probScale_toMeasure, map_smul, map_one]; rfl

/-- Predicate stating that a diagonal scaling vector `q : Fin n → ℝ` has positive entries. -/
@[expose] def IsPosDiag {n : ℕ} (q : Fin n → ℝ) : Prop := ∀ i, 0 < q i

/-- Definitional unfolding of `IsPosDiag`. -/
theorem isPosDiag_def {n : ℕ} (q : Fin n → ℝ) : IsPosDiag q = (∀ i, 0 < q i) := rfl

/-- Equivalence characterizing `IsPosDiag q` componentwise. -/
@[grind =]
theorem isPosDiag_iff {n : ℕ} {q : Fin n → ℝ} : IsPosDiag q ↔ ∀ i, 0 < q i := Iff.rfl

/-- Constant positive vectors satisfy `IsPosDiag`. -/
theorem isPosDiag_const {n : ℕ} {c : ℝ} (hc : 0 < c) : IsPosDiag (fun _ : Fin n ↦ c) :=
  fun _ ↦ hc

/-- Positive diagonal scaling pushforward `x ↦ diag(q) x` on `𝒫(ℝⁿ)`. -/
def probDiagScale {n : ℕ} (q : Fin n → ℝ) (μ : ProbMeasure n) : ProbMeasure n :=
  probLinearMap (Matrix.diagonal q) μ

/-- Underlying measure of `probDiagScale q μ` is the pushforward by `diag(q)`. -/
@[simp, grind =]
theorem probDiagScale_toMeasure {n : ℕ} (q : Fin n → ℝ) (μ : ProbMeasure n) :
    (probDiagScale q μ : Measure (EuclidVec n)) =
      (μ : Measure (EuclidVec n)).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal q)) := by
  rfl

/-- All-ones diagonal scaling leaves `μ` unchanged. -/
@[simp]
theorem probDiagScale_one {n : ℕ} (μ : ProbMeasure n) : probDiagScale (fun _ ↦ 1) μ = μ := by
  simp [probDiagScale]

/-- Constant diagonal scaling agrees with scalar dilation `probScale`. -/
theorem probDiagScale_const {n : ℕ} (c : ℝ) (μ : ProbMeasure n) :
    probDiagScale (fun _ ↦ c) μ = probScale c μ := by
  rw [probDiagScale, ← Matrix.smul_one_eq_diagonal, probLinearMap_smul_one]

/-- Iterated diagonal scaling multiplies the diagonal entries pointwise. -/
theorem probDiagScale_mul {n : ℕ} (q q' : Fin n → ℝ) (μ : ProbMeasure n) :
    probDiagScale q (probDiagScale q' μ) = probDiagScale (fun i ↦ q i * q' i) μ := by
  simp only [probDiagScale, ← probLinearMap_mul, Matrix.diagonal_mul_diagonal]

/-- Additive convolution of two probability measures on `ℝⁿ`. -/
def probConv {n : ℕ} (μ ν : ProbMeasure n) : ProbMeasure n :=
  ⟨(μ : Measure (EuclidVec n)) ∗ (ν : Measure (EuclidVec n)), inferInstance⟩

/-- Underlying measure of `probConv μ ν` is the additive measure convolution `μ ∗ ν`. -/
@[simp, grind =]
theorem probConv_toMeasure {n : ℕ} (μ ν : ProbMeasure n) :
    (probConv μ ν : Measure (EuclidVec n)) =
      (μ : Measure (EuclidVec n)) ∗ (ν : Measure (EuclidVec n)) := by rfl

/-- Additive convolution on `𝒫(ℝⁿ)` is commutative. -/
theorem probConv_comm {n : ℕ} (μ ν : ProbMeasure n) : probConv μ ν = probConv ν μ :=
  ProbabilityMeasure.toMeasure_injective (Measure.conv_comm _ _)

/-- Additive convolution on `𝒫(ℝⁿ)` is associative. -/
theorem probConv_assoc {n : ℕ} (μ ν ρ : ProbMeasure n) :
    probConv (probConv μ ν) ρ = probConv μ (probConv ν ρ) :=
  ProbabilityMeasure.toMeasure_injective (Measure.conv_assoc _ _ _)

/-- Point mass at `0` is a right identity for `probConv`. -/
@[simp]
theorem probConv_dirac_zero {n : ℕ} (μ : ProbMeasure n) : probConv μ (probDirac 0) = μ :=
  ProbabilityMeasure.toMeasure_injective (by simp)

/-- Matrix linear maps distribute over additive convolution. -/
theorem probLinearMap_probConv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ ν : ProbMeasure n) :
    probLinearMap A (probConv μ ν) = probConv (probLinearMap A μ) (probLinearMap A ν) :=
  ProbabilityMeasure.toMeasure_injective
    (Measure.map_conv_continuousLinearMap (Matrix.toEuclideanCLM (𝕜 := ℝ) A))

/-- Scalar dilation distributes over additive convolution. -/
theorem probScale_probConv {n : ℕ} (c : ℝ) (μ ν : ProbMeasure n) :
    probScale c (probConv μ ν) = probConv (probScale c μ) (probScale c ν) := by
  simpa only [probLinearMap_smul_one] using
    probLinearMap_probConv (c • (1 : Matrix (Fin n) (Fin n) ℝ)) μ ν

/-- Law of the sum of two independent Euclidean random vectors equals the additive convolution. -/
theorem map_add_eq_conv_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X Z : Ω → EuclidVec n}
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hXZ : IndepFun X Z P) :
    P.map (X + Z) = P.map X ∗ P.map Z := by
  have hprod : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX hZ).mp hXZ
  have hcomp : (X + Z) = (fun p : EuclidVec n × EuclidVec n ↦ p.1 + p.2) ∘
      fun ω ↦ (X ω, Z ω) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hX.prodMk hZ),
    hprod, Measure.conv]

/-- `ProbMeasure` version of `map_add_eq_conv_of_indepFun`. -/
theorem probConv_map_eq_map_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X Z : Ω → EuclidVec n}
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hXZ : IndepFun X Z P) :
    probConv ⟨P.map X, (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance⟩
        ⟨P.map Z, (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance⟩ =
      ⟨P.map (X + Z), (Measure.isProbabilityMeasure_map_iff (hX.add hZ)).mpr inferInstance⟩ :=
  ProbabilityMeasure.toMeasure_injective (map_add_eq_conv_of_indepFun hX hZ hXZ).symm

end Carriers

/-! ### Moments, positive-definite covariance sets, and empirical measures -/

section MomentsAndCovariance

/-- `μ ∈ 𝒫_p(ℝⁿ)` iff its underlying measure has finite `p`-th moment. -/
@[expose] def HasFiniteMoment {n : ℕ} (p : ℝ≥0∞) (μ : ProbMeasure n) : Prop :=
  TauCeti.HasFiniteMoment p (μ : Measure (EuclidVec n))

/-- Definitional unfolding of `HasFiniteMoment`. -/
theorem hasFiniteMoment_def {n : ℕ} (p : ℝ≥0∞) (μ : ProbMeasure n) :
    HasFiniteMoment p μ = TauCeti.HasFiniteMoment p (μ : Measure (EuclidVec n)) := rfl

/-- Characterization of `HasFiniteMoment p μ` via `TauCeti.HasFiniteMoment`. -/
@[simp, grind =]
theorem hasFiniteMoment_iff {n : ℕ} {p : ℝ≥0∞} {μ : ProbMeasure n} :
    HasFiniteMoment p μ ↔ TauCeti.HasFiniteMoment p (μ : Measure (EuclidVec n)) := Iff.rfl

/-- `HasFiniteMoment p μ` is equivalent to `MemLp id p (μ : Measure _)`. -/
theorem hasFiniteMoment_iff_memLp_id {n : ℕ} {p : ℝ≥0∞} {μ : ProbMeasure n} :
    HasFiniteMoment p μ ↔ MemLp id p (μ : Measure (EuclidVec n)) := by
  refine ⟨fun h ↦ TauCeti.HasFiniteMoment.memLp_id h,
    fun h ↦ TauCeti.hasFiniteMoment_def.mpr ⟨0, ?_⟩⟩
  exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
    aestronglyMeasurable_id (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).2 h

/-- Real-power finite moment condition `∫ ‖x‖^r dμ(x) < ∞`. -/
@[expose] def HasRealMoment {n : ℕ} (r : ℝ) (μ : ProbMeasure n) : Prop :=
  Integrable (fun x ↦ ‖x‖ ^ r) (μ : Measure (EuclidVec n))

/-- Definitional unfolding of `HasRealMoment`. -/
theorem hasRealMoment_def {n : ℕ} (r : ℝ) (μ : ProbMeasure n) :
    HasRealMoment r μ = Integrable (fun x ↦ ‖x‖ ^ r) (μ : Measure (EuclidVec n)) := rfl

/-- Characterization of `HasRealMoment r μ` by norm-power integrability. -/
@[simp, grind =]
theorem hasRealMoment_iff {n : ℕ} {r : ℝ} {μ : ProbMeasure n} :
    HasRealMoment r μ ↔ Integrable (fun x ↦ ‖x‖ ^ r) (μ : Measure (EuclidVec n)) := Iff.rfl

/-- For `r > 0`, `HasRealMoment r μ` agrees with `HasFiniteMoment (ENNReal.ofReal r) μ`. -/
theorem hasRealMoment_iff_hasFiniteMoment {n : ℕ} {r : ℝ} (hr : 0 < r) {μ : ProbMeasure n} :
    HasRealMoment r μ ↔ HasFiniteMoment (ENNReal.ofReal r) μ := by
  rw [hasRealMoment_iff, hasFiniteMoment_iff_memLp_id, memLp_iff]
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hp : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp aestronglyMeasurable_id,
    ENNReal.toReal_ofReal hr.le]
  have hmeas : AEStronglyMeasurable (fun x : EuclidVec n ↦ ‖x‖ ^ r) (μ : Measure (EuclidVec n)) :=
    (Continuous.rpow continuous_norm continuous_const (fun _ ↦ Or.inr hr)).aestronglyMeasurable
  have heq : ∫⁻ x : EuclidVec n, ‖id x‖ₑ ^ r ∂(μ : Measure (EuclidVec n)) =
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ r) ∂(μ : Measure (EuclidVec n)) :=
    lintegral_congr fun x ↦ by
      rw [id_eq, ← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hr.le]
  rw [heq, lt_top_iff_ne_top,
    lintegral_ofReal_ne_top_iff_integrable hmeas (.of_forall fun x ↦ rpow_nonneg (norm_nonneg x) r)]

/-- Monotonicity of `HasRealMoment` in nonnegative moment exponents `0 ≤ r ≤ s`. -/
theorem HasRealMoment.mono {n : ℕ} {r s : ℝ} {μ : ProbMeasure n} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hs : HasRealMoment s μ) : HasRealMoment r μ := by
  refine ((integrable_const (1 : ℝ)).add hs).mono'
    (continuous_norm.aemeasurable.pow_const r).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg x) r)]
  dsimp only [Pi.add_apply]
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · linarith [rpow_le_one (norm_nonneg x) hx hr, rpow_nonneg (norm_nonneg x) s]
  · linarith [rpow_le_rpow_of_exponent_le hx.le hrs]

/-- Finite real moments (`r ≥ 0`) are preserved under matrix linear pushforwards. -/
theorem HasRealMoment.probLinearMap {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (A : Matrix (Fin n) (Fin n) ℝ) {μ : ProbMeasure n} (hμ : HasRealMoment r μ) :
    HasRealMoment r (probLinearMap A μ) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  rw [hasRealMoment_iff, probLinearMap_toMeasure,
    integrable_map_measure (continuous_norm.aemeasurable.pow_const r).aestronglyMeasurable
      L.continuous.aemeasurable]
  refine (hμ.const_mul (‖L‖ ^ r)).mono'
    ((continuous_norm.comp L.continuous).aemeasurable.pow_const r).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) r),
    ← mul_rpow (norm_nonneg L) (norm_nonneg x)]
  exact rpow_le_rpow (norm_nonneg _) (L.le_opNorm x) hr

/-- Finite real moments (`r ≥ 0`) are preserved under scalar dilations. -/
theorem HasRealMoment.probScale {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (c : ℝ) {μ : ProbMeasure n}
    (hμ : HasRealMoment r μ) : HasRealMoment r (probScale c μ) := by
  simpa only [← probLinearMap_smul_one] using
    hμ.probLinearMap hr (c • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Finite real moments (`r ≥ 0`) are closed under additive convolution. -/
theorem HasRealMoment.conv {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {μ ν : ProbMeasure n}
    (hμ : HasRealMoment r μ) (hν : HasRealMoment r ν) : HasRealMoment r (probConv μ ν) := by
  rw [hasRealMoment_iff, probConv_toMeasure, Measure.conv,
    integrable_map_measure (continuous_norm.aemeasurable.pow_const r).aestronglyMeasurable
      measurable_add.aemeasurable]
  have hint1 := (hμ.const_mul (2 ^ r)).comp_fst (ν := (ν : Measure (EuclidVec n)))
  have hint2 := (hν.const_mul (2 ^ r)).comp_snd (μ := (μ : Measure (EuclidVec n)))
  refine (hint1.add hint2).mono'
    ((continuous_norm.comp continuous_add).aemeasurable.pow_const r).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) r)]
  have htri : ‖p.1 + p.2‖ ≤ 2 * max ‖p.1‖ ‖p.2‖ := by
    linarith [norm_add_le p.1 p.2, le_max_left ‖p.1‖ ‖p.2‖, le_max_right ‖p.1‖ ‖p.2‖]
  calc ‖p.1 + p.2‖ ^ r ≤ (2 * max ‖p.1‖ ‖p.2‖) ^ r := rpow_le_rpow (norm_nonneg _) htri hr
    _ = 2 ^ r * (max ‖p.1‖ ‖p.2‖) ^ r := mul_rpow (by positivity) (by positivity)
    _ ≤ 2 ^ r * (‖p.1‖ ^ r + ‖p.2‖ ^ r) := by
        gcongr
        rcases le_total ‖p.1‖ ‖p.2‖ with h | h
        · rw [max_eq_right h]; linarith [rpow_nonneg (norm_nonneg p.1) r]
        · rw [max_eq_left h]; linarith [rpow_nonneg (norm_nonneg p.2) r]
    _ = 2 ^ r * ‖p.1‖ ^ r + 2 ^ r * ‖p.2‖ ^ r := mul_add _ _ _

/-- Two probability measures on `ℝⁿ` have finite `k`-th moments and equal multilinear moments up
to order `k`. -/
@[expose] def EqualMomentsUpTo {n : ℕ} (k : ℕ) (μ ν : ProbMeasure n) : Prop :=
  HasRealMoment (k : ℝ) μ ∧ HasRealMoment (k : ℝ) ν ∧
    ∀ (m : ℕ), m ≤ k → ∀ v : Fin m → EuclidVec n,
      ∫ x, ∏ i, ⟪x, v i⟫ ∂(μ : Measure (EuclidVec n)) =
        ∫ x, ∏ i, ⟪x, v i⟫ ∂(ν : Measure (EuclidVec n))

/-- Definitional unfolding of `EqualMomentsUpTo`. -/
theorem equalMomentsUpTo_def {n : ℕ} (k : ℕ) (μ ν : ProbMeasure n) :
    EqualMomentsUpTo k μ ν =
      (HasRealMoment (k : ℝ) μ ∧ HasRealMoment (k : ℝ) ν ∧
        ∀ (m : ℕ), m ≤ k → ∀ v : Fin m → EuclidVec n,
          ∫ x, ∏ i, ⟪x, v i⟫ ∂(μ : Measure (EuclidVec n)) =
            ∫ x, ∏ i, ⟪x, v i⟫ ∂(ν : Measure (EuclidVec n))) := rfl

/-- Equivalence characterizing `EqualMomentsUpTo k μ ν`. -/
@[grind =]
theorem equalMomentsUpTo_iff {n : ℕ} {k : ℕ} {μ ν : ProbMeasure n} :
    EqualMomentsUpTo k μ ν ↔
      HasRealMoment (k : ℝ) μ ∧ HasRealMoment (k : ℝ) ν ∧
        ∀ (m : ℕ), m ≤ k → ∀ v : Fin m → EuclidVec n,
          ∫ x, ∏ i, ⟪x, v i⟫ ∂(μ : Measure (EuclidVec n)) =
            ∫ x, ∏ i, ⟪x, v i⟫ ∂(ν : Measure (EuclidVec n)) := Iff.rfl

/-- Every pair of probability measures matches moments up to order `0`. -/
theorem equalMomentsUpTo_zero {n : ℕ} (μ ν : ProbMeasure n) : EqualMomentsUpTo 0 μ ν := by
  have h0 (ρ : ProbMeasure n) : HasRealMoment ((0 : ℕ) : ℝ) ρ := by
    rw [hasRealMoment_iff]
    simp
  refine ⟨h0 μ, h0 ν, fun m hm _ ↦ ?_⟩
  obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
  simp

/-- Reflexivity of `EqualMomentsUpTo k` on measures with finite `k`-th moment. -/
theorem EqualMomentsUpTo.refl {n : ℕ} (k : ℕ) (μ : ProbMeasure n)
    (hμ : HasRealMoment (k : ℝ) μ) : EqualMomentsUpTo k μ μ :=
  ⟨hμ, hμ, fun _ _ _ ↦ rfl⟩

/-- Symmetry of `EqualMomentsUpTo k`. -/
theorem EqualMomentsUpTo.symm {n : ℕ} {k : ℕ} {μ ν : ProbMeasure n}
    (h : EqualMomentsUpTo k μ ν) : EqualMomentsUpTo k ν μ :=
  ⟨h.2.1, h.1, fun m hm v ↦ (h.2.2 m hm v).symm⟩

/-- Transitivity of `EqualMomentsUpTo k`. -/
theorem EqualMomentsUpTo.trans {n : ℕ} {k : ℕ} {μ ν ρ : ProbMeasure n}
    (h₁ : EqualMomentsUpTo k μ ν) (h₂ : EqualMomentsUpTo k ν ρ) : EqualMomentsUpTo k μ ρ :=
  ⟨h₁.1, h₂.2.1, fun m hm v ↦ (h₁.2.2 m hm v).trans (h₂.2.2 m hm v)⟩

/-- Monotonicity of `EqualMomentsUpTo` under lowering the order `l ≤ k`. -/
theorem EqualMomentsUpTo.mono {n : ℕ} {l k : ℕ} {μ ν : ProbMeasure n} (hlk : l ≤ k)
    (h : EqualMomentsUpTo k μ ν) : EqualMomentsUpTo l μ ν :=
  ⟨h.1.mono (Nat.cast_nonneg l) (Nat.cast_le.mpr hlk),
    h.2.1.mono (Nat.cast_nonneg l) (Nat.cast_le.mpr hlk),
    fun m hm v ↦ h.2.2 m (hm.trans hlk) v⟩

private lemma integrable_prod_inner_of_hasRealMoment {n m : ℕ} {μ : ProbMeasure n}
    (hμ : HasRealMoment (m : ℝ) μ) (v : Fin m → EuclidVec n) :
    Integrable (fun x : EuclidVec n ↦ ∏ i, ⟪x, v i⟫) (μ : Measure (EuclidVec n)) := by
  have hcont : Continuous (fun x : EuclidVec n ↦ ∏ i, ⟪x, v i⟫) := by fun_prop
  refine (hμ.const_mul (∏ i, ‖v i‖)).mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc ∏ i : Fin m, |⟪x, v i⟫| ≤ ∏ i : Fin m, ‖x‖ * ‖v i‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ abs_real_inner_le_norm x (v i))
    _ = (∏ i : Fin m, ‖v i‖) * ‖x‖ ^ (m : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_comm,
          Real.rpow_natCast]

/-- Matching moments up to order `k` are preserved under matrix linear pushforwards. -/
theorem EqualMomentsUpTo.probLinearMap {n : ℕ} {k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {μ ν : ProbMeasure n} (h : EqualMomentsUpTo k μ ν) :
    EqualMomentsUpTo k (probLinearMap A μ) (probLinearMap A ν) := by
  refine ⟨h.1.probLinearMap (Nat.cast_nonneg k) A, h.2.1.probLinearMap (Nat.cast_nonneg k) A, ?_⟩
  intro m hm v
  have hcont : Continuous (fun x : EuclidVec n ↦ ∏ i, ⟪x, v i⟫) := by fun_prop
  rw [probLinearMap_toMeasure, probLinearMap_toMeasure,
    integral_map (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.aemeasurable
      hcont.aestronglyMeasurable,
    integral_map (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.aemeasurable
      hcont.aestronglyMeasurable]
  have hadj : ∀ x : EuclidVec n,
      ∏ i : Fin m, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, v i⟫ =
        ∏ i : Fin m, ⟪x, (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint (v i)⟫ :=
    fun x ↦ Finset.prod_congr rfl fun i _ ↦ by
      rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  simp_rw [hadj]
  exact h.2.2 m hm (fun i ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint (v i))

/-- Matching moments up to order `k` are preserved under scalar dilations. -/
theorem EqualMomentsUpTo.probScale {n : ℕ} {k : ℕ} (c : ℝ) {μ ν : ProbMeasure n}
    (h : EqualMomentsUpTo k μ ν) : EqualMomentsUpTo k (probScale c μ) (probScale c ν) := by
  simpa only [← probLinearMap_smul_one] using
    h.probLinearMap (c • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Matching moments up to order `k` are preserved under additive convolution. -/
theorem EqualMomentsUpTo.conv {n : ℕ} {k : ℕ} {μ ν ρ η : ProbMeasure n}
    (h₁ : EqualMomentsUpTo k μ ν) (h₂ : EqualMomentsUpTo k ρ η) :
    EqualMomentsUpTo k (probConv μ ρ) (probConv ν η) := by
  refine ⟨h₁.1.conv (Nat.cast_nonneg k) h₂.1, h₁.2.1.conv (Nat.cast_nonneg k) h₂.2.1, ?_⟩
  intro m hm v
  have hcont : Continuous (fun x : EuclidVec n ↦ ∏ i, ⟪x, v i⟫) := by fun_prop
  have int_sub (a : ProbMeasure n) (ha : HasRealMoment (k : ℝ) a) (S : Finset (Fin m)) :
      Integrable (fun x : EuclidVec n ↦ ∏ i ∈ S, ⟪x, v i⟫) (a : Measure (EuclidVec n)) ∧
        (∫ x, ∏ i ∈ S, ⟪x, v i⟫ ∂(a : Measure (EuclidVec n)) =
          ∫ x, ∏ j : Fin S.card, ⟪x, v (S.equivFin.symm j).1⟫ ∂(a : Measure (EuclidVec n))) := by
    have hrew : (fun x : EuclidVec n ↦ ∏ i ∈ S, ⟪x, v i⟫) =
        fun x ↦ ∏ j : Fin S.card, ⟪x, v (S.equivFin.symm j).1⟫ := by
      ext x; rw [← Finset.prod_coe_sort S]
      exact Fintype.prod_equiv S.equivFin (fun i : S ↦ ⟪x, v i.1⟫)
        (fun j : Fin S.card ↦ ⟪x, v (S.equivFin.symm j).1⟫) fun i ↦ by simp
    rw [hrew]
    have hcard : S.card ≤ k := (by simpa using S.card_le_univ : S.card ≤ m).trans hm
    exact ⟨integrable_prod_inner_of_hasRealMoment
      (ha.mono (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard)) _, rfl⟩
  have aux (a b : ProbMeasure n) (ha : HasRealMoment (k : ℝ) a) (hb : HasRealMoment (k : ℝ) b) :
      ∫ x, ∏ i, ⟪x, v i⟫ ∂(probConv a b : Measure (EuclidVec n)) =
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
          (∫ x, ∏ j : Fin S.card, ⟪x, v (S.equivFin.symm j).1⟫ ∂(a : Measure (EuclidVec n))) *
          (∫ y, ∏ j : Fin (Finset.univ \ S).card,
            ⟪y, v ((Finset.univ \ S).equivFin.symm j).1⟫ ∂(b : Measure (EuclidVec n))) := by
    rw [probConv_toMeasure, Measure.conv,
      integral_map measurable_add.aemeasurable hcont.aestronglyMeasurable]
    have hexp : ∀ p : EuclidVec n × EuclidVec n,
        (∏ i : Fin m, ⟪p.1 + p.2, v i⟫) = ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
          (∏ i ∈ S, ⟪p.1, v i⟫) * (∏ i ∈ Finset.univ \ S, ⟪p.2, v i⟫) := fun p ↦ by
      simp_rw [inner_add_left]
      exact Finset.prod_add (fun i ↦ ⟪p.1, v i⟫) (fun i ↦ ⟪p.2, v i⟫) Finset.univ
    simp_rw [hexp]
    rw [integral_finsetSum _ fun S _ ↦
      (int_sub a ha S).1.mul_prod (int_sub b hb (Finset.univ \ S)).1]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [integral_prod_mul (f := fun x ↦ ∏ i ∈ S, ⟪x, v i⟫)
        (g := fun y ↦ ∏ i ∈ Finset.univ \ S, ⟪y, v i⟫),
      (int_sub a ha S).2, (int_sub b hb (Finset.univ \ S)).2]
  rw [aux μ ρ h₁.1 h₂.1, aux ν η h₁.2.1 h₂.2.1]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hS : S.card ≤ k := (by simpa using S.card_le_univ : S.card ≤ m).trans hm
  have hSc : (Finset.univ \ S).card ≤ k :=
    (by simpa using (Finset.univ \ S).card_le_univ : (Finset.univ \ S).card ≤ m).trans hm
  rw [h₁.2.2 S.card hS _, h₂.2.2 (Finset.univ \ S).card hSc _]

/-- Predicate stating that `μ ∈ 𝒫₂(ℝⁿ)` has positive definite covariance matrix. -/
@[expose] def HasPosDefCov {n : ℕ} (μ : ProbMeasure n) : Prop :=
  MemLp id 2 (μ : Measure (EuclidVec n)) ∧
    (TauCeti.covMatrix (μ : Measure (EuclidVec n))).PosDef

/-- Definitional unfolding of `HasPosDefCov`. -/
theorem hasPosDefCov_def {n : ℕ} (μ : ProbMeasure n) :
    HasPosDefCov μ = (MemLp id 2 (μ : Measure (EuclidVec n)) ∧
      (TauCeti.covMatrix (μ : Measure (EuclidVec n))).PosDef) := rfl

/-- Equivalence characterizing `HasPosDefCov μ`. -/
@[grind =]
theorem hasPosDefCov_iff {n : ℕ} {μ : ProbMeasure n} :
    HasPosDefCov μ ↔ MemLp id 2 (μ : Measure (EuclidVec n)) ∧
      (TauCeti.covMatrix (μ : Measure (EuclidVec n))).PosDef := Iff.rfl

/-- Subset `𝒫_I(ℝⁿ)` of probability measures with finite second moment and identity covariance. -/
@[expose] def ProbIdCov (n : ℕ) : Set (ProbMeasure n) :=
  {μ | MemLp id 2 (μ : Measure (EuclidVec n)) ∧
    TauCeti.covMatrix (μ : Measure (EuclidVec n)) = 1}

/-- Membership characterization for `ProbIdCov n`. -/
@[grind =]
theorem mem_probIdCov_iff {n : ℕ} {μ : ProbMeasure n} :
    μ ∈ ProbIdCov n ↔ MemLp id 2 (μ : Measure (EuclidVec n)) ∧
      TauCeti.covMatrix (μ : Measure (EuclidVec n)) = 1 := Iff.rfl

/-- Every measure in `ProbIdCov n` has positive definite covariance matrix. -/
theorem hasPosDefCov_of_mem_probIdCov {n : ℕ} {μ : ProbMeasure n} (hμ : μ ∈ ProbIdCov n) :
    HasPosDefCov μ := ⟨hμ.1, hμ.2 ▸ Matrix.PosDef.one⟩

/-- Empirical probability measure `(1/N) ∑ δ_{x i}` of `N ≥ 1` Euclidean samples. -/
def empiricalMeasureN {N n : ℕ} [NeZero N] (x : Fin N → EuclidVec n) : ProbMeasure n :=
  TauCeti.Probability.empiricalMeasureOfFintype x

/-- Underlying measure of `empiricalMeasureN x` is the uniform average of Dirac masses. -/
@[simp]
theorem empiricalMeasureN_toMeasure {N n : ℕ} [NeZero N] (x : Fin N → EuclidVec n) :
    (empiricalMeasureN x : Measure (EuclidVec n)) =
      (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x i) := by
  rw [empiricalMeasureN, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    Fintype.card_fin, Finset.smul_sum]

/-- Integral of a strongly measurable function against `empiricalMeasureN x` is the sample mean. -/
theorem integral_empiricalMeasureN {N n : ℕ} [NeZero N] (x : Fin N → EuclidVec n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : EuclidVec n → E} (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(empiricalMeasureN x : Measure (EuclidVec n)) = (N : ℝ)⁻¹ • ∑ i : Fin N, f (x i) := by
  rw [empiricalMeasureN]
  simpa [Fintype.card_fin] using TauCeti.Probability.integral_empiricalMeasureOfFintype (x := x) hf

/-- The empirical measure map `empiricalMeasureN` is measurable. -/
theorem measurable_empiricalMeasureN (N n : ℕ) [NeZero N] :
    Measurable (empiricalMeasureN : (Fin N → EuclidVec n) → ProbMeasure n) :=
  TauCeti.Probability.measurable_empiricalMeasureOfFintype

/-- Every empirical measure `empiricalMeasureN x` has finite `r`-th real moment. -/
theorem hasRealMoment_empiricalMeasureN {N n : ℕ} [NeZero N] (r : ℝ) (_hr : 0 ≤ r)
    (x : Fin N → EuclidVec n) : HasRealMoment r (empiricalMeasureN x) := by
  rw [hasRealMoment_iff, empiricalMeasureN, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
  refine integrable_finsetSum_measure.mpr fun i _ ↦ ?_
  exact (integrable_dirac eNorm_lt_top).smul_measure (by simp [NeZero.ne N])

end MomentsAndCovariance

end Papers.arxiv_2507_11387
