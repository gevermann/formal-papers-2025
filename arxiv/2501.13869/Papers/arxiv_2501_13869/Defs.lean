module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Engelstein, Ignasi Guillén-Mola,
   "Unique continuation for locally uniformly distributed measures", arXiv:2501.13869,
   https://arxiv.org/abs/2501.13869v2, DOI: https://doi.org/10.1007/s12220-025-01978-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import PaperLib.MeasureTheory.Geometric.LocallyUniformMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Definitions for Unique Continuation of Locally Uniformly Distributed Measures

Core definitions and `@[simp]` / `_def` / `_iff` API lemmas for the formalization of
Max Engelstein and Ignasi Guillén-Mola, *Unique continuation for locally uniformly distributed
measures* (`arXiv:2501.13869v2`, DOI `10.1007/s12220-025-01978-6`), placed strictly inside
`namespace Papers.arxiv_2501_13869`.

## Main declarations

- `Papers.arxiv_2501_13869.ballVolume` ($w_k = V_k$): $k$-dimensional Euclidean unit ball volume.
- `Papers.arxiv_2501_13869.bVecTilde` ($\widetilde{b}_{z,r}$),
  `Papers.arxiv_2501_13869.bVec` ($b_{z,r}$): first moment vectors on $B(z, r)$.
- `Papers.arxiv_2501_13869.qFormTilde` ($\widetilde{Q}_{z,r}$),
  `Papers.arxiv_2501_13869.qForm` ($Q_{z,r}$): second moment quadratic forms on $B(z, r)$.
- `Papers.arxiv_2501_13869.normalizedMeanCurvature` ($H_i(x)$): normalized mean curvature
  vector $\frac{1}{k}\mathrm{tr}\,\mathrm{II} = k^{-1}\cdot\text{meanCurvatureVector}$.
- `Papers.arxiv_2501_13869.splitEquiv` / `splitFirst` / `splitSecond` / `ambientPair`:
  canonical orthogonal splitting $\mathbb{R}^{n+1} \simeq_{\mathrm{li}} \mathbb{R}^k \times
  \mathbb{R}^m$ when $k + m = n + 1$ (with `Fin.append` / `Fin.addCases`).
- `Papers.arxiv_2501_13869.graphImmersionCodim`: graph parameterization
  $x' \mapsto (x', \varphi(x'))$ in $\mathbb{R}^{n+1}$ ($\varphi : \mathbb{R}^k \to \mathbb{R}^m$).
- `Papers.arxiv_2501_13869.IsLocallyC2GraphAt`,
  `Papers.arxiv_2501_13869.IsLocallyC2SubmanifoldAt`: local $C^2$ graph and
  submanifold regularity predicates on $S \subseteq \mathbb{R}^{n+1}$.
- `Papers.arxiv_2501_13869.HasVanishingMeanCurvatureAt`: vanishing of the normalized mean
  curvature vector of a $k$-dimensional local $C^2$ submanifold at a point.

## Source correspondence (`main.tex`, `arXiv:2501.13869v2`)

- Eq. `(localuniformcondition)` (L382–384): `MeasureTheory.IsLocallyUniformMeasure` and
  `ballVolume`.
- Eq. `(localunifdistrcondition)` (L420–423): `MeasureTheory.IsLocallyUniformlyDistributedMeasure`.
- Section 3 (L490–518): `normalizedMeanCurvature`, `graphImmersionCodim`,
  `IsLocallyC2GraphAt`, `IsLocallyC2SubmanifoldAt`, `HasVanishingMeanCurvatureAt`.
- Eqs. `(vector b)`–`(quadratic form Q normalized)` (L520–536): `bVec`, `bVecTilde`, `qForm`,
  `qFormTilde`.

## Formalization Notes

None (checked against compiled `main.tex`, L1–650).
-/

public section

namespace Papers.arxiv_2501_13869

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

section VolumesAndMoments

/-- The $k$-dimensional Euclidean unit ball volume $w_k$, defined on the canonical shared carrier
`EuclideanSpace.unitBallVolume k`. -/
noncomputable def ballVolume (k : ℕ) : ℝ :=
  EuclideanSpace.unitBallVolume k

/-- Definitional unfolding of `ballVolume`. -/
theorem ballVolume_def (k : ℕ) : ballVolume k = EuclideanSpace.unitBallVolume k := by
  rw [ballVolume]

@[simp]
theorem ballVolume_eq_unitBallVolume (k : ℕ) :
    ballVolume k = EuclideanSpace.unitBallVolume k := by
  rw [ballVolume]

theorem ballVolume_pos (k : ℕ) : 0 < ballVolume k :=
  EuclideanSpace.unitBallVolume_pos k

theorem ballVolume_ne_zero (k : ℕ) : ballVolume k ≠ 0 :=
  (ballVolume_pos k).ne'

/-- Nonnormalized first-moment vector
$\widetilde{b}_{z, r} = \int_{B(z, r)} (r^2 - \|y - z\|^2)(y - z)\, d\mu(y)$
(`vector b normalized`). -/
noncomputable def bVecTilde {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (z : E) (r : ℝ) : E :=
  ∫ y in Metric.ball z r, (r ^ 2 - ‖y - z‖ ^ 2) • (y - z) ∂μ

/-- Definitional unfolding of `bVecTilde`. -/
theorem bVecTilde_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (z : E) (r : ℝ) :
    bVecTilde μ z r = ∫ y in Metric.ball z r, (r ^ 2 - ‖y - z‖ ^ 2) • (y - z) ∂μ := by
  rw [bVecTilde]

@[simp]
theorem bVecTilde_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (z : E) (r : ℝ) :
    bVecTilde μ z r = ∫ y in Metric.ball z r, (r ^ 2 - ‖y - z‖ ^ 2) • (y - z) ∂μ := by
  rw [bVecTilde]

/-- Normalized first-moment vector
$b_{z, r} = \frac{k + 2}{2 w_k r^{k+2}} \widetilde{b}_{z, r}$ (`vector b`). -/
noncomputable def bVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (k : ℕ) (μ : Measure E) (z : E) (r : ℝ) : E :=
  ((k + 2 : ℝ) / (2 * ballVolume k * r ^ (k + 2))) • bVecTilde μ z r

/-- Definitional unfolding of `bVec`. -/
theorem bVec_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (k : ℕ) (μ : Measure E) (z : E) (r : ℝ) :
    bVec k μ z r = ((k + 2 : ℝ) / (2 * ballVolume k * r ^ (k + 2))) • bVecTilde μ z r := by
  rw [bVec]

@[simp]
theorem bVec_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (k : ℕ) (μ : Measure E) (z : E) (r : ℝ) :
    bVec k μ z r = ((k + 2 : ℝ) / (2 * ballVolume k * r ^ (k + 2))) • bVecTilde μ z r := by
  rw [bVec]

theorem bVecTilde_eq_smul_bVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (k : ℕ) (μ : Measure E) (z : E) {r : ℝ} (hr : r ≠ 0) :
    bVecTilde μ z r = ((2 * ballVolume k * r ^ (k + 2)) / (k + 2 : ℝ)) • bVec k μ z r := by
  rw [bVec_apply, smul_smul]
  have h1 : (2 * ballVolume k * r ^ (k + 2)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero (ballVolume_ne_zero k)) (pow_ne_zero _ hr)
  have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
  rw [div_mul_div_cancel₀ h2, div_self h1, one_smul]

/-- Nonnormalized second-moment quadratic form
$\widetilde{Q}_{z, r}(x) = \int_{B(z, r)} \langle x, y - z \rangle^2\, d\mu(y)$
(`quadratic form Q normalized`). -/
noncomputable def qFormTilde {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (z : E) (r : ℝ) (x : E) : ℝ :=
  ∫ y in Metric.ball z r, ⟪x, y - z⟫ ^ 2 ∂μ

/-- Definitional unfolding of `qFormTilde`. -/
theorem qFormTilde_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (z : E) (r : ℝ) (x : E) :
    qFormTilde μ z r x = ∫ y in Metric.ball z r, ⟪x, y - z⟫ ^ 2 ∂μ := by
  rw [qFormTilde]

@[simp]
theorem qFormTilde_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (z : E) (r : ℝ) (x : E) :
    qFormTilde μ z r x = ∫ y in Metric.ball z r, ⟪x, y - z⟫ ^ 2 ∂μ := by
  rw [qFormTilde]

/-- Normalized second-moment quadratic form
$Q_{z, r}(x) = \frac{k + 2}{w_k r^{k+2}} \widetilde{Q}_{z, r}(x)$ (`quadratic form Q`). -/
noncomputable def qForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (k : ℕ) (μ : Measure E) (z : E) (r : ℝ) (x : E) : ℝ :=
  ((k + 2 : ℝ) / (ballVolume k * r ^ (k + 2))) * qFormTilde μ z r x

/-- Definitional unfolding of `qForm`. -/
theorem qForm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (k : ℕ) (μ : Measure E) (z : E) (r : ℝ) (x : E) :
    qForm k μ z r x = ((k + 2 : ℝ) / (ballVolume k * r ^ (k + 2))) * qFormTilde μ z r x := by
  rw [qForm]

@[simp]
theorem qForm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (k : ℕ) (μ : Measure E) (z : E) (r : ℝ) (x : E) :
    qForm k μ z r x = ((k + 2 : ℝ) / (ballVolume k * r ^ (k + 2))) * qFormTilde μ z r x := by
  rw [qForm]

theorem qFormTilde_eq_mul_qForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (k : ℕ) (μ : Measure E) (z : E) {r : ℝ} (hr : r ≠ 0) (x : E) :
    qFormTilde μ z r x = ((ballVolume k * r ^ (k + 2)) / (k + 2 : ℝ)) * qForm k μ z r x := by
  rw [qForm_apply, ← mul_assoc]
  have h1 : (ballVolume k * r ^ (k + 2)) ≠ 0 :=
    mul_ne_zero (ballVolume_ne_zero k) (pow_ne_zero _ hr)
  have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
  rw [div_mul_div_cancel₀ h2, div_self h1, one_mul]

end VolumesAndMoments

section CoordinateSplitting

/-- Canonical finite-index equivalence `Fin k ⊕ Fin m ≃ Fin N` whenever `k + m = N`. -/
def finSumEquivOfEq {k m N : ℕ} (hkm : k + m = N) : Fin k ⊕ Fin m ≃ Fin N :=
  finSumFinEquiv.trans (finCongr hkm)

/-- Left projection `ℝ^N →L[ℝ] ℝ^k` induced by `k + m = N`. -/
noncomputable def splitFirst {k m N : ℕ} (hkm : k + m = N) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
        (finSumEquivOfEq hkm (Sum.inl i))).comp
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toContinuousLinearMap)

/-- Right projection `ℝ^N →L[ℝ] ℝ^m` induced by `k + m = N`. -/
noncomputable def splitSecond {k m N : ℕ} (hkm : k + m = N) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun j ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
        (finSumEquivOfEq hkm (Sum.inr j))).comp
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toContinuousLinearMap)

/-- Pairing `ℝ^k × ℝ^m →L[ℝ] ℝ^N` assembling `(x', y')` into `ℝ^N` when `k + m = N`. -/
noncomputable def ambientPair {k m N : ℕ} (hkm : k + m = N) :
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun p : Fin N ↦
      match (finSumEquivOfEq hkm).symm p with
      | Sum.inl i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).comp
          ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin m))))
      | Sum.inr j =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
          ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin m))))))

@[simp]
theorem splitFirst_apply {k m N : ℕ} (hkm : k + m = N)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin k) :
    splitFirst hkm x i = x (finSumEquivOfEq hkm (Sum.inl i)) := by
  rw [splitFirst]
  rfl

@[simp]
theorem splitSecond_apply {k m N : ℕ} (hkm : k + m = N)
    (x : EuclideanSpace ℝ (Fin N)) (j : Fin m) :
    splitSecond hkm x j = x (finSumEquivOfEq hkm (Sum.inr j)) := by
  rw [splitSecond]
  rfl

@[simp]
theorem ambientPair_apply_inl {k m N : ℕ} (hkm : k + m = N)
    (x' : EuclideanSpace ℝ (Fin k)) (y' : EuclideanSpace ℝ (Fin m)) (i : Fin k) :
    ambientPair hkm (x', y') (finSumEquivOfEq hkm (Sum.inl i)) = x' i := by
  rw [ambientPair]
  change (ContinuousLinearMap.pi fun p : Fin N ↦
    match (finSumEquivOfEq hkm).symm p with
    | Sum.inl i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).comp
        ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin m))))
    | Sum.inr j =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
        ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin m)))))
    (x', y') (finSumEquivOfEq hkm (Sum.inl i)) = x' i
  rw [ContinuousLinearMap.pi_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem ambientPair_apply_inr {k m N : ℕ} (hkm : k + m = N)
    (x' : EuclideanSpace ℝ (Fin k)) (y' : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    ambientPair hkm (x', y') (finSumEquivOfEq hkm (Sum.inr j)) = y' j := by
  rw [ambientPair]
  change (ContinuousLinearMap.pi fun p : Fin N ↦
    match (finSumEquivOfEq hkm).symm p with
    | Sum.inl i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).comp
        ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin m))))
    | Sum.inr j =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
        ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin m)))))
    (x', y') (finSumEquivOfEq hkm (Sum.inr j)) = y' j
  rw [ContinuousLinearMap.pi_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem splitFirst_ambientPair {k m N : ℕ} (hkm : k + m = N)
    (x' : EuclideanSpace ℝ (Fin k)) (y' : EuclideanSpace ℝ (Fin m)) :
    splitFirst hkm (ambientPair hkm (x', y')) = x' := by
  ext i
  simp

@[simp]
theorem splitSecond_ambientPair {k m N : ℕ} (hkm : k + m = N)
    (x' : EuclideanSpace ℝ (Fin k)) (y' : EuclideanSpace ℝ (Fin m)) :
    splitSecond hkm (ambientPair hkm (x', y')) = y' := by
  ext j
  simp

@[simp]
theorem ambientPair_split {k m N : ℕ} (hkm : k + m = N)
    (x : EuclideanSpace ℝ (Fin N)) :
    ambientPair hkm (splitFirst hkm x, splitSecond hkm x) = x := by
  ext p
  rcases h : (finSumEquivOfEq hkm).symm p with i | j
  · have hp : p = finSumEquivOfEq hkm (Sum.inl i) :=
      ((finSumEquivOfEq hkm).symm_apply_eq).mp h
    subst hp
    simp
  · have hp : p = finSumEquivOfEq hkm (Sum.inr j) :=
      ((finSumEquivOfEq hkm).symm_apply_eq).mp h
    subst hp
    simp

theorem inner_ambientPair {k m N : ℕ} (hkm : k + m = N)
    (x₁ x₂ : EuclideanSpace ℝ (Fin k)) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪ambientPair hkm (x₁, y₁), ambientPair hkm (x₂, y₂)⟫ = ⟪x₁, x₂⟫ + ⟪y₁, y₂⟫ := by
  rw [PiLp.inner_apply, ← (finSumEquivOfEq hkm).sum_comp]
  rw [Fintype.sum_sum_type, PiLp.inner_apply, PiLp.inner_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.inner_apply]

theorem norm_sq_ambientPair {k m N : ℕ} (hkm : k + m = N)
    (x' : EuclideanSpace ℝ (Fin k)) (y' : EuclideanSpace ℝ (Fin m)) :
    ‖ambientPair hkm (x', y')‖ ^ 2 = ‖x'‖ ^ 2 + ‖y'‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_ambientPair,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem inner_eq_split {k m N : ℕ} (hkm : k + m = N) (x y : EuclideanSpace ℝ (Fin N)) :
    ⟪x, y⟫ = ⟪splitFirst hkm x, splitFirst hkm y⟫ + ⟪splitSecond hkm x, splitSecond hkm y⟫ := by
  conv_lhs => rw [← ambientPair_split hkm x, ← ambientPair_split hkm y]
  exact inner_ambientPair hkm _ _ _ _

theorem norm_sq_eq_split {k m N : ℕ} (hkm : k + m = N) (x : EuclideanSpace ℝ (Fin N)) :
    ‖x‖ ^ 2 = ‖splitFirst hkm x‖ ^ 2 + ‖splitSecond hkm x‖ ^ 2 := by
  conv_lhs => rw [← ambientPair_split hkm x]
  exact norm_sq_ambientPair hkm _ _

/-- Coordinate hyperplane $P_0 = \mathbb{R}^k \times \{0\}^m \subseteq \mathbb{R}^N$. -/
def horizontalSubplane {k m N : ℕ} (hkm : k + m = N) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin N)) where
  carrier := {x | splitSecond hkm x = 0}
  smul_vsub_vadd_mem' := by
    intro c p₁ p₂ p₃ hp₁ hp₂ hp₃
    change splitSecond hkm (c • (p₁ -ᵥ p₂) +ᵥ p₃) = 0
    rw [vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub]
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃
    rw [hp₁, hp₂, hp₃, sub_zero, smul_zero, zero_add]

@[simp]
theorem mem_horizontalSubplane_iff {k m N : ℕ} (hkm : k + m = N)
    (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ horizontalSubplane hkm ↔ splitSecond hkm x = 0 := by
  rw [← SetLike.mem_coe, horizontalSubplane]
  rfl

theorem horizontalSubplane_eq_range_ambientPair {k m N : ℕ} (hkm : k + m = N) :
    (horizontalSubplane hkm : Set (EuclideanSpace ℝ (Fin N))) =
      Set.range fun x' : EuclideanSpace ℝ (Fin k) ↦ ambientPair hkm (x', 0) := by
  ext x
  simp only [SetLike.mem_coe, mem_horizontalSubplane_iff, Set.mem_range]
  constructor
  · intro hx
    refine ⟨splitFirst hkm x, ?_⟩
    conv_rhs => rw [← ambientPair_split hkm x, hx]
  · rintro ⟨x', rfl⟩
    simp

instance instNonemptyHorizontalSubplane {k m N : ℕ} (hkm : k + m = N) :
    Nonempty (horizontalSubplane hkm) :=
  ⟨⟨0, by simp⟩⟩

theorem finrank_horizontalSubplane_direction {k m N : ℕ} (hkm : k + m = N) :
    Module.finrank ℝ (horizontalSubplane hkm).direction = k := by
  let L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (horizontalSubplane hkm).direction :=
    { toFun := fun x' ↦ ⟨ambientPair hkm (x', 0), by
        have hmem0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ horizontalSubplane hkm := by simp
        have hmemx : ambientPair hkm (x', 0) ∈ horizontalSubplane hkm := by simp
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hmemx hmem0⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (by
        change ambientPair hkm (x₁ + x₂, 0) = ambientPair hkm (x₁, 0) + ambientPair hkm (x₂, 0)
        rw [← map_add, Prod.mk_add_mk, zero_add])
      map_smul' := fun c x' ↦ Subtype.ext (by
        change ambientPair hkm (c • x', 0) = c • ambientPair hkm (x', 0)
        rw [← map_smul, Prod.smul_mk, smul_zero]) }
  have hL_bij : Function.Bijective L := by
    constructor
    · intro x₁ x₂ h
      have h' := congrArg (fun v : (horizontalSubplane hkm).direction ↦
        splitFirst hkm (v : EuclideanSpace ℝ (Fin N))) h
      simpa [L] using h'
    · rintro ⟨v, hv⟩
      have hv0 : splitSecond hkm v = 0 := by
        have hmem0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ horizontalSubplane hkm := by simp
        have hv_mem : v +ᵥ (0 : EuclideanSpace ℝ (Fin N)) ∈ horizontalSubplane hkm :=
          AffineSubspace.vadd_mem_of_mem_direction hv hmem0
        simpa [vadd_eq_add] using hv_mem
      refine ⟨splitFirst hkm v, Subtype.ext ?_⟩
      change ambientPair hkm (splitFirst hkm v, 0) = v
      conv_rhs => rw [← ambientPair_split hkm v, hv0]
  rw [← (LinearEquiv.ofBijective L hL_bij).finrank_eq, finrank_euclideanSpace_fin]

end CoordinateSplitting

section MeanCurvatureAndSubmanifolds

/-- Normalized mean curvature vector of an immersion `i : V → E` at `x : V`:
$H_i(x) = \frac{1}{\dim_{\mathbb{R}} V} \mathrm{tr}\,\mathrm{II}_i(x)
= (\dim_{\mathbb{R}} V)^{-1} \cdot \text{TauCeti.meanCurvatureVector } i\ x$ (Section 3, L490,
L502–518). -/
noncomputable def normalizedMeanCurvature {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i : V → E) (x : V) : E :=
  ((Module.finrank ℝ V : ℝ)⁻¹) • TauCeti.meanCurvatureVector i x

/-- Definitional unfolding of `normalizedMeanCurvature`. -/
theorem normalizedMeanCurvature_def {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i : V → E) (x : V) :
    normalizedMeanCurvature i x =
      ((Module.finrank ℝ V : ℝ)⁻¹) • TauCeti.meanCurvatureVector i x := by
  rw [normalizedMeanCurvature]

@[simp]
theorem normalizedMeanCurvature_apply {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i : V → E) (x : V) :
    normalizedMeanCurvature i x =
      ((Module.finrank ℝ V : ℝ)⁻¹) • TauCeti.meanCurvatureVector i x := by
  rw [normalizedMeanCurvature]

theorem normalizedMeanCurvature_eq_zero_iff {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {i : V → E} {x : V} (hk : 0 < Module.finrank ℝ V) :
    normalizedMeanCurvature i x = 0 ↔ TauCeti.meanCurvatureVector i x = 0 := by
  have hk0 : ((Module.finrank ℝ V : ℝ)⁻¹) ≠ 0 := by positivity
  simp [normalizedMeanCurvature_apply, hk0]

/-- Graph immersion $x' \mapsto (x', \varphi(x'))$ in $\mathbb{R}^N$ for `k + m = N`. -/
noncomputable def graphImmersionCodim {k m N : ℕ} (hkm : k + m = N)
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin N) :=
  ambientPair hkm (x', φ x')

/-- Definitional unfolding of `graphImmersionCodim`. -/
theorem graphImmersionCodim_def {k m N : ℕ} (hkm : k + m = N)
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) :
    graphImmersionCodim hkm φ = fun x' ↦ ambientPair hkm (x', φ x') := by
  ext x' p
  rw [graphImmersionCodim]

@[simp]
theorem graphImmersionCodim_apply {k m N : ℕ} (hkm : k + m = N)
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin k)) :
    graphImmersionCodim hkm φ x' = ambientPair hkm (x', φ x') := by
  rw [graphImmersionCodim]

/-- Local $C^2$ graph parameterization at the origin: `S ∩ B(0, r₀)` coincides with the graph of a
`C²` function `φ : ℝ^k → ℝ^m` (`k + m = n + 1`) having `φ 0 = 0` and `fderiv ℝ φ 0 = 0`
(after rotating/translating so `z₀ = 0` and the tangent space is `ℝ^k × {0}^m`). -/
def IsLocallyC2GraphAt {k m n : ℕ} (hkm : k + m = n + 1)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) (r₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) : Prop :=
  0 < r₀ ∧ ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
    S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀ =
      Set.range (graphImmersionCodim hkm φ) ∩
        Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀

/-- Definitional unfolding of `IsLocallyC2GraphAt`. -/
theorem isLocallyC2GraphAt_def {k m n : ℕ} (hkm : k + m = n + 1)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) (r₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) :
    IsLocallyC2GraphAt hkm S r₀ φ =
      (0 < r₀ ∧ ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
        S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀ =
          Set.range (graphImmersionCodim hkm φ) ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀) := by
  rw [IsLocallyC2GraphAt]

@[simp]
theorem isLocallyC2GraphAt_iff {k m n : ℕ} (hkm : k + m = n + 1)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {r₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} :
    IsLocallyC2GraphAt hkm S r₀ φ ↔
      0 < r₀ ∧ ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
        S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀ =
          Set.range (graphImmersionCodim hkm φ) ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀ := by
  rw [IsLocallyC2GraphAt]

/-- `S ⊆ ℝ^{n+1}` is locally a $k$-dimensional $C^2$ submanifold around `z₀` if after an ambient
Euclidean rigid motion (`x ↦ x +ᵥ (-z₀)` followed by an orthogonal linear isometry `Φ`),
`S ∩ B(z₀, r₀)` is a local $C^2$ graph over `ℝ^k` with horizontal tangent space at the origin
(`0 ≤ k ≤ n + 1`). -/
def IsLocallyC2SubmanifoldAt {n : ℕ} (k : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) (z₀ : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∃ m : ℕ, ∃ hkm : k + m = n + 1,
    ∃ (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (r₀ : ℝ) (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)),
      IsLocallyC2GraphAt hkm (Φ '' ((fun x ↦ x - z₀) '' S)) r₀ φ

/-- Definitional unfolding of `IsLocallyC2SubmanifoldAt`. -/
theorem isLocallyC2SubmanifoldAt_def {n : ℕ} (k : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) (z₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    IsLocallyC2SubmanifoldAt k S z₀ =
      (∃ m : ℕ, ∃ hkm : k + m = n + 1,
        ∃ (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
          (r₀ : ℝ) (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)),
          IsLocallyC2GraphAt hkm (Φ '' ((fun x ↦ x - z₀) '' S)) r₀ φ) := by
  rw [IsLocallyC2SubmanifoldAt]

@[simp]
theorem isLocallyC2SubmanifoldAt_iff {n : ℕ} {k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {z₀ : EuclideanSpace ℝ (Fin (n + 1))} :
    IsLocallyC2SubmanifoldAt k S z₀ ↔
      ∃ m : ℕ, ∃ hkm : k + m = n + 1,
        ∃ (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
          (r₀ : ℝ) (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)),
          IsLocallyC2GraphAt hkm (Φ '' ((fun x ↦ x - z₀) '' S)) r₀ φ := by
  rw [IsLocallyC2SubmanifoldAt]

/-- `S ⊆ ℝ^{n+1}` is locally a $k$-dimensional $C^2$ submanifold at `z₀` **with vanishing mean
curvature vector** at `z₀` if there is a rigid-motion chart sending `z₀` to `0` where `S` is
locally a $C^2$ graph `graphImmersionCodim hkm φ` whose normalized mean curvature vector
vanishes at `0`. (Note that `normalizedMeanCurvature` is invariant under Euclidean isometries,
so vanishing in one local $C^2$ graph chart is intrinsic to `S` at `z₀`.) -/
def HasVanishingMeanCurvatureAt {n : ℕ} (k : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) (z₀ : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∃ m : ℕ, ∃ hkm : k + m = n + 1,
    ∃ (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (r₀ : ℝ) (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)),
      IsLocallyC2GraphAt hkm (Φ '' ((fun x ↦ x - z₀) '' S)) r₀ φ ∧
        normalizedMeanCurvature (graphImmersionCodim hkm φ) 0 = 0

/-- Definitional unfolding of `HasVanishingMeanCurvatureAt`. -/
theorem hasVanishingMeanCurvatureAt_def {n : ℕ} (k : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) (z₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    HasVanishingMeanCurvatureAt k S z₀ =
      (∃ m : ℕ, ∃ hkm : k + m = n + 1,
        ∃ (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
          (r₀ : ℝ) (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)),
          IsLocallyC2GraphAt hkm (Φ '' ((fun x ↦ x - z₀) '' S)) r₀ φ ∧
            normalizedMeanCurvature (graphImmersionCodim hkm φ) 0 = 0) := by
  rw [HasVanishingMeanCurvatureAt]

@[simp]
theorem hasVanishingMeanCurvatureAt_iff {n : ℕ} {k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {z₀ : EuclideanSpace ℝ (Fin (n + 1))} :
    HasVanishingMeanCurvatureAt k S z₀ ↔
      ∃ m : ℕ, ∃ hkm : k + m = n + 1,
        ∃ (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
          (r₀ : ℝ) (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)),
          IsLocallyC2GraphAt hkm (Φ '' ((fun x ↦ x - z₀) '' S)) r₀ φ ∧
            normalizedMeanCurvature (graphImmersionCodim hkm φ) 0 = 0 := by
  rw [HasVanishingMeanCurvatureAt]

theorem HasVanishingMeanCurvatureAt.isLocallyC2SubmanifoldAt {n k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {z₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (h : HasVanishingMeanCurvatureAt k S z₀) :
    IsLocallyC2SubmanifoldAt k S z₀ := by
  rcases h with ⟨m, hkm, Φ, r₀, φ, hg, _⟩
  exact ⟨m, hkm, Φ, r₀, φ, hg⟩

end MeanCurvatureAndSubmanifolds

end Papers.arxiv_2501_13869
