module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.Generator

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Diffusion Tensor, Confining Potentials, and Multiplicative Noise Conversion

This module formalizes the standing diffusion-geometry definitions and stochastic-calculus
conversion dictionary from Section 1.2, Section 2.4, and Appendix A of Ayala, Dirr, Pavliotis,
and Zimmer (`arXiv:2511.03347v1`) under standard Lean axioms:

1. **Diffusion tensor, uniform ellipticity, and confining potentials**:
   `diffusionMatrix` ($M = \sigma\sigma^\top$), `IsUniformlyElliptic`, `IsConfiningPotential`, and
   basic positivity and Gaussian witness lemmas (`diffusionMatrix_posDef`,
   `isUniformlyElliptic_const_smul_one`, `isConfiningPotential_quadratic`).
2. **Row-wise Euclidean divergence and $(\lambda, \gamma)$ noise conversion**:
   `euclideanRowDiv`, `noiseDriftCorrection` and its coordinate sum formula
   (`noiseDriftCorrection_apply_eq_sum`), and `noiseConvertedDrift` together with self, cocycle,
   additive, Stratonovich-to-Itô, and Klimontovich-to-Itô identities.
3. **Multivariate $\lambda$-Langevin generator**: `euclidGrad`, `langevinLambdaDrift`,
   `langevinLambdaGenerator`, coordinate expansion (`langevinLambdaGenerator_eq_coord_sum`), and
   its $\lambda$-independent carré du champ (`bilinearCarreDuChamp_langevinLambdaGenerator`).

## Main declarations

* `Papers.arxiv_2511_03347.diffusionMatrix`, `Papers.arxiv_2511_03347.IsUniformlyElliptic`,
  `Papers.arxiv_2511_03347.IsConfiningPotential`,
  `Papers.arxiv_2511_03347.isConfiningPotential_quadratic`
* `Papers.arxiv_2511_03347.euclideanRowDiv`,
  `Papers.arxiv_2511_03347.noiseDriftCorrection`,
  `Papers.arxiv_2511_03347.noiseDriftCorrection_apply_eq_sum`,
  `Papers.arxiv_2511_03347.noiseConvertedDrift`,
  `Papers.arxiv_2511_03347.noiseConvertedDrift_trans`
* `Papers.arxiv_2511_03347.euclidGrad`, `Papers.arxiv_2511_03347.langevinLambdaDrift`,
  `Papers.arxiv_2511_03347.langevinLambdaGenerator`,
  `Papers.arxiv_2511_03347.bilinearCarreDuChamp_langevinLambdaGenerator`

## Source correspondence

Corresponds to `main.tex`:
* `\label{Vgrowsfast}` and `\label{eq: noise-Lange}` (`main.tex:134-161`):
  `diffusionMatrix`, `IsUniformlyElliptic`, `IsConfiningPotential`,
  `isConfiningPotential_quadratic`, `euclidGrad`, `langevinLambdaDrift`,
  `langevinLambdaGenerator`, `bilinearCarreDuChamp_langevinLambdaGenerator`.
* `\label{eq.rowwisecovdiv}` and `\label{DriftDictionary}` (`main.tex:458-460, 1030-1062`):
  `euclideanRowDiv`, `noiseDriftCorrection`, `noiseDriftCorrection_apply_eq_sum`,
  `noiseConvertedDrift`, `noiseConvertedDrift_trans`,
  `noiseConvertedDrift_stratonovich_to_ito`, `noiseConvertedDrift_klimontovich_to_ito`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Matrix Set ProbabilityTheory
open scoped ContDiff

/-- Diffusion (mobility) tensor $M(x) := \sigma(x)\sigma(x)^\top$ associated with a volatility
matrix field $\sigma : \mathbb{R}^d \to \mathbb{R}^{d \times m}$. -/
def diffusionMatrix {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := σ x * (σ x).transpose

/-- Definitional function equality for `diffusionMatrix`. -/
theorem diffusionMatrix_def {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    diffusionMatrix σ = fun x ↦ σ x * (σ x).transpose := by rfl

/-- Pointwise evaluation of `diffusionMatrix`. -/
@[simp, grind =] theorem diffusionMatrix_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    diffusionMatrix σ x = σ x * (σ x).transpose := by rfl

/-- Entrywise expansion $M_{ij}(x) = \sum_{\ell=1}^m \sigma_{i\ell}(x)\sigma_{j\ell}(x)$. -/
theorem diffusionMatrix_entry {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) (i j : Fin d) :
    diffusionMatrix σ x i j = ∑ ℓ : Fin m, σ x i ℓ * σ x j ℓ := by
  simp [diffusionMatrix_apply, Matrix.mul_apply]

private lemma dotProduct_diffusionMatrix_mulVec {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x ξ : Fin d → ℝ) :
    dotProduct ξ (diffusionMatrix σ x *ᵥ ξ) = ∑ ℓ : Fin m, ((σ x).transpose *ᵥ ξ) ℓ ^ 2 := by
  rw [diffusionMatrix_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct]
  exact Finset.sum_congr rfl fun ℓ _ ↦ (sq _).symm

/-- Every diffusion matrix $M(x) = \sigma(x)\sigma(x)^\top$ is symmetric. -/
theorem diffusionMatrix_isSymm {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) : (diffusionMatrix σ x).IsSymm := by
  rw [diffusionMatrix_apply, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Every diffusion matrix $M(x) = \sigma(x)\sigma(x)^\top$ is positive semidefinite. -/
theorem diffusionMatrix_posSemidef {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) : (diffusionMatrix σ x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨diffusionMatrix_isSymm σ x, fun ξ ↦ ?_⟩
  rw [star_trivial, dotProduct_diffusionMatrix_mulVec]
  exact Finset.sum_nonneg fun ℓ _ ↦ sq_nonneg _

/-- When a square volatility matrix $\sigma(x)$ has invertible determinant, its diffusion matrix
$M(x) = \sigma(x)\sigma(x)^\top$ is strictly positive definite. -/
theorem diffusionMatrix_posDef {d : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {x : Fin d → ℝ} (hdet : IsUnit (σ x).det) : (diffusionMatrix σ x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨diffusionMatrix_isSymm σ x, fun ξ hξ ↦ ?_⟩
  rw [star_trivial, dotProduct_diffusionMatrix_mulVec]
  have hdetT : IsUnit (σ x).transpose.det := by rwa [Matrix.det_transpose]
  have huT : IsUnit (σ x).transpose := (Matrix.isUnit_iff_isUnit_det _).mpr hdetT
  have hne : (σ x).transpose *ᵥ ξ ≠ 0 := fun hzero ↦
    hξ (Matrix.mulVec_injective_of_isUnit huT (by simpa using hzero))
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

/-- Uniform ellipticity of $\sigma$: there exists $C > 0$ such that
$\xi^\top M(x) \xi \ge C \sum_i \xi_i^2$ for all $x, \xi \in \mathbb{R}^d$. -/
def IsUniformlyElliptic {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (x ξ : Fin d → ℝ),
    C * (∑ i : Fin d, ξ i ^ 2) ≤ dotProduct ξ (diffusionMatrix σ x *ᵥ ξ)

/-- Definitional proposition equality for `IsUniformlyElliptic`. -/
theorem isUniformlyElliptic_def {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    IsUniformlyElliptic σ =
      (∃ C : ℝ, 0 < C ∧ ∀ (x ξ : Fin d → ℝ),
        C * (∑ i : Fin d, ξ i ^ 2) ≤ dotProduct ξ (diffusionMatrix σ x *ᵥ ξ)) := by rfl

/-- Logical characterization of `IsUniformlyElliptic`. -/
@[simp, grind =] theorem isUniformlyElliptic_iff {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    IsUniformlyElliptic σ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (x ξ : Fin d → ℝ),
        C * (∑ i : Fin d, ξ i ^ 2) ≤ dotProduct ξ (diffusionMatrix σ x *ᵥ ξ) := by rfl

/-- Uniform ellipticity implies pointwise positive definiteness of $M(x) = \sigma(x)\sigma(x)^\top$.
-/
theorem IsUniformlyElliptic.posDef {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} (hell : IsUniformlyElliptic σ)
    (x : Fin d → ℝ) : (diffusionMatrix σ x).PosDef := by
  rw [isUniformlyElliptic_iff] at hell
  obtain ⟨C, hC, hbound⟩ := hell
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨diffusionMatrix_isSymm σ x, fun ξ hξ ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ
  have hsum_pos : 0 < ∑ i : Fin d, ξ i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  simpa using lt_of_lt_of_le (mul_pos hC hsum_pos) (hbound x ξ)

/-- Uniform ellipticity implies $\det M(x) > 0$ at every point $x \in \mathbb{R}^d$. -/
theorem IsUniformlyElliptic.det_diffusionMatrix_pos {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} (hell : IsUniformlyElliptic σ)
    (x : Fin d → ℝ) : 0 < (diffusionMatrix σ x).det := (hell.posDef x).det_pos

/-- For a square volatility matrix $\sigma$, uniform ellipticity implies $\sigma(x) \in
\mathrm{GL}(d, \mathbb{R})$ at every $x \in \mathbb{R}^d$. -/
theorem IsUniformlyElliptic.isUnit_det {d : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (hell : IsUniformlyElliptic σ)
    (x : Fin d → ℝ) : IsUnit (σ x).det := by
  have hpos : 0 < (σ x).det * (σ x).det := by
    simpa [diffusionMatrix_apply, Matrix.det_mul, Matrix.det_transpose] using
      hell.det_diffusionMatrix_pos x
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hpos

/-- Any nonzero scalar multiple of the identity matrix defines a uniformly elliptic constant
volatility field (covering classical additive Langevin noise $\sigma = I$). -/
theorem isUniformlyElliptic_const_smul_one {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    IsUniformlyElliptic (fun _ : Fin d → ℝ ↦ c • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [isUniformlyElliptic_iff]
  refine ⟨c ^ 2, sq_pos_of_ne_zero hc, fun x ξ ↦ ?_⟩
  rw [dotProduct_diffusionMatrix_mulVec, Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.smul_mulVec]; ring)

/-- Smooth confining potential $V : \mathbb{R}^d \to \mathbb{R}$: $V \in C^\infty(\mathbb{R}^d)$,
$\lim_{|x| \to \infty} V(x) = +\infty$ along the cocompact filter, and $e^{-\beta V} \in
L^1(\mathbb{R}^d)$ for every $\beta > 0$. -/
def IsConfiningPotential {d : ℕ} (V : (Fin d → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) V ∧
    Filter.Tendsto V (Filter.cocompact (Fin d → ℝ)) Filter.atTop ∧
    ∀ β : ℝ, 0 < β →
      Integrable (fun x : Fin d → ℝ ↦ Real.exp (-β * V x)) (volume : Measure (Fin d → ℝ))

/-- Definitional proposition equality for `IsConfiningPotential`. -/
theorem isConfiningPotential_def {d : ℕ} (V : (Fin d → ℝ) → ℝ) :
    IsConfiningPotential V =
      (ContDiff ℝ (⊤ : ℕ∞) V ∧
        Filter.Tendsto V (Filter.cocompact (Fin d → ℝ)) Filter.atTop ∧
        ∀ β : ℝ, 0 < β →
          Integrable (fun x : Fin d → ℝ ↦ Real.exp (-β * V x))
            (volume : Measure (Fin d → ℝ))) := by rfl

/-- Logical characterization of `IsConfiningPotential`. -/
@[simp, grind =] theorem isConfiningPotential_iff {d : ℕ} (V : (Fin d → ℝ) → ℝ) :
    IsConfiningPotential V ↔
      ContDiff ℝ (⊤ : ℕ∞) V ∧
        Filter.Tendsto V (Filter.cocompact (Fin d → ℝ)) Filter.atTop ∧
        ∀ β : ℝ, 0 < β →
          Integrable (fun x : Fin d → ℝ ↦ Real.exp (-β * V x))
            (volume : Measure (Fin d → ℝ)) := by rfl

/-- The harmonic quadratic potential $V(x) = \frac{1}{2}\sum_{i=1}^d x_i^2$ is a smooth confining
potential in every dimension $d \ge 0$. -/
theorem isConfiningPotential_quadratic (d : ℕ) :
    IsConfiningPotential (fun x : Fin d → ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2) := by
  rw [isConfiningPotential_iff]
  refine ⟨isAdmissibleObservable_halfSumSq.contDiff, ?_, fun β hβ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [cocompact_eq_bot]
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      refine tendsto_atTop_mono (fun x : Fin d → ℝ ↦ ?_)
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
          ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop))
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hnorm : ‖x‖ ≤ √(∑ i : Fin d, x i ^ 2) :=
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
      dsimp only [Function.comp_apply]
      calc
        ‖x‖ ^ 2 ≤ (√(∑ i : Fin d, x i ^ 2)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg x]) hnorm
        _ = ∑ i : Fin d, x i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))
  · have hprod : (fun x : Fin d → ℝ ↦ Real.exp (-β * ((1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2))) =
        fun x ↦ ∏ i : Fin d, Real.exp (-(β / 2) * x i ^ 2) := funext fun x ↦ by
      rw [← Real.exp_sum]; congr 1; rw [← Finset.mul_sum]; ring
    rw [hprod]
    exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (half_pos hβ)

/-- Row-wise Euclidean divergence of a matrix field $A : \mathbb{R}^d \to
\mathrm{Matrix}\,r\,(\mathrm{Fin}\,d)\,\mathbb{R}$:
$(\nabla \cdot A)_j(x) := \sum_{i=1}^d \partial_i A_{ji}(x)$. -/
noncomputable def euclideanRowDiv {d : ℕ} {r : Type*}
    (A : (Fin d → ℝ) → Matrix r (Fin d) ℝ) (x : Fin d → ℝ) (j : r) : ℝ :=
  ∑ i : Fin d, coordPartial i (fun y ↦ A y j i) x

/-- Definitional function equality for `euclideanRowDiv`. -/
theorem euclideanRowDiv_def {d : ℕ} {r : Type*}
    (A : (Fin d → ℝ) → Matrix r (Fin d) ℝ) :
    euclideanRowDiv A = fun x j ↦ ∑ i : Fin d, coordPartial i (fun y ↦ A y j i) x := by rfl

/-- Pointwise evaluation of `euclideanRowDiv`. -/
@[simp, grind =] theorem euclideanRowDiv_apply {d : ℕ} {r : Type*}
    (A : (Fin d → ℝ) → Matrix r (Fin d) ℝ) (x : Fin d → ℝ) (j : r) :
    euclideanRowDiv A x j = ∑ i : Fin d, coordPartial i (fun y ↦ A y j i) x := by rfl

/-- The row-wise Euclidean divergence of any constant matrix field vanishes identically. -/
@[simp] theorem euclideanRowDiv_const {d : ℕ} {r : Type*} (C : Matrix r (Fin d) ℝ) :
    euclideanRowDiv (fun _ : Fin d → ℝ ↦ C) = 0 := by ext x j; simp [coordPartial_const]

/-- Noise-induced drift correction vector
$\nabla \cdot (\sigma\sigma^\top) - \sigma\,(\nabla \cdot \sigma^\top)$ governing conversions
between multiplicative stochastic integral conventions. -/
noncomputable def noiseDriftCorrection {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  euclideanRowDiv (diffusionMatrix σ) x - σ x *ᵥ euclideanRowDiv (fun y ↦ (σ y).transpose) x

/-- Definitional function equality for `noiseDriftCorrection`. -/
theorem noiseDriftCorrection_def {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    noiseDriftCorrection σ = fun x ↦
      euclideanRowDiv (diffusionMatrix σ) x -
        σ x *ᵥ euclideanRowDiv (fun y ↦ (σ y).transpose) x := by rfl

/-- Pointwise evaluation of `noiseDriftCorrection`. -/
@[simp, grind =] theorem noiseDriftCorrection_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    noiseDriftCorrection σ x =
      euclideanRowDiv (diffusionMatrix σ) x -
        σ x *ᵥ euclideanRowDiv (fun y ↦ (σ y).transpose) x := by rfl

private lemma coordPartial_mul_at_nc {d : ℕ} (i : Fin d) {F G : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    coordPartial i (fun y ↦ F y * G y) x =
      coordPartial i F x * G x + F x * coordPartial i G x := by
  simpa [coordPartial_apply, vecFieldAct_apply] using
    vecFieldAct_mul (fun _ ↦ Pi.single i (1 : ℝ)) hF hG

private lemma coordPartial_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι) (i : Fin d)
    {F : ι → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    coordPartial i (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, coordPartial i (F k) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [coordPartial_const]
  | @insert a s ha ih =>
    have ha_diff : LineDifferentiableAt ℝ (F a) x (Pi.single i (1 : ℝ)) :=
      (hF a (Finset.mem_insert_self a s)).lineDifferentiableAt
    have hs_diff : LineDifferentiableAt ℝ (fun y ↦ ∑ k ∈ s, F k y) x (Pi.single i (1 : ℝ)) :=
      (DifferentiableAt.fun_sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)).lineDifferentiableAt
    simp only [Finset.sum_insert ha]
    have hadd := vecFieldAct_add_of_lineDifferentiableAt
      (fun _ : Fin d → ℝ ↦ Pi.single i (1 : ℝ)) ha_diff hs_diff
    simp only [vecFieldAct_apply, ← coordPartial_apply] at hadd
    rw [hadd, ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]

/-- Coordinate expansion of `noiseDriftCorrection` for an entrywise $C^1$ volatility field:
$\bigl[\nabla\cdot(\sigma\sigma^\top) - \sigma(\nabla\cdot\sigma^\top)\bigr]_j(x) =
\sum_{i=1}^d \sum_{\ell=1}^m (\partial_i \sigma_{j\ell})(x)\,\sigma_{i\ell}(x)$. -/
theorem noiseDriftCorrection_apply_eq_sum {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), ContDiff ℝ 1 (fun y ↦ σ y i ℓ))
    (x : Fin d → ℝ) (j : Fin d) :
    noiseDriftCorrection σ x j =
      ∑ i : Fin d, ∑ ℓ : Fin m, coordPartial i (fun y ↦ σ y j ℓ) x * σ x i ℓ := by
  have hdiff : ∀ (a : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y a ℓ) x :=
    fun a ℓ ↦ (hσ a ℓ).differentiable one_ne_zero x
  have hrow1 : euclideanRowDiv (diffusionMatrix σ) x j =
      ∑ i : Fin d, ∑ ℓ : Fin m,
        (coordPartial i (fun y ↦ σ y j ℓ) x * σ x i ℓ +
          σ x j ℓ * coordPartial i (fun y ↦ σ y i ℓ) x) := by
    rw [euclideanRowDiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hentry : (fun y ↦ diffusionMatrix σ y j i) =
        fun y ↦ ∑ ℓ : Fin m, σ y j ℓ * σ y i ℓ :=
      funext fun y ↦ diffusionMatrix_entry σ y j i
    rw [hentry]
    have hsum := coordPartial_finset_sum Finset.univ i (x := x)
      (F := fun ℓ y ↦ σ y j ℓ * σ y i ℓ) (fun ℓ _ ↦ (hdiff j ℓ).mul (hdiff i ℓ))
    rw [hsum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ coordPartial_mul_at_nc i (hdiff j ℓ) (hdiff i ℓ)
  have hrow2 : (σ x *ᵥ euclideanRowDiv (fun y ↦ (σ y).transpose) x) j =
      ∑ i : Fin d, ∑ ℓ : Fin m, σ x j ℓ * coordPartial i (fun y ↦ σ y i ℓ) x := by
    simp only [Matrix.mulVec, dotProduct, euclideanRowDiv_apply, Matrix.transpose_apply,
      Finset.mul_sum]
    exact Finset.sum_comm
  simp only [noiseDriftCorrection_apply, Pi.sub_apply, hrow1, hrow2, Finset.sum_add_distrib]
  ring

/-- For a constant volatility matrix, `noiseDriftCorrection` vanishes identically. -/
@[simp] theorem noiseDriftCorrection_const {d m : ℕ} (C : Matrix (Fin d) (Fin m) ℝ) :
    noiseDriftCorrection (fun _ : Fin d → ℝ ↦ C) = 0 := by
  ext x j; simp [noiseDriftCorrection_apply, diffusionMatrix_def, euclideanRowDiv_const]

/-- Conversion dictionary translating the drift $B$ of the SDE
$dX_t = B(X_t)\,dt + \sqrt{2}\,\sigma(X_t) \circ_\lambda dW_t$ into the equivalent drift under
the $\gamma$-interpretation:
$\widetilde{B}(x) = B(x) + 2(\lambda - \gamma)\bigl(\nabla\cdot(\sigma\sigma^\top)(x) -
\sigma(x)\,\nabla\cdot\sigma^\top(x)\bigr)$. -/
noncomputable def noiseConvertedDrift {d m : ℕ} (lam gam : ℝ)
    (B : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  B x + (2 * (lam - gam)) • noiseDriftCorrection σ x

/-- Definitional function equality for `noiseConvertedDrift`. -/
theorem noiseConvertedDrift_def {d m : ℕ} (lam gam : ℝ)
    (B : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    noiseConvertedDrift lam gam B σ =
      fun x ↦ B x + (2 * (lam - gam)) • noiseDriftCorrection σ x := by rfl

/-- Pointwise evaluation of `noiseConvertedDrift`. -/
@[simp, grind =] theorem noiseConvertedDrift_apply {d m : ℕ} (lam gam : ℝ)
    (B : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) :
    noiseConvertedDrift lam gam B σ x =
      B x + (2 * (lam - gam)) • noiseDriftCorrection σ x := by rfl

/-- Converting a noise interpretation to itself leaves the drift unchanged. -/
@[simp] theorem noiseConvertedDrift_self {d m : ℕ} (lam : ℝ)
    (B : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    noiseConvertedDrift lam lam B σ = B := by ext x j; simp

/-- Transitivity (cocycle law) of noise conversion: converting $\lambda \to \mu$ and then
$\mu \to \gamma$ agrees with converting directly $\lambda \to \gamma$. -/
theorem noiseConvertedDrift_trans {d m : ℕ} (lam mu gam : ℝ)
    (B : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    noiseConvertedDrift mu gam (noiseConvertedDrift lam mu B σ) σ =
      noiseConvertedDrift lam gam B σ := by ext x j; simp [noiseConvertedDrift_apply]; ring

/-- For constant volatility (additive noise), all stochastic integral interpretations coincide. -/
@[simp] theorem noiseConvertedDrift_const_vol {d m : ℕ} (lam gam : ℝ)
    (B : (Fin d → ℝ) → Fin d → ℝ) (C : Matrix (Fin d) (Fin m) ℝ) :
    noiseConvertedDrift lam gam B (fun _ ↦ C) = B := by ext x j; simp

/-- Stratonovich-to-Itô conversion ($\lambda = 1/2$, $\gamma = 0$) adds exactly one copy of
`noiseDriftCorrection`. -/
theorem noiseConvertedDrift_stratonovich_to_ito {d m : ℕ}
    (B : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) :
    noiseConvertedDrift (1 / 2 : ℝ) 0 B σ x = B x + noiseDriftCorrection σ x := by
  ext j; simp [noiseConvertedDrift_apply]

/-- Klimontovich-to-Itô conversion ($\lambda = 1$, $\gamma = 0$) adds twice
`noiseDriftCorrection`. -/
theorem noiseConvertedDrift_klimontovich_to_ito {d m : ℕ}
    (B : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) :
    noiseConvertedDrift 1 0 B σ x = B x + (2 : ℝ) • noiseDriftCorrection σ x := by
  ext j; simp [noiseConvertedDrift_apply]

/-- Euclidean coordinate gradient $(\nabla V)_i(x) := (\partial_i V)(x)$ on
$\mathrm{Fin}\,d \to \mathbb{R}$. -/
noncomputable def euclidGrad {d : ℕ} (V : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  coordPartial i V x

/-- Definitional function equality for `euclidGrad`. -/
theorem euclidGrad_def {d : ℕ} (V : (Fin d → ℝ) → ℝ) :
    euclidGrad V = fun x i ↦ coordPartial i V x := by rfl

/-- Pointwise evaluation of `euclidGrad`. -/
@[simp, grind =] theorem euclidGrad_apply {d : ℕ} (V : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (i : Fin d) : euclidGrad V x i = coordPartial i V x := by rfl

/-- Equivalent Itô drift of the generalized $\lambda$-Langevin SDE
$dX_t = -\sigma(X_t)\sigma(X_t)^\top \nabla V(X_t)\,dt + \sqrt{2}\,\sigma(X_t)\circ_\lambda dW_t$.
-/
noncomputable def langevinLambdaDrift {d m : ℕ} (lam : ℝ)
    (V : (Fin d → ℝ) → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  noiseConvertedDrift lam 0 (fun y ↦ -(diffusionMatrix σ y *ᵥ euclidGrad V y)) σ x

/-- Definitional function equality for `langevinLambdaDrift`. -/
theorem langevinLambdaDrift_def {d m : ℕ} (lam : ℝ)
    (V : (Fin d → ℝ) → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    langevinLambdaDrift lam V σ =
      fun x ↦ noiseConvertedDrift lam 0 (fun y ↦ -(diffusionMatrix σ y *ᵥ euclidGrad V y)) σ x := by
  rfl

/-- Pointwise evaluation of `langevinLambdaDrift`. -/
@[simp, grind =] theorem langevinLambdaDrift_apply {d m : ℕ} (lam : ℝ)
    (V : (Fin d → ℝ) → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    langevinLambdaDrift lam V σ x =
      noiseConvertedDrift lam 0 (fun y ↦ -(diffusionMatrix σ y *ᵥ euclidGrad V y)) σ x := by rfl

/-- Infinitesimal generator of the generalized $\lambda$-Langevin SDE
$dX_t = -M(X_t)\nabla V(X_t)\,dt + \sqrt{2}\,\sigma(X_t)\circ_\lambda dW_t$. -/
noncomputable def langevinLambdaGenerator {d m : ℕ} (lam : ℝ)
    (V : (Fin d → ℝ) → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  multivariateDiffusionGenerator
    (langevinLambdaDrift lam V σ) (fun y ↦ (2 : ℝ) • diffusionMatrix σ y) f x

/-- Definitional function equality for `langevinLambdaGenerator`. -/
theorem langevinLambdaGenerator_def {d m : ℕ} (lam : ℝ)
    (V : (Fin d → ℝ) → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    langevinLambdaGenerator lam V σ f =
      multivariateDiffusionGenerator
        (langevinLambdaDrift lam V σ) (fun y ↦ (2 : ℝ) • diffusionMatrix σ y) f := by rfl

/-- Pointwise evaluation of `langevinLambdaGenerator`. -/
@[simp, grind =] theorem langevinLambdaGenerator_apply {d m : ℕ} (lam : ℝ)
    (V : (Fin d → ℝ) → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    langevinLambdaGenerator lam V σ f x =
      multivariateDiffusionGenerator
        (langevinLambdaDrift lam V σ) (fun y ↦ (2 : ℝ) • diffusionMatrix σ y) f x := by rfl

/-- `langevinLambdaGenerator` annihilates constant observables. -/
@[simp] theorem langevinLambdaGenerator_const {d m : ℕ} (lam : ℝ)
    (V : (Fin d → ℝ) → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (c : ℝ) :
    langevinLambdaGenerator lam V σ (fun _ ↦ c) = 0 := by
  rw [langevinLambdaGenerator_def, multivariateDiffusionGenerator_const]

/-- Explicit coordinate expansion of `langevinLambdaGenerator`: the $\sqrt{2}\,\sigma$ volatility
scaling cancels the $\frac{1}{2}$ factor, yielding second-order symbol
$M^{ij}\partial_i\partial_j f$. -/
theorem langevinLambdaGenerator_eq_coord_sum {d m : ℕ} (lam : ℝ)
    (V : (Fin d → ℝ) → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    langevinLambdaGenerator lam V σ f x =
      ∑ i : Fin d, langevinLambdaDrift lam V σ x i * coordPartial i f x +
        ∑ i : Fin d, ∑ j : Fin d,
          diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x := by
  rw [langevinLambdaGenerator_apply, multivariateDiffusionGenerator_apply]; congr 1
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Bilinear carré du champ of `langevinLambdaGenerator` on $C^2(\mathbb{R}^d)$ observables:
$\Gamma(f, g)(x) = \sum_{i, j} M^{ij}(x)\,\partial_i f(x)\,\partial_j g(x)$, independent of the
noise parameter $\lambda$. -/
theorem bilinearCarreDuChamp_langevinLambdaGenerator {d m : ℕ} (lam : ℝ)
    (V : (Fin d → ℝ) → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Fin d → ℝ) :
    bilinearCarreDuChamp (langevinLambdaGenerator lam V σ) f g x =
      ∑ i : Fin d, ∑ j : Fin d,
        diffusionMatrix σ x i j * coordPartial i f x * coordPartial j g x := by
  have hfn : langevinLambdaGenerator lam V σ =
      multivariateDiffusionGenerator
        (langevinLambdaDrift lam V σ) (fun y ↦ (2 : ℝ) • diffusionMatrix σ y) :=
    funext (langevinLambdaGenerator_def lam V σ)
  have hsym : (((2 : ℝ) • diffusionMatrix σ x)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, (diffusionMatrix_isSymm σ x).eq]
  rw [hfn, bilinearCarreDuChamp_multivariateDiffusionGenerator_of_isSymm _ hf hg hsym]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end Papers.arxiv_2511_03347
end
