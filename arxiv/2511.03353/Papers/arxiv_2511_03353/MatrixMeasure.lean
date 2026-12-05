module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
public import Papers.arxiv_2511_03353.PeriodicDesign

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Covariance, Autocorrelation, Positive Semidefinite Matrix Measures, and Trace Diagonalization

Formalization of Section 2.4 (`eq:defCcx`, `eq:defGx`, `eq:G0Gx`) and the matrix-measure trace
decomposition and spectral diagonalization of Section 2.5 (`eq:tCs`, `quadraticCs`) of
`arXiv:2511.03353v1` (`localopt_with_CM_all.tex`):
- Section 2.4: `covMatrix`, `autocorrMatrix`, `covMatrix_apply_eq_integral`,
  `trace_covMatrix_eq_integral`, `autocorrMatrix_symm`, `autocorrMatrix_neg`,
  `covMatrix_eq_two_sub_autocorr`, `autocorrMatrix_posSemidef`.
- Section 2.5: `PosSemidefMatrixMeasure`, `signedIntegral`, `signedIntegral_add`,
  `signedIntegral_smul`, `signedIntegral_eq_integral_rnDeriv`, `signedIntegral_toSignedMeasure`,
  `signedIntegral_measure_add`, `signedIntegral_measure_smul`, `signedIntegral_measure_sub`,
  `signedIntegral_measure_finset_sum`, `PosSemidefMatrixMeasure.diagMeasure`,
  `PosSemidefMatrixMeasure.traceMeasure`, `PosSemidefMatrixMeasure.traceDeriv`,
  `ae_posSemidef_and_trace_one_traceDeriv`, `eigVal1`, `eigVal2`, `eigVec1`, `eigVec2`,
  `sum_mul_posSemidef_trace_one`, `sum_signedIntegral_eq_integral_eig`.
-/

public section

namespace Papers.arxiv_2511_03353

open MeasureTheory Complex Filter Topology
open scoped InnerProductSpace NNReal ENNReal Matrix ComplexOrder

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev SM2 := MeasureTheory.SignedMeasure R2

/-! ### Part 1: Covariance `C_x` and Autocorrelation `R_x` (Section 2.4) -/

section CovarianceAndAutocorrelation

/-- Covariance matrix `C_x = (1 / N²) ∑_{x' ∈ A₂ / N A₂} (p(x' + x) - p(x')) (p(x' + x) - p(x'))ᵀ`
from `eq:defCcx`. -/
noncomputable def covMatrix (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2))
    (x : hexSubmodule) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ ((N : ℝ) ^ 2)⁻¹ *
    ∑ x' ∈ periodFundDomain N, (p (x' + x) - p x') a * (p (x' + x) - p x') b

theorem covMatrix_def (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) (x : hexSubmodule) :
    covMatrix N p x = Matrix.of fun a b ↦ ((N : ℝ) ^ 2)⁻¹ *
      ∑ x' ∈ periodFundDomain N, (p (x' + x) - p x') a * (p (x' + x) - p x') b := by rfl

@[simp]
theorem covMatrix_apply (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2))
    (x : hexSubmodule) (a b : Fin 2) :
    covMatrix N p x a b = ((N : ℝ) ^ 2)⁻¹ *
      ∑ x' ∈ periodFundDomain N, (p (x' + x) - p x') a * (p (x' + x) - p x') b := by rfl

/-- Autocorrelation matrix
`R_x = (1 / (2 N²)) ∑_{x' ∈ A₂ / N A₂} (p(x' + x) p(x')ᵀ + p(x') p(x' + x)ᵀ)` from `eq:defGx`. -/
noncomputable def autocorrMatrix (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2))
    (x : hexSubmodule) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ (2 * (N : ℝ) ^ 2)⁻¹ *
    ∑ x' ∈ periodFundDomain N, (p (x' + x) a * p x' b + p x' a * p (x' + x) b)

theorem autocorrMatrix_def (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2))
    (x : hexSubmodule) :
    autocorrMatrix N p x = Matrix.of fun a b ↦ (2 * (N : ℝ) ^ 2)⁻¹ *
      ∑ x' ∈ periodFundDomain N, (p (x' + x) a * p x' b + p x' a * p (x' + x) b) := by rfl

@[simp]
theorem autocorrMatrix_apply (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2))
    (x : hexSubmodule) (a b : Fin 2) :
    autocorrMatrix N p x a b = (2 * (N : ℝ) ^ 2)⁻¹ *
      ∑ x' ∈ periodFundDomain N, (p (x' + x) a * p x' b + p x' a * p (x' + x) b) := by rfl

/-- Entry `(a, b)` of `covMatrix N p x` equals `∫ u, u a * u b ∂Q_x(u)`. -/
theorem covMatrix_apply_eq_integral (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2))
    (x : hexSubmodule) (a b : Fin 2) :
    covMatrix N p x a b = ∫ u, u a * u b ∂(relDispMeasure N p x) := by
  rw [covMatrix_apply, integral_relDispMeasure, smul_eq_mul]

/-- The trace of `covMatrix N p x` equals the second moment `∫ ‖u‖² dQ_x(u)` (`eq:G0Gx`). -/
theorem trace_covMatrix_eq_integral (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2))
    (x : hexSubmodule) : (covMatrix N p x).trace = ∫ u, ‖u‖ ^ 2 ∂(relDispMeasure N p x) := by
  rw [Matrix.trace_fin_two, covMatrix_apply, covMatrix_apply, integral_relDispMeasure, smul_eq_mul,
    ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun _ _ ↦ ?_)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq]

/-- `autocorrMatrix N p x` is symmetric. -/
theorem autocorrMatrix_symm (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2))
    (x : hexSubmodule) : (autocorrMatrix N p x).transpose = autocorrMatrix N p x := by
  ext a b; simp only [Matrix.transpose_apply, autocorrMatrix_apply]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- `autocorrMatrix N p` is even in `x` for `N A₂`-periodic `p`. -/
theorem autocorrMatrix_neg {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p)
    (x : hexSubmodule) : autocorrMatrix N p (-x) = autocorrMatrix N p x := by
  ext a b; simp only [autocorrMatrix_apply]; congr 1
  rw [← sum_periodFundDomain_add_right hN (fun y z ↦ by
    rw [show y + N • z + -x = (y + -x) + N • z by abel, hp, hp]) x]
  exact Finset.sum_congr rfl fun x' _ ↦ by rw [show x' + x + -x = x' by abel]; ring

/-- Identity (`eq:G0Gx`): `C_x = 2 (R_0 - R_x)` for `N A₂`-periodic `p`. -/
theorem covMatrix_eq_two_sub_autocorr {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p)
    (x : hexSubmodule) :
    covMatrix N p x = (2 : ℝ) • (autocorrMatrix N p 0 - autocorrMatrix N p x) := by
  ext a b
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, covMatrix_apply,
    autocorrMatrix_apply, add_zero]
  have hshift := sum_periodFundDomain_add_right (g := fun y ↦ p y a * p y b) hN
    (fun y z ↦ by simp only [hp y z]) x
  rw [show ∑ x' ∈ periodFundDomain N, (p (x' + x) - p x') a * (p (x' + x) - p x') b =
      (∑ x' ∈ periodFundDomain N, p (x' + x) a * p (x' + x) b +
        ∑ x' ∈ periodFundDomain N, p x' a * p x' b) -
        ∑ x' ∈ periodFundDomain N, (p (x' + x) a * p x' b + p x' a * p (x' + x) b) by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [PiLp.sub_apply]; ring,
    hshift, show ∑ x' ∈ periodFundDomain N, (p x' a * p x' b + p x' a * p x' b) =
      2 * ∑ x' ∈ periodFundDomain N, p x' a * p x' b by rw [Finset.sum_add_distrib, two_mul],
    mul_inv]; ring

/-- The autocorrelation `R` is matrix positive semidefinite (Section 2.4). -/
theorem autocorrMatrix_posSemidef {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p)
    (S : Finset hexSubmodule) (h : hexSubmodule → ℂ) :
    Matrix.PosSemidef (Matrix.of fun a b : Fin 2 ↦
      ∑ x ∈ S, ∑ y ∈ S, h x * star (h y) * (autocorrMatrix N p (x - y) a b : ℂ)) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun c ↦ ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', Complex.star_def,
      Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hR : autocorrMatrix N p (y - x) b a = autocorrMatrix N p (x - y) a b := by
      rw [show y - x = -(x - y) by abel, autocorrMatrix_neg hN hp]
      simpa [Matrix.transpose_apply] using
        congrFun (congrFun (autocorrMatrix_symm N p (x - y)) a) b
    rw [hR]; ring
  · have hshift : ∀ x y a b, (autocorrMatrix N p (x - y) a b : ℂ) =
        (((2 * (N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ x' ∈ periodFundDomain N,
          ((p (x' + x) a : ℂ) * (p (x' + y) b : ℂ) + (p (x' + y) a : ℂ) * (p (x' + x) b : ℂ)) :=
      fun x y a b ↦ by
        rw [autocorrMatrix_apply, ← sum_periodFundDomain_add_right hN (fun u z ↦ by
          rw [show u + N • z + (x - y) = (u + (x - y)) + N • z by abel, hp, hp]) y]
        push_cast; exact congrArg _ (Finset.sum_congr rfl fun x' _ ↦ by
          rw [show x' + y + (x - y) = x' + x by abel])
    let A : hexSubmodule → ℂ := fun x' ↦
      ∑ x ∈ S, h x * (star (c 0) * (p (x' + x) 0 : ℂ) + star (c 1) * (p (x' + x) 1 : ℂ))
    let B : hexSubmodule → ℂ := fun x' ↦
      ∑ x ∈ S, h x * (c 0 * (p (x' + x) 0 : ℂ) + c 1 * (p (x' + x) 1 : ℂ))
    have hterm : ∀ x', A x' * star (A x') + B x' * star (B x') =
        ∑ x ∈ S, ∑ y ∈ S, h x * star (h y) * ∑ a : Fin 2, ∑ b : Fin 2,
          star (c a) * ((p (x' + x) a : ℂ) * (p (x' + y) b : ℂ) +
            (p (x' + y) a : ℂ) * (p (x' + x) b : ℂ)) * c b := fun x' ↦ by
      simp only [A, B, Fin.sum_univ_two, star_sum, star_add, star_mul', Complex.star_def,
        Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.sum_mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show star c ⬝ᵥ (Matrix.of fun a b : Fin 2 ↦ ∑ x ∈ S, ∑ y ∈ S,
          h x * star (h y) * (autocorrMatrix N p (x - y) a b : ℂ)) *ᵥ c =
        (((2 * (N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
          ∑ x' ∈ periodFundDomain N, (A x' * star (A x') + B x' * star (B x')) by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, hshift, hterm,
        Fin.sum_univ_two, mul_add, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]; arg 2; ext x; rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hnnR : ∀ r : ℝ, 0 ≤ r → (0 : ℂ) ≤ (r : ℂ) := fun r hr ↦
      Complex.le_def.mpr ⟨by simpa using hr, rfl⟩
    refine mul_nonneg (hnnR _ (by positivity)) (Finset.sum_nonneg fun x' _ ↦ add_nonneg ?_ ?_) <;>
      · rw [Complex.star_def, Complex.mul_conj]; exact hnnR _ (Complex.normSq_nonneg _)

end CovarianceAndAutocorrelation

/-! ### Part 2: `PosSemidefMatrixMeasure`, Trace Measure, Trace Derivative & Diagonalization -/

section MatrixMeasureAndDiagonalization

/-- An `S₂⁺`-valued Borel measure supported on `dualVoronoiCell` (`Ω`) (Section 2.5). -/
structure PosSemidefMatrixMeasure where
  /-- Matrix entries as Borel signed measures on `ℝ²`. -/
  entry : Fin 2 → Fin 2 → MeasureTheory.SignedMeasure (EuclideanSpace ℝ (Fin 2))
  /-- Symmetry of the matrix-valued measure. -/
  symm : ∀ a b, entry a b = entry b a
  /-- Positive semidefiniteness on every measurable set. -/
  posSemidef : ∀ s, MeasurableSet s → Matrix.PosSemidef (fun a b ↦ entry a b s)
  /-- Support contained in the dual Voronoi cell `Ω`. -/
  support_subset : ∀ a b s, MeasurableSet s → Disjoint s dualVoronoiCell → entry a b s = 0

/-- Integration of a real-valued function against a `SignedMeasure` via its Jordan decomposition. -/
noncomputable def signedIntegral (s : MeasureTheory.SignedMeasure (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ ω, f ω ∂s.toJordanDecomposition.posPart - ∫ ω, f ω ∂s.toJordanDecomposition.negPart

theorem signedIntegral_def (s : MeasureTheory.SignedMeasure (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    signedIntegral s f =
      ∫ ω, f ω ∂s.toJordanDecomposition.posPart - ∫ ω, f ω ∂s.toJordanDecomposition.negPart := by
  rfl

private lemma isFiniteMeasure_jordan (s : SM2) :
    IsFiniteMeasure s.toJordanDecomposition.posPart ∧
      IsFiniteMeasure s.toJordanDecomposition.negPart :=
  ⟨⟨lt_of_le_of_lt (le_self_add (b := s.toJordanDecomposition.negPart Set.univ)) (by simp)⟩,
   ⟨lt_of_le_of_lt (le_add_self (a := s.toJordanDecomposition.negPart Set.univ)
     (b := s.toJordanDecomposition.posPart Set.univ)) (by simp)⟩⟩

/-- Bounded measurable real functions on `ℝ²` are integrable against any finite measure. -/
theorem integrable_of_measurable_bdd {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ ω, |f ω| ≤ C) :
    Integrable f μ := by
  rcases hf_bdd with ⟨C, hC⟩
  exact Integrable.of_bound hf_meas.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

private lemma integrable_mul_of_bdd {μ : Measure R2} {f g : R2 → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ ω, |f ω| ≤ C) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  rcases hf_bdd with ⟨C, hC⟩
  refine Integrable.mono (hg.norm.const_mul (max C 0))
    (hf_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right C 0),
    Real.norm_eq_abs, abs_abs]
  exact mul_le_mul_of_nonneg_right ((hC ω).trans (le_max_left C 0)) (abs_nonneg _)

/-- Coordinate products of bounded measurable `ℝ²`-valued functions are bounded and measurable. -/
theorem coord_prod_meas_bdd {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ ω, ‖f ω‖ ≤ C) (a b : Fin 2) :
    Measurable (fun ω ↦ f ω a * f ω b) ∧ ∃ B, ∀ ω, |f ω a * f ω b| ≤ B := by
  rcases hf_bdd with ⟨C, hC⟩
  refine ⟨((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) a).measurable.comp hf_meas).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) b).measurable.comp hf_meas),
    (max C 0) ^ 2, fun ω ↦ ?_⟩
  have hcb : ∀ i : Fin 2, |f ω i| ≤ max C 0 := fun i ↦
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (f ω) i).trans ((hC ω).trans (le_max_left C 0))
  rw [abs_mul, sq]; exact mul_le_mul (hcb a) (hcb b) (abs_nonneg _) (le_max_right C 0)

/-- Linearity of `signedIntegral` under addition of bounded measurable functions. -/
theorem signedIntegral_add (s : MeasureTheory.SignedMeasure (EuclideanSpace ℝ (Fin 2)))
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ ω, |f ω| ≤ C)
    (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ ω, |g ω| ≤ C) :
    signedIntegral s (fun ω ↦ f ω + g ω) = signedIntegral s f + signedIntegral s g := by
  have ⟨_, _⟩ := isFiniteMeasure_jordan s
  rw [signedIntegral_def, signedIntegral_def, signedIntegral_def,
    integral_add (integrable_of_measurable_bdd hf_meas hf_bdd)
      (integrable_of_measurable_bdd hg_meas hg_bdd),
    integral_add (integrable_of_measurable_bdd hf_meas hf_bdd)
      (integrable_of_measurable_bdd hg_meas hg_bdd)]; ring

/-- Homogeneity of `signedIntegral` under scalar multiplication of functions. -/
theorem signedIntegral_smul (s : MeasureTheory.SignedMeasure (EuclideanSpace ℝ (Fin 2)))
    (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    signedIntegral s (fun ω ↦ c * f ω) = c * signedIntegral s f := by
  rw [signedIntegral_def, signedIntegral_def, integral_const_mul, integral_const_mul]; ring

/-- Radon–Nikodym representation of `signedIntegral` when `s.totalVariation ≪ μ`. -/
theorem signedIntegral_eq_integral_rnDeriv
    (s : MeasureTheory.SignedMeasure (EuclideanSpace ℝ (Fin 2)))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ] (hac : s.totalVariation ≪ μ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ ω, |f ω| ≤ C) :
    signedIntegral s f = ∫ ω, f ω * s.rnDeriv μ ω ∂μ := by
  have ⟨_, _⟩ := isFiniteMeasure_jordan s
  rcases (SignedMeasure.totalVariation_absolutelyContinuous_iff s μ).mp hac with ⟨hpos, hneg⟩
  set μp := s.toJordanDecomposition.posPart; set μn := s.toJordanDecomposition.negPart
  have hint_rn : ∀ ν : Measure R2, [IsFiniteMeasure ν] →
      Integrable (fun ω ↦ (ν.rnDeriv μ ω).toReal) μ := fun ν _ ↦
    ⟨(Measure.measurable_rnDeriv ν μ).ennreal_toReal.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]
      exact (lintegral_mono fun _ ↦ by
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le).trans_lt
          (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top ν Set.univ))⟩
  have hrw : ∀ (ν : Measure R2), [IsFiniteMeasure ν] → ν ≪ μ →
      ∫ ω, f ω ∂ν = ∫ ω, f ω * (ν.rnDeriv μ ω).toReal ∂μ := fun ν _ hν ↦ by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν μ hν]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ν μ)
      (Measure.rnDeriv_lt_top ν μ)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm])
  rw [signedIntegral_def, hrw μp hpos, hrw μn hneg,
    ← integral_sub (integrable_mul_of_bdd hf_meas hf_bdd (hint_rn μp))
      (integrable_mul_of_bdd hf_meas hf_bdd (hint_rn μn))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    rw [SignedMeasure.rnDeriv_def]; dsimp only [μp, μn]; ring)

/-- `signedIntegral` against a finite positive measure agrees with the Bochner integral. -/
theorem signedIntegral_toSignedMeasure (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure μ] (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    signedIntegral μ.toSignedMeasure f = ∫ ω, f ω ∂μ := by
  rw [signedIntegral_def, SignedMeasure.toJordanDecomposition_eq (j := ⟨μ, 0,
      Measure.MutuallySingular.zero_right⟩) (by
    ext s hs
    simp [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_apply_measurable hs])]
  simp

private lemma totalVariation_ac_of_null {s : SM2} {μ : Measure R2}
    (h : ∀ A, MeasurableSet A → μ A = 0 → s A = 0) : s.totalVariation ≪ μ := by
  rw [SignedMeasure.totalVariation_absolutelyContinuous_iff]
  obtain ⟨i, hi₁, hi₂, hi₃, hpos, hneg⟩ := SignedMeasure.toJordanDecomposition_spec s
  exact ⟨Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ by
      rw [hpos, s.toMeasureOfZeroLE_apply hi₂ hi₁ hA]
      simp [h (i ∩ A) (hi₁.inter hA) (measure_mono_null Set.inter_subset_right hμA)],
    Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ by
      rw [hneg, s.toMeasureOfLEZero_apply hi₃ hi₁.compl hA]
      simp [h (iᶜ ∩ A) (hi₁.compl.inter hA) (measure_mono_null Set.inter_subset_right hμA)]⟩

/-- Additivity of `signedIntegral` in the signed measure for bounded measurable functions. -/
theorem signedIntegral_measure_add
    (s t : MeasureTheory.SignedMeasure (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ ω, |f ω| ≤ C) :
    signedIntegral (s + t) f = signedIntegral s f + signedIntegral t f := by
  let ν : Measure R2 := s.totalVariation + t.totalVariation
  have hst : (s + t).totalVariation ≪ ν := totalVariation_ac_of_null fun A _ hνA ↦ by
    have hs0 : s.totalVariation A = 0 := le_antisymm (hνA ▸ le_self_add) zero_le
    have ht0 : t.totalVariation A = 0 := le_antisymm (hνA ▸ le_add_self) zero_le
    simp [SignedMeasure.null_of_totalVariation_zero s hs0,
      SignedMeasure.null_of_totalVariation_zero t ht0]
  rw [signedIntegral_eq_integral_rnDeriv (s + t) ν hst hf_meas hf_bdd,
    signedIntegral_eq_integral_rnDeriv s ν (Measure.AbsolutelyContinuous.rfl.add_right _)
      hf_meas hf_bdd,
    signedIntegral_eq_integral_rnDeriv t ν (Measure.AbsolutelyContinuous.rfl.add_right' _)
      hf_meas hf_bdd,
    ← integral_add (integrable_mul_of_bdd hf_meas hf_bdd (s.integrable_rnDeriv ν))
      (integrable_mul_of_bdd hf_meas hf_bdd (t.integrable_rnDeriv ν))]
  exact integral_congr_ae ((SignedMeasure.rnDeriv_add s t ν).mono fun ω hω ↦ by
    dsimp only; rw [hω, Pi.add_apply, mul_add])

/-- Homogeneity of `signedIntegral` under scalar multiplication of the signed measure. -/
theorem signedIntegral_measure_smul (r : ℝ)
    (s : MeasureTheory.SignedMeasure (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    signedIntegral (r • s) f = r * signedIntegral s f := by
  rw [signedIntegral_def, signedIntegral_def, SignedMeasure.toJordanDecomposition_smul_real]
  by_cases hr : 0 ≤ r
  · rw [s.toJordanDecomposition.real_smul_posPart_nonneg r hr,
      s.toJordanDecomposition.real_smul_negPart_nonneg r hr,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal r hr]; ring
  · rw [s.toJordanDecomposition.real_smul_posPart_neg r (not_le.mp hr),
      s.toJordanDecomposition.real_smul_negPart_neg r (not_le.mp hr),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal (-r) (by linarith)]; ring

/-- Subtraction law for `signedIntegral` in the signed measure. -/
theorem signedIntegral_measure_sub
    (s t : MeasureTheory.SignedMeasure (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ ω, |f ω| ≤ C) :
    signedIntegral (s - t) f = signedIntegral s f - signedIntegral t f := by
  rw [sub_eq_add_neg, signedIntegral_measure_add s (-t) hf_meas hf_bdd,
    ← neg_one_smul ℝ t, signedIntegral_measure_smul]; ring

/-- Finite-sum additivity of `signedIntegral` in the signed measure. -/
theorem signedIntegral_measure_finset_sum {ι : Type*} (I : Finset ι)
    (s : ι → MeasureTheory.SignedMeasure (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ ω, |f ω| ≤ C) :
    signedIntegral (∑ i ∈ I, s i) f = ∑ i ∈ I, signedIntegral (s i) f := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [signedIntegral_def, SignedMeasure.toJordanDecomposition_zero,
      JordanDecomposition.zero_posPart, JordanDecomposition.zero_negPart]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      signedIntegral_measure_add _ _ hf_meas hf_bdd, ih]

/-- Evaluation of a finite sum of signed measures on a set. -/
theorem finset_sum_signedMeasure_apply {ι : Type*} (I : Finset ι)
    (s : ι → MeasureTheory.SignedMeasure (EuclideanSpace ℝ (Fin 2)))
    (A : Set (EuclideanSpace ℝ (Fin 2))) :
    (∑ i ∈ I, s i) A = ∑ i ∈ I, s i A := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, add_apply, ih]

private lemma zero_le_univ_of_nonneg {s : SM2} (h : ∀ A, MeasurableSet A → 0 ≤ s A) :
    0 ≤[Set.univ] s := fun A hA ↦ by simp [h A hA]

/-- Diagonal entries of a `PosSemidefMatrixMeasure` are nonnegative signed measures. -/
theorem PosSemidefMatrixMeasure.diag_nonneg (Cs : PosSemidefMatrixMeasure) (a : Fin 2) :
    0 ≤[Set.univ] Cs.entry a a :=
  zero_le_univ_of_nonneg fun s hs ↦ (Cs.posSemidef s hs).diag_nonneg

/-- Diagonal positive measure `Cs^{aa}` associated to `Cs : PosSemidefMatrixMeasure`. -/
noncomputable def PosSemidefMatrixMeasure.diagMeasure (Cs : PosSemidefMatrixMeasure)
    (a : Fin 2) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (Cs.entry a a).toMeasureOfZeroLE Set.univ MeasurableSet.univ (Cs.diag_nonneg a)

theorem PosSemidefMatrixMeasure.diagMeasure_def (Cs : PosSemidefMatrixMeasure) (a : Fin 2) :
    Cs.diagMeasure a =
      (Cs.entry a a).toMeasureOfZeroLE Set.univ MeasurableSet.univ (Cs.diag_nonneg a) := by rfl

instance PosSemidefMatrixMeasure.isFiniteMeasure_diagMeasure
    (Cs : PosSemidefMatrixMeasure) (a : Fin 2) : IsFiniteMeasure (Cs.diagMeasure a) := by
  rw [diagMeasure_def]; infer_instance

theorem PosSemidefMatrixMeasure.diagMeasure_toSignedMeasure (Cs : PosSemidefMatrixMeasure)
    (a : Fin 2) : (Cs.diagMeasure a).toSignedMeasure = Cs.entry a a :=
  (Cs.entry a a).toMeasureOfZeroLE_toSignedMeasure (Cs.diag_nonneg a)

theorem PosSemidefMatrixMeasure.signedIntegral_diag (Cs : PosSemidefMatrixMeasure)
    (a : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    signedIntegral (Cs.entry a a) f = ∫ ω, f ω ∂(Cs.diagMeasure a) := by
  rw [← Cs.diagMeasure_toSignedMeasure a, signedIntegral_toSignedMeasure]

/-- Trace measure `tCs = Cs^{00} + Cs^{11}` from `eq:tCs`. -/
noncomputable def PosSemidefMatrixMeasure.traceMeasure (Cs : PosSemidefMatrixMeasure) :
    Measure (EuclideanSpace ℝ (Fin 2)) := Cs.diagMeasure 0 + Cs.diagMeasure 1

theorem PosSemidefMatrixMeasure.traceMeasure_def (Cs : PosSemidefMatrixMeasure) :
    Cs.traceMeasure = Cs.diagMeasure 0 + Cs.diagMeasure 1 := by rfl

instance PosSemidefMatrixMeasure.isFiniteMeasure_traceMeasure (Cs : PosSemidefMatrixMeasure) :
    IsFiniteMeasure Cs.traceMeasure := by rw [traceMeasure_def]; infer_instance

/-- The trace measure `Cs.traceMeasure` is supported on `dualVoronoiCell`. -/
theorem PosSemidefMatrixMeasure.traceMeasure_compl_dualVoronoiCell
    (Cs : PosSemidefMatrixMeasure) : Cs.traceMeasure dualVoronoiCellᶜ = 0 := by
  have hmeas : MeasurableSet (dualVoronoiCellᶜ : Set R2) :=
    (ZLattice.isClosed_voronoiCell dualHexSubmodule).measurableSet.compl
  have hdiag : ∀ a : Fin 2, Cs.diagMeasure a dualVoronoiCellᶜ = 0 := fun a ↦ by
    rw [diagMeasure_def, (Cs.entry a a).toMeasureOfZeroLE_apply (Cs.diag_nonneg a)
      MeasurableSet.univ hmeas]
    simp [Cs.support_subset a a dualVoronoiCellᶜ hmeas disjoint_compl_left]
  rw [traceMeasure_def, FunLike.coe_add, Pi.add_apply, hdiag 0, hdiag 1, add_zero]

/-- Every entry `Cs.entry a b` has total variation absolutely continuous with respect to
`Cs.traceMeasure`. -/
theorem PosSemidefMatrixMeasure.entry_absolutelyContinuous_traceMeasure
    (Cs : PosSemidefMatrixMeasure) (a b : Fin 2) :
    (Cs.entry a b).totalVariation ≪ Cs.traceMeasure :=
  totalVariation_ac_of_null fun t ht htr ↦ by
    have htr' : Cs.diagMeasure 0 t + Cs.diagMeasure 1 t = 0 := by simpa [traceMeasure_def] using htr
    have hdiag0 : ∀ c : Fin 2, Cs.entry c c t = 0 := fun c ↦ by
      have hc : Cs.diagMeasure c t = 0 := by
        fin_cases c
        · exact le_antisymm (htr' ▸ le_self_add) zero_le
        · exact le_antisymm (htr' ▸ le_add_self) zero_le
      have := congrArg ENNReal.toReal hc
      rw [← Measure.real_def, diagMeasure_def, (Cs.entry c c).toMeasureOfZeroLE_real_apply
        (Cs.diag_nonneg c) MeasurableSet.univ ht, Set.univ_inter] at this
      simpa using this
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Cs.posSemidef t ht)).2
    have hplus := hpsd ![1, 1]; have hminus := hpsd ![1, -1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, hdiag0 0, hdiag0 1, Cs.symm 1 0] at hplus hminus
    have he01 : Cs.entry 0 1 t = 0 := by linarith
    fin_cases a <;> fin_cases b
    · exact hdiag0 0
    · exact he01
    · exact (congrArg (fun m : SM2 ↦ m t) (Cs.symm 1 0)).trans he01
    · exact hdiag0 1

/-- Radon–Nikodym trace derivative `dCs / dtCs` (Section 2.5). -/
noncomputable def PosSemidefMatrixMeasure.traceDeriv (Cs : PosSemidefMatrixMeasure)
    (ω : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ (Cs.entry a b).rnDeriv Cs.traceMeasure ω

theorem PosSemidefMatrixMeasure.traceDeriv_def (Cs : PosSemidefMatrixMeasure)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    Cs.traceDeriv ω = Matrix.of fun a b ↦ (Cs.entry a b).rnDeriv Cs.traceMeasure ω := by rfl

@[simp]
theorem PosSemidefMatrixMeasure.traceDeriv_apply (Cs : PosSemidefMatrixMeasure)
    (ω : EuclideanSpace ℝ (Fin 2)) (a b : Fin 2) :
    Cs.traceDeriv ω a b = (Cs.entry a b).rnDeriv Cs.traceMeasure ω := by rfl

private lemma ae_rnDeriv_nonneg_of_zero_le {s : SM2} (hs : 0 ≤[Set.univ] s) (μ : Measure R2) :
    ∀ᵐ ω ∂μ, 0 ≤ s.rnDeriv μ ω := by
  have hj : s.toJordanDecomposition =
      ⟨s.toMeasureOfZeroLE Set.univ MeasurableSet.univ hs, 0,
        Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by
      conv_lhs => rw [← s.toMeasureOfZeroLE_toSignedMeasure hs]
      ext A hA
      simp [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_apply_measurable hA])
  filter_upwards [Measure.rnDeriv_zero μ] with ω h0
  rw [SignedMeasure.rnDeriv_def, hj]; dsimp only
  rw [h0, Pi.zero_apply, ENNReal.toReal_zero, sub_zero]; exact ENNReal.toReal_nonneg

/-- For `Cs.traceMeasure`-a.e. `ω`, `Cs.traceDeriv ω` is positive semidefinite with trace `1`. -/
theorem ae_posSemidef_and_trace_one_traceDeriv (Cs : PosSemidefMatrixMeasure) :
    ∀ᵐ ω ∂Cs.traceMeasure, (Cs.traceDeriv ω).PosSemidef ∧ (Cs.traceDeriv ω).trace = 1 := by
  have htr_eq : Cs.entry 0 0 + Cs.entry 1 1 = Cs.traceMeasure.toSignedMeasure := by
    ext s hs
    simp only [add_apply, Measure.toSignedMeasure_apply_measurable hs,
      ← Cs.diagMeasure_toSignedMeasure 0, ← Cs.diagMeasure_toSignedMeasure 1,
      PosSemidefMatrixMeasure.traceMeasure_def, Measure.real_def,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have htr_one : (Cs.traceMeasure.toSignedMeasure).rnDeriv Cs.traceMeasure =ᵐ[Cs.traceMeasure]
      (fun _ ↦ (1 : ℝ)) :=
    (SignedMeasure.eq_rnDeriv (t := 0) (fun _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ))
      VectorMeasure.MutuallySingular.zero_left (by
        rw [zero_add]; ext s hs
        rw [Measure.toSignedMeasure_apply_measurable hs,
          withDensityᵥ_apply (integrable_const (1 : ℝ)) hs, setIntegral_const, smul_eq_mul,
          mul_one])).symm
  have htrace_ae : ∀ᵐ ω ∂Cs.traceMeasure, (Cs.traceDeriv ω).trace = 1 := by
    filter_upwards [SignedMeasure.rnDeriv_add (Cs.entry 0 0) (Cs.entry 1 1) Cs.traceMeasure,
      htr_one] with ω hadd hone
    rw [htr_eq] at hadd
    simpa [Matrix.trace_fin_two, PosSemidefMatrixMeasure.traceDeriv_apply, Pi.add_apply] using
      hadd.symm.trans hone
  have hquad_q : ∀ q : ℚ × ℚ, ∀ᵐ ω ∂Cs.traceMeasure,
      0 ≤ (q.1 : ℝ) ^ 2 * Cs.traceDeriv ω 0 0 + 2 * (q.1 : ℝ) * (q.2 : ℝ) * Cs.traceDeriv ω 0 1 +
        (q.2 : ℝ) ^ 2 * Cs.traceDeriv ω 1 1 := fun q ↦ by
    set c₀ := (q.1 : ℝ) ^ 2; set c₁ := 2 * (q.1 : ℝ) * (q.2 : ℝ); set c₂ := (q.2 : ℝ) ^ 2
    let sq : SM2 := c₀ • Cs.entry 0 0 + c₁ • Cs.entry 0 1 + c₂ • Cs.entry 1 1
    have hsq_nn : 0 ≤[Set.univ] sq := zero_le_univ_of_nonneg fun A hA ↦ by
      have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Cs.posSemidef A hA)).2
        ![(q.1 : ℝ), (q.2 : ℝ)]
      simp only [sq, c₀, c₁, c₂, add_apply, smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, Pi.star_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Cs.symm 1 0] at hpsd ⊢; linarith
    filter_upwards [ae_rnDeriv_nonneg_of_zero_le hsq_nn Cs.traceMeasure,
      SignedMeasure.rnDeriv_add (c₀ • Cs.entry 0 0 + c₁ • Cs.entry 0 1) (c₂ • Cs.entry 1 1)
        Cs.traceMeasure,
      SignedMeasure.rnDeriv_add (c₀ • Cs.entry 0 0) (c₁ • Cs.entry 0 1) Cs.traceMeasure,
      SignedMeasure.rnDeriv_smul (Cs.entry 0 0) Cs.traceMeasure c₀,
      SignedMeasure.rnDeriv_smul (Cs.entry 0 1) Cs.traceMeasure c₁,
      SignedMeasure.rnDeriv_smul (Cs.entry 1 1) Cs.traceMeasure c₂]
      with ω hnn h1 h2 hs0 hs1 hs2
    dsimp only [sq] at hnn
    rw [h1, Pi.add_apply, h2, Pi.add_apply, hs0, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hnn
    simpa [PosSemidefMatrixMeasure.traceDeriv_apply] using hnn
  filter_upwards [htrace_ae, ae_all_iff.mpr hquad_q] with ω htr hq
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
    ext a b; simp [PosSemidefMatrixMeasure.traceDeriv_apply, Cs.symm b a], fun v ↦ ?_⟩, htr⟩
  have hcont : Continuous (fun p : ℝ × ℝ ↦ p.1 ^ 2 * Cs.traceDeriv ω 0 0 +
      2 * p.1 * p.2 * Cs.traceDeriv ω 0 1 + p.2 ^ 2 * Cs.traceDeriv ω 1 1) := by fun_prop
  have hnn : 0 ≤ v 0 ^ 2 * Cs.traceDeriv ω 0 0 + 2 * v 0 * v 1 * Cs.traceDeriv ω 0 1 +
      v 1 ^ 2 * Cs.traceDeriv ω 1 1 :=
    ((isClosed_le continuous_const hcont).closure_subset_iff.mpr (by
      rintro _ ⟨q, rfl⟩; exact hq q))
      ((Rat.denseRange_cast.prodMap Rat.denseRange_cast) (v 0, v 1))
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
    PosSemidefMatrixMeasure.traceDeriv_apply, Cs.symm 1 0] at hnn ⊢; linarith

/-- Larger eigenvalue `(1 + √((a - d)² + 4 b²)) / 2` of a trace-1 `2 × 2` symmetric matrix. -/
noncomputable def eigVal1 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2)) / 2

theorem eigVal1_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    eigVal1 M = (1 + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2)) / 2 := by rfl

/-- Smaller eigenvalue `(1 - √((a - d)² + 4 b²)) / 2` of a trace-1 `2 × 2` symmetric matrix. -/
noncomputable def eigVal2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 - Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2)) / 2

theorem eigVal2_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    eigVal2 M = (1 - Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2)) / 2 := by rfl

/-- Borel-measurable unit eigenvector corresponding to `eigVal1 M`. -/
noncomputable def eigVec1 (M : Matrix (Fin 2) (Fin 2) ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if M 0 1 = 0 then
    if M 1 1 ≤ M 0 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
  else
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![eigVal1 M - M 1 1, M 0 1]
    ‖w‖⁻¹ • w

/-- Borel-measurable unit eigenvector `planarRot90 (eigVec1 M)` corresponding to `eigVal2 M`. -/
noncomputable def eigVec2 (M : Matrix (Fin 2) (Fin 2) ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarRot90 (eigVec1 M)

theorem eigVec2_def (M : Matrix (Fin 2) (Fin 2) ℝ) : eigVec2 M = planarRot90 (eigVec1 M) := by rfl

theorem eigVal1_add_eigVal2 (M : Matrix (Fin 2) (Fin 2) ℝ) : eigVal1 M + eigVal2 M = 1 := by
  rw [eigVal1_def, eigVal2_def]; ring

theorem eigVal1_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ eigVal1 M := by
  rw [eigVal1_def]; linarith [Real.sqrt_nonneg ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2)]

theorem eigVal2_nonneg_of_posSemidef_trace_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (htr : M.trace = 1) : 0 ≤ eigVal2 M := by
  have hsymm : M 1 0 = M 0 1 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian 0) 1
  have htr' : M 0 0 + M 1 1 = 1 := by simpa [Matrix.trace_fin_two] using htr
  have hdet : 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2 := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2
    by_cases hd0 : M 1 1 = 0
    · have hb0 : M 0 1 = 0 := by
        by_contra hb
        have hval := hq ![1, -(M 0 0 + 1) / (2 * M 0 1)]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one, hsymm, hd0, zero_mul, add_zero] at hval
        have : M 0 0 * 1 + M 0 1 * (-(M 0 0 + 1) / (2 * M 0 1)) +
            -(M 0 0 + 1) / (2 * M 0 1) * (M 0 1 * 1) = -1 := by field_simp [hb]; ring
        linarith
      rw [hd0, hb0]; norm_num
    · have hdpos : 0 < M 1 1 := lt_of_le_of_ne hM.diag_nonneg (Ne.symm hd0)
      have hval := hq ![M 1 1, -M 0 1]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one, hsymm] at hval; nlinarith
  have hsq : Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [eigVal2_def]; linarith

theorem norm_eigVec1 (M : Matrix (Fin 2) (Fin 2) ℝ) : ‖eigVec1 M‖ = 1 := by
  have hunit : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → ‖(WithLp.toLp 2 ![u, v] : R2)‖ = 1 := fun u v huv ↦ by
    have hsq : ‖(WithLp.toLp 2 ![u, v] : R2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simpa [Real.norm_eq_abs] using huv
    nlinarith [norm_nonneg (WithLp.toLp 2 ![u, v] : R2)]
  unfold eigVec1; split_ifs with hb hle
  · exact hunit 1 0 (by norm_num)
  · exact hunit 0 1 (by norm_num)
  · set w : R2 := WithLp.toLp 2 ![eigVal1 M - M 1 1, M 0 1]
    have hw : ‖w‖ ≠ 0 := fun h0 ↦ hb (by rw [show M 0 1 = w 1 from rfl, norm_eq_zero.mp h0]; rfl)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg w), inv_mul_cancel₀ hw]

theorem norm_eigVec2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ‖eigVec2 M‖ = 1 := by
  rw [eigVec2_def, planarRot90.norm_map, norm_eigVec1]

theorem inner_eigVec1_eigVec2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ⟪eigVec1 M, eigVec2 M⟫_ℝ = 0 := by
  rw [eigVec2_def, real_inner_comm, inner_planarRot90_self]

/-- Pointwise spectral quadratic-form identity for a trace-1 `2 × 2` PSD matrix. -/
theorem sum_mul_posSemidef_trace_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (htr : M.trace = 1) (f : EuclideanSpace ℝ (Fin 2)) :
    ∑ a : Fin 2, ∑ b : Fin 2, f a * f b * M a b =
      eigVal1 M * ⟪f, eigVec1 M⟫_ℝ ^ 2 + eigVal2 M * ⟪f, eigVec2 M⟫_ℝ ^ 2 := by
  have hsymm : M 1 0 = M 0 1 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian 0) 1
  have htr' : M 0 0 + M 1 1 = 1 := by simpa [Matrix.trace_fin_two] using htr
  set a := M 0 0; set b := M 0 1; set d := M 1 1
  set Δ := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  have hΔsq : Δ ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hsymm]
  by_cases hb : b = 0
  · have hΔ : Δ = |a - d| := by simp [Δ, hb, Real.sqrt_sq_eq_abs]
    by_cases hle : d ≤ a
    · have hΔ' : Δ = a - d := by rw [hΔ, abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [eigVal1_def, eigVal2_def, show (1 + Δ) / 2 = a by linarith,
        show (1 - Δ) / 2 = d by linarith, eigVec2_def,
        show eigVec1 M = WithLp.toLp 2 ![1, 0] by simp [eigVec1, b, hb, d, a, hle],
        PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [b, hb]; ring
    · have hΔ' : Δ = d - a := by rw [hΔ, abs_of_neg (sub_neg.mpr (not_le.mp hle))]; ring
      rw [eigVal1_def, eigVal2_def, show (1 + Δ) / 2 = d by linarith,
        show (1 - Δ) / 2 = a by linarith, eigVec2_def,
        show eigVec1 M = WithLp.toLp 2 ![0, 1] by simp [eigVec1, b, hb, d, a, hle],
        PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [b, hb]; ring
  · set l₁ := eigVal1 M; set l₂ := eigVal2 M; set w : R2 := WithLp.toLp 2 ![l₁ - d, b]
    have hv1 : eigVec1 M = ‖w‖⁻¹ • w := by simp [eigVec1, b, hb, w, l₁, d]
    have hw_sq : ‖w‖ ^ 2 = (l₁ - d) ^ 2 + b ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w, Real.norm_eq_abs]
    have hw_pos : 0 < ‖w‖ ^ 2 := by rw [hw_sq]; positivity
    have hchar : (l₁ - a) * (l₁ - d) = b ^ 2 := by
      have hd : d = 1 - a := by linarith
      rw [hd] at hΔsq ⊢; rw [show l₁ = (1 + Δ) / 2 from rfl]; linear_combination (1 / 4 : ℝ) * hΔsq
    have hw_mul : ‖w‖ ^ 2 * (f 0 * f 0 * a + f 0 * f 1 * b + (f 1 * f 0 * b + f 1 * f 1 * d)) =
        l₁ * ⟪f, w⟫_ℝ ^ 2 + l₂ * ⟪f, planarRot90 w⟫_ℝ ^ 2 := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two, hw_sq]
      simp only [w, planarRot90_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]
      linear_combination (-(f 0 ^ 2) * (l₁ - d) + f 1 ^ 2 * (l₁ - d) - 2 * f 0 * f 1 * b) * hchar +
        (f 0 ^ 2 * b ^ 2 + f 1 ^ 2 * (l₁ - d) ^ 2 - 2 * f 0 * f 1 * b * (l₁ - d)) *
          (htr' - eigVal1_add_eigVal2 M)
    have hcancel : ∀ x y : ℝ, ‖w‖ ^ 2 * (x * ((‖w‖ ^ 2)⁻¹ * y)) = x * y := fun x y ↦ by
      rw [← mul_assoc, mul_comm (‖w‖ ^ 2) x, mul_assoc, ← mul_assoc (‖w‖ ^ 2),
        mul_inv_cancel₀ hw_pos.ne', one_mul]
    rw [eigVec2_def, hv1, map_smul, real_inner_smul_right, real_inner_smul_right, mul_pow, mul_pow,
      inv_pow]
    apply mul_left_cancel₀ hw_pos.ne'
    change ‖w‖ ^ 2 * (f 0 * f 0 * a + f 0 * f 1 * b + (f 1 * f 0 * b + f 1 * f 1 * d)) = _
    rw [hw_mul, mul_add, hcancel, hcancel]

/-- Quadratic identity (`quadraticCs`, L658): integrating a bounded measurable quadratic form
against `Cs : PosSemidefMatrixMeasure` diagonalizes over `Cs.traceMeasure`. -/
theorem sum_signedIntegral_eq_integral_eig (Cs : PosSemidefMatrixMeasure)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ ω, ‖f ω‖ ≤ C) :
    ∑ a : Fin 2, ∑ b : Fin 2, signedIntegral (Cs.entry a b) (fun ω ↦ f ω a * f ω b) =
      ∫ ω, (eigVal1 (Cs.traceDeriv ω) * ⟪f ω, eigVec1 (Cs.traceDeriv ω)⟫_ℝ ^ 2 +
        eigVal2 (Cs.traceDeriv ω) * ⟪f ω, eigVec2 (Cs.traceDeriv ω)⟫_ℝ ^ 2) ∂Cs.traceMeasure := by
  have hint : ∀ a b : Fin 2,
      Integrable (fun ω ↦ f ω a * f ω b * Cs.traceDeriv ω a b) Cs.traceMeasure := fun a b ↦
    integrable_mul_of_bdd (coord_prod_meas_bdd hf_meas hf_bdd a b).1
      (coord_prod_meas_bdd hf_meas hf_bdd a b).2 ((Cs.entry a b).integrable_rnDeriv Cs.traceMeasure)
  have hint2 : ∀ a : Fin 2, Integrable
      (fun ω ↦ f ω a * f ω 0 * Cs.traceDeriv ω a 0 + f ω a * f ω 1 * Cs.traceDeriv ω a 1)
      Cs.traceMeasure := fun a ↦ (hint a 0).add (hint a 1)
  simp_rw [fun a b ↦ signedIntegral_eq_integral_rnDeriv (Cs.entry a b) Cs.traceMeasure
    (Cs.entry_absolutelyContinuous_traceMeasure a b) (coord_prod_meas_bdd hf_meas hf_bdd a b).1
    (coord_prod_meas_bdd hf_meas hf_bdd a b).2, ← PosSemidefMatrixMeasure.traceDeriv_apply]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    ← integral_add (hint 0 0) (hint 0 1), ← integral_add (hint 1 0) (hint 1 1),
    ← integral_add (hint2 0) (hint2 1)]
  exact integral_congr_ae ((ae_posSemidef_and_trace_one_traceDeriv Cs).mono fun ω ⟨hpsd, htr⟩ ↦ by
    simpa [Fin.sum_univ_two] using sum_mul_posSemidef_trace_one hpsd htr (f ω))

end MatrixMeasureAndDiagonalization

end Papers.arxiv_2511_03353
