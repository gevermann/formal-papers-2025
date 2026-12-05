module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Nadimpalli, Caleb Pascale, "On the
   Maximal Gaussian Perimeter of Convex Sets, Revisited", arXiv:2508.20079v1,
   https://arxiv.org/abs/2508.20079v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.HermiteLpNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis

/-!
# Multivariate Gaussian Hermite Analysis

This module formalizes the background on multivariate Hermite analysis over standard Gaussian space
`EuclideanSpace ℝ (Fin n)` equipped with `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))`
from Appendix A of Nadimpalli and Pascale (arXiv:2508.20079).

## Main definitions and results

* `Papers.arxiv_2508_20079.hermitePoly1D` and `Papers.arxiv_2508_20079.hermitePoly`:
  the normalized univariate and multivariate probabilists' Hermite polynomials `h_j` and
  `h_α(x) = ∏ i, h_{α i}(x i)`, together with `hermitePoly1D_zero`, `hermitePoly1D_one`, and
  `hermitePoly1D_two` (`h_2(x) = (x^2 - 1) / √2`).
* `Papers.arxiv_2508_20079.hermiteCoeff`: the `α`-th Hermite coefficient
  `f̂(α) = ∫ x, f x * h_α x ∂stdGaussian (EuclideanSpace ℝ (Fin n))`.
* `Papers.arxiv_2508_20079.gaussianHermiteHilbertBasis`: the orthonormal Hilbert basis of
  `L²(stdGaussian (EuclideanSpace ℝ (Fin n)))` formed by the multivariate Hermite polynomials,
  together with `orthonormal_hermitePoly` and `hasSum_hermiteExpansion`.
* `Papers.arxiv_2508_20079.hermite_parseval` and
  `Papers.arxiv_2508_20079.hermite_parseval_self`: Parseval's identity in polarized and
  quadratic forms.
* `Papers.arxiv_2508_20079.integral_eq_hermiteCoeff_zero` and
  `Papers.arxiv_2508_20079.variance_eq_tsum_hermiteCoeff_sq`: the mean and variance formulas in
  terms of Hermite coefficients.

All results are proved using standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2508_20079

/-! ### Univariate and multivariate normalized Hermite polynomials -/

/-- The `j`-th normalized univariate probabilists' Hermite polynomial `h_j(x) = H_j(x) / √(j!)`. -/
@[expose]
noncomputable def hermitePoly1D (j : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (Polynomial.hermite j) / Real.sqrt (j.factorial : ℝ)

/-- Unfolding identity for `hermitePoly1D`. -/
theorem hermitePoly1D_def (j : ℕ) (x : ℝ) :
    hermitePoly1D j x = Polynomial.aeval x (Polynomial.hermite j) / Real.sqrt (j.factorial : ℝ) :=
  rfl

/-- `hermitePoly1D` coincides with `ProbabilityTheory.normHermite`. -/
theorem hermitePoly1D_eq_normHermite (j : ℕ) (x : ℝ) :
    hermitePoly1D j x = ProbabilityTheory.normHermite j x := by
  rw [hermitePoly1D_def, ProbabilityTheory.normHermite_def]

/-- The degree-0 normalized Hermite polynomial is identically `1`. -/
@[simp, grind =]
theorem hermitePoly1D_zero (x : ℝ) : hermitePoly1D 0 x = 1 :=
  ProbabilityTheory.normHermite_zero x

/-- The degree-1 normalized Hermite polynomial is the identity `x`. -/
@[simp, grind =]
theorem hermitePoly1D_one (x : ℝ) : hermitePoly1D 1 x = x :=
  ProbabilityTheory.normHermite_one x

/-- The degree-2 normalized Hermite polynomial is `h_2(x) = (x^2 - 1) / √2`. -/
@[simp, grind =]
theorem hermitePoly1D_two (x : ℝ) : hermitePoly1D 2 x = (x ^ 2 - 1) / Real.sqrt 2 := by
  rw [hermitePoly1D_def, Polynomial.hermite_succ, Polynomial.hermite_one, Polynomial.derivative_X]
  simp only [map_sub, map_mul, Polynomial.aeval_X, map_one, Nat.factorial_two, Nat.cast_ofNat]
  ring

/-- Parity of the normalized univariate Hermite polynomial: `h_j(-x) = (-1)^j h_j(x)`. -/
theorem hermitePoly1D_neg (j : ℕ) (x : ℝ) :
    hermitePoly1D j (-x) = (-1) ^ j * hermitePoly1D j x :=
  ProbabilityTheory.normHermite_neg j x

/-- Each normalized univariate Hermite polynomial is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_hermitePoly1D (j : ℕ) : Continuous (hermitePoly1D j) :=
  ProbabilityTheory.continuous_normHermite j

/-- Each normalized univariate Hermite polynomial is strongly measurable on `ℝ`. -/
@[fun_prop]
theorem stronglyMeasurable_hermitePoly1D (j : ℕ) : StronglyMeasurable (hermitePoly1D j) :=
  ProbabilityTheory.stronglyMeasurable_normHermite j

/-- Orthonormality of `hermitePoly1D` with respect to the 1D standard Gaussian `gaussianReal 0 1`.
-/
theorem integral_hermitePoly1D_mul (i j : ℕ) :
    ∫ x : ℝ, hermitePoly1D i x * hermitePoly1D j x ∂ProbabilityTheory.gaussianReal 0 1 =
      if i = j then 1 else 0 :=
  ProbabilityTheory.integral_normHermite_mul_normHermite_gaussianReal i j

/-- The multi-index normalized Hermite polynomial `h_α(x) = ∏ i, h_{α i}(x i)` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose]
noncomputable def hermitePoly (n : ℕ) (α : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, hermitePoly1D (α i) (x i)

/-- Unfolding identity for `hermitePoly`. -/
theorem hermitePoly_def (n : ℕ) (α : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    hermitePoly n α x = ∏ i : Fin n, hermitePoly1D (α i) (x i) :=
  rfl

/-- The constant multi-index `0` yields the constant function `1`. -/
@[simp, grind =]
theorem hermitePoly_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    hermitePoly n 0 x = 1 := by
  simp [hermitePoly_def]

/-- Evaluating `hermitePoly` at a single-coordinate multi-index `Pi.single i j`. -/
@[simp, grind =]
theorem hermitePoly_single {n : ℕ} (i : Fin n) (j : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    hermitePoly n (Pi.single i j) x = hermitePoly1D j (x i) := by
  rw [hermitePoly_def, Finset.prod_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Evaluating `hermitePoly` at the unit basis vector `Pi.single i 1` recovers coordinate `x i`. -/
theorem hermitePoly_single_one {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    hermitePoly n (Pi.single i 1) x = x i := by
  rw [hermitePoly_single, hermitePoly1D_one]

/-- Each multivariate normalized Hermite polynomial is continuous on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_hermitePoly (n : ℕ) (α : Fin n → ℕ) : Continuous (hermitePoly n α) := by
  unfold hermitePoly
  fun_prop

/-- Each multivariate normalized Hermite polynomial is strongly measurable. -/
@[fun_prop]
theorem stronglyMeasurable_hermitePoly (n : ℕ) (α : Fin n → ℕ) :
    StronglyMeasurable (hermitePoly n α) :=
  (continuous_hermitePoly n α).stronglyMeasurable

/-- Each multivariate normalized Hermite polynomial is a.e.-strongly measurable for any measure. -/
@[fun_prop]
theorem aestronglyMeasurable_hermitePoly (n : ℕ) (α : Fin n → ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    AEStronglyMeasurable (hermitePoly n α) μ :=
  (stronglyMeasurable_hermitePoly n α).aestronglyMeasurable

/-! ### Hermite coefficients -/

/-- The `α`-th Hermite coefficient `f̂(α) = ∫ x, f x * h_α(x) dγ_n(x)` of a function
`f : EuclideanSpace ℝ (Fin n) → ℝ` under `stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
@[expose]
noncomputable def hermiteCoeff (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : Fin n → ℕ) : ℝ :=
  ∫ x, f x * hermitePoly n α x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))

/-- Unfolding identity for `hermiteCoeff`. -/
theorem hermiteCoeff_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : Fin n → ℕ) :
    hermiteCoeff n f α =
      ∫ x, f x * hermitePoly n α x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) :=
  rfl

/-- Almost-everywhere equal functions have identical Hermite coefficients. -/
theorem hermiteCoeff_congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfg : f =ᵐ[ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))] g) (α : Fin n → ℕ) :
    hermiteCoeff n f α = hermiteCoeff n g α := by
  rw [hermiteCoeff_def, hermiteCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with x hx
  rw [hx]

/-- Passing to the `Lp` representative `hf.toLp f` preserves all Hermite coefficients. -/
theorem hermiteCoeff_toLp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MeasureTheory.MemLp f 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))))
    (α : Fin n → ℕ) :
    hermiteCoeff n (hf.toLp f) α = hermiteCoeff n f α :=
  hermiteCoeff_congr_ae hf.coeFn_toLp α

/-- Scaling a function scales its Hermite coefficients linearly. -/
theorem hermiteCoeff_smul (n : ℕ) (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : Fin n → ℕ) :
    hermiteCoeff n (c • f) α = c * hermiteCoeff n f α := by
  rw [hermiteCoeff_def, hermiteCoeff_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_assoc]

/-! ### Measure-preserving bridge and Gaussian Hermite Hilbert basis -/

private theorem measurePreserving_toLp_stdGaussian (n : ℕ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  MeasurePreserving.mk (WithLp.measurable_toLp 2 (Fin n → ℝ))
    ProbabilityTheory.map_pi_eq_stdGaussian

private theorem measurePreserving_ofLp_stdGaussian (n : ℕ) :
    MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) := by
  refine MeasurePreserving.mk (WithLp.measurable_ofLp 2 (Fin n → ℝ)) ?_
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
    Measure.map_map (WithLp.measurable_ofLp 2 (Fin n → ℝ)) (WithLp.measurable_toLp 2 (Fin n → ℝ))]
  have hcomp : ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) ∘
      WithLp.toLp 2) = id := funext fun _ ↦ rfl
  rw [hcomp, Measure.map_id]

/-- The linear isometric equivalence between `L²((Fin n → ℝ), γ^⊗n)` and
`L²(EuclideanSpace ℝ (Fin n), stdGaussian)` induced by `WithLp.ofLp` and `WithLp.toLp 2`. -/
noncomputable def stdGaussianPiL2Equiv (n : ℕ) :
    MeasureTheory.Lp ℝ 2 (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) ≃ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℝ
    (measurePreserving_ofLp_stdGaussian n) (measurePreserving_toLp_stdGaussian n)
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- The orthonormal Hilbert basis `(h_α)_{α ∈ (Fin n → ℕ)}` of
`L²(EuclideanSpace ℝ (Fin n), stdGaussian)`. -/
noncomputable def gaussianHermiteHilbertBasis (n : ℕ) :
    HilbertBasis (Fin n → ℕ) ℝ
      (MeasureTheory.Lp ℝ 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) :=
  (TauCeti.gaussianHermitePiBasis ℝ (Fin n)).mapₗᵢ (stdGaussianPiL2Equiv n)

/-- Almost-everywhere identification of the `α`-th basis vector with `hermitePoly n α`. -/
theorem coeFn_gaussianHermiteHilbertBasis (n : ℕ) (α : Fin n → ℕ) :
    ⇑(gaussianHermiteHilbertBasis n α) =ᵐ[ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))]
      hermitePoly n α := by
  rw [gaussianHermiteHilbertBasis, HilbertBasis.mapₗᵢ_apply, stdGaussianPiL2Equiv]
  refine (MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ
    (measurePreserving_ofLp_stdGaussian n) (measurePreserving_toLp_stdGaussian n)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
    (TauCeti.gaussianHermitePiBasis ℝ (Fin n) α)).trans ?_
  have hqmp := (measurePreserving_ofLp_stdGaussian n).quasiMeasurePreserving
  filter_upwards [hqmp.ae_eq_comp (TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin n) α)] with x hx
  simpa only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
    hermitePoly_def, hermitePoly1D_def] using hx

/-- Every multivariate Hermite polynomial belongs to `L²(stdGaussian (EuclideanSpace ℝ (Fin n)))`.
-/
theorem memLp_hermitePoly (n : ℕ) (α : Fin n → ℕ) :
    MeasureTheory.MemLp (hermitePoly n α) 2
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  (MeasureTheory.Lp.memLp (gaussianHermiteHilbertBasis n α)).ae_eq
    (coeFn_gaussianHermiteHilbertBasis n α)

/-- Every multivariate Hermite polynomial is integrable against `stdGaussian`. -/
theorem integrable_hermitePoly (n : ℕ) (α : Fin n → ℕ) :
    MeasureTheory.Integrable (hermitePoly n α)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  (memLp_hermitePoly n α).integrable one_le_two

/-- **Orthonormality of multivariate Hermite polynomials**:
`∫ x, h_α(x) h_β(x) dγ_n(x) = δ_{α, β}`. -/
theorem orthonormal_hermitePoly (n : ℕ) (α β : Fin n → ℕ) :
    ∫ x, hermitePoly n α x * hermitePoly n β x
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
      if α = β then 1 else 0 := by
  have hortho := orthonormal_iff_ite.mp (gaussianHermiteHilbertBasis n).orthonormal α β
  rw [MeasureTheory.L2.inner_def] at hortho
  rw [← hortho]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gaussianHermiteHilbertBasis n α,
    coeFn_gaussianHermiteHilbertBasis n β] with x hα hβ
  simp [RCLike.inner_apply, conj_trivial, hα, hβ, mul_comm]

/-- Hermite coefficients of a basis polynomial `h_α` against `h_β`. -/
theorem hermiteCoeff_hermitePoly (n : ℕ) (α β : Fin n → ℕ) :
    hermiteCoeff n (hermitePoly n α) β = if α = β then 1 else 0 :=
  orthonormal_hermitePoly n α β

/-- The `α`-th coordinate of `f ∈ L²(stdGaussian)` in `gaussianHermiteHilbertBasis n` equals
`hermiteCoeff n f α`. -/
theorem gaussianHermiteHilbertBasis_repr_apply {n : ℕ}
    (f : MeasureTheory.Lp ℝ 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))))
    (α : Fin n → ℕ) :
    (gaussianHermiteHilbertBasis n).repr f α = hermiteCoeff n f α := by
  rw [(gaussianHermiteHilbertBasis n).repr_apply_apply, MeasureTheory.L2.inner_def,
    hermiteCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gaussianHermiteHilbertBasis n α] with x hx
  simp [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- **Multivariate Hermite expansion in `L²`**: every
`f ∈ L²(stdGaussian (EuclideanSpace ℝ (Fin n)))` is the unconditional `L²` sum
`∑_{α ∈ ℕ^n} f̂(α) h_α`. -/
theorem hasSum_hermiteExpansion {n : ℕ}
    (f : MeasureTheory.Lp ℝ 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    HasSum (fun α : Fin n → ℕ ↦ hermiteCoeff n f α • gaussianHermiteHilbertBasis n α) f := by
  simpa only [gaussianHermiteHilbertBasis_repr_apply] using
    (gaussianHermiteHilbertBasis n).hasSum_repr f

/-- **Inner product in `L²(stdGaussian)`**: `⟪f, g⟫ = ∫ x, f(x) g(x) dγ_n(x)`. -/
theorem inner_eq_integral_mul {n : ℕ}
    (f g : MeasureTheory.Lp ℝ 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    inner ℝ f g =
      ∫ x, f x * g x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- **Squared `L²` norm in `L²(stdGaussian)`**: `‖f‖^2 = ∫ x, f(x)^2 dγ_n(x)`. -/
theorem norm_sq_eq_integral_sq {n : ℕ}
    (f : MeasureTheory.Lp ℝ 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- The `α`-th Hermite coefficient of `f ∈ L²(stdGaussian)` as the inner product `⟪f, h_α⟫`. -/
theorem hermiteCoeff_eq_inner {n : ℕ}
    (f : MeasureTheory.Lp ℝ 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))))
    (α : Fin n → ℕ) :
    hermiteCoeff n f α = inner ℝ f (gaussianHermiteHilbertBasis n α) := by
  rw [real_inner_comm, ← (gaussianHermiteHilbertBasis n).repr_apply_apply f α,
    gaussianHermiteHilbertBasis_repr_apply]

/-- Additivity of Hermite coefficients for `L²` functions. -/
theorem hermiteCoeff_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MeasureTheory.MemLp f 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))))
    (hg : MeasureTheory.MemLp g 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))))
    (α : Fin n → ℕ) :
    hermiteCoeff n (f + g) α = hermiteCoeff n f α + hermiteCoeff n g α := by
  rw [hermiteCoeff_def, hermiteCoeff_def, hermiteCoeff_def, ← integral_add]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [add_mul]
  · exact hf.integrable_mul (memLp_hermitePoly n α)
  · exact hg.integrable_mul (memLp_hermitePoly n α)

/-- **Parseval's identity (polarized form)**: for `f, g ∈ L²(stdGaussian)`,
`⟪f, g⟫ = ∑' α, f̂(α) ĝ(α)`. -/
theorem hermite_parseval {n : ℕ}
    (f g : MeasureTheory.Lp ℝ 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    inner ℝ f g = ∑' α : Fin n → ℕ, hermiteCoeff n f α * hermiteCoeff n g α := by
  have h := (gaussianHermiteHilbertBasis n).tsum_inner_mul_inner f g
  rw [← h]
  refine tsum_congr fun α ↦ ?_
  rw [real_inner_comm, ← (gaussianHermiteHilbertBasis n).repr_apply_apply f α,
    ← (gaussianHermiteHilbertBasis n).repr_apply_apply g α,
    gaussianHermiteHilbertBasis_repr_apply, gaussianHermiteHilbertBasis_repr_apply]

/-- **Parseval's identity (quadratic form)**: for `f ∈ L²(stdGaussian)`,
`∫ x, f(x)^2 dγ_n(x) = ∑' α, f̂(α)^2`. -/
theorem hermite_parseval_self {n : ℕ}
    (f : MeasureTheory.Lp ℝ 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ∫ x, f x ^ 2 ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∑' α : Fin n → ℕ, hermiteCoeff n f α ^ 2 := by
  rw [← norm_sq_eq_integral_sq, ← real_inner_self_eq_norm_sq, hermite_parseval f f]
  refine tsum_congr fun α ↦ ?_
  ring

/-- **Parseval's identity in norm form**: for `f ∈ L²(stdGaussian)`,
`‖f‖^2 = ∑' α, f̂(α)^2`. -/
theorem norm_sq_eq_tsum_hermiteCoeff_sq {n : ℕ}
    (f : MeasureTheory.Lp ℝ 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ‖f‖ ^ 2 = ∑' α : Fin n → ℕ, hermiteCoeff n f α ^ 2 := by
  rw [norm_sq_eq_integral_sq, hermite_parseval_self]

/-- Square-summability of Hermite coefficients for any `f ∈ L²(stdGaussian)`. -/
theorem summable_hermiteCoeff_sq {n : ℕ}
    (f : MeasureTheory.Lp ℝ 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Summable fun α : Fin n → ℕ ↦ hermiteCoeff n f α ^ 2 := by
  have h := (gaussianHermiteHilbertBasis n).summable_inner_mul_inner f f
  refine h.congr fun α ↦ ?_
  rw [real_inner_comm, ← (gaussianHermiteHilbertBasis n).repr_apply_apply f α,
    gaussianHermiteHilbertBasis_repr_apply]
  ring

/-- **Mean formula**: for `f ∈ L²(stdGaussian)`, `𝔼[f] = f̂(0)`. -/
theorem integral_eq_hermiteCoeff_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MeasureTheory.MemLp f 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ∫ x, f x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) = hermiteCoeff n f 0 := by
  rw [← hermiteCoeff_toLp hf 0, ← gaussianHermiteHilbertBasis_repr_apply,
    (gaussianHermiteHilbertBasis n).repr_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gaussianHermiteHilbertBasis n 0, hf.coeFn_toLp] with x h0 hfx
  simp [RCLike.inner_apply, conj_trivial, h0, hfx]

/-- **Mean formula on `Lp`**: for `f ∈ L²(stdGaussian)`, `𝔼[f] = f̂(0)`. -/
theorem integral_lp_eq_hermiteCoeff_zero {n : ℕ}
    (f : MeasureTheory.Lp ℝ 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ∫ x, f x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) = hermiteCoeff n f 0 :=
  integral_eq_hermiteCoeff_zero (MeasureTheory.Lp.memLp f)

/-- **Variance formula**: for `f ∈ L²(stdGaussian)`, `Var[f] = ∑_{α ≠ 0} f̂(α)^2`. -/
theorem variance_eq_tsum_hermiteCoeff_sq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MeasureTheory.MemLp f 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ProbabilityTheory.variance f (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∑' α : {α : Fin n → ℕ // α ≠ 0}, hermiteCoeff n f α.1 ^ 2 := by
  rw [ProbabilityTheory.variance_eq_sub hf, integral_eq_hermiteCoeff_zero hf]
  simp only [Pi.pow_apply]
  set F := hf.toLp f
  have hsq :
      (∫ x, f x ^ 2 ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) =
        ∑' α : Fin n → ℕ, hermiteCoeff n f α ^ 2 := by
    have hcongr :
        (∫ x, f x ^ 2 ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) =
          ∫ x, F x ^ 2 ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
    rw [hcongr, hermite_parseval_self F]
    refine tsum_congr fun α ↦ ?_
    rw [hermiteCoeff_toLp hf α]
  have hsumm : Summable fun α : Fin n → ℕ ↦ hermiteCoeff n f α ^ 2 := by
    refine (summable_hermiteCoeff_sq F).congr fun α ↦ ?_
    rw [hermiteCoeff_toLp hf α]
  have hsplit :
      (∑' α : Fin n → ℕ, hermiteCoeff n f α ^ 2) =
        hermiteCoeff n f 0 ^ 2 +
          ∑' α : {α : Fin n → ℕ // α ≠ 0}, hermiteCoeff n f α.1 ^ 2 := by
    classical
    rw [hsumm.tsum_eq_add_tsum_ite (0 : Fin n → ℕ)]
    congr 1
    refine ((tsum_subtype {α : Fin n → ℕ | α ≠ 0}
      (fun α ↦ hermiteCoeff n f α ^ 2)).trans ?_).symm
    refine tsum_congr fun α ↦ ?_
    by_cases hα : α = 0 <;> simp [hα]
  rw [hsq, hsplit]
  ring

/-- **Variance formula on `Lp`**: for `f ∈ L²(stdGaussian)`, `Var[f] = ∑_{α ≠ 0} f̂(α)^2`. -/
theorem variance_lp_eq_tsum_hermiteCoeff_sq {n : ℕ}
    (f : MeasureTheory.Lp ℝ 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ProbabilityTheory.variance f (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∑' α : {α : Fin n → ℕ // α ≠ 0}, hermiteCoeff n f α.1 ^ 2 :=
  variance_eq_tsum_hermiteCoeff_sq (MeasureTheory.Lp.memLp f)

end Papers.arxiv_2508_20079
