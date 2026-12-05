module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia Caponera, Vinicius Ferreira, Emilio
   Porcu, "Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian Measures",
   arXiv:2511.23008, https://arxiv.org/abs/2511.23008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.OperatorIdeal.PartialTrace
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.MvPolynomial.CircleZonal
import PaperLib.Analysis.MvPolynomial.FunkHeckeGeneral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hyperspherical Projections and Operator-Valued Schoenberg Decompositions

This module formalizes the hyperspherical harmonic projections and operator-valued Schoenberg
covariance operator infrastructure from Section 2.1 and 2.2 of Caponera, Ferreira, and Porcu,
*Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian Measures*, under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.23008».sphericalHarmonicDim`: dimension $h(l)$ of degree-$l$ hyperspherical
  harmonics on $\mathbb{S}^d \subset \mathbb{R}^{d+1}$, its closed-form combinatorial formula for
  $d \ge 2$, and positivity $h(l) \ge 1$ for $d \ge 1$.
* `Papers.«arxiv-2511.23008».postcompLp` and `Papers.«arxiv-2511.23008».sphereProj`: pointwise
  operator multiplication and vector-valued degree-$l$ spherical harmonic projections on
  $L^2(\mathbb{S}^d; \mathcal{H})$, with idempotence, mutual orthogonality, Parseval
  decomposition, pure-tensor action, and commutation with `postcompLp`.
* `Papers.«arxiv-2511.23008».IsSchoenbergOperatorSeq` and
  `Papers.«arxiv-2511.23008».schoenbergCovOp`: $d$-functional Schoenberg sequences of positive
  self-adjoint trace-class operators and the resulting spectral covariance operator
  $\mathcal{B} = \sum_{l \ge 0} b_l P_l$ on $L^2(\mathbb{S}^d; \mathcal{H})$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Metric Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology Interval

namespace Papers.arxiv_2511_23008

local notation "𝕊" d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation "σₛ" d:arg =>
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))

/-! ### Section 1: Hyperspherical harmonic dimension and orthonormal harmonic basis -/

section SphericalHarmonicDimension

/-- Dimension $h(l)$ of the degree-$l$ hyperspherical harmonic subspace on
$\mathbb{S}^d \subset \mathbb{R}^{d+1}$. -/
@[expose] def sphericalHarmonicDim (d l : ℕ) : ℕ :=
  Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) l)

/-- Definitional unfolding of `sphericalHarmonicDim`. -/
theorem sphericalHarmonicDim_def (d l : ℕ) :
    sphericalHarmonicDim d l =
      Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) l) := rfl

/-- Closed-form combinatorial formula for $h(l)$ when $d \ge 2$:
$(d - 1) h(l) = (2l + d - 1) \binom{l + d - 2}{l}$. -/
theorem mul_sphericalHarmonicDim_eq {d : ℕ} (hd : 2 ≤ d) (l : ℕ) :
    (d - 1) * sphericalHarmonicDim d l = (2 * l + d - 1) * (l + d - 2).choose l := by
  rw [sphericalHarmonicDim_def, MvPolynomial.finrank_sphericalHarmonicLpSubmodule]
  exact MvPolynomial.finrank_harmonicSubmodule_fin_succ hd l

/-- Every degree-$l$ spherical harmonic subspace on $\mathbb{S}^d$ ($d \ge 1$) has positive
dimension $1 \le h(l)$. -/
theorem one_le_sphericalHarmonicDim {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    1 ≤ sphericalHarmonicDim d l := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [sphericalHarmonicDim_def, MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
      MvPolynomial.finrank_harmonicSubmodule_fin_two]
    split_ifs <;> omega
  · have hmul := mul_sphericalHarmonicDim_eq (by omega : 2 ≤ d) l
    have hprod : 0 < (d - 1) * sphericalHarmonicDim d l := by
      rw [hmul]; exact Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    exact Nat.pos_of_mul_pos_left hprod

/-- Continuous real-valued fully normalized degree-$l$ spherical harmonic $\mathcal{Y}_{l,m}$ on
$\mathbb{S}^d \subset \mathbb{R}^{d+1}$. -/
def sphericalHarmonicBasisFun (d l : ℕ) (m : Fin (sphericalHarmonicDim d l)) : C(𝕊 d, ℝ) :=
  ((MvPolynomial.sphericalHarmonicEquivLp l).symm
    ⟨MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1)) ⟨l, m⟩,
      MvPolynomial.sphericalHarmonicHilbertBasis_mem ⟨l, m⟩⟩ : C(𝕊 d, ℝ))

/-- Membership of `sphericalHarmonicBasisFun d l m` in `sphericalHarmonicSubmodule`. -/
theorem sphericalHarmonicBasisFun_mem (d l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
    sphericalHarmonicBasisFun d l m ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) l :=
  ((MvPolynomial.sphericalHarmonicEquivLp l).symm
    ⟨MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1)) ⟨l, m⟩,
      MvPolynomial.sphericalHarmonicHilbertBasis_mem ⟨l, m⟩⟩).2

/-- Embedding `sphericalHarmonicBasisFun d l m` into $L^2(\mathbb{S}^d)$ recovers the
`m`-th element of `MvPolynomial.sphericalHarmonicHilbertBasis`. -/
theorem toLp_sphericalHarmonicBasisFun (d l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
    ContinuousMap.toLp 2 (σₛ d) ℝ (sphericalHarmonicBasisFun d l m) =
      MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1)) ⟨l, m⟩ :=
  congrArg Subtype.val ((MvPolynomial.sphericalHarmonicEquivLp l).apply_symm_apply
    ⟨MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1)) ⟨l, m⟩,
      MvPolynomial.sphericalHarmonicHilbertBasis_mem ⟨l, m⟩⟩)

/-- Orthonormality of `sphericalHarmonicBasisFun` under the uniform sphere integral. -/
theorem integral_sphericalHarmonicBasisFun_mul (d l l' : ℕ)
    (m : Fin (sphericalHarmonicDim d l)) (m' : Fin (sphericalHarmonicDim d l')) :
    ∫ u : 𝕊 d, sphericalHarmonicBasisFun d l m u * sphericalHarmonicBasisFun d l' m' u ∂σₛ d =
      if (⟨l, m⟩ : Σ k : ℕ, Fin (sphericalHarmonicDim d k)) = ⟨l', m'⟩ then 1 else 0 := by
  have hinner : ⟪ContinuousMap.toLp 2 (σₛ d) ℝ (sphericalHarmonicBasisFun d l m),
      ContinuousMap.toLp 2 (σₛ d) ℝ (sphericalHarmonicBasisFun d l' m')⟫ =
      ∫ u, sphericalHarmonicBasisFun d l m u * sphericalHarmonicBasisFun d l' m' u ∂σₛ d := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(sphericalHarmonicBasisFun d l m).coeFn_toAEEqFun (σₛ d),
      (sphericalHarmonicBasisFun d l' m').coeFn_toAEEqFun (σₛ d)] with u h₁ h₂
    simp [h₁, h₂, mul_comm]
  rw [← hinner, toLp_sphericalHarmonicBasisFun, toLp_sphericalHarmonicBasisFun]
  have horth := (MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1))).orthonormal
  by_cases h : (⟨l, m⟩ : Σ k : ℕ, Fin (sphericalHarmonicDim d k)) = ⟨l', m'⟩
  · cases h; simp [horth.1 _]
  · rw [ite_eq_right h]; exact horth.2 h

/-- **Spherical harmonic addition theorem** on $\mathbb{S}^d$ ($d \ge 2$):
$$\sum_{m=1}^{h(l)} \mathcal{Y}_{l,m}(x)\,\mathcal{Y}_{l,m}(y)
  = \frac{2l + d - 1}{d - 1}\,C_l^{(d-1)/2}(\langle x, y \rangle).$$ -/
theorem sum_sphericalHarmonicBasisFun_mul_eq_gegenbauer {d : ℕ} (hd : 2 ≤ d) (l : ℕ)
    (x y : 𝕊 d) :
    (∑ m : Fin (sphericalHarmonicDim d l),
        sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y) =
      ((2 * (l : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
        (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) l).eval
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  let shb := MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1))
  let v : Fin (sphericalHarmonicDim d l) →
      MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) l :=
    fun m ↦ ⟨shb ⟨l, m⟩, MvPolynomial.sphericalHarmonicHilbertBasis_mem ⟨l, m⟩⟩
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro m₁ m₂
    change ⟪shb ⟨l, m₁⟩, shb ⟨l, m₂⟩⟫ = if m₁ = m₂ then 1 else 0
    by_cases hm : m₁ = m₂
    · subst hm; simp [shb.orthonormal.1 _]
    · rw [ite_eq_right hm]
      exact shb.orthonormal.2 fun heq ↦ by cases heq; exact hm rfl
  have : Nonempty (Fin (sphericalHarmonicDim d l)) :=
    ⟨⟨0, one_le_sphericalHarmonicDim (by omega) l⟩⟩
  let ob : OrthonormalBasis (Fin (sphericalHarmonicDim d l)) ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) l) :=
    OrthonormalBasis.mk hv_orth
      (hv_orth.linearIndependent.span_eq_top_of_card_eq_finrank (Fintype.card_fin _)).ge
  have hob_eq (m : Fin (sphericalHarmonicDim d l)) : ob m = v m :=
    congrFun (OrthonormalBasis.coe_mk hv_orth _) m
  have hadd := MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis l ob y x
  simp_rw [hob_eq] at hadd
  change (MvPolynomial.zonalHarmonic l y : C(_, ℝ)) x =
    ∑ m : Fin (sphericalHarmonicDim d l),
      sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y at hadd
  rw [← hadd, MvPolynomial.zonalHarmonic_symm, MvPolynomial.zonalHarmonic_fin_succ_apply hd]

/-- Diagonal spherical harmonic addition identity on $\mathbb{S}^d$ ($d \ge 1$):
$\sum_{m=1}^{h(l)} \mathcal{Y}_{l,m}(x)^2 = h(l)$. -/
theorem sum_sphericalHarmonicBasisFun_sq {d : ℕ} (hd : 1 ≤ d) (l : ℕ) (x : 𝕊 d) :
    (∑ m : Fin (sphericalHarmonicDim d l), sphericalHarmonicBasisFun d l m x ^ 2) =
      (sphericalHarmonicDim d l : ℝ) := by
  let shb := MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1))
  let v : Fin (sphericalHarmonicDim d l) →
      MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) l :=
    fun m ↦ ⟨shb ⟨l, m⟩, MvPolynomial.sphericalHarmonicHilbertBasis_mem ⟨l, m⟩⟩
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro m₁ m₂
    change ⟪shb ⟨l, m₁⟩, shb ⟨l, m₂⟩⟫ = if m₁ = m₂ then 1 else 0
    by_cases hm : m₁ = m₂
    · subst hm; simp [shb.orthonormal.1 _]
    · rw [ite_eq_right hm]; exact shb.orthonormal.2 fun heq ↦ by cases heq; exact hm rfl
  have : Nonempty (Fin (sphericalHarmonicDim d l)) := ⟨⟨0, one_le_sphericalHarmonicDim hd l⟩⟩
  let ob : OrthonormalBasis (Fin (sphericalHarmonicDim d l)) ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) l) :=
    OrthonormalBasis.mk hv_orth
      (hv_orth.linearIndependent.span_eq_top_of_card_eq_finrank (Fintype.card_fin _)).ge
  have hob_eq (m : Fin (sphericalHarmonicDim d l)) : ob m = v m :=
    congrFun (OrthonormalBasis.coe_mk hv_orth _) m
  have hadd := MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis l ob x x
  simp_rw [hob_eq] at hadd
  change (MvPolynomial.zonalHarmonic l x : C(_, ℝ)) x =
    ∑ m : Fin (sphericalHarmonicDim d l),
      sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m x at hadd
  simp_rw [← sq] at hadd
  rw [← hadd, MvPolynomial.zonalHarmonic_apply_self,
    ← MvPolynomial.finrank_sphericalHarmonicLpSubmodule, ← sphericalHarmonicDim_def]

end SphericalHarmonicDimension

/-! ### Section 2: Vector-valued spherical harmonic projections on $L^2(\mathbb{S}^d; \mathcal{H})$
-/

section VectorSphericalProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise postcomposition with a bounded operator `T : H →L[ℝ] H` on
$L^2(\mathbb{S}^d; \mathcal{H})$. -/
def postcompLp (d : ℕ) (T : H →L[ℝ] H) : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d) :=
  T.compLpL 2 (σₛ d)

/-- Definitional unfolding of `postcompLp`. -/
theorem postcompLp_def (d : ℕ) (T : H →L[ℝ] H) :
    postcompLp d T = T.compLpL 2 (σₛ d) := by
  unfold postcompLp; rfl

/-- Almost-everywhere pointwise action of `postcompLp d T`. -/
theorem ae_postcompLp_apply (d : ℕ) (T : H →L[ℝ] H) (f : Lp H 2 (σₛ d)) :
    ∀ᵐ u ∂σₛ d, (postcompLp d T f) u = T (f u) :=
  T.coeFn_compLpL f

/-- Operator norm bound `‖postcompLp d T‖ ≤ ‖T‖`. -/
theorem norm_postcompLp_le (d : ℕ) (T : H →L[ℝ] H) : ‖postcompLp d T‖ ≤ ‖T‖ :=
  T.norm_compLpL_le

/-- `postcompLp d` preserves operator composition. -/
theorem postcompLp_comp (d : ℕ) (S T : H →L[ℝ] H) :
    postcompLp d (S ∘L T) = postcompLp d S ∘L postcompLp d T := by
  ext f
  filter_upwards [ae_postcompLp_apply d (S ∘L T) f, ae_postcompLp_apply d S (postcompLp d T f),
    ae_postcompLp_apply d T f] with u h1 h2 h3
  simp [h1, h2, h3]

/-- `postcompLp d` preserves the identity operator. -/
@[simp]
theorem postcompLp_id (d : ℕ) :
    postcompLp d (ContinuousLinearMap.id ℝ H) = ContinuousLinearMap.id ℝ (Lp H 2 (σₛ d)) := by
  ext f
  filter_upwards [ae_postcompLp_apply d (ContinuousLinearMap.id ℝ H) f] with u hu
  simp [hu]

variable [CompleteSpace H]

/-- `postcompLp d` commutes with Hilbert-space adjoints. -/
theorem adjoint_postcompLp (d : ℕ) (T : H →L[ℝ] H) :
    ContinuousLinearMap.adjoint (postcompLp d T) =
      postcompLp d (ContinuousLinearMap.adjoint T) := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  rw [adjoint_inner_left, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_postcompLp_apply d T g,
    ae_postcompLp_apply d (ContinuousLinearMap.adjoint T) f] with u h1 h2
  rw [h1, h2, adjoint_inner_left]

/-- `postcompLp d` preserves self-adjointness. -/
theorem isSelfAdjoint_postcompLp (d : ℕ) {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (postcompLp d T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_postcompLp,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hT]

/-- `postcompLp d` preserves operator positivity. -/
theorem isPositive_postcompLp (d : ℕ) {T : H →L[ℝ] H} (hT : T.IsPositive) :
    (postcompLp d T).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric (A := postcompLp d T)).mp
    (isSelfAdjoint_postcompLp d hT.isSelfAdjoint), fun f ↦ ?_⟩
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_postcompLp_apply d T f] with u hu
  rw [hu]
  exact hT.inner_nonneg_left (f u)

omit [CompleteSpace H] in
private lemma integrable_continuousMap_smul_lp (d : ℕ) (Y : C(𝕊 d, ℝ)) (f : Lp H 2 (σₛ d)) :
    Integrable (fun u ↦ Y u • f u) (σₛ d) := by
  refine (((Lp.memLp f).integrable one_le_two).norm.const_mul ‖Y‖).mono'
    (Y.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun u ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Y.norm_coe_le_norm u) (norm_nonneg (f u))

omit [CompleteSpace H] in
/-- Cauchy–Schwarz bound for scalar-harmonic Bochner integration on
$L^2(\mathbb{S}^d; \mathcal{H})$. -/
theorem norm_integral_continuousMap_smul_lp_le (d : ℕ) (Y : C(𝕊 d, ℝ)) (f : Lp H 2 (σₛ d)) :
    ‖∫ u, Y u • f u ∂σₛ d‖ ≤ ‖ContinuousMap.toLp 2 (σₛ d) ℝ Y‖ * ‖f‖ := by
  let YLp : Lp ℝ 2 (σₛ d) := ContinuousMap.toLp 2 (σₛ d) ℝ Y
  have hY_sq : Integrable (fun u ↦ ‖YLp u‖ ^ 2) (σₛ d) :=
    (Lp.memLp YLp).integrable_norm_pow (p := 2) two_ne_zero
  have hf_sq : Integrable (fun u ↦ ‖f u‖ ^ 2) (σₛ d) :=
    (Lp.memLp f).integrable_norm_pow (p := 2) two_ne_zero
  have hprod : Integrable (fun u ↦ ‖YLp u‖ * ‖f u‖) (σₛ d) :=
    ((Lp.memLp YLp).norm).integrable_mul ((Lp.memLp f).norm)
  have h1 : ‖∫ u, Y u • f u ∂σₛ d‖ ≤ ∫ u, ‖YLp u‖ * ‖f u‖ ∂σₛ d := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (integrable_continuousMap_smul_lp d Y f).norm hprod ?_)
    filter_upwards [Y.coeFn_toAEEqFun (σₛ d)] with u hu
    simp [YLp, hu, norm_smul]
  have hQ (t : ℝ) :
      0 ≤ ‖YLp‖ ^ 2 * (t * t) + (-2 * ∫ u, ‖YLp u‖ * ‖f u‖ ∂σₛ d) * t + ‖f‖ ^ 2 := by
    have hnn : 0 ≤ ∫ u, (t * ‖YLp u‖ - ‖f u‖) ^ 2 ∂σₛ d := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp (u) : (t * ‖YLp u‖ - ‖f u‖) ^ 2 =
        (t ^ 2 * ‖YLp u‖ ^ 2 - 2 * t * (‖YLp u‖ * ‖f u‖)) + ‖f u‖ ^ 2 := by ring
    simp_rw [hexp] at hnn
    rw [integral_add ((hY_sq.const_mul (t ^ 2)).sub' (hprod.const_mul (2 * t))) hf_sq,
      integral_sub (hY_sq.const_mul (t ^ 2)) (hprod.const_mul (2 * t)),
      integral_const_mul, integral_const_mul, Lp.integral_norm_sq_eq_norm_sq,
      Lp.integral_norm_sq_eq_norm_sq] at hnn
    linarith
  have hdisc := discrim_le_zero hQ
  rw [discrim] at hdisc
  have hprod_nn : 0 ≤ ∫ u, ‖YLp u‖ * ‖f u‖ ∂σₛ d :=
    integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq_le : (∫ u, ‖YLp u‖ * ‖f u‖ ∂σₛ d) ^ 2 ≤ (‖YLp‖ * ‖f‖) ^ 2 := by linarith
  change ‖∫ u, Y u • f u ∂σₛ d‖ ≤ ‖YLp‖ * ‖f‖
  exact h1.trans (by nlinarith [mul_nonneg (norm_nonneg YLp) (norm_nonneg f), hprod_nn])

/-- Scalar-harmonic Bochner evaluation functional
$f \mapsto \int_{\mathbb{S}^d} Y(u)\,f(u)\,d\sigma(u)$ on $L^2(\mathbb{S}^d; \mathcal{H})$. -/
def harmonicEvalFunctional (d : ℕ) (Y : C(𝕊 d, ℝ)) : Lp H 2 (σₛ d) →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ u, Y u • f u ∂σₛ d
      map_add' := fun f g ↦ by
        simp_rw [← integral_add (integrable_continuousMap_smul_lp d Y f)
          (integrable_continuousMap_smul_lp d Y g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with u hu
        change Y u • ((f + g : Lp H 2 _) u) = Y u • f u + Y u • g u
        rw [hu]; simp [smul_add]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with u hu
        simp [hu, smul_comm c (Y u)] }
    ‖ContinuousMap.toLp 2 (σₛ d) ℝ Y‖ (norm_integral_continuousMap_smul_lp_le d Y)

omit [CompleteSpace H] in
/-- Evaluation of `harmonicEvalFunctional`. -/
@[simp, grind =]
theorem harmonicEvalFunctional_apply (d : ℕ) (Y : C(𝕊 d, ℝ)) (f : Lp H 2 (σₛ d)) :
    harmonicEvalFunctional d Y f = ∫ u, Y u • f u ∂σₛ d := by
  unfold harmonicEvalFunctional; rfl

omit [CompleteSpace H] in
/-- Pure-tensor embedding $x \mapsto (u \mapsto Y(u) \bullet x)$ from $\mathcal{H}$ into
$L^2(\mathbb{S}^d; \mathcal{H})$. -/
def pureTensorLp (d : ℕ) (Y : C(𝕊 d, ℝ)) : H →L[ℝ] Lp H 2 (σₛ d) :=
  ((ContinuousLinearMap.compLpL₂ (𝕜 := ℝ) (G := H) (E := ℝ) (F := H) 2 (σₛ d)
    (ContinuousLinearMap.smulRightL ℝ ℝ H (ContinuousLinearMap.id ℝ ℝ))).flip
    (ContinuousMap.toLp 2 (σₛ d) ℝ Y))

omit [CompleteSpace H] in
/-- Almost-everywhere pointwise evaluation of `pureTensorLp d Y x`. -/
theorem ae_pureTensorLp_apply (d : ℕ) (Y : C(𝕊 d, ℝ)) (x : H) :
    ∀ᵐ u ∂σₛ d, (pureTensorLp d Y x) u = Y u • x := by
  have h1 := ((ContinuousLinearMap.smulRightL ℝ ℝ H (ContinuousLinearMap.id ℝ ℝ)) x).coeFn_compLp
    (ContinuousMap.toLp 2 (σₛ d) ℝ Y)
  filter_upwards [h1, Y.coeFn_toAEEqFun (σₛ d)] with u hu1 hu2
  change (((ContinuousLinearMap.smulRightL ℝ ℝ H (ContinuousLinearMap.id ℝ ℝ)) x).compLp
    (ContinuousMap.toLp 2 (σₛ d) ℝ Y)) u = Y u • x
  rw [hu1]
  change ((ContinuousLinearMap.smulRightL ℝ ℝ H (ContinuousLinearMap.id ℝ ℝ)) x)
    (ContinuousMap.toAEEqFun (σₛ d) Y u) = Y u • x
  rw [hu2]; simp

/-- Adjoint duality between `pureTensorLp` and `harmonicEvalFunctional`:
$\langle Y \otimes x, f \rangle_{L^2(\mathbb{S}^d; \mathcal{H})}
  = \langle x, \int_{\mathbb{S}^d} Y(u)\,f(u)\,d\sigma(u) \rangle_{\mathcal{H}}$. -/
theorem inner_pureTensorLp_eq (d : ℕ) (Y : C(𝕊 d, ℝ)) (x : H) (f : Lp H 2 (σₛ d)) :
    ⟪pureTensorLp d Y x, f⟫ = ⟪x, harmonicEvalFunctional d Y f⟫ := by
  rw [L2.inner_def, harmonicEvalFunctional_apply]
  change ∫ u, ⟪(pureTensorLp d Y x) u, f u⟫ ∂σₛ d = (innerSL ℝ x) (∫ u, Y u • f u ∂σₛ d)
  rw [← (innerSL ℝ x).integral_comp_comm (integrable_continuousMap_smul_lp d Y f)]
  refine integral_congr_ae ?_
  filter_upwards [ae_pureTensorLp_apply d Y x] with u hu
  rw [hu, inner_smul_left, RCLike.conj_to_real, innerSL_apply_apply, inner_smul_right]

omit [CompleteSpace H] in
/-- Inner product of two pure tensors in $L^2(\mathbb{S}^d; \mathcal{H})$. -/
theorem inner_pureTensorLp_pureTensorLp (d : ℕ) (Y₁ Y₂ : C(𝕊 d, ℝ)) (x y : H) :
    ⟪pureTensorLp d Y₁ x, pureTensorLp d Y₂ y⟫ = (∫ u, Y₁ u * Y₂ u ∂σₛ d) * ⟪x, y⟫ := by
  rw [L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [ae_pureTensorLp_apply d Y₁ x, ae_pureTensorLp_apply d Y₂ y] with u h1 h2
  rw [h1, h2, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring

/-- `harmonicEvalFunctional` applied to `pureTensorLp` on spherical harmonic basis functions. -/
theorem harmonicEvalFunctional_pureTensorLp_basis (d l l' : ℕ)
    (m : Fin (sphericalHarmonicDim d l)) (m' : Fin (sphericalHarmonicDim d l')) (x : H) :
    harmonicEvalFunctional d (sphericalHarmonicBasisFun d l' m')
      (pureTensorLp d (sphericalHarmonicBasisFun d l m) x) =
      if (⟨l', m'⟩ : Σ k : ℕ, Fin (sphericalHarmonicDim d k)) = ⟨l, m⟩ then x else 0 := by
  refine ext_inner_left ℝ fun z ↦ ?_
  rw [← inner_pureTensorLp_eq, inner_pureTensorLp_pureTensorLp,
    integral_sphericalHarmonicBasisFun_mul]
  split_ifs with h <;> simp

/-- Rank-one-like mode projection $f \mapsto \mathcal{Y}_{l,m} \otimes \int \mathcal{Y}_{l,m} f$ on
$L^2(\mathbb{S}^d; \mathcal{H})$. -/
def modeProj (d l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
    Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d) :=
  (pureTensorLp d (sphericalHarmonicBasisFun d l m)).comp
    (harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m))

omit [CompleteSpace H] in
/-- Definitional unfolding of `modeProj`. -/
theorem modeProj_def (d l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
    (modeProj d l m : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d)) =
      (pureTensorLp d (sphericalHarmonicBasisFun d l m)).comp
        (harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m)) := by
  unfold modeProj; rfl

/-- Vector-valued degree-$l$ spherical harmonic projection $P_l$ on
$L^2(\mathbb{S}^d; \mathcal{H})$. -/
def sphereProj (d l : ℕ) : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d) :=
  ∑ m : Fin (sphericalHarmonicDim d l), modeProj d l m

omit [CompleteSpace H] in
/-- Definitional unfolding of `sphereProj`. -/
theorem sphereProj_def (d l : ℕ) :
    (sphereProj d l : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d)) =
      ∑ m : Fin (sphericalHarmonicDim d l), modeProj d l m := by
  unfold sphereProj; rfl

/-- Composition of `modeProj` operators is orthogonal across `(l, m)`. -/
theorem modeProj_comp_modeProj (d l l' : ℕ)
    (m : Fin (sphericalHarmonicDim d l)) (m' : Fin (sphericalHarmonicDim d l')) :
    (modeProj d l' m' : Lp H 2 (σₛ d) →L[ℝ] _) ∘L modeProj d l m =
      if (⟨l', m'⟩ : Σ k : ℕ, Fin (sphericalHarmonicDim d k)) = ⟨l, m⟩ then
        modeProj d l m else 0 := by
  ext f
  simp only [modeProj_def, comp_apply, harmonicEvalFunctional_pureTensorLp_basis]
  split_ifs with h
  · cases h; rfl
  · simp

/-- `sphereProj d l` is idempotent: $P_l \circ P_l = P_l$. -/
@[simp]
theorem sphereProj_comp_self (d l : ℕ) :
    (sphereProj d l : Lp H 2 (σₛ d) →L[ℝ] _) ∘L sphereProj d l = sphereProj d l := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [sphereProj_def, comp_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m
    (fun m' _ hm' ↦ by
      have hne : (⟨l, m'⟩ : Σ k : ℕ, Fin (sphericalHarmonicDim d k)) ≠ ⟨l, m⟩ :=
        fun h ↦ hm' (by cases h; rfl)
      simpa [comp_apply, hne] using
        congrArg (fun T ↦ T f) (modeProj_comp_modeProj (H := H) d l l m m'))
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simpa [comp_apply] using congrArg (fun T ↦ T f) (modeProj_comp_modeProj (H := H) d l l m m)

/-- Pointwise idempotence $P_l(P_l f) = P_l f$. -/
@[simp]
theorem sphereProj_idem (d l : ℕ) (f : Lp H 2 (σₛ d)) :
    sphereProj d l (sphereProj d l f) = sphereProj d l f :=
  congrArg (fun T ↦ T f) (sphereProj_comp_self d l)

/-- Distinct spherical harmonic projections compose to zero: $P_{l'} \circ P_l = 0$ for $l \ne l'$.
-/
theorem sphereProj_comp_of_ne (d : ℕ) {l l' : ℕ} (hne : l ≠ l') :
    (sphereProj d l' : Lp H 2 (σₛ d) →L[ℝ] _) ∘L sphereProj d l = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [sphereProj_def, comp_apply, sum_apply, map_sum, zero_apply]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun m' _ ↦ ?_
  have hne' : (⟨l', m'⟩ : Σ k : ℕ, Fin (sphericalHarmonicDim d k)) ≠ ⟨l, m⟩ :=
    fun h ↦ hne (by cases h; rfl)
  simpa [comp_apply, hne'] using
    congrArg (fun T ↦ T f) (modeProj_comp_modeProj (H := H) d l l' m m')

/-- `sphereProj d l` is self-adjoint on $L^2(\mathbb{S}^d; \mathcal{H})$. -/
theorem isSelfAdjoint_sphereProj (d l : ℕ) :
    IsSelfAdjoint (sphereProj d l : Lp H 2 (σₛ d) →L[ℝ] _) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  rw [adjoint_inner_left]
  simp only [sphereProj_def, sum_apply, modeProj_def, comp_apply, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [real_inner_comm _ f, inner_pureTensorLp_eq, inner_pureTensorLp_eq, real_inner_comm]

/-- `sphereProj d l` is a positive operator on $L^2(\mathbb{S}^d; \mathcal{H})$. -/
theorem isPositive_sphereProj (d l : ℕ) :
    (sphereProj d l : Lp H 2 (σₛ d) →L[ℝ] _).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp (isSelfAdjoint_sphereProj d l),
    fun f ↦ ?_⟩
  simp only [sphereProj_def, sum_apply, modeProj_def, comp_apply, sum_inner,
    inner_pureTensorLp_eq, real_inner_self_eq_norm_sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Adjoint identity $P_l^* = P_l$. -/
@[simp]
theorem adjoint_sphereProj (d l : ℕ) :
    ContinuousLinearMap.adjoint (sphereProj d l : Lp H 2 (σₛ d) →L[ℝ] _) = sphereProj d l :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_sphereProj d l)

/-- Quadratic form identity $\langle P_l f, f \rangle = \|P_l f\|^2$. -/
theorem inner_sphereProj_self_eq_norm_sq (d l : ℕ) (f : Lp H 2 (σₛ d)) :
    ⟪sphereProj d l f, f⟫ = ‖sphereProj d l f‖ ^ 2 := by
  calc ⟪sphereProj d l f, f⟫
    _ = ⟪sphereProj d l (sphereProj d l f), f⟫ := by rw [sphereProj_idem]
    _ = ⟪sphereProj d l f, sphereProj d l f⟫ := by rw [← adjoint_inner_left, adjoint_sphereProj]
    _ = ‖sphereProj d l f‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Norm-squared decomposition $\|P_l f\|^2 = \sum_{m=1}^{h(l)} \|a_{l,m}(f)\|_{\mathcal{H}}^2$. -/
theorem norm_sphereProj_sq_eq_sum (d l : ℕ) (f : Lp H 2 (σₛ d)) :
    ‖sphereProj d l f‖ ^ 2 =
      ∑ m : Fin (sphericalHarmonicDim d l),
        ‖harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f‖ ^ 2 := by
  rw [← inner_sphereProj_self_eq_norm_sq]
  simp only [sphereProj_def, sum_apply, modeProj_def, comp_apply, sum_inner,
    inner_pureTensorLp_eq, real_inner_self_eq_norm_sq]

/-- Mutual orthogonality of $P_l f$ and $P_{l'} g$ for $l \ne l'$. -/
theorem inner_sphereProj_eq_zero_of_ne (d : ℕ) {l l' : ℕ} (hne : l ≠ l')
    (f g : Lp H 2 (σₛ d)) :
    ⟪sphereProj d l f, sphereProj d l' g⟫ = 0 := by
  rw [← adjoint_inner_left, adjoint_sphereProj, ← comp_apply, sphereProj_comp_of_ne d hne,
    zero_apply, inner_zero_left]

/-- Action of `sphereProj d l'` on pure spherical harmonic tensors
$x \otimes \mathcal{Y}_{l,m}$. -/
@[simp]
theorem sphereProj_pureTensorLp (d l l' : ℕ) (m : Fin (sphericalHarmonicDim d l)) (x : H) :
    sphereProj d l' (pureTensorLp d (sphericalHarmonicBasisFun d l m) x) =
      if l' = l then pureTensorLp d (sphericalHarmonicBasisFun d l m) x else 0 := by
  simp only [sphereProj_def, sum_apply, modeProj_def, comp_apply,
    harmonicEvalFunctional_pureTensorLp_basis]
  by_cases hll : l' = l
  · subst hll
    rw [ite_eq_left rfl, Finset.sum_eq_single m
      (fun m' _ hm' ↦ by
        have hne : (⟨l', m'⟩ : Σ k : ℕ, Fin (sphericalHarmonicDim d k)) ≠ ⟨l', m⟩ :=
          fun h ↦ hm' (by cases h; rfl)
        rw [ite_eq_right hne, map_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
  · rw [ite_eq_right hll]
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    have hne : (⟨l', m'⟩ : Σ k : ℕ, Fin (sphericalHarmonicDim d k)) ≠ ⟨l, m⟩ :=
      fun h ↦ hll (by cases h; rfl)
    rw [ite_eq_right hne, map_zero]

/-- Pointwise operator multiplication `postcompLp d T` commutes with `sphereProj d l`. -/
theorem postcompLp_comp_sphereProj (d l : ℕ) (T : H →L[ℝ] H) :
    postcompLp d T ∘L sphereProj d l = sphereProj d l ∘L postcompLp d T := by
  have hmode (m : Fin (sphericalHarmonicDim d l)) (f : Lp H 2 _) :
      postcompLp d T (modeProj d l m f) = modeProj d l m (postcompLp d T f) := by
    let Y := sphericalHarmonicBasisFun d l m
    have h1 : T (harmonicEvalFunctional d Y f) = harmonicEvalFunctional d Y (postcompLp d T f) := by
      rw [harmonicEvalFunctional_apply, harmonicEvalFunctional_apply,
        ← T.integral_comp_comm (integrable_continuousMap_smul_lp d Y f)]
      refine integral_congr_ae ?_
      filter_upwards [ae_postcompLp_apply d T f] with u hu; simp [hu]
    ext1
    filter_upwards [ae_postcompLp_apply d T (modeProj d l m f),
      ae_pureTensorLp_apply d Y (harmonicEvalFunctional d Y f),
      ae_pureTensorLp_apply d Y (harmonicEvalFunctional d Y (postcompLp d T f))]
      with u hu1 hu2 hu3
    change (postcompLp d T (modeProj d l m f)) u =
      (pureTensorLp d Y (harmonicEvalFunctional d Y (postcompLp d T f))) u
    rw [hu1, hu3, show (modeProj d l m f) u =
      (pureTensorLp d Y (harmonicEvalFunctional d Y f)) u from rfl, hu2, map_smul, h1]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [comp_apply, sphereProj_def, sum_apply, map_sum, hmode]

private lemma norm_sub_sum_sphereProj_sq (d : ℕ) (f : Lp H 2 (σₛ d)) (F : Finset ℕ) :
    ‖f - ∑ l ∈ F, sphereProj d l f‖ ^ 2 = ‖f‖ ^ 2 - ∑ l ∈ F, ‖sphereProj d l f‖ ^ 2 := by
  let pF := ∑ l ∈ F, sphereProj d l f
  have hsum_sq : ‖pF‖ ^ 2 = ∑ l ∈ F, ‖sphereProj d l f‖ ^ 2 :=
    (TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
      (fun _ _ _ _ hne ↦ inner_sphereProj_eq_zero_of_ne d hne f f) :
        ‖∑ l ∈ F, sphereProj d l f‖ ^ 2 = ∑ l ∈ F, ‖sphereProj d l f‖ ^ 2)
  have horth : ⟪pF, f - pF⟫ = 0 := by
    dsimp only [pF]; rw [sum_inner]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [inner_sub_right, inner_sphereProj_self_eq_norm_sq, inner_sum,
      Finset.sum_eq_single l (fun l' _ hne ↦ inner_sphereProj_eq_zero_of_ne d hne.symm f f)
        (fun h ↦ (h hl).elim), real_inner_self_eq_norm_sq, sub_self]
  have hpyth := norm_add_sq_real pF (f - pF)
  rw [add_sub_cancel, horth, hsum_sq] at hpyth; linarith

omit [CompleteSpace H] in
private lemma countable_of_hilbertBasis [TopologicalSpace.SeparableSpace H]
    {ι : Type*} (e : HilbertBasis ι ℝ H) : Countable ι := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hU_cnt : (⋃ x ∈ D, Function.support (e.repr x)).Countable :=
    hD_cnt.biUnion fun x _ ↦ by
      have hs : Summable fun k : ι ↦ ‖(e.repr x) k‖ ^ (2 : ℝ≥0∞).toReal :=
        (lp.memℓp (e.repr x)).summable (by norm_num)
      have heq : Function.support (e.repr x) =
          Function.support fun k : ι ↦ ‖(e.repr x) k‖ ^ (2 : ℝ≥0∞).toReal := by ext k; simp
      exact heq ▸ hs.countable_support
  have hU_univ : (⋃ x ∈ D, Function.support (e.repr x)) = Set.univ := by
    ext k; simp only [Set.mem_iUnion, Function.mem_support, ne_eq, Set.mem_univ, iff_true]
    by_contra hnot; push Not at hnot
    have h1 : ⟪e k, e k⟫ = 0 :=
      (hD_dense.closure_eq ▸
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const).closure_subset_iff.mpr
          fun x hx ↦ by change ⟪e k, x⟫ = 0; rw [← e.repr_apply_apply]; exact hnot x hx)
        (Set.mem_univ (e k))
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow] at h1; exact one_ne_zero h1
  exact Set.countable_univ_iff.mp (hU_univ ▸ hU_cnt)

omit [CompleteSpace H] in
private lemma hasSum_hilbertBasis_inner_sq {ι : Type*} (e : HilbertBasis ι ℝ H) (v : H) :
    HasSum (fun k : ι ↦ ⟪e k, v⟫ ^ 2) (‖v‖ ^ 2) := by
  have hp := (e.hasSum_repr v).mapL (innerSL ℝ v)
  have hp' : HasSum (fun k : ι ↦ ⟪v, e k⟫ ^ 2) ((innerSL ℝ v) v) :=
    hp.congr_fun fun k ↦ by
      rw [innerSL_apply_apply, HilbertBasis.repr_apply_apply, inner_smul_right,
        real_inner_comm (e k) v, sq]
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at hp'
  exact hp'.congr_fun fun k ↦ by rw [real_inner_comm v (e k)]

omit [CompleteSpace H] in
private lemma hasSum_norm_coord_sq [TopologicalSpace.SeparableSpace H] (d : ℕ)
    {ι : Type*} (e : HilbertBasis ι ℝ H) (f : Lp H 2 (σₛ d)) :
    HasSum (fun k : ι ↦ ‖((innerSL ℝ (e k)).compLp f)‖ ^ 2) (‖f‖ ^ 2) := by
  let coord (k : ι) : Lp ℝ 2 (σₛ d) := (innerSL ℝ (e k)).compLp f
  have hcoord_sq (k : ι) : ‖coord k‖ ^ 2 = ∫ u, ⟪e k, f u⟫ ^ 2 ∂σₛ d := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [(innerSL ℝ (e k)).coeFn_compLp f] with u hu
    change ‖(coord k) u‖ ^ 2 = ⟪e k, f u⟫ ^ 2
    rw [hu, innerSL_apply_apply, Real.norm_eq_abs, sq_abs]
  have : Countable ι := countable_of_hilbertBasis e
  have hpt_eq : (fun u : 𝕊 d ↦ ∑' k : ι, ENNReal.ofReal (⟪e k, f u⟫ ^ 2)) =
      fun u ↦ ENNReal.ofReal (‖f u‖ ^ 2) := by
    ext u; have hp := hasSum_hilbertBasis_inner_sq e (f u)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hp.summable, hp.tsum_eq]
  have hmeas_k (k : ι) : AEMeasurable (fun u ↦ ENNReal.ofReal (⟪e k, f u⟫ ^ 2)) (σₛ d) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((continuous_const.inner continuous_id).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable f)).aemeasurable).pow_const 2)
  have hcoord_int (k : ι) : Integrable (fun u ↦ ⟪e k, f u⟫ ^ 2) (σₛ d) := by
    refine ((Lp.memLp (coord k)).integrable_norm_pow (p := 2) two_ne_zero).congr ?_
    filter_upwards [(innerSL ℝ (e k)).coeFn_compLp f] with u hu
    rw [hu, innerSL_apply_apply, Real.norm_eq_abs, sq_abs]
  have h_eq_enn : (∑' k : ι, ENNReal.ofReal (‖coord k‖ ^ 2)) = ENNReal.ofReal (‖f‖ ^ 2) := by
    have h1 (k : ι) :
        ENNReal.ofReal (‖coord k‖ ^ 2) = ∫⁻ u, ENNReal.ofReal (⟪e k, f u⟫ ^ 2) ∂σₛ d := by
      rw [hcoord_sq k, ← ofReal_integral_eq_lintegral_ofReal (hcoord_int k)
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
    rw [tsum_congr h1, ← lintegral_tsum hmeas_k, hpt_eq, ← Lp.integral_norm_sq_eq_norm_sq,
      ← ofReal_integral_eq_lintegral_ofReal ((Lp.memLp f).integrable_norm_pow (p := 2) two_ne_zero)
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have hsumm_c : Summable (fun k : ι ↦ ‖coord k‖ ^ 2) :=
    summable_of_sum_le (c := ‖f‖ ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦
      (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp (by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), ← h_eq_enn]; exact sum_le_tsum s)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm_c] at h_eq_enn
  exact ((ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _)
    (sq_nonneg _)).mp h_eq_enn) ▸ hsumm_c.hasSum

private lemma hasSum_inner_harmonicEval_sq (d : ℕ)
    (v : H) (f : Lp H 2 (σₛ d)) :
    HasSum (fun idx : Σ l : ℕ, Fin (sphericalHarmonicDim d l) ↦
      ⟪v, harmonicEvalFunctional d (sphericalHarmonicBasisFun d idx.1 idx.2) f⟫ ^ 2)
      (‖((innerSL ℝ v).compLp f)‖ ^ 2) := by
  let coord : Lp ℝ 2 (σₛ d) := (innerSL ℝ v).compLp f
  let shb := MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1))
  have hcoord_inner (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
      ⟪shb ⟨l, m⟩, coord⟫ = ⟪v, harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f⟫ := by
    rw [← toLp_sphericalHarmonicBasisFun, L2.inner_def, harmonicEvalFunctional_apply]
    change ∫ u,
      ⟪(ContinuousMap.toLp 2 (σₛ d) ℝ (sphericalHarmonicBasisFun d l m)) u, coord u⟫ ∂σₛ d =
      (innerSL ℝ v) (∫ u, sphericalHarmonicBasisFun d l m u • f u ∂σₛ d)
    rw [← (innerSL ℝ v).integral_comp_comm
      (integrable_continuousMap_smul_lp d (sphericalHarmonicBasisFun d l m) f)]
    refine integral_congr_ae ?_
    filter_upwards [(sphericalHarmonicBasisFun d l m).coeFn_toAEEqFun (σₛ d),
      (innerSL ℝ v).coeFn_compLp f] with u h1 h2
    change ⟪(ContinuousMap.toAEEqFun (σₛ d) (sphericalHarmonicBasisFun d l m)) u, coord u⟫ =
      (innerSL ℝ v) (sphericalHarmonicBasisFun d l m u • f u)
    rw [h1, h2, innerSL_apply_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
      inner_smul_right, mul_comm]
  have hnorm := ((shb.hasSum_repr coord).mapL (innerSL ℝ coord)).congr_fun fun idx ↦ by
    rw [innerSL_apply_apply, HilbertBasis.repr_apply_apply, inner_smul_right]
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at hnorm
  exact hnorm.congr_fun fun idx ↦ by
    let idx' : Σ l : ℕ, Fin (sphericalHarmonicDim d l) := ⟨idx.1, idx.2⟩
    have h1 : ⟪shb idx, coord⟫ * ⟪coord, shb idx⟫ = ⟪shb ⟨idx'.1, idx'.2⟩, coord⟫ ^ 2 := by
      rw [real_inner_comm coord (shb idx), sq]
    rw [h1, hcoord_inner idx'.1 idx'.2]

/-- **Parseval decomposition** in $L^2(\mathbb{S}^d; \mathcal{H})$:
$\|f\|_{L^2(\mathbb{S}^d; \mathcal{H})}^2 =
\sum_{l=0}^\infty \|P_l f\|_{L^2(\mathbb{S}^d; \mathcal{H})}^2$. -/
theorem hasSum_norm_sphereProj_sq [TopologicalSpace.SeparableSpace H] (d : ℕ)
    (f : Lp H 2 (σₛ d)) : HasSum (fun l : ℕ ↦ ‖sphereProj d l f‖ ^ 2) (‖f‖ ^ 2) := by
  have hsumm : Summable (fun l : ℕ ↦ ‖sphereProj d l f‖ ^ 2) :=
    summable_of_sum_le (c := ‖f‖ ^ 2) (fun _ ↦ sq_nonneg _) fun F ↦ by
      have hsq := norm_sub_sum_sphereProj_sq d f F
      linarith [sq_nonneg ‖f - ∑ l ∈ F, sphereProj d l f‖]
  suffices htsum : (∑' l : ℕ, ‖sphereProj d l f‖ ^ 2) = ‖f‖ ^ 2 from htsum ▸ hsumm.hasSum
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℝ H
  have hcp (k : ι) := hasSum_inner_harmonicEval_sq d (e k) f
  have hmp (idx : Σ l : ℕ, Fin (sphericalHarmonicDim d l)) :=
    hasSum_hilbertBasis_inner_sq e
      (harmonicEvalFunctional d (sphericalHarmonicBasisFun d idx.1 idx.2) f)
  have hfp := hasSum_norm_coord_sq d e f
  let G : ι × (Σ l : ℕ, Fin (sphericalHarmonicDim d l)) → ℝ := fun p ↦
    ⟪e p.1, harmonicEvalFunctional d (sphericalHarmonicBasisFun d p.2.1 p.2.2) f⟫ ^ 2
  have hG : Summable G := (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr
    ⟨fun k ↦ (hcp k).summable, hfp.summable.congr fun k ↦ (hcp k).tsum_eq.symm⟩
  let term : (Σ l : ℕ, Fin (sphericalHarmonicDim d l)) → ℝ := fun idx ↦
    ‖harmonicEvalFunctional d (sphericalHarmonicBasisFun d idx.1 idx.2) f‖ ^ 2
  have ht : Summable term := (Summable.prod hG.prod_symm).congr fun idx ↦ (hmp idx).tsum_eq
  have hsigma :
      (∑' l : ℕ, ∑ m : Fin (sphericalHarmonicDim d l), term ⟨l, m⟩) = ∑' idx, term idx := by
    simp_rw [← tsum_fintype (L := SummationFilter.unconditional _)]; exact ht.tsum_sigma.symm
  calc (∑' l : ℕ, ‖sphereProj d l f‖ ^ 2)
    _ = ∑' l : ℕ, ∑ m : Fin (sphericalHarmonicDim d l), term ⟨l, m⟩ := by
        simp_rw [norm_sphereProj_sq_eq_sum]; rfl
    _ = ∑' idx, term idx := hsigma
    _ = ∑' idx, ∑' k : ι, G (k, idx) := tsum_congr fun idx ↦ (hmp idx).tsum_eq.symm
    _ = ∑' k : ι, ∑' idx, G (k, idx) := hG.tsum_comm
    _ = ∑' k : ι, ‖((innerSL ℝ (e k)).compLp f)‖ ^ 2 := tsum_congr fun k ↦ (hcp k).tsum_eq
    _ = ‖f‖ ^ 2 := hfp.tsum_eq

/-- Norm-convergent series expansion $f = \sum_{l=0}^\infty P_l f$ in
$L^2(\mathbb{S}^d; \mathcal{H})$. -/
theorem hasSum_sphereProj [TopologicalSpace.SeparableSpace H] (d : ℕ) (f : Lp H 2 (σₛ d)) :
    HasSum (fun l : ℕ ↦ sphereProj d l f) f := by
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_nhds]; intro ε hε
  have hparseval := hasSum_norm_sphereProj_sq d f
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_nhds] at hparseval
  filter_upwards [hparseval (ε ^ 2) (sq_pos_of_pos hε)] with F hF
  have hpyth := norm_sub_sum_sphereProj_sq d f F
  rw [Real.dist_eq, abs_of_nonpos (by linarith [sq_nonneg ‖f - ∑ l ∈ F, sphereProj d l f‖])] at hF
  rw [dist_comm, dist_eq_norm]; nlinarith [norm_nonneg (f - ∑ l ∈ F, sphereProj d l f)]

end VectorSphericalProjections

/-! ### Section 3: Operator-valued Schoenberg sequences and spectral covariance operators -/

section SchoenbergOperatorSequences

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A $d$-functional Schoenberg sequence $\{b_l\}_{l \ge 0}$ on $\mathcal{H}$: each $b_l$ is a
positive trace-class operator on $\mathcal{H}$ and
$\sum_{l=0}^\infty h(l)\,\mathrm{tr}(b_l) < \infty$. -/
structure IsSchoenbergOperatorSeq (d : ℕ) (b : ℕ → (H →L[ℝ] H)) : Prop where
  isPositive : ∀ l : ℕ, (b l).IsPositive
  mem_traceClass : ∀ l : ℕ,
    b l ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule
  summable_dim_mul_trace :
    Summable (fun l : ℕ ↦ (sphericalHarmonicDim d l : ℝ) * (b l).operatorTrace)

/-- Strict positivity (injectivity) of every spectral component $b_l$ of a $d$-functional
Schoenberg sequence, corresponding to $\ker \mathcal{B} = \{0\}$ (Section 3, Assumption A1). -/
structure IsStrictlyPositiveSchoenbergOperatorSeq (d : ℕ) (b : ℕ → (H →L[ℝ] H)) : Prop
    extends IsSchoenbergOperatorSeq d b where
  ker_eq_bot : ∀ l : ℕ, LinearMap.ker (b l : H →ₗ[ℝ] H) = ⊥

/-- Operator norm bound `‖sphereProj d l‖ ≤ 1`. -/
theorem norm_sphereProj_le (d l : ℕ) :
    ‖(sphereProj d l : Lp H 2 (σₛ d) →L[ℝ] _)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  have hle : ‖sphereProj d l f‖ ^ 2 ≤ ‖sphereProj d l f‖ * ‖f‖ :=
    (inner_sphereProj_self_eq_norm_sq d l f) ▸ real_inner_le_norm (sphereProj d l f) f
  by_cases h0 : ‖sphereProj d l f‖ = 0
  · rw [h0]; exact norm_nonneg f
  · have hpos : 0 < ‖sphereProj d l f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Nonnegativity of `operatorTrace` for a positive operator. -/
theorem operatorTrace_nonneg_of_isPositive {T : H →L[ℝ] H} (hT : T.IsPositive) :
    0 ≤ T.operatorTrace := by
  rw [ContinuousLinearMap.operatorTrace_def]
  exact tsum_nonneg fun i ↦ hT.inner_nonneg_right _

/-- Operator norm is bounded by `operatorTrace` for a positive trace-class operator. -/
theorem norm_le_operatorTrace_of_isPositive {T : H →L[ℝ] H} (hT : T.IsPositive)
    (hTc : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    ‖T‖ ≤ T.operatorTrace := by
  have hle : ‖T‖ₑ ≤ ENNReal.ofReal T.operatorTrace :=
    T.enorm_le_nuclearENorm.trans_eq
      (ContinuousLinearMap.nuclearENorm_eq_ofReal_re_operatorTrace_of_isPositive hT hTc)
  exact (ENNReal.ofReal_le_ofReal_iff (operatorTrace_nonneg_of_isPositive hT)).mp
    (by simpa using hle)

/-- Spectral covariance operator $\mathcal{B} = \sum_{l=0}^\infty b_l P_l$ on
$L^2(\mathbb{S}^d; \mathcal{H})$ associated with an operator sequence $\{b_l\}_{l \ge 0}$. -/
def schoenbergCovOp (d : ℕ) (b : ℕ → (H →L[ℝ] H)) : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d) :=
  ∑' l : ℕ, postcompLp d (b l) ∘L sphereProj d l

omit [CompleteSpace H] in
/-- Definitional unfolding of `schoenbergCovOp`. -/
theorem schoenbergCovOp_def (d : ℕ) (b : ℕ → (H →L[ℝ] H)) :
    schoenbergCovOp d b = ∑' l : ℕ, postcompLp d (b l) ∘L sphereProj d l := by
  unfold schoenbergCovOp; rfl

/-- Unconditional operator-norm summability of `l ↦ postcompLp d (b l) ∘L sphereProj d l` for
any $d$-functional Schoenberg sequence ($d \ge 1$). -/
theorem summable_schoenbergCovOp_term {d : ℕ} (hd : 1 ≤ d) {b : ℕ → (H →L[ℝ] H)}
    (hb : IsSchoenbergOperatorSeq d b) :
    Summable (fun l : ℕ ↦ postcompLp d (b l) ∘L sphereProj d l) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
    hb.summable_dim_mul_trace)
  have hdim : (1 : ℝ) ≤ (sphericalHarmonicDim d l : ℝ) := by
    exact_mod_cast one_le_sphericalHarmonicDim hd l
  calc ‖postcompLp d (b l) ∘L sphereProj d l‖
    _ ≤ ‖postcompLp d (b l)‖ * ‖sphereProj (H := H) d l‖ := opNorm_comp_le _ _
    _ ≤ ‖b l‖ * 1 := mul_le_mul (norm_postcompLp_le d (b l)) (norm_sphereProj_le d l)
        (norm_nonneg _) (norm_nonneg _)
    _ = ‖b l‖ := mul_one _
    _ ≤ (b l).operatorTrace := norm_le_operatorTrace_of_isPositive (hb.isPositive l)
        (hb.mem_traceClass l)
    _ ≤ (sphericalHarmonicDim d l : ℝ) * (b l).operatorTrace :=
        le_mul_of_one_le_left (operatorTrace_nonneg_of_isPositive (hb.isPositive l)) hdim

/-- Unconditional operator-norm summability of `l ↦ postcompLp d (T l) ∘L sphereProj d l`
whenever `‖T l‖ → 0` as `l → ∞`. -/
theorem summable_postcompLp_comp_sphereProj_of_tendsto_norm_zero
    [TopologicalSpace.SeparableSpace H] (d : ℕ) {T : ℕ → (H →L[ℝ] H)}
    (hT0 : Tendsto (fun l : ℕ ↦ ‖T l‖) atTop (𝓝 0)) :
    Summable (fun l : ℕ ↦ postcompLp d (T l) ∘L sphereProj d l) := by
  refine summable_iff_cauchySeq_finset.mpr (cauchySeq_finset_iff_vanishing_norm.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hT0 (ε / 2) (half_pos hε)
  refine ⟨Finset.range N, fun t ht ↦ lt_of_le_of_lt
    (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun f ↦ ?_) (half_lt_self hε)⟩
  have hpair : Pairwise fun l l' : ℕ ↦
      ⟪(postcompLp d (T l) ∘L sphereProj d l) f,
        (postcompLp d (T l') ∘L sphereProj d l') f⟫ = 0 := by
    intro l l' hne
    rw [congrArg (fun A ↦ A f) (postcompLp_comp_sphereProj d l (T l)),
      congrArg (fun A ↦ A f) (postcompLp_comp_sphereProj d l' (T l')), comp_apply, comp_apply]
    exact inner_sphereProj_eq_zero_of_ne d hne _ _
  have hsum_sq : ‖∑ l ∈ t, (postcompLp d (T l) ∘L sphereProj d l) f‖ ^ 2 =
      ∑ l ∈ t, ‖(postcompLp d (T l) ∘L sphereProj d l) f‖ ^ 2 :=
    TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
      (fun _ _ _ _ hne ↦ hpair hne)
  have hbound : ∑ l ∈ t, ‖(postcompLp d (T l) ∘L sphereProj d l) f‖ ^ 2 ≤
      (ε / 2) ^ 2 * ‖f‖ ^ 2 := by
    calc ∑ l ∈ t, ‖(postcompLp d (T l) ∘L sphereProj d l) f‖ ^ 2
      _ ≤ ∑ l ∈ t, (ε / 2) ^ 2 * ‖sphereProj d l f‖ ^ 2 := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hNl : N ≤ l := by
            by_contra hlt; exact Finset.disjoint_left.mp ht hl (Finset.mem_range.mpr (by omega))
          have hTl : ‖T l‖ ≤ ε / 2 := by
            simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hN l hNl).le
          have hstep : ‖postcompLp d (T l) (sphereProj d l f)‖ ≤ (ε / 2) * ‖sphereProj d l f‖ :=
            ((postcompLp d (T l)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right ((norm_postcompLp_le d (T l)).trans hTl) (norm_nonneg _))
          have hsq : ‖postcompLp d (T l) (sphereProj d l f)‖ ^ 2 ≤
              ((ε / 2) * ‖sphereProj d l f‖) ^ 2 :=
            sq_le_sq₀ (norm_nonneg _) (mul_nonneg (half_pos hε).le (norm_nonneg _)) |>.mpr hstep
          simpa [comp_apply, mul_pow] using hsq
      _ = (ε / 2) ^ 2 * ∑ l ∈ t, ‖sphereProj d l f‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (ε / 2) ^ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left
          (sum_le_hasSum t (fun _ _ ↦ sq_nonneg _) (hasSum_norm_sphereProj_sq (H := H) d f))
          (sq_nonneg _)
  rw [sum_apply, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (half_pos hε).le (norm_nonneg f)),
    hsum_sq, mul_pow]
  exact hbound

omit [CompleteSpace H] in
/-- Pointwise series expansion of `schoenbergCovOp`. -/
theorem schoenbergCovOp_apply (d : ℕ) {b : ℕ → (H →L[ℝ] H)}
    (hsumm : Summable (fun l : ℕ ↦ postcompLp d (b l) ∘L sphereProj d l))
    (f : Lp H 2 (σₛ d)) :
    schoenbergCovOp d b f = ∑' l : ℕ, postcompLp d (b l) (sphereProj d l f) := by
  rw [schoenbergCovOp_def]
  exact (ContinuousLinearMap.apply ℝ (Lp H 2 (σₛ d)) f).map_tsum hsumm

/-- Left spectral projection: $P_l \circ \mathcal{B} = b_l P_l$. -/
theorem sphereProj_comp_schoenbergCovOp (d l : ℕ) {b : ℕ → (H →L[ℝ] H)}
    (hsumm : Summable (fun k : ℕ ↦ postcompLp d (b k) ∘L sphereProj d k)) :
    sphereProj d l ∘L schoenbergCovOp d b = postcompLp d (b l) ∘L sphereProj d l := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hsf : Summable (fun k : ℕ ↦ postcompLp d (b k) (sphereProj d k f)) := by
    simpa using ((ContinuousLinearMap.apply ℝ (Lp H 2 _) f).hasSum hsumm.hasSum).summable
  rw [comp_apply, schoenbergCovOp_apply d hsumm, (sphereProj d l).map_tsum hsf, tsum_eq_single l]
  · rw [← comp_apply, ← postcompLp_comp_sphereProj, comp_apply, sphereProj_idem]; rfl
  · intro k hkl
    have hcomm : sphereProj d l (postcompLp d (b k) (sphereProj d k f)) =
        postcompLp d (b k) ((sphereProj d l ∘L sphereProj d k) f) :=
      (congrArg (fun A ↦ A (sphereProj d k f)) (postcompLp_comp_sphereProj d l (b k))).symm
    rw [hcomm, sphereProj_comp_of_ne d hkl]; simp

/-- Right spectral projection: $\mathcal{B} \circ P_l = b_l P_l$. -/
theorem schoenbergCovOp_comp_sphereProj (d l : ℕ) {b : ℕ → (H →L[ℝ] H)}
    (hsumm : Summable (fun k : ℕ ↦ postcompLp d (b k) ∘L sphereProj d k)) :
    schoenbergCovOp d b ∘L sphereProj d l = postcompLp d (b l) ∘L sphereProj d l := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [comp_apply, schoenbergCovOp_apply d hsumm, tsum_eq_single l]
  · simp [sphereProj_idem]
  · intro k hkl
    have h0 : (sphereProj d k ∘L sphereProj d l) f = 0 := by
      rw [sphereProj_comp_of_ne d hkl.symm]; rfl
    change postcompLp d (b k) ((sphereProj d k ∘L sphereProj d l) f) = 0; rw [h0, map_zero]

/-- `schoenbergCovOp` is self-adjoint when every $b_l$ is self-adjoint. -/
theorem isSelfAdjoint_schoenbergCovOp (d : ℕ) {b : ℕ → (H →L[ℝ] H)}
    (hsa : ∀ l : ℕ, IsSelfAdjoint (b l))
    (hsumm : Summable (fun l : ℕ ↦ postcompLp d (b l) ∘L sphereProj d l)) :
    IsSelfAdjoint (schoenbergCovOp d b) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  have hsf : Summable (fun k : ℕ ↦ postcompLp d (b k) (sphereProj d k f)) := by
    simpa using ((ContinuousLinearMap.apply ℝ (Lp H 2 _) f).hasSum hsumm.hasSum).summable
  have hsg : Summable (fun k : ℕ ↦ postcompLp d (b k) (sphereProj d k g)) := by
    simpa using ((ContinuousLinearMap.apply ℝ (Lp H 2 _) g).hasSum hsumm.hasSum).summable
  change ⟪schoenbergCovOp d b f, g⟫ = ⟪f, schoenbergCovOp d b g⟫
  rw [schoenbergCovOp_apply d hsumm, schoenbergCovOp_apply d hsumm,
    show ⟪∑' l : ℕ, postcompLp d (b l) (sphereProj d l f), g⟫ =
      (innerSL ℝ g) (∑' l : ℕ, postcompLp d (b l) (sphereProj d l f)) from real_inner_comm _ _,
    show ⟪f, ∑' l : ℕ, postcompLp d (b l) (sphereProj d l g)⟫ =
      (innerSL ℝ f) (∑' l : ℕ, postcompLp d (b l) (sphereProj d l g)) from rfl,
    (innerSL ℝ g).map_tsum hsf, (innerSL ℝ f).map_tsum hsg]
  simp_rw [innerSL_apply_apply]
  refine tsum_congr fun l ↦ ?_
  have hcomm : postcompLp d (b l) (sphereProj d l g) =
      sphereProj d l (postcompLp d (b l) g) :=
    congrArg (fun A ↦ A g) (postcompLp_comp_sphereProj d l (b l))
  calc ⟪g, postcompLp d (b l) (sphereProj d l f)⟫
    _ = ⟪postcompLp d (b l) (sphereProj d l f), g⟫ := real_inner_comm _ _
    _ = ⟪sphereProj d l f, (ContinuousLinearMap.adjoint (postcompLp d (b l))) g⟫ :=
        (adjoint_inner_right (postcompLp d (b l)) (sphereProj d l f) g).symm
    _ = ⟪sphereProj d l f, postcompLp d (b l) g⟫ := by
        rw [adjoint_postcompLp, ContinuousLinearMap.isSelfAdjoint_iff'.mp (hsa l)]
    _ = ⟪f, (ContinuousLinearMap.adjoint (sphereProj d l)) (postcompLp d (b l) g)⟫ :=
        (adjoint_inner_right (sphereProj d l) f (postcompLp d (b l) g)).symm
    _ = ⟪f, postcompLp d (b l) (sphereProj d l g)⟫ := by rw [adjoint_sphereProj, hcomm]

/-- `schoenbergCovOp` is a positive operator when every $b_l$ is positive. -/
theorem isPositive_schoenbergCovOp (d : ℕ) {b : ℕ → (H →L[ℝ] H)}
    (hpos : ∀ l : ℕ, (b l).IsPositive)
    (hsumm : Summable (fun l : ℕ ↦ postcompLp d (b l) ∘L sphereProj d l)) :
    (schoenbergCovOp d b).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
      (isSelfAdjoint_schoenbergCovOp d (fun l ↦ (hpos l).isSelfAdjoint) hsumm), fun f ↦ ?_⟩
  have hsf : Summable (fun k : ℕ ↦ postcompLp d (b k) (sphereProj d k f)) := by
    simpa using ((ContinuousLinearMap.apply ℝ (Lp H 2 _) f).hasSum hsumm.hasSum).summable
  rw [schoenbergCovOp_apply d hsumm, real_inner_comm]
  change 0 ≤ (innerSL ℝ f) (∑' l : ℕ, postcompLp d (b l) (sphereProj d l f))
  rw [(innerSL ℝ f).map_tsum hsf]
  simp_rw [innerSL_apply_apply]
  refine tsum_nonneg fun l ↦ ?_
  have hc : postcompLp d (b l) (sphereProj d l f) =
      sphereProj d l (postcompLp d (b l) (sphereProj d l f)) := by
    calc postcompLp d (b l) (sphereProj d l f)
      _ = (postcompLp d (b l) ∘L sphereProj d l) (sphereProj d l f) := by
          rw [comp_apply, sphereProj_idem]
      _ = sphereProj d l (postcompLp d (b l) (sphereProj d l f)) :=
          congrArg (fun A ↦ A (sphereProj d l f)) (postcompLp_comp_sphereProj d l (b l))
  have hidem : ⟪f, postcompLp d (b l) (sphereProj d l f)⟫ =
      ⟪postcompLp d (b l) (sphereProj d l f), sphereProj d l f⟫ := by
    conv_lhs => rw [hc]
    rw [← adjoint_inner_left, adjoint_sphereProj, real_inner_comm]
  rw [hidem]; exact (isPositive_postcompLp d (hpos l)).inner_nonneg_left _

/-- Injectivity equivalence $\ker \mathcal{B} = \{0\} \iff \forall l,\; \ker b_l = \{0\}$ for
$d \ge 1$. -/
theorem ker_schoenbergCovOp_eq_bot_iff [TopologicalSpace.SeparableSpace H] {d : ℕ} (hd : 1 ≤ d)
    {b : ℕ → (H →L[ℝ] H)} (hb : IsSchoenbergOperatorSeq d b) :
    LinearMap.ker (schoenbergCovOp d b).toLinearMap = ⊥ ↔
      ∀ l : ℕ, LinearMap.ker (b l).toLinearMap = ⊥ := by
  have hsumm := summable_schoenbergCovOp_term hd hb
  constructor
  · intro hker l
    rw [Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    let Y := sphericalHarmonicBasisFun d l ⟨0, one_le_sphericalHarmonicDim hd l⟩
    let f := pureTensorLp d Y x
    have hBf : schoenbergCovOp d b f = 0 := by
      have h1 := congrArg (fun A ↦ A f) (schoenbergCovOp_comp_sphereProj d l hsumm)
      have hPf : sphereProj d l f = f := by simp only [f, Y, sphereProj_pureTensorLp, ↓reduceIte]
      rw [comp_apply, comp_apply, hPf] at h1; rw [h1]
      refine Lp.ext_iff.mpr ?_
      filter_upwards [ae_postcompLp_apply d (b l) f, ae_pureTensorLp_apply d Y x,
        Lp.coeFn_zero H 2 _] with u hu1 hu2 hu3
      rw [hu1, show f u = (pureTensorLp d Y x) u from rfl, hu2, hu3, Pi.zero_apply,
        map_smul, hx, smul_zero]
    have hf0 : f = 0 := (Submodule.eq_bot_iff _).mp hker f hBf
    have hev := congrArg (harmonicEvalFunctional d Y) hf0
    simp only [f, Y, harmonicEvalFunctional_pureTensorLp_basis, ↓reduceIte, map_zero] at hev
    exact hev
  · intro hker
    rw [Submodule.eq_bot_iff]; intro f hf
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
    have hproj0 (l : ℕ) : sphereProj d l f = 0 := by
      have h1 := congrArg (fun A ↦ A f) (sphereProj_comp_schoenbergCovOp d l hsumm)
      rw [comp_apply, hf, map_zero, comp_apply] at h1
      have hidem_P : sphereProj d l (sphereProj d l f) = 0 := by
        rw [sphereProj_def, sum_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [modeProj_def, comp_apply]; let Y := sphericalHarmonicBasisFun d l m
        have h2 := congrArg (harmonicEvalFunctional d Y) h1.symm
        rw [map_zero, harmonicEvalFunctional_apply] at h2
        have h3 : (b l) (harmonicEvalFunctional d Y (sphereProj d l f)) = 0 := by
          rw [harmonicEvalFunctional_apply,
            ← (b l).integral_comp_comm (integrable_continuousMap_smul_lp d Y (sphereProj d l f))]
          refine Eq.trans ?_ h2; refine integral_congr_ae ?_
          filter_upwards [ae_postcompLp_apply d (b l) (sphereProj d l f)] with u hu
          rw [hu, map_smul]
        have hm0 : harmonicEvalFunctional d Y (sphereProj d l f) = 0 :=
          (Submodule.eq_bot_iff _).mp (hker l) _ h3
        change pureTensorLp d Y (harmonicEvalFunctional d Y (sphereProj d l f)) = 0
        rw [hm0, map_zero]
      rwa [sphereProj_idem] at hidem_P
    have hsum := hasSum_sphereProj d f; simp_rw [hproj0] at hsum; exact hsum.unique hasSum_zero

private lemma nuclearENorm_le_of_tendsto_isPositive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : ℕ → (E →L[ℝ] E)} {T : E →L[ℝ] E}
    (htend : Tendsto S atTop (𝓝 T)) (hpos : ∀ n : ℕ, (S n).IsPositive)
    (htc : ∀ n : ℕ,
      S n ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge E E).finiteSubmodule)
    {C : ℝ} (hC : ∀ n : ℕ, (S n).operatorTrace ≤ C) : T.nuclearENorm ≤ ENNReal.ofReal C := by
  rw [ContinuousLinearMap.nuclearENorm_eq_iSup_kyFanGauge]; refine iSup_le fun k ↦ ?_
  refine le_of_tendsto
    ((ENNReal.continuous_coe.comp (ContinuousLinearMap.continuous_kyFanGauge k)).tendsto _ |>.comp
      htend)
    (Eventually.of_forall fun n ↦ ((S n).kyFanGauge_le_nuclearENorm k).trans ?_)
  rw [ContinuousLinearMap.nuclearENorm_eq_ofReal_re_operatorTrace_of_isPositive (hpos n) (htc n),
    RCLike.re_to_real]
  exact ENNReal.ofReal_le_ofReal (hC n)

omit [CompleteSpace H] in
private lemma postcompLp_zero (d : ℕ) : postcompLp d (0 : H →L[ℝ] H) = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext_iff.mpr ?_
  filter_upwards [ae_postcompLp_apply d (0 : H →L[ℝ] H) f, Lp.coeFn_zero H 2 (σₛ d)] with u hu1 _
  simp [hu1]

private lemma isPositive_single_postcomp_sphereProj (d l : ℕ) {T : H →L[ℝ] H}
    (hT : T.IsPositive) : (postcompLp d T ∘L sphereProj d l).IsPositive := by
  let b1 : ℕ → (H →L[ℝ] H) := fun k ↦ if k = l then T else 0
  have hb1_pos : ∀ k : ℕ, (b1 k).IsPositive := fun k ↦ by
    dsimp only [b1]; split_ifs
    · exact hT
    · simp [ContinuousLinearMap.isPositive_iff, LinearMap.IsSymmetric]
  have hb1_zero {k : ℕ} (hk : k ≠ l) : postcompLp d (b1 k) ∘L sphereProj d k = 0 := by
    have h0 : b1 k = 0 := ite_eq_right_iff.mpr fun h ↦ (hk h).elim
    exact ContinuousLinearMap.ext fun f ↦ by simp [h0, postcompLp_zero]
  have hb1_summ : Summable fun k : ℕ ↦ postcompLp d (b1 k) ∘L sphereProj d k :=
    summable_of_ne_finset_zero (s := {l}) fun k hk ↦ hb1_zero (Finset.notMem_singleton.mp hk)
  have hb1_eq : schoenbergCovOp d b1 = postcompLp d T ∘L sphereProj d l := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have hz {k : ℕ} (hk : k ≠ l) : postcompLp d (b1 k) (sphereProj d k f) = 0 :=
      congrArg (fun A ↦ A f) (hb1_zero hk)
    rw [schoenbergCovOp_apply d hb1_summ f, tsum_eq_single l fun k hk ↦ hz hk]
    have hbl : b1 l = T := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    rw [hbl, comp_apply]
  rw [← hb1_eq]; exact isPositive_schoenbergCovOp d hb1_pos hb1_summ

private lemma traceClass_and_trace_postcomp_modeProj (d l : ℕ)
    (m : Fin (sphericalHarmonicDim d l)) {T : H →L[ℝ] H}
    (hT_tc : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    postcompLp d T ∘L modeProj d l m ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge _ _).finiteSubmodule ∧
      (postcompLp d T ∘L modeProj d l m).operatorTrace = T.operatorTrace := by
  let Y := sphericalHarmonicBasisFun d l m
  have hmode_fac :
      postcompLp d T ∘L modeProj d l m = pureTensorLp d Y ∘L (T ∘L harmonicEvalFunctional d Y) := by
    refine ContinuousLinearMap.ext fun f ↦ ?_; ext1
    filter_upwards [ae_postcompLp_apply d T (modeProj d l m f),
      ae_pureTensorLp_apply d Y (harmonicEvalFunctional d Y f),
      ae_pureTensorLp_apply d Y (T (harmonicEvalFunctional d Y f))] with u hu1 hu2 hu3
    change (postcompLp d T (modeProj d l m f)) u =
      (pureTensorLp d Y (T (harmonicEvalFunctional d Y f))) u
    rw [hu1, show (modeProj d l m f) u = (pureTensorLp d Y (harmonicEvalFunctional d Y f)) u
      from rfl, hu2, hu3, map_smul]
  have h1_fin : (T ∘L harmonicEvalFunctional d Y).nuclearENorm < ∞ := by
    have hT_fin : T.nuclearENorm < ∞ := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hT_tc
    have hle := ContinuousLinearMap.nuclearENorm_comp_comp_le
      (ContinuousLinearMap.id ℝ H) T (harmonicEvalFunctional d Y)
    rw [id_comp] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT_fin) eNorm_lt_top)
  refine ⟨?_, ?_⟩
  · rw [hmode_fac, TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.OperatorIdealFamily.gauge_traceClass]
    have hle := ContinuousLinearMap.nuclearENorm_comp_comp_le
      (pureTensorLp d Y) (T ∘L harmonicEvalFunctional d Y)
      (ContinuousLinearMap.id ℝ (Lp H 2 (σₛ d)))
    rw [comp_id] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top h1_fin) eNorm_lt_top)
  · rw [hmode_fac, ContinuousLinearMap.operatorTrace_comp_comm h1_fin, comp_assoc]
    have hid : harmonicEvalFunctional d Y ∘L pureTensorLp d Y = ContinuousLinearMap.id ℝ H :=
      ContinuousLinearMap.ext fun x ↦ by
        simp only [Y, comp_apply, harmonicEvalFunctional_pureTensorLp_basis, ↓reduceIte,
          ContinuousLinearMap.id_apply]
    rw [hid, comp_id]

private lemma traceClass_and_trace_postcomp_sphereProj (d l : ℕ) {T : H →L[ℝ] H}
    (hT_tc : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    postcompLp d T ∘L sphereProj d l ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge _ _).finiteSubmodule ∧
      (postcompLp d T ∘L sphereProj d l).operatorTrace =
        (sphericalHarmonicDim d l : ℝ) * T.operatorTrace := by
  let f (m : Fin (sphericalHarmonicDim d l)) := postcompLp d T ∘L modeProj d l m
  have hf_tc (m : Fin (sphericalHarmonicDim d l)) : f m ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge _ _).finiteSubmodule :=
    (traceClass_and_trace_postcomp_modeProj d l m hT_tc).1
  have hblock : postcompLp d T ∘L sphereProj d l = ∑ m : Fin (sphericalHarmonicDim d l), f m :=
    ContinuousLinearMap.ext fun g ↦ by simp [f, sphereProj_def, sum_apply, map_sum]
  refine ⟨hblock ▸ Submodule.sum_mem _ fun m _ ↦ hf_tc m, ?_⟩
  have hsum_tr : ∀ s : Finset (Fin (sphericalHarmonicDim d l)),
      (∑ m ∈ s, f m).operatorTrace = ∑ m ∈ s, (f m).operatorTrace := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [ContinuousLinearMap.operatorTrace_def]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (hf_tc a)
          (Submodule.sum_mem _ fun m _ ↦ hf_tc m), ih]
  rw [hblock, hsum_tr]
  exact (Finset.sum_congr rfl fun m _ ↦
    (traceClass_and_trace_postcomp_modeProj d l m hT_tc).2).trans (by simp)

private lemma partialSum_mem_traceClass_and_trace (d : ℕ) {b : ℕ → (H →L[ℝ] H)}
    (hb : IsSchoenbergOperatorSeq d b) (F : Finset ℕ) :
    (∑ l ∈ F, postcompLp d (b l) ∘L sphereProj d l) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge _ _).finiteSubmodule ∧
      (∑ l ∈ F, postcompLp d (b l) ∘L sphereProj d l).operatorTrace =
        ∑ l ∈ F, (sphericalHarmonicDim d l : ℝ) * (b l).operatorTrace := by
  induction F using Finset.induction_on with
  | empty => exact ⟨Submodule.zero_mem _, by simp [ContinuousLinearMap.operatorTrace_def]⟩
  | insert a s ha ih =>
    have ha_tc := traceClass_and_trace_postcomp_sphereProj d a (hb.mem_traceClass a)
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_insert ha]; exact Submodule.add_mem _ ha_tc.1 ih.1
    · rw [Finset.sum_insert ha, Finset.sum_insert ha,
        ContinuousLinearMap.operatorTrace_add_of_mem_traceClass ha_tc.1 ih.1, ha_tc.2, ih.2]

private lemma nuclearENorm_sub_schoenbergPartialSum_le {d : ℕ} (hd : 1 ≤ d)
    {b : ℕ → (H →L[ℝ] H)} (hb : IsSchoenbergOperatorSeq d b) (L : ℕ) :
    (schoenbergCovOp d b - ∑ l ∈ Finset.range L,
      postcompLp d (b l) ∘L sphereProj d l).nuclearENorm ≤
      ENNReal.ofReal
        (∑' m : ℕ, (sphericalHarmonicDim d (L + m) : ℝ) * (b (L + m)).operatorTrace) := by
  let term (k : ℕ) := postcompLp d (b k) ∘L sphereProj d k
  let S_shift (M : ℕ) := ∑ m ∈ Finset.range M, term (L + m)
  have hshift_eq (M : ℕ) : S_shift M = ∑ l ∈ (Finset.range M).image (L + ·), term l :=
    (Finset.sum_image (f := term) fun _ _ _ _ h ↦ add_right_injective L h).symm
  have hshift_pos (M : ℕ) : (S_shift M).IsPositive := by
    induction M with
    | zero => simp [S_shift, ContinuousLinearMap.isPositive_iff, LinearMap.IsSymmetric]
    | succ M ih =>
      rw [show S_shift (M + 1) = S_shift M + term (L + M) from Finset.sum_range_succ _ M]
      exact ih.add (isPositive_single_postcomp_sphereProj d (L + M) (hb.isPositive (L + M)))
  have hshift_tr (M : ℕ) : (S_shift M).operatorTrace =
      ∑ m ∈ Finset.range M, (sphericalHarmonicDim d (L + m) : ℝ) * (b (L + m)).operatorTrace := by
    rw [hshift_eq M, (partialSum_mem_traceClass_and_trace d hb _).2,
      Finset.sum_image (f := fun l ↦ (sphericalHarmonicDim d l : ℝ) * (b l).operatorTrace)
        fun _ _ _ _ h ↦ add_right_injective L h]
  have hsumm : Summable term := summable_schoenbergCovOp_term hd hb
  have htend_tail : Tendsto S_shift atTop
      (𝓝 (schoenbergCovOp d b - ∑ l ∈ Finset.range L, term l)) := by
    have hsplit := hsumm.sum_add_tsum_nat_add L
    have hcomm : (∑' m : ℕ, term (L + m)) = ∑' m : ℕ, term (m + L) :=
      tsum_congr fun m ↦ congrArg term (add_comm L m)
    rw [show schoenbergCovOp d b - ∑ l ∈ Finset.range L, term l = ∑' m : ℕ, term (L + m) by
      rw [schoenbergCovOp_def, hcomm]; exact sub_eq_of_eq_add' hsplit.symm]
    exact (hsumm.comp_injective (add_right_injective L)).hasSum.tendsto_sum_nat
  exact nuclearENorm_le_of_tendsto_isPositive htend_tail hshift_pos
    (fun M ↦ hshift_eq M ▸ (partialSum_mem_traceClass_and_trace d hb _).1) fun M ↦
    (hshift_tr M).trans_le (sum_le_hasSum (Finset.range M)
      (fun m _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (operatorTrace_nonneg_of_isPositive (hb.isPositive (L + m))))
      (hb.summable_dim_mul_trace.comp_injective (add_right_injective L)).hasSum)

/-- Trace-class membership and exact trace formula
$\mathrm{tr}(\mathcal{B}) = \sum_{l=0}^\infty h(l)\,\mathrm{tr}(b_l)$ for a
$d$-functional Schoenberg sequence ($d \ge 1$). -/
theorem schoenbergCovOp_mem_traceClass_and_operatorTrace {d : ℕ} (hd : 1 ≤ d)
    {b : ℕ → (H →L[ℝ] H)} (hb : IsSchoenbergOperatorSeq d b) :
    schoenbergCovOp d b ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge _ _).finiteSubmodule ∧
      (schoenbergCovOp d b).operatorTrace =
        ∑' l : ℕ, (sphericalHarmonicDim d l : ℝ) * (b l).operatorTrace := by
  let B := schoenbergCovOp (H := H) d b
  let S (L : ℕ) := ∑ l ∈ Finset.range L, postcompLp d (b l) ∘L sphereProj (H := H) d l
  have hS_tc (L : ℕ) : S L ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge _ _).finiteSubmodule :=
    (partialSum_mem_traceClass_and_trace d hb _).1
  have hS_trace (L : ℕ) : (S L).operatorTrace =
      ∑ l ∈ Finset.range L, (sphericalHarmonicDim d l : ℝ) * (b l).operatorTrace :=
    (partialSum_mem_traceClass_and_trace d hb _).2
  have hB_tc : B ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge _ _).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    exact (by simpa [B] using nuclearENorm_sub_schoenbergPartialSum_le hd hb 0 :
      B.nuclearENorm ≤ _).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hB_tc, ?_⟩
  let Ctot : ℝ := ∑' l : ℕ, (sphericalHarmonicDim d l : ℝ) * (b l).operatorTrace
  have htend_rhs : Tendsto (fun L : ℕ ↦ (S L).operatorTrace) atTop (𝓝 Ctot) := by
    simp_rw [hS_trace]; exact hb.summable_dim_mul_trace.hasSum.tendsto_sum_nat
  have htend_tr : Tendsto (fun L : ℕ ↦ (S L).operatorTrace) atTop (𝓝 B.operatorTrace) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_rhs ε hε
    refine ⟨N, fun L hL ↦ ?_⟩
    have hBS : B = S L + (B - S L) := (add_sub_cancel (S L) B).symm
    have hsub : B.operatorTrace - (S L).operatorTrace = (B - S L).operatorTrace := by
      have hadd := ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (hS_tc L)
        (Submodule.sub_mem _ hB_tc (hS_tc L))
      calc B.operatorTrace - (S L).operatorTrace
        _ = (S L + (B - S L)).operatorTrace - (S L).operatorTrace := by
            rw [congrArg ContinuousLinearMap.operatorTrace hBS]
        _ = ((S L).operatorTrace + (B - S L).operatorTrace) - (S L).operatorTrace := by
            rw [hadd]
        _ = (B - S L).operatorTrace := add_sub_cancel_left _ _
    have htail_nn :
        0 ≤ ∑' m : ℕ, (sphericalHarmonicDim d (L + m) : ℝ) * (b (L + m)).operatorTrace :=
      tsum_nonneg fun m ↦ mul_nonneg (Nat.cast_nonneg _)
        (operatorTrace_nonneg_of_isPositive (hb.isPositive (L + m)))
    have htoReal : (B - S L).nuclearENorm.toReal ≤
        ∑' m : ℕ, (sphericalHarmonicDim d (L + m) : ℝ) * (b (L + m)).operatorTrace :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (nuclearENorm_sub_schoenbergPartialSum_le hd hb L)).trans_eq
        (ENNReal.toReal_ofReal htail_nn)
    have hNd := hN L hL
    have hsplit_tr := hb.summable_dim_mul_trace.sum_add_tsum_nat_add L
    simp_rw [add_comm _ L] at hsplit_tr
    rw [hS_trace L, Real.dist_eq, show (∑ l ∈ Finset.range L,
        (sphericalHarmonicDim d l : ℝ) * (b l).operatorTrace) - Ctot =
      -(∑' m : ℕ, (sphericalHarmonicDim d (L + m) : ℝ) * (b (L + m)).operatorTrace) by
        dsimp only [Ctot]; linarith, abs_neg, abs_of_nonneg htail_nn] at hNd
    rw [Real.dist_eq, abs_sub_comm, hsub]
    have htr_le := ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm
      (Submodule.sub_mem _ hB_tc (hS_tc L))
    rw [Real.norm_eq_abs] at htr_le
    exact (htr_le.trans htoReal).trans_lt hNd
  exact tendsto_nhds_unique htend_tr htend_rhs

/-- Trace-class membership of `schoenbergCovOp`. -/
theorem schoenbergCovOp_mem_traceClass {d : ℕ} (hd : 1 ≤ d) {b : ℕ → (H →L[ℝ] H)}
    (hb : IsSchoenbergOperatorSeq d b) :
    schoenbergCovOp d b ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge _ _).finiteSubmodule :=
  (schoenbergCovOp_mem_traceClass_and_operatorTrace hd hb).1

/-- Exact trace formula
$\mathrm{tr}(\mathcal{B}) = \sum_{l=0}^\infty h(l)\,\mathrm{tr}(b_l)$. -/
theorem operatorTrace_schoenbergCovOp {d : ℕ} (hd : 1 ≤ d) {b : ℕ → (H →L[ℝ] H)}
    (hb : IsSchoenbergOperatorSeq d b) :
    (schoenbergCovOp d b).operatorTrace =
      ∑' l : ℕ, (sphericalHarmonicDim d l : ℝ) * (b l).operatorTrace :=
  (schoenbergCovOp_mem_traceClass_and_operatorTrace hd hb).2

/-- Spectral operator square root $\mathcal{B}^{1/2} = \sum_{l=0}^\infty b_l^{1/2} P_l$ on
$L^2(\mathbb{S}^d; \mathcal{H})$. -/
theorem cfc_sqrt_schoenbergCovOp [TopologicalSpace.SeparableSpace H] {d : ℕ} (hd : 1 ≤ d)
    {b : ℕ → (H →L[ℝ] H)} (hb : IsSchoenbergOperatorSeq d b) :
    CFC.sqrt (schoenbergCovOp d b) = schoenbergCovOp d (fun l ↦ CFC.sqrt (b l)) := by
  have hsumm_b := summable_schoenbergCovOp_term hd hb
  have hsqrt_norm_sq (l : ℕ) : ‖CFC.sqrt (b l)‖ ^ 2 = ‖b l‖ := by
    have hcs := CStarRing.norm_star_mul_self (x := CFC.sqrt (b l))
    rw [(CFC.sqrt_nonneg (b l)).star_eq, CFC.sqrt_mul_sqrt_self (b l)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hb.isPositive l))] at hcs
    linarith [sq ‖CFC.sqrt (b l)‖]
  have hb_norm_tendsto : Tendsto (fun l : ℕ ↦ ‖b l‖) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hb.summable_dim_mul_trace.tendsto_atTop_zero (fun _ ↦ norm_nonneg _)
      fun l ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hdim : (1 : ℝ) ≤ (sphericalHarmonicDim d l : ℝ) := by
      exact_mod_cast one_le_sphericalHarmonicDim hd l
    exact (norm_le_operatorTrace_of_isPositive (hb.isPositive l) (hb.mem_traceClass l)).trans
      (le_mul_of_one_le_left (operatorTrace_nonneg_of_isPositive (hb.isPositive l)) hdim)
  have hsqrt_tendsto : Tendsto (fun l : ℕ ↦ ‖CFC.sqrt (b l)‖) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hb_norm_tendsto; rw [Real.sqrt_zero] at h1
    refine h1.congr fun l ↦ ?_; dsimp only [Function.comp_apply]
    rw [← hsqrt_norm_sq l, Real.sqrt_sq (norm_nonneg _)]
  have hsumm_sqrt := summable_postcompLp_comp_sphereProj_of_tendsto_norm_zero d hsqrt_tendsto
  refine CFC.sqrt_unique (a := schoenbergCovOp d b)
    (b := schoenbergCovOp d (fun l ↦ CFC.sqrt (b l))) ?_ ?_
  · refine ContinuousLinearMap.ext fun f ↦ ?_
    change schoenbergCovOp d (fun l ↦ CFC.sqrt (b l))
      (schoenbergCovOp d (fun l ↦ CFC.sqrt (b l)) f) = schoenbergCovOp d b f
    rw [schoenbergCovOp_apply d hsumm_sqrt (schoenbergCovOp d (fun l ↦ CFC.sqrt (b l)) f),
      schoenbergCovOp_apply d hsumm_b f]
    refine tsum_congr fun l ↦ ?_
    have h1 := congrArg (fun A ↦ A f) (sphereProj_comp_schoenbergCovOp d l hsumm_sqrt)
    rw [comp_apply, comp_apply] at h1
    rw [h1, ← comp_apply, ← postcompLp_comp, ← ContinuousLinearMap.mul_def,
      CFC.sqrt_mul_sqrt_self (b l)
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hb.isPositive l))]
  · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_schoenbergCovOp d
      (fun l ↦ ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (b l))) hsumm_sqrt)

end SchoenbergOperatorSequences

end Papers.arxiv_2511_23008
