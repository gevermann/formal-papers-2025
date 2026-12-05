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

public import PaperLib.Probability.Distributions.FeldmanHajek
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2511_23008.FeldmanHajekSphere
public import Papers.arxiv_2511_23008.SphericalField
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Scalar Marginalization and Finite-Dimensional Matrix Specialization

Formalizes the scalar marginalization inequalities and finite-dimensional specialization from
Section 3.2 of Caponera, Ferreira, and Porcu, *Functional Gaussian Fields on Hyperspheres with
their Equivalent Gaussian Measures*, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.23008».abs_inner_sub_div_inner_le_hilbertSchmidtNorm`: pointwise ratio
  bound $|\langle (A - B) u, u \rangle_{\mathbb{R}} / \langle B u, u \rangle_{\mathbb{R}}| \le
  \|D\|_{\mathcal{L}_2(\mathcal{H})}$ for positive injective $B$ and
  $A = B^{1/2}(I + D)B^{1/2}$.
* `Papers.«arxiv-2511.23008».mul_sq_inner_div_sub_one_le`,
  `Papers.«arxiv-2511.23008».summable_and_tsum_scalarMarginal_le`,
  `Papers.«arxiv-2511.23008».measureEquiv_map_scalarProj_of_summable_hs`,
  `Papers.«arxiv-2511.23008».scalarMarginal_indexSwap_counterexample`:
  dominance of the functional Feldman–Hájek sum over every scalar marginal projection
  $\langle Z^{(j)}(\cdot), u \rangle_{\mathcal{H}}$, scalar marginal equivalence, and a
  counterexample showing the inequality fails if indices $b_l^{(1)}, b_l^{(2)}$ are swapped.
* `Papers.«arxiv-2511.23008».isInvertible_cfc_sqrt_of_finiteDimensional`,
  `Papers.«arxiv-2511.23008».measureEquiv_iff_summable_hilbertSchmidtNorm_sq_of_finiteDimensional`,
  `Papers.«arxiv-2511.23008».measureEquiv_iff_summable_norm_sq_euclidean`:
  finite-dimensional specialization on $\mathbb{R}^p$ for any matrix norm equivalent to the
  operator norm.

## Source correspondence

`Caponera_arXiv.tex` (`arXiv:2511.23008`), Section 3.2:

* `\label{proposition_norms}`, `\label{inequality1}`:
  `abs_inner_sub_div_inner_le_hilbertSchmidtNorm`.
* `\label{corollary_inequality}`:
  `mul_sq_inner_div_sub_one_le`, `summable_and_tsum_scalarMarginal_le`,
  `measureEquiv_map_scalarProj_of_summable_hs` (repaired index order).
* `\label{equiv_condition_matrix}`:
  `measureEquiv_iff_summable_hilbertSchmidtNorm_sq_of_finiteDimensional`,
  `measureEquiv_iff_summable_norm_sq_euclidean`.

## Formalization notes

* `\label{corollary_inequality}` (and `\label{equiv_condition2}`) reverse the indices
  $b_l^{(2)}$ and $b_l^{(1)}$ on the left-hand side (`scalarMarginal_indexSwap_counterexample`);
  `mul_sq_inner_div_sub_one_le` and `summable_and_tsum_scalarMarginal_le` formalize the repaired
  matching-index inequality.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Metric Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology lp ProbabilityTheory

namespace Papers.arxiv_2511_23008

local notation "𝕊" d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation "σₛ" d:arg =>
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))

/-! ### Section 1: Pointwise ratio bound and scalar marginalization inequality -/

section Proposition32AndCorollary1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointwise operator ratio bound: for $B$ positive injective and $A = B^{1/2}(1 + D)B^{1/2}$
with $D$ Hilbert–Schmidt, $0 < \langle B u, u\rangle_{\mathbb{R}}$ and
$|\langle (A - B) u, u \rangle_{\mathbb{R}} / \langle B u, u \rangle_{\mathbb{R}}| \le
\|D\|_{\mathcal{L}_2(\mathcal{H})}$ for every $u \ne 0$. -/
theorem abs_inner_sub_div_inner_le_hilbertSchmidtNorm {A B D : H →L[ℝ] H}
    (hB_pos : B.IsPositive) (hB_ker : LinearMap.ker B.toLinearMap = ⊥)
    (hD_hs : D.IsHilbertSchmidt) (hA : A = CFC.sqrt B ∘L (1 + D) ∘L CFC.sqrt B)
    {u : H} (hu : u ≠ 0) :
    0 < ⟪B u, u⟫_ℝ ∧ |⟪(A - B) u, u⟫_ℝ / ⟪B u, u⟫_ℝ| ≤ D.hilbertSchmidtNorm := by
  let S := CFC.sqrt B
  have hS_s (x y : H) : ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (CFC.sqrt_nonneg B : (0 : H →L[ℝ] H) ≤ CFC.sqrt B)).isSelfAdjoint) x y
  have hS_sq : S ∘L S = B :=
    CFC.sqrt_mul_sqrt_self B (ContinuousLinearMap.nonneg_iff_isPositive.mpr hB_pos)
  have hS_ker : LinearMap.ker S.toLinearMap = ⊥ :=
    ker_cfc_sqrt_eq_bot_of_isPositive hB_pos hB_ker
  have hSu_ne : S u ≠ 0 :=
    fun h0 ↦ hu ((Submodule.eq_bot_iff _).mp hS_ker u (LinearMap.mem_ker.mpr h0))
  have hBu_eq : ⟪B u, u⟫_ℝ = ‖S u‖ ^ 2 := by
    rw [← hS_sq, comp_apply, hS_s (S u) u, real_inner_self_eq_norm_sq]
  have hBu_pos : 0 < ⟪B u, u⟫_ℝ := by
    rw [hBu_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hSu_ne)
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℝ H
  have hD_norm : ‖D‖ ≤ D.hilbertSchmidtNorm :=
    D.norm_le_hilbertSchmidtNorm e (hD_hs.hilbertSchmidtEnergy_ne_top e)
  have hnum_eq : ⟪(A - B) u, u⟫_ℝ = ⟪D (S u), S u⟫_ℝ := by
    have hAu : A u = S ((1 + D) (S u)) := congrArg (fun T ↦ T u) hA
    have hBu : B u = S (S u) := congrArg (fun T ↦ T u) hS_sq.symm
    rw [sub_apply, inner_sub_left, hAu, hBu, hS_s _ u, add_apply, one_apply_eq_self, inner_add_left,
      hS_s (S u) u]
    ring
  have hnum_le : |⟪(A - B) u, u⟫_ℝ| ≤ D.hilbertSchmidtNorm * ⟪B u, u⟫_ℝ := by
    rw [hnum_eq, hBu_eq]
    calc |⟪D (S u), S u⟫_ℝ|
      _ ≤ ‖D (S u)‖ * ‖S u‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖D‖ * ‖S u‖) * ‖S u‖ :=
          mul_le_mul_of_nonneg_right (D.le_opNorm (S u)) (norm_nonneg _)
      _ ≤ (D.hilbertSchmidtNorm * ‖S u‖) * ‖S u‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hD_norm (norm_nonneg _)) (norm_nonneg _)
      _ = D.hilbertSchmidtNorm * ‖S u‖ ^ 2 := by ring
  refine ⟨hBu_pos, ?_⟩
  rw [abs_div, abs_of_pos hBu_pos, div_le_iff₀ hBu_pos]
  exact hnum_le

/-- Levelwise scalar marginalization bound: with matching indices $b_l^{(1)}$ in the numerator and
$b_l^{(2)}$ in the denominator,
$h(l) (\langle b_l^{(1)} u, u \rangle_{\mathbb{R}} / \langle b_l^{(2)} u, u \rangle_{\mathbb{R}} -
1)^2 \le h(l)\,\|d_l\|_{\mathcal{L}_2(\mathcal{H})}^2$. -/
theorem mul_sq_inner_div_sub_one_le (d l : ℕ) {b₁ b₂ d_seq : ℕ → (H →L[ℝ] H)}
    (hb₂_pos : (b₂ l).IsPositive) (hb₂_ker : LinearMap.ker (b₂ l).toLinearMap = ⊥)
    (hd_hs : (d_seq l).IsHilbertSchmidt)
    (hfac : b₁ l = CFC.sqrt (b₂ l) ∘L (1 + d_seq l) ∘L CFC.sqrt (b₂ l))
    {u : H} (hu : u ≠ 0) :
    (sphericalHarmonicDim d l : ℝ) * (⟪b₁ l u, u⟫_ℝ / ⟪b₂ l u, u⟫_ℝ - 1) ^ 2 ≤
      (sphericalHarmonicDim d l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2 := by
  obtain ⟨hBu_pos, hle⟩ :=
    abs_inner_sub_div_inner_le_hilbertSchmidtNorm hb₂_pos hb₂_ker hd_hs hfac hu
  have hfrac : ⟪b₁ l u, u⟫_ℝ / ⟪b₂ l u, u⟫_ℝ - 1 = ⟪(b₁ l - b₂ l) u, u⟫_ℝ / ⟪b₂ l u, u⟫_ℝ := by
    rw [sub_apply, inner_sub_left, sub_div, div_self hBu_pos.ne']
  have hsq_le : (⟪b₁ l u, u⟫_ℝ / ⟪b₂ l u, u⟫_ℝ - 1) ^ 2 ≤ (d_seq l).hilbertSchmidtNorm ^ 2 := by
    rw [hfrac, ← sq_abs]
    exact sq_le_sq₀ (abs_nonneg _) (d_seq l).hilbertSchmidtNorm_nonneg |>.mpr hle
  exact mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)

/-- Summability and series bound for the scalar marginal projections
$\langle Z^{(j)}(\cdot), u \rangle_{\mathcal{H}}$. -/
theorem summable_and_tsum_scalarMarginal_le (d : ℕ) {b₁ b₂ d_seq : ℕ → (H →L[ℝ] H)}
    (hb₂_pos : ∀ l : ℕ, (b₂ l).IsPositive)
    (hb₂_ker : ∀ l : ℕ, LinearMap.ker (b₂ l).toLinearMap = ⊥)
    (hd_hs : ∀ l : ℕ, (d_seq l).IsHilbertSchmidt)
    (hfac : ∀ l : ℕ, b₁ l = CFC.sqrt (b₂ l) ∘L (1 + d_seq l) ∘L CFC.sqrt (b₂ l))
    (hsum : Summable fun l : ℕ ↦
      (sphericalHarmonicDim d l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2)
    {u : H} (hu : u ≠ 0) :
    Summable (fun l : ℕ ↦
        (sphericalHarmonicDim d l : ℝ) * (⟪b₁ l u, u⟫_ℝ / ⟪b₂ l u, u⟫_ℝ - 1) ^ 2) ∧
      (∑' l : ℕ, (sphericalHarmonicDim d l : ℝ) * (⟪b₁ l u, u⟫_ℝ / ⟪b₂ l u, u⟫_ℝ - 1) ^ 2) ≤
        ∑' l : ℕ, (sphericalHarmonicDim d l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2 := by
  have hterm (l : ℕ) :=
    mul_sq_inner_div_sub_one_le d l (hb₂_pos l) (hb₂_ker l) (hd_hs l) (hfac l) hu
  have hsumm_lhs : Summable (fun l : ℕ ↦
      (sphericalHarmonicDim d l : ℝ) * (⟪b₁ l u, u⟫_ℝ / ⟪b₂ l u, u⟫_ℝ - 1) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hsum
  exact ⟨hsumm_lhs, Summable.tsum_le_tsum hterm hsumm_lhs hsum⟩

private lemma adjoint_innerSL_compLpL_basis (d l : ℕ) (m : Fin (sphericalHarmonicDim d l)) (u : H) :
    ((innerSL ℝ u).compLpL 2 (σₛ d)).adjoint
      (ContinuousMap.toLp 2 (σₛ d) ℝ (sphericalHarmonicBasisFun d l m)) =
      pureTensorLp d (sphericalHarmonicBasisFun d l m) u := by
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [adjoint_inner_right, real_inner_comm (pureTensorLp d _ u), inner_pureTensorLp_eq,
    L2.inner_def, harmonicEvalFunctional_apply]
  let Y := sphericalHarmonicBasisFun d l m
  have hint_Yf : Integrable (fun x : 𝕊 d ↦ Y x • f x) (σₛ d) :=
    (((Lp.memLp f).integrable one_le_two).norm.const_mul ‖Y‖).mono'
      (Y.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
      (ae_of_all _ fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (Y.norm_coe_le_norm x) (norm_nonneg _))
  have hY_ae : (ContinuousMap.toLp 2 (σₛ d) ℝ Y : 𝕊 d → ℝ) =ᵐ[σₛ d] Y :=
    ContinuousMap.coeFn_toLp (σₛ d) Y
  change ∫ x, ⟪((innerSL ℝ u).compLpL 2 (σₛ d) f) x, (ContinuousMap.toLp 2 (σₛ d) ℝ Y) x⟫ ∂σₛ d =
    (innerSL ℝ u) (∫ x, Y x • f x ∂σₛ d)
  rw [← (innerSL ℝ u).integral_comp_comm hint_Yf]
  refine integral_congr_ae ?_
  filter_upwards [(innerSL ℝ u).coeFn_compLpL f, hY_ae] with x hx1 hx2
  rw [hx1, hx2, innerSL_apply_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
    inner_smul_right, mul_comm]

omit [CompleteSpace H] in
private lemma innerSL_compLpL_pureTensorLp (d l : ℕ) (m : Fin (sphericalHarmonicDim d l))
    (u v : H) :
    ((innerSL ℝ u).compLpL 2 (σₛ d))
      (pureTensorLp d (sphericalHarmonicBasisFun d l m) v) =
      ⟪v, u⟫_ℝ • ContinuousMap.toLp 2 (σₛ d) ℝ (sphericalHarmonicBasisFun d l m) := by
  let Y := sphericalHarmonicBasisFun d l m
  have hY_ae : (ContinuousMap.toLp 2 (σₛ d) ℝ Y : 𝕊 d → ℝ) =ᵐ[σₛ d] Y :=
    ContinuousMap.coeFn_toLp (σₛ d) Y
  refine Lp.ext_iff.mpr ?_
  filter_upwards [(innerSL ℝ u).coeFn_compLpL (pureTensorLp d Y v),
    ae_pureTensorLp_apply d Y v, Lp.coeFn_smul (⟪v, u⟫_ℝ) (ContinuousMap.toLp 2 (σₛ d) ℝ Y),
    hY_ae] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, hx3, Pi.smul_apply, hx4, innerSL_apply_apply, inner_smul_right, smul_eq_mul,
    mul_comm, real_inner_comm]

omit [CompleteSpace H] in
private lemma centeredCovarianceOperator_map_clm
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    (P : Measure E) [IsGaussian P] (hmean : P[id] = 0)
    (π : E →L[ℝ] F) (y : F) :
    centeredCovarianceOperator (P.map π) y = π (centeredCovarianceOperator P (π.adjoint y)) := by
  have hg : HasGaussianLaw π P := (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun π
  have : IsGaussian (P.map π) := hg.isGaussian_map
  have hmean_map : (P.map π)[id] = 0 := by
    rw [integral_map π.continuous.aemeasurable aestronglyMeasurable_id]
    exact (π.integral_comp_id_comm
      ((IsGaussian.hasGaussianLaw_id (μ := P)).memLp_two.integrable one_le_two)).trans
      ((congrArg π hmean).trans (map_zero π))
  have hmap_lp : MemLp id 2 (P.map π) :=
    (memLp_map_measure_iff aestronglyMeasurable_id π.continuous.aemeasurable).mpr hg.memLp_two
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [inner_centeredCovarianceOperator_eq_integral hmap_lp y g, hmean_map]
  simp only [sub_zero]
  have hf_meas : AEStronglyMeasurable (fun z : F ↦ ⟪z, y⟫ * ⟪z, g⟫) (P.map π) :=
    ((continuous_id.inner continuous_const).mul
      (continuous_id.inner continuous_const)).aestronglyMeasurable
  rw [integral_map π.continuous.aemeasurable hf_meas]
  have hpt (f : E) : ⟪π f, y⟫ * ⟪π f, g⟫ = ⟪f, π.adjoint y⟫ * ⟪f, π.adjoint g⟫ :=
    congrArg₂ (· * ·) (π.adjoint_inner_right f y).symm (π.adjoint_inner_right f g).symm
  rw [integral_congr_ae (ae_of_all _ hpt)]
  have hcov_apply : ⟪centeredCovarianceOperator P (π.adjoint y), π.adjoint g⟫_ℝ =
      ∫ f : E, ⟪f, π.adjoint y⟫ * ⟪f, π.adjoint g⟫ ∂P :=
    (inner_centeredCovarianceOperator_eq_integral
      (IsGaussian.hasGaussianLaw_id (μ := P)).memLp_two _ _).trans (by simp only [hmean, sub_zero])
  rw [← hcov_apply, π.adjoint_inner_right]

private lemma scalarProj_cov_apply_basis {d : ℕ} (hd : 1 ≤ d)
    [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace (Lp H 2 (σₛ d))] [BorelSpace (Lp H 2 (σₛ d))]
    [MeasurableSpace (Lp ℝ 2 (σₛ d))] [BorelSpace (Lp ℝ 2 (σₛ d))]
    (P : Measure (Lp H 2 (σₛ d))) [IsGaussian P] (hmean : P[id] = 0)
    {b : ℕ → (H →L[ℝ] H)} (hb : IsStrictlyPositiveSchoenbergOperatorSeq d b)
    (hcov : centeredCovarianceOperator P = schoenbergCovOp d b) (u : H)
    (l : ℕ) (m : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) l))) :
    let π_u : Lp H 2 (σₛ d) →L[ℝ] Lp ℝ 2 (σₛ d) := (innerSL ℝ u).compLpL 2 (σₛ d)
    let shb := MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1))
    centeredCovarianceOperator (P.map π_u) (shb ⟨l, m⟩) = ⟪b l u, u⟫_ℝ • shb ⟨l, m⟩ := by
  intro π_u shb
  have : SecondCountableTopology (Lp H 2 (σₛ d)) := secondCountableTopology_lp_sphere d
  have : SecondCountableTopology (Lp ℝ 2 (σₛ d)) := secondCountableTopology_lp_sphere d
  let m' : Fin (sphericalHarmonicDim d l) := Fin.cast (sphericalHarmonicDim_def d l).symm m
  have hshb_eq : shb ⟨l, m⟩ =
      ContinuousMap.toLp 2 (σₛ d) ℝ (sphericalHarmonicBasisFun d l m') := by
    dsimp only [shb]; rw [toLp_sphericalHarmonicBasisFun]; rfl
  have hadj_basis : π_u.adjoint (shb ⟨l, m⟩) =
      pureTensorLp d (sphericalHarmonicBasisFun d l m') u :=
    (congrArg π_u.adjoint hshb_eq).trans (adjoint_innerSL_compLpL_basis d l m' u)
  have hsumm := summable_schoenbergCovOp_term (H := H) hd hb.toIsSchoenbergOperatorSeq
  calc centeredCovarianceOperator (P.map π_u) (shb ⟨l, m⟩)
    _ = π_u (centeredCovarianceOperator P (π_u.adjoint (shb ⟨l, m⟩))) :=
        centeredCovarianceOperator_map_clm P hmean π_u (shb ⟨l, m⟩)
    _ = π_u (schoenbergCovOp d b (pureTensorLp d (sphericalHarmonicBasisFun d l m') u)) := by
        rw [hadj_basis, hcov]
    _ = π_u (pureTensorLp d (sphericalHarmonicBasisFun d l m') (b l u)) :=
        congrArg π_u (schoenbergCovOp_pureTensorLp_eq d l m' hsumm u)
    _ = ⟪b l u, u⟫_ℝ • shb ⟨l, m⟩ :=
        (innerSL_compLpL_pureTensorLp d l m' u (b l u)).trans
          (congrArg (⟪b l u, u⟫_ℝ • ·) hshb_eq.symm)

/-- Scalar marginal equivalence criterion: under the Hilbert–Schmidt spectral condition on
$b^{(1)}, b^{(2)}$, for every nonzero $u \in \mathcal{H}$, the scalar marginal pushforward laws
$\mathbf{P}_j \circ (f \mapsto \langle f(\cdot), u \rangle_{\mathcal{H}})^{-1}$ on
$L^2(\mathbb{S}^d; \mathbb{R})$ are equivalent. -/
theorem measureEquiv_map_scalarProj_of_summable_hs
    {d : ℕ} (hd : 1 ≤ d) [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace (Lp H 2 (σₛ d))] [BorelSpace (Lp H 2 (σₛ d))]
    [MeasurableSpace (Lp ℝ 2 (σₛ d))] [BorelSpace (Lp ℝ 2 (σₛ d))]
    {b₁ b₂ d_seq : ℕ → (H →L[ℝ] H)}
    (hb₁ : IsStrictlyPositiveSchoenbergOperatorSeq d b₁)
    (hb₂ : IsStrictlyPositiveSchoenbergOperatorSeq d b₂)
    (hd_hs : ∀ l : ℕ, (d_seq l).IsHilbertSchmidt)
    (hfac : ∀ l : ℕ, b₁ l = CFC.sqrt (b₂ l) ∘L (1 + d_seq l) ∘L CFC.sqrt (b₂ l))
    (hsum : Summable fun l : ℕ ↦
      (sphericalHarmonicDim d l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2)
    {P₁ P₂ : Measure (Lp H 2 (σₛ d))} [IsGaussian P₁] [IsGaussian P₂]
    (hmean₁ : P₁[id] = 0) (hmean₂ : P₂[id] = 0)
    (hcov₁ : centeredCovarianceOperator P₁ = schoenbergCovOp d b₁)
    (hcov₂ : centeredCovarianceOperator P₂ = schoenbergCovOp d b₂)
    {u : H} (hu : u ≠ 0) :
    let π_u : Lp H 2 (σₛ d) →L[ℝ] Lp ℝ 2 (σₛ d) := (innerSL ℝ u).compLpL 2 (σₛ d)
    MeasureEquiv (P₁.map π_u) (P₂.map π_u) := by
  intro π_u
  have : SecondCountableTopology (Lp H 2 (σₛ d)) := secondCountableTopology_lp_sphere d
  have : SecondCountableTopology (Lp ℝ 2 (σₛ d)) := secondCountableTopology_lp_sphere d
  let shb := MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1))
  have hg₁ : HasGaussianLaw π_u P₁ := (IsGaussian.hasGaussianLaw_id (μ := P₁)).map_fun π_u
  have hg₂ : HasGaussianLaw π_u P₂ := (IsGaussian.hasGaussianLaw_id (μ := P₂)).map_fun π_u
  have : IsGaussian (P₁.map π_u) := hg₁.isGaussian_map
  have : IsGaussian (P₂.map π_u) := hg₂.isGaussian_map
  have hm₁ : (P₁.map π_u)[id] = 0 := by
    rw [integral_map π_u.continuous.aemeasurable aestronglyMeasurable_id]
    exact (π_u.integral_comp_id_comm
      ((IsGaussian.hasGaussianLaw_id (μ := P₁)).memLp_two.integrable one_le_two)).trans
      ((congrArg π_u hmean₁).trans (map_zero π_u))
  have hm₂ : (P₂.map π_u)[id] = 0 := by
    rw [integral_map π_u.continuous.aemeasurable aestronglyMeasurable_id]
    exact (π_u.integral_comp_id_comm
      ((IsGaussian.hasGaussianLaw_id (μ := P₂)).memLp_two.integrable one_le_two)).trans
      ((congrArg π_u hmean₂).trans (map_zero π_u))
  have hfac_zero (b : ℕ → (H →L[ℝ] H)) (hb : IsStrictlyPositiveSchoenbergOperatorSeq d b) (l : ℕ) :
      b l = CFC.sqrt (b l) ∘L (1 + 0) ∘L CFC.sqrt (b l) := by
    simp only [add_zero]
    exact (CFC.sqrt_mul_sqrt_self (b l)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hb.isPositive l))).symm
  have hpos₁ (idx : Σ l : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) l))) : 0 < ⟪b₁ idx.1 u, u⟫_ℝ :=
    (abs_inner_sub_div_inner_le_hilbertSchmidtNorm (hb₁.isPositive idx.1) (hb₁.ker_eq_bot idx.1)
      isHilbertSchmidt_zero (hfac_zero b₁ hb₁ idx.1) hu).1
  have hpos₂ (idx : Σ l : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) l))) : 0 < ⟪b₂ idx.1 u, u⟫_ℝ :=
    (abs_inner_sub_div_inner_le_hilbertSchmidtNorm (hb₂.isPositive idx.1) (hb₂.ker_eq_bot idx.1)
      isHilbertSchmidt_zero (hfac_zero b₂ hb₂ idx.1) hu).1
  have hsum_idx : Summable fun idx : Σ l : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) l)) ↦
      (⟪b₁ idx.1 u, u⟫_ℝ / ⟪b₂ idx.1 u, u⟫_ℝ - 1) ^ 2 := by
    refine summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _) |>.mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    exact (summable_and_tsum_scalarMarginal_le d hb₂.isPositive hb₂.ker_eq_bot hd_hs hfac
      hsum hu).1.congr fun l ↦ by simp [sphericalHarmonicDim_def]
  exact ProbabilityTheory.isGaussian_measureEquiv_of_hilbertBasisDiag hm₁ hm₂ shb hpos₁ hpos₂
    (fun idx ↦ scalarProj_cov_apply_basis hd P₁ hmean₁ hb₁ hcov₁ u idx.1 idx.2)
    (fun idx ↦ scalarProj_cov_apply_basis hd P₂ hmean₂ hb₂ hcov₂ u idx.1 idx.2)
    hsum_idx

/-- Index-swap counterexample: on $\mathcal{H} = \mathbb{R}$, $d = 1$, $u = 1$, taking
$b_l^{(2)} = 2^{-(l+1)} I$, $d_l = -2^{-(l+1)} I$, and
$b_l^{(1)} = (1 - 2^{-(l+1)}) 2^{-(l+1)} I$ gives $\ker(1 + d_l) = \{0\}$, both weighted series
summable, strict termwise inequality, and strict infinite-sum violation
$\sum_l h(l)\,\|d_l\|_{\mathcal{L}_2}^2 <
\sum_l h(l)\left(\frac{\langle b_l^{(2)} u, u \rangle}{\langle b_l^{(1)} u, u \rangle}
- 1\right)^2$. -/
theorem scalarMarginal_indexSwap_counterexample :
    ∃ (b₁ b₂ d_seq : ℕ → (ℝ →L[ℝ] ℝ)),
      IsStrictlyPositiveSchoenbergOperatorSeq 1 b₁ ∧
      IsStrictlyPositiveSchoenbergOperatorSeq 1 b₂ ∧
      (∀ l : ℕ, IsSelfAdjoint (d_seq l) ∧ (d_seq l).IsHilbertSchmidt ∧
        LinearMap.ker (1 + d_seq l : ℝ →L[ℝ] ℝ).toLinearMap = ⊥ ∧
        b₁ l = CFC.sqrt (b₂ l) ∘L (1 + d_seq l) ∘L CFC.sqrt (b₂ l)) ∧
      Summable (fun l : ℕ ↦
        (sphericalHarmonicDim 1 l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2) ∧
      Summable (fun l : ℕ ↦ (sphericalHarmonicDim 1 l : ℝ) *
        (⟪b₂ l (1 : ℝ), (1 : ℝ)⟫_ℝ / ⟪b₁ l (1 : ℝ), (1 : ℝ)⟫_ℝ - 1) ^ 2) ∧
      (∀ l : ℕ, (sphericalHarmonicDim 1 l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2 <
        (sphericalHarmonicDim 1 l : ℝ) *
          (⟪b₂ l (1 : ℝ), (1 : ℝ)⟫_ℝ / ⟪b₁ l (1 : ℝ), (1 : ℝ)⟫_ℝ - 1) ^ 2) ∧
      (∑' l : ℕ, (sphericalHarmonicDim 1 l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2) <
        ∑' l : ℕ, (sphericalHarmonicDim 1 l : ℝ) *
          (⟪b₂ l (1 : ℝ), (1 : ℝ)⟫_ℝ / ⟪b₁ l (1 : ℝ), (1 : ℝ)⟫_ℝ - 1) ^ 2 := by
  let e : HilbertBasis Unit ℝ ℝ := HilbertBasis.mk (v := fun _ : Unit ↦ (1 : ℝ))
    (orthonormal_iff_ite.mpr fun i j ↦ by simp [Subsingleton.elim i j])
    (fun z _ ↦ Submodule.le_topologicalClosure _
      (Submodule.mem_span_range_iff_exists_fun _ |>.mpr ⟨fun _ ↦ z, by simp⟩))
  have he0 : e () = (1 : ℝ) := congrFun (HilbertBasis.coe_mk _ _) ()
  let r : ℕ → ℝ := fun l ↦ ((2 : ℝ)⁻¹) ^ (l + 1)
  have hr_pos (l : ℕ) : 0 < r l := by dsimp [r]; positivity
  have hr_le_half (l : ℕ) : r l ≤ 1 / 2 := by
    dsimp [r]; rw [pow_succ']
    have hpow : ((2 : ℝ)⁻¹) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h1mr_pos (l : ℕ) : 0 < 1 - r l := by linarith [hr_le_half l]
  have h1mr_lt1 (l : ℕ) : 1 - r l < 1 := by linarith [hr_pos l]
  let b₂ : ℕ → (ℝ →L[ℝ] ℝ) := fun l ↦ hilbertBasisDiagCLM e (fun _ : Unit ↦ r l)
  let b₁ : ℕ → (ℝ →L[ℝ] ℝ) := fun l ↦ hilbertBasisDiagCLM e (fun _ : Unit ↦ (1 - r l) * r l)
  let d_seq : ℕ → (ℝ →L[ℝ] ℝ) := fun l ↦ hilbertBasisDiagCLM e (fun _ : Unit ↦ -r l)
  have hmem (c : ℝ) : Memℓp (fun _ : Unit ↦ c) ∞ := memℓp_infty_of_abs_bound _ |c| fun _ ↦ le_rfl
  have hhalf_lt : (2 : ℝ)⁻¹ < 1 := by norm_num
  have hqtr_lt : (4 : ℝ)⁻¹ < 1 := by norm_num
  have htr₂ (l : ℕ) : (b₂ l).operatorTrace = r l := by
    rw [operatorTrace_hilbertBasisDiagCLM e (hasSum_fintype _).summable, tsum_fintype,
      Finset.univ_unique]; simp
  have htr₁ (l : ℕ) : (b₁ l).operatorTrace = (1 - r l) * r l := by
    rw [operatorTrace_hilbertBasisDiagCLM e (hasSum_fintype _).summable, tsum_fintype,
      Finset.univ_unique]; simp
  have hb₂_pos (l : ℕ) : (b₂ l).IsPositive :=
    isPositive_hilbertBasisDiagCLM e fun _ ↦ (hr_pos l).le
  have hb₁_pos (l : ℕ) : (b₁ l).IsPositive :=
    isPositive_hilbertBasisDiagCLM e fun _ ↦ mul_nonneg (h1mr_pos l).le (hr_pos l).le
  have hb₂_strict : IsStrictlyPositiveSchoenbergOperatorSeq 1 b₂ :=
    ⟨⟨hb₂_pos, fun _ ↦ hilbertBasisDiagCLM_mem_traceClass e (hasSum_fintype _).summable,
      Summable.of_nonneg_of_le
        (fun l ↦ mul_nonneg (Nat.cast_nonneg _) (operatorTrace_nonneg_of_isPositive (hb₂_pos l)))
        (fun l ↦ by rw [htr₂ l]; dsimp [r]; rw [pow_add]; nlinarith [sphericalHarmonicDim_one_le l,
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) l])
        ((summable_geometric_of_lt_one (by norm_num) hhalf_lt).mul_left 1)⟩,
      fun _ ↦ (ker_hilbertBasisDiagCLM_eq_bot_iff e (hmem _)).mpr fun _ ↦ (hr_pos _).ne'⟩
  have hb₁_strict : IsStrictlyPositiveSchoenbergOperatorSeq 1 b₁ :=
    ⟨⟨hb₁_pos, fun _ ↦ hilbertBasisDiagCLM_mem_traceClass e (hasSum_fintype _).summable,
      Summable.of_nonneg_of_le
        (fun l ↦ mul_nonneg (Nat.cast_nonneg _) (operatorTrace_nonneg_of_isPositive (hb₁_pos l)))
        (fun l ↦ by
          rw [htr₁ l]
          have hle1 : (1 - r l) * r l ≤ r l :=
            mul_le_of_le_one_left (hr_pos l).le (h1mr_lt1 l).le
          have htr_le : (sphericalHarmonicDim 1 l : ℝ) * ((1 - r l) * r l) ≤ 2 * r l :=
            mul_le_mul (sphericalHarmonicDim_one_le l) hle1
              (mul_nonneg (h1mr_pos l).le (hr_pos l).le) (by norm_num)
          refine htr_le.trans_eq ?_; dsimp [r]; rw [pow_add]; ring)
        ((summable_geometric_of_lt_one (by norm_num) hhalf_lt).mul_left 1)⟩,
      fun l ↦ (ker_hilbertBasisDiagCLM_eq_bot_iff e (hmem _)).mpr fun _ ↦
        (mul_pos (h1mr_pos l) (hr_pos l)).ne'⟩
  have hd_hs (l : ℕ) : (d_seq l).IsHilbertSchmidt :=
    ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _
  have hd_ker (l : ℕ) : LinearMap.ker (1 + d_seq l : ℝ →L[ℝ] ℝ).toLinearMap = ⊥ := by
    have h1d : (1 + d_seq l : ℝ →L[ℝ] ℝ) = hilbertBasisDiagCLM e (fun _ : Unit ↦ 1 - r l) := by
      refine ContinuousLinearMap.ext_on
        (Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span) ?_
      rintro _ ⟨i, rfl⟩
      rw [add_apply, one_apply_eq_self, hilbertBasisDiagCLM_apply_basis e (hmem _),
        hilbertBasisDiagCLM_apply_basis e (hmem _)]
      nth_rw 1 [← one_smul ℝ (e i)]; rw [← add_smul]; congr 1
    rw [h1d]; exact (ker_hilbertBasisDiagCLM_eq_bot_iff e (hmem _)).mpr fun _ ↦ (h1mr_pos l).ne'
  have hd_norm_sq (l : ℕ) : (d_seq l).hilbertSchmidtNorm ^ 2 = r l ^ 2 := by
    rw [← (hd_hs l).tsum_norm_sq_apply e, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    dsimp [d_seq]
    rw [hilbertBasisDiagCLM_apply_basis e (hmem _), he0, smul_eq_mul, mul_one, abs_neg,
      abs_of_pos (hr_pos l)]
  have hratio_sub (l : ℕ) :
      ⟪b₂ l (1 : ℝ), (1 : ℝ)⟫_ℝ / ⟪b₁ l (1 : ℝ), (1 : ℝ)⟫_ℝ - 1 = r l / (1 - r l) := by
    have h1 : (1 : ℝ) = e () := he0.symm
    rw [h1]; dsimp [b₁, b₂]
    rw [hilbertBasisDiagCLM_apply_basis e (hmem _) (),
      hilbertBasisDiagCLM_apply_basis e (hmem _) (), he0]
    simp only [smul_eq_mul, mul_one, conj_trivial, one_mul]
    field_simp [(hr_pos l).ne', (h1mr_pos l).ne']; ring
  have hr_sq_summ : Summable fun l : ℕ ↦ (sphericalHarmonicDim 1 l : ℝ) * r l ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) hqtr_lt).mul_left (1 / 2))
    have hpow : r l ^ 2 = ((4 : ℝ)⁻¹) ^ (l + 1) := by
      dsimp [r]; rw [← pow_mul, mul_comm (l + 1) 2, pow_mul]; norm_num
    have hle : (sphericalHarmonicDim 1 l : ℝ) * r l ^ 2 ≤ 2 * r l ^ 2 :=
      mul_le_mul_of_nonneg_right (sphericalHarmonicDim_one_le l) (sq_nonneg _)
    refine hle.trans_eq ?_; rw [hpow, pow_add]; ring
  have hsumm_d : Summable fun l : ℕ ↦
      (sphericalHarmonicDim 1 l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2 :=
    hr_sq_summ.congr fun l ↦ by rw [hd_norm_sq l]
  have hsumm_lhs : Summable fun l : ℕ ↦ (sphericalHarmonicDim 1 l : ℝ) *
      (⟪b₂ l (1 : ℝ), (1 : ℝ)⟫_ℝ / ⟪b₁ l (1 : ℝ), (1 : ℝ)⟫_ℝ - 1) ^ 2 := by
    refine (hr_sq_summ.mul_left 4).of_nonneg_of_le (fun _ ↦ by positivity) fun l ↦ ?_
    rw [hratio_sub l, div_pow]
    have h1mr_ge : (1 / 2 : ℝ) ≤ 1 - r l := by linarith [hr_le_half l]
    have hden_ge : (1 / 4 : ℝ) ≤ (1 - r l) ^ 2 := by nlinarith
    have hdiv_le : r l ^ 2 / (1 - r l) ^ 2 ≤ 4 * r l ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos (h1mr_pos l))]; nlinarith
    have hdim_nn : (0 : ℝ) ≤ (sphericalHarmonicDim 1 l : ℝ) := Nat.cast_nonneg _
    calc (sphericalHarmonicDim 1 l : ℝ) * (r l ^ 2 / (1 - r l) ^ 2)
      _ ≤ (sphericalHarmonicDim 1 l : ℝ) * (4 * r l ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv_le hdim_nn
      _ = 4 * ((sphericalHarmonicDim 1 l : ℝ) * r l ^ 2) := by ring
  have hterm_lt (l : ℕ) : (sphericalHarmonicDim 1 l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2 <
      (sphericalHarmonicDim 1 l : ℝ) *
        (⟪b₂ l (1 : ℝ), (1 : ℝ)⟫_ℝ / ⟪b₁ l (1 : ℝ), (1 : ℝ)⟫_ℝ - 1) ^ 2 := by
    rw [hd_norm_sq l, hratio_sub l, div_pow]
    have hsq_lt : (1 - r l) ^ 2 < 1 := by
      have : 0 < 1 - r l := h1mr_pos l; have : 1 - r l < 1 := h1mr_lt1 l; nlinarith
    have hfrac_lt : r l ^ 2 < r l ^ 2 / (1 - r l) ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos (h1mr_pos l))]
      nlinarith [sq_pos_of_pos (hr_pos l)]
    have hdim_pos : (0 : ℝ) < (sphericalHarmonicDim 1 l : ℝ) := by
      exact_mod_cast one_le_sphericalHarmonicDim le_rfl l
    exact mul_lt_mul_of_pos_left hfrac_lt hdim_pos
  exact ⟨b₁, b₂, d_seq, hb₁_strict, hb₂_strict, fun l ↦ ⟨isSelfAdjoint_hilbertBasisDiagCLM e _,
      hd_hs l, hd_ker l, hilbertBasisDiagCLM_factorization e (fun _ ↦ (hr_pos l).le)
        (hmem _) (hmem _) (hmem _) (hmem _) fun _ ↦ by ring⟩,
    hsumm_d, hsumm_lhs, hterm_lt,
    Summable.tsum_lt_tsum (fun l ↦ (hterm_lt l).le) (hterm_lt 0) hsumm_d hsumm_lhs⟩

end Proposition32AndCorollary1

/-! ### Section 2: Corollary 2 — Finite-dimensional matrix specialization -/

section Corollary2

/-- Invertibility and self-adjointness of `(CFC.sqrt B).inverse` for a positive injective
operator $B$ on a finite-dimensional real Hilbert space. -/
theorem isInvertible_cfc_sqrt_of_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {B : H →L[ℝ] H}
    (hB_pos : B.IsPositive) (hB_ker : LinearMap.ker B.toLinearMap = ⊥) :
    (CFC.sqrt B).IsInvertible ∧
      CFC.sqrt B ∘L (CFC.sqrt B).inverse = ContinuousLinearMap.id ℝ H ∧
      (CFC.sqrt B).inverse ∘L CFC.sqrt B = ContinuousLinearMap.id ℝ H ∧
      IsSelfAdjoint (CFC.sqrt B).inverse := by
  let S := CFC.sqrt B
  have hS_symm : (S : H →ₗ[ℝ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (CFC.sqrt_nonneg B : (0 : H →L[ℝ] H) ≤ CFC.sqrt B)).isSelfAdjoint
  have hS_inj : Function.Injective S.toLinearMap :=
    LinearMap.ker_eq_bot.mp (ker_cfc_sqrt_eq_bot_of_isPositive hB_pos hB_ker)
  have hS_bi : Function.Bijective S.toLinearMap :=
    ⟨hS_inj, LinearMap.injective_iff_surjective.mp hS_inj⟩
  let S_inv : H →L[ℝ] H := (LinearEquiv.ofBijective S.toLinearMap hS_bi).symm.toContinuousLinearMap
  have hr : S ∘L S_inv = ContinuousLinearMap.id ℝ H := ContinuousLinearMap.ext fun x ↦
    (LinearEquiv.ofBijective S.toLinearMap hS_bi).apply_symm_apply x
  have hl : S_inv ∘L S = ContinuousLinearMap.id ℝ H := ContinuousLinearMap.ext fun x ↦
    (LinearEquiv.ofBijective S.toLinearMap hS_bi).symm_apply_apply x
  have hinv := ContinuousLinearMap.IsInvertible.of_inverse hr hl
  refine ⟨hinv, hinv.self_comp_inverse, hinv.inverse_comp_self, ?_⟩
  rw [ContinuousLinearMap.inverse_eq hr hl, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  calc ⟪S_inv x, y⟫_ℝ
    _ = ⟪S_inv x, S (S_inv y)⟫_ℝ := by rw [← comp_apply, hr, id_apply]
    _ = ⟪S (S_inv x), S_inv y⟫_ℝ := (hS_symm _ _).symm
    _ = ⟪x, S_inv y⟫_ℝ := by rw [← comp_apply, hr, id_apply]

/-- Finite-dimensional Hilbert-space equivalence criterion: when $\dim \mathcal{H} < \infty$,
$(b_l^{(2)})^{-1/2}$ is globally bounded invertible for every $l \ge 0$, so
$\mathbf{P}_1 \equiv \mathbf{P}_2$ holds iff
$\sum_{l=0}^\infty h(l)\,\|(b_l^{(2)})^{-1/2} b_l^{(1)} (b_l^{(2)})^{-1/2} -
I\|_{\mathcal{L}_2(\mathcal{H})}^2 < \infty$. -/
theorem measureEquiv_iff_summable_hilbertSchmidtNorm_sq_of_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {d : ℕ} (hd : 1 ≤ d)
    [MeasurableSpace (Lp H 2 (σₛ d))] [BorelSpace (Lp H 2 (σₛ d))]
    {b₁ b₂ : ℕ → (H →L[ℝ] H)}
    (hb₁ : IsStrictlyPositiveSchoenbergOperatorSeq d b₁)
    (hb₂ : IsStrictlyPositiveSchoenbergOperatorSeq d b₂)
    {P₁ P₂ : Measure (Lp H 2 (σₛ d))} [IsGaussian P₁] [IsGaussian P₂]
    (hmean₁ : P₁[id] = 0) (hmean₂ : P₂[id] = 0)
    (hcov₁ : centeredCovarianceOperator P₁ = schoenbergCovOp d b₁)
    (hcov₂ : centeredCovarianceOperator P₂ = schoenbergCovOp d b₂) :
    MeasureEquiv P₁ P₂ ↔
      Summable (fun l : ℕ ↦ (sphericalHarmonicDim d l : ℝ) *
        ((CFC.sqrt (b₂ l)).inverse ∘L b₁ l ∘L
          (CFC.sqrt (b₂ l)).inverse - 1).hilbertSchmidtNorm ^ 2) := by
  let d₀ : ℕ → (H →L[ℝ] H) := fun l ↦
    (CFC.sqrt (b₂ l)).inverse ∘L b₁ l ∘L (CFC.sqrt (b₂ l)).inverse - 1
  have hinv_prop (l : ℕ) :=
    isInvertible_cfc_sqrt_of_finiteDimensional (hb₂.isPositive l) (hb₂.ker_eq_bot l)
  have hd₀_sa (l : ℕ) : IsSelfAdjoint (d₀ l) := by
    refine (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_).sub
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl)
    have hinv_s (u v : H) : ⟪(CFC.sqrt (b₂ l)).inverse u, v⟫_ℝ =
        ⟪u, (CFC.sqrt (b₂ l)).inverse v⟫_ℝ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hinv_prop l).2.2.2) u v
    have hb₁_s (u v : H) : ⟪b₁ l u, v⟫_ℝ = ⟪u, b₁ l v⟫_ℝ := (hb₁.isPositive l).isSymmetric u v
    change ⟪(CFC.sqrt (b₂ l)).inverse (b₁ l ((CFC.sqrt (b₂ l)).inverse x)), y⟫_ℝ =
      ⟪x, (CFC.sqrt (b₂ l)).inverse (b₁ l ((CFC.sqrt (b₂ l)).inverse y))⟫_ℝ
    rw [hinv_s _ y, hb₁_s _ _, hinv_s x _]
  have hd₀_fac (l : ℕ) : b₁ l = CFC.sqrt (b₂ l) ∘L (1 + d₀ l) ∘L CFC.sqrt (b₂ l) := by
    rw [show (1 + d₀ l : H →L[ℝ] H) =
      (CFC.sqrt (b₂ l)).inverse ∘L b₁ l ∘L (CFC.sqrt (b₂ l)).inverse from add_sub_cancel _ _]
    refine ContinuousLinearMap.ext fun x ↦ ?_; simp only [comp_apply]
    have hl : (CFC.sqrt (b₂ l)).inverse (CFC.sqrt (b₂ l) x) = x :=
      congrArg (fun A ↦ A x) (hinv_prop l).2.2.1
    have hr (y : H) : CFC.sqrt (b₂ l) ((CFC.sqrt (b₂ l)).inverse y) = y :=
      congrArg (fun A ↦ A y) (hinv_prop l).2.1
    rw [hl, hr]
  have hd₀_ker (l : ℕ) : LinearMap.ker (1 + d₀ l : H →L[ℝ] H).toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    have h5 : CFC.sqrt (b₂ l) ((CFC.sqrt (b₂ l)).inverse x) = x :=
      congrArg (fun A ↦ A x) (hinv_prop l).2.1
    have h1 : (CFC.sqrt (b₂ l)).inverse x = 0 := by
      refine (Submodule.eq_bot_iff _).mp (hb₁.ker_eq_bot l) _ (LinearMap.mem_ker.mpr ?_)
      change b₁ l ((CFC.sqrt (b₂ l)).inverse x) = 0
      have h4 := congrArg (fun A ↦ A ((CFC.sqrt (b₂ l)).inverse x)) (hd₀_fac l)
      simp only [comp_apply] at h4
      rw [h4, h5, hx, map_zero]
    rw [← h5, h1, map_zero]
  rw [measureEquiv_iff_summable_hilbertSchmidtNorm_sq hd hb₁ hb₂ hmean₁ hmean₂ hcov₁ hcov₂]
  constructor
  · rintro ⟨d_seq, hd_prop, hsum⟩
    have hd_eq (l : ℕ) : d_seq l = d₀ l := by
      refine ContinuousLinearMap.ext fun y ↦ ?_
      obtain ⟨x, rfl⟩ := (hinv_prop l).1.surjective y
      have heq := congrArg (fun A ↦ A x) ((hd_prop l).2.2.2.symm.trans (hd₀_fac l))
      simp only [comp_apply] at heq
      have h1 := (hinv_prop l).1.injective heq
      simp only [add_apply, one_apply_eq_self] at h1
      exact add_left_cancel h1
    simpa [d₀, hd_eq] using hsum
  · exact fun hsum ↦ ⟨d₀, fun l ↦ ⟨hd₀_sa l,
      ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _, hd₀_ker l, hd₀_fac l⟩, hsum⟩

/-- Finite-dimensional Euclidean matrix equivalence criterion on $\mathbb{R}^p$
(`EuclideanSpace ℝ (Fin p)`): $\mathbf{P}_1 \equiv \mathbf{P}_2$ holds iff
$\sum_{l=0}^\infty h(l)\,N((b_l^{(2)})^{-1/2} b_l^{(1)} (b_l^{(2)})^{-1/2} - I)^2 < \infty$
for any norm $N$ on $\mathbb{R}^{p \times p}$ equivalent to the operator norm, where $S_l$ is the
unique positive square root $(b_l^{(2)})^{1/2}$. -/
theorem measureEquiv_iff_summable_norm_sq_euclidean {p d : ℕ} (hd : 1 ≤ d)
    [MeasurableSpace (Lp (EuclideanSpace ℝ (Fin p)) 2 (σₛ d))]
    [BorelSpace (Lp (EuclideanSpace ℝ (Fin p)) 2 (σₛ d))]
    {b₁ b₂ S₂ : ℕ → (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))}
    (hb₁ : IsStrictlyPositiveSchoenbergOperatorSeq d b₁)
    (hb₂ : IsStrictlyPositiveSchoenbergOperatorSeq d b₂)
    (hS₂ : ∀ l : ℕ, (S₂ l).IsPositive ∧ S₂ l ∘L S₂ l = b₂ l)
    {P₁ P₂ : Measure (Lp (EuclideanSpace ℝ (Fin p)) 2 (σₛ d))}
    [IsGaussian P₁] [IsGaussian P₂]
    (hmean₁ : P₁[id] = 0) (hmean₂ : P₂[id] = 0)
    (hcov₁ : centeredCovarianceOperator P₁ = schoenbergCovOp d b₁)
    (hcov₂ : centeredCovarianceOperator P₂ = schoenbergCovOp d b₂)
    (N : (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) → ℝ)
    (hN_equiv : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ T, c₁ * ‖T‖ ≤ N T ∧ N T ≤ c₂ * ‖T‖) :
    MeasureEquiv P₁ P₂ ↔
      Summable (fun l : ℕ ↦ (sphericalHarmonicDim d l : ℝ) *
        N ((S₂ l).inverse ∘L b₁ l ∘L (S₂ l).inverse - 1) ^ 2) := by
  have hS₂_eq (l : ℕ) : S₂ l = CFC.sqrt (b₂ l) :=
    (CFC.sqrt_unique (hS₂ l).2 (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hS₂ l).1)).symm
  simp_rw [hS₂_eq]
  rw [measureEquiv_iff_summable_hilbertSchmidtNorm_sq_of_finiteDimensional hd hb₁ hb₂
    hmean₁ hmean₂ hcov₁ hcov₂]
  obtain ⟨c₁, c₂, hc₁, hc₂, hN⟩ := hN_equiv
  let e : HilbertBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
    (EuclideanSpace.basisFun (Fin p) ℝ).toHilbertBasis
  have hhs_le_op (T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
      T.hilbertSchmidtNorm ^ 2 ≤ (p : ℝ) * ‖T‖ ^ 2 := by
    rw [← (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional T).tsum_norm_sq_apply e,
      tsum_fintype]
    calc ∑ i : Fin p, ‖T (e i)‖ ^ 2
      _ ≤ ∑ i : Fin p, (‖T‖ * ‖e i‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (T.le_opNorm (e i))
      _ = (p : ℝ) * ‖T‖ ^ 2 := by simp [e.orthonormal.1]
  have hop_le_hs (T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
      ‖T‖ ^ 2 ≤ T.hilbertSchmidtNorm ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) T.hilbertSchmidtNorm_nonneg |>.mpr (T.norm_le_hilbertSchmidtNorm e
      ((ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional T).hilbertSchmidtEnergy_ne_top e))
  let D (l : ℕ) := (CFC.sqrt (b₂ l)).inverse ∘L b₁ l ∘L (CFC.sqrt (b₂ l)).inverse - 1
  refine ⟨fun h ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_)
      (h.mul_left (c₂ ^ 2)),
    fun h ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_)
      (h.mul_left ((p : ℝ) / c₁ ^ 2))⟩
  · have h1 : N (D l) ^ 2 ≤ c₂ ^ 2 * ‖D l‖ ^ 2 := by
      rw [← mul_pow]
      exact sq_le_sq₀ ((mul_nonneg hc₁.le (norm_nonneg _)).trans (hN (D l)).1) (by positivity)
        |>.mpr (hN (D l)).2
    have h2 : N (D l) ^ 2 ≤ c₂ ^ 2 * (D l).hilbertSchmidtNorm ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left (hop_le_hs (D l)) (sq_nonneg c₂))
    nlinarith [show (0 : ℝ) ≤ sphericalHarmonicDim d l from Nat.cast_nonneg _]
  · have h1 : c₁ ^ 2 * ‖D l‖ ^ 2 ≤ N (D l) ^ 2 := by
      rw [← mul_pow]
      exact sq_le_sq₀ (by positivity) ((mul_nonneg hc₁.le (norm_nonneg _)).trans (hN (D l)).1)
        |>.mpr (hN (D l)).1
    have h2 : (D l).hilbertSchmidtNorm ^ 2 ≤ ((p : ℝ) / c₁ ^ 2) * N (D l) ^ 2 := by
      have h3 : ‖D l‖ ^ 2 ≤ N (D l) ^ 2 / c₁ ^ 2 := (le_div_iff₀' (sq_pos_of_pos hc₁)).mpr h1
      calc (D l).hilbertSchmidtNorm ^ 2
        _ ≤ (p : ℝ) * ‖D l‖ ^ 2 := hhs_le_op (D l)
        _ ≤ (p : ℝ) * (N (D l) ^ 2 / c₁ ^ 2) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
        _ = ((p : ℝ) / c₁ ^ 2) * N (D l) ^ 2 := by ring
    nlinarith [show (0 : ℝ) ≤ sphericalHarmonicDim d l from Nat.cast_nonneg _]

end Corollary2

end Papers.arxiv_2511_23008
