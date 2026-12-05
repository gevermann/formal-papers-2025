module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaël Da Costa, Bálint Mucsányi, Philipp
   Hennig, "Geometric Gaussian Approximations of Probability Distributions", arXiv:2507.00616v1,
   https://arxiv.org/abs/2507.00616. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Papers.arxiv_2507_00616.Defs
public import Papers.arxiv_2507_00616.MoserGlobal
public import Papers.arxiv_2507_00616.Relationship
public import Papers.arxiv_2507_00616.Rosenblatt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Universality of Reparametrised Gaussian Approximations and Families of Approximations

This module formalizes the main theorems of Section 4 ("Universality of Reparametrised Gaussian
Approximations", `main.tex:140-186`) and Section 5 ("Families of Reparametrised Gaussian
Approximations", `main.tex:187-208`) of Nathaël Da Costa, Bálint Mucsányi, and Philipp Hennig,
*Geometric Gaussian Approximations of Probability Distributions* (`arXiv:2507.00616v1`), under
standard Lean axioms:

* **Part A — Unconditional Lemma 1 (`\label{lem:mapping-distributions}`, `main.tex:144-146`)**:
  Combines the trivial $d = 0$ case, the unconditional 1D CDF/quantile diffeomorphism from
  `Rosenblatt.lean` ($d = 1$), and the global noncompact Moser/Greene–Shiohama diffeomorphism from
  `MoserGlobal.lean` ($d \ge 2$) into the unconditional mapping lemma `exists_diffeomorph_map_eq`
  for all $d \in \mathbb{N}$, together with the constructive Rosenblatt corollary
  `exists_diffeomorph_map_eq_of_rosenblattRegular`.
* **Part B — Unconditional Theorem 3 (`\label{thm:universality}`, `main.tex:174-181`)**:
  Establishes smoothness and strict positivity of the multivariate Gaussian density and deduces
  exact universality of ReparamGAs and RiemannGAs (`universality_reparamGA`,
  `universality_isReparamGA`, `universality_isRiemannGA`, `universality_reparamGA_and_riemannGA`),
  as well as finite-regularity versions (`universality_contDiff_dim_one`,
  `universality_contDiff_of_rosenblattRegular`).
* **Part C — Non-Uniqueness & Arbitrary Base Distributions (`main.tex:183-185`)**:
  Proves orthogonal invariance of $\mathcal{N}(\boldsymbol{0}, \boldsymbol{I})$
  (`map_orthogonal_gaussianApprox_zero_one`, `reparamGA_orthogonal_trans`), deduces non-uniqueness
  of the universal diffeomorphism for all $d \ge 1$ (`universality_nonunique`), and extends
  universality to any nondegenerate Gaussian base distribution
  (`exists_diffeomorph_map_nondegenerateGaussian`).
* **Part D — Families of ReparamGAs & Information Geometry (`\label{sec:families}`,
  `main.tex:187-208`)**:
  Defines the score function (`logDensityScore`) and Fisher information matrix (`fisherInfoMatrix`),
  proves diffeomorphism invariance of the Fisher information metric
  (`logDensityScore_pushforwardDensity_eq`, `fisherInfoMatrix_pushforwardDensity_eq`), and
  formalizes pointwise intersection and Dirac expected-divergence optimality
  (`exists_diffeomorph_intersect_gaussianFamily`, `inf_divergence_eq_zero_of_intersect`,
  `lintegral_dirac_inf_divergence_eq_zero`, `exists_diffeomorph_dirac_divergence_eq_zero`).
-/

public section

namespace Papers.arxiv_2507_00616

open Filter MeasureTheory Matrix ProbabilityTheory Real Set TauCeti Topology
open scoped ContDiff ENNReal Manifold MatrixOrder RealInnerProductSpace

noncomputable section

/-! ### Part A: Unconditional Lemma 1 -/

private theorem eq_of_isProbabilityMeasure_subsingleton {α : Type*} [MeasurableSpace α]
    [Subsingleton α] (p₁ p₂ : Measure α) [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂] :
    p₁ = p₂ := by
  ext s _
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hs : s = Set.univ := by
      ext y
      simp [Subsingleton.elim y x, hx]
    rw [hs]
    simp

/-- **Lemma 1 (`\label{lem:mapping-distributions}`, `main.tex:144-146`)**: For any dimension
$d \in \mathbb{N}$ and any two probability measures $p_1, p_2$ on $\mathbb{R}^d$ with smooth
strictly positive probability densities $f_1, f_2$, there exists a global smooth diffeomorphism
$\boldsymbol{\varphi}\colon \mathbb{R}^d \to \mathbb{R}^d$ such that
$\boldsymbol{\varphi}_* p_1 = p_2$. -/
theorem exists_diffeomorph_map_eq {d : ℕ}
    {p₁ p₂ : Measure (EuclideanSpaceD d)}
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂]
    {f₁ f₂ : EuclideanSpaceD d → ℝ}
    (hf₁_smooth : ContDiff ℝ ∞ f₁) (hf₁_pos : ∀ x, 0 < f₁ x)
    (hp₁ : p₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₂_smooth : ContDiff ℝ ∞ f₂) (hf₂_pos : ∀ x, 0 < f₂ x)
    (hp₂ : p₂ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x))) :
    ∃ φ : EuclideanDiffeomorph d, p₁.map φ = p₂ := by
  cases d with
  | zero =>
    refine ⟨Diffeomorph.refl (EuclideanModel 0) (EuclideanSpaceD 0) ∞, ?_⟩
    rw [Diffeomorph.coe_refl, Measure.map_id]
    exact eq_of_isProbabilityMeasure_subsingleton p₁ p₂
  | succ d =>
    cases d with
    | zero =>
      exact exists_diffeomorph_map_eq_one hf₁_smooth hf₁_pos hp₁ hf₂_smooth hf₂_pos hp₂
    | succ d =>
      exact exists_diffeomorph_map_eq_of_two_le (by omega)
        hf₁_smooth hf₁_pos hp₁ hf₂_smooth hf₂_pos hp₂

/-- Constructive Rosenblatt corollary of Lemma 1 (`main.tex:144-171`): when both densities satisfy
`IsRosenblattRegular ∞`, the explicit Rosenblatt composition
$\boldsymbol{\varphi} = (\boldsymbol{\varphi}^2)^{-1} \circ \boldsymbol{\varphi}^1$ pushes $p_1$
forward to $p_2$. -/
theorem exists_diffeomorph_map_eq_of_rosenblattRegular {d : ℕ}
    {p₁ p₂ : Measure (EuclideanSpaceD d)}
    {f₁ f₂ : EuclideanSpaceD d → ℝ}
    (hf₁ : IsRosenblattRegular ∞ f₁)
    (hp₁ : p₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₂ : IsRosenblattRegular ∞ f₂)
    (hp₂ : p₂ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x))) :
    ∃ φ : EuclideanDiffeomorph d, p₁.map φ = p₂ :=
  ⟨rosenblattBetweenDiffeomorph hf₁ hf₂, by
    rw [hp₁, hp₂]
    exact map_rosenblattBetweenDiffeomorph hf₁ hf₂⟩

/-! ### Part B: Unconditional Theorem 3 and Regularity Remarks -/

/-- The real-valued multivariate Gaussian density on $\mathbb{R}^d$ is $C^\infty$ for every mean
$\boldsymbol{\mu}$ and matrix $\boldsymbol{\Sigma}$. -/
theorem contDiff_multivariateGaussianPDFReal {d : ℕ} (μ : EuclideanSpaceD d)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ ∞ (TauCeti.Probability.multivariateGaussianPDFReal μ S) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hshift : ContDiff ℝ ∞ (fun x : EuclideanSpaceD d ↦ x - μ) :=
    contDiff_id.sub contDiff_const
  have hlin : ContDiff ℝ ∞ (fun x : EuclideanSpaceD d ↦ S⁻¹.toEuclideanLin (x - μ)) :=
    (S⁻¹.toEuclideanLin.toContinuousLinearMap.contDiff.of_le le_top).comp hshift
  have hquad : ContDiff ℝ ∞
      (fun x : EuclideanSpaceD d ↦ -⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) :=
    ((hshift.inner ℝ hlin).neg).div_const 2
  exact contDiff_const.mul ((Real.contDiff_exp.of_le le_top).comp hquad)

/-- The standard multivariate Gaussian density on $\mathbb{R}^d$ is $C^\infty$. -/
theorem contDiff_stdGaussianPDFReal (d : ℕ) :
    ContDiff ℝ ∞ (TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpaceD d) 1) :=
  contDiff_multivariateGaussianPDFReal 0 1

/-- The standard multivariate Gaussian density on $\mathbb{R}^d$ is strictly positive everywhere. -/
theorem stdGaussianPDFReal_pos (d : ℕ) (x : EuclideanSpaceD d) :
    0 < TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpaceD d) 1 x :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp) 0 x

private theorem gaussianApprox_eq_withDensity_ofReal {d : ℕ} (μ : EuclideanSpaceD d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    gaussianApprox μ S =
      volume.withDensity (fun x ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ S x)) := by
  rw [gaussianApprox_eq_withDensity μ hS, TauCeti.Probability.multivariateGaussianPDF_def]

/-- **Theorem 3 (`\label{thm:universality}`, `main.tex:174-179`)**: Every probability measure $p$ on
$\mathbb{R}^d$ with a smooth strictly positive density is the pushforward of the standard Gaussian
$\mathcal{N}(\boldsymbol{0}, \boldsymbol{I})$ by a global smooth diffeomorphism
$\boldsymbol{\varphi}\colon \mathbb{R}^d \to \mathbb{R}^d$. -/
theorem universality_reparamGA {d : ℕ}
    {p : Measure (EuclideanSpaceD d)} [IsProbabilityMeasure p]
    {f : EuclideanSpaceD d → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hp : p = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ∃ φ : EuclideanDiffeomorph d, p = reparamGA φ 0 1 := by
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_map_eq
    (contDiff_stdGaussianPDFReal d) (stdGaussianPDFReal_pos d)
    (gaussianApprox_eq_withDensity_ofReal 0 Matrix.PosDef.one)
    hf_smooth hf_pos hp
  exact ⟨φ, by rw [reparamGA_def, hφ]⟩

/-- **Theorem 3 (ReparamGA universality, `main.tex:174-179`)**: Every probability measure on
$\mathbb{R}^d$ with a smooth strictly positive density admits an exact ReparamGA. -/
theorem universality_isReparamGA {d : ℕ}
    {p : Measure (EuclideanSpaceD d)} [IsProbabilityMeasure p]
    {f : EuclideanSpaceD d → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hp : p = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    IsReparamGA p := by
  obtain ⟨φ, hφ⟩ := universality_reparamGA hf_smooth hf_pos hp
  rw [isReparamGA_iff]
  exact ⟨φ, 0, 1, Matrix.PosDef.one.posSemidef, hφ⟩

/-- **Theorem 3 (RiemannGA universality, `main.tex:174-179`)**: By Theorem 1
(`IsReparamGA.isRiemannGA`), every probability measure on $\mathbb{R}^d$ with a smooth strictly
positive density admits an exact RiemannGA. -/
theorem universality_isRiemannGA {d : ℕ}
    {p : Measure (EuclideanSpaceD d)} [IsProbabilityMeasure p]
    {f : EuclideanSpaceD d → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hp : p = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    IsRiemannGA p :=
  (universality_isReparamGA hf_smooth hf_pos hp).isRiemannGA

/-- **Theorem 3 (Combined statement, `main.tex:174-179`)**: Any probability measure $p$ on
$\mathbb{R}^d$ with a smooth strictly positive density is an exact ReparamGA from
$\mathcal{N}(\boldsymbol{0}, \boldsymbol{I})$, satisfies `IsReparamGA p`, and satisfies
`IsRiemannGA p`. -/
theorem universality_reparamGA_and_riemannGA {d : ℕ}
    {p : Measure (EuclideanSpaceD d)} [IsProbabilityMeasure p]
    {f : EuclideanSpaceD d → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hp : p = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    (∃ φ : EuclideanDiffeomorph d, p = reparamGA φ 0 1) ∧ IsReparamGA p ∧ IsRiemannGA p :=
  ⟨universality_reparamGA hf_smooth hf_pos hp,
    universality_isReparamGA hf_smooth hf_pos hp,
    universality_isRiemannGA hf_smooth hf_pos hp⟩

/-- Finite-regularity universality in dimension $1$ (`main.tex:181`): if $p$ on $\mathbb{R}^1$ has
a $C^k$ strictly positive density ($k \in \mathbb{N}$), then $p$ is the pushforward of
$\mathcal{N}(0, 1)$ by a global $C^{k+1}$ diffeomorphism. -/
theorem universality_contDiff_dim_one {k : ℕ}
    {p : Measure (EuclideanSpaceD 1)} [IsProbabilityMeasure p]
    {f : EuclideanSpaceD 1 → ℝ}
    (hf_cd : ContDiff ℝ (k : ℕ∞ω) f) (hf_pos : ∀ x, 0 < f x)
    (hp : p = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ∃ φ : Diffeomorph (EuclideanModel 1) (EuclideanModel 1)
        (EuclideanSpaceD 1) (EuclideanSpaceD 1) ((k + 1 : ℕ) : ℕ∞ω),
      p = (gaussianApprox 0 1).map φ := by
  have hk_le : ((k : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  obtain ⟨φ, hφ⟩ := exists_contDiffDiffeomorph_map_eq_one (n := (k : ℕ∞))
    ((contDiff_stdGaussianPDFReal 1).of_le hk_le) (stdGaussianPDFReal_pos 1)
    (gaussianApprox_eq_withDensity_ofReal 0 Matrix.PosDef.one)
    (by exact_mod_cast hf_cd) hf_pos hp
  have hcast : (((k : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) = ((k + 1 : ℕ) : ℕ∞ω) := by norm_cast
  exact ⟨{ toEquiv := φ.toEquiv
           contMDiff_toFun := hcast ▸ φ.contMDiff_toFun
           contMDiff_invFun := hcast ▸ φ.contMDiff_invFun }, hφ.symm⟩

/-- Monotonicity of `IsRosenblattRegular` in the smoothness order. -/
theorem IsRosenblattRegular.of_le {d : ℕ} {m n : ℕ∞ω} {f : EuclideanSpaceD d → ℝ}
    (hf : IsRosenblattRegular n f) (hmn : m ≤ n) :
    IsRosenblattRegular m f where
  contDiff := hf.contDiff.of_le hmn
  pos := hf.pos
  integrable := hf.integrable
  integral_eq_one := hf.integral_eq_one
  integrable_slice := hf.integrable_slice
  contDiff_marginal k hk := (hf.contDiff_marginal k hk).of_le hmn
  contDiff_condCdfNum i := (hf.contDiff_condCdfNum i).of_le hmn

/-- Finite-regularity universality in general dimension $d$ under Rosenblatt regularity
(`main.tex:181`): for $k \ge 1$, any probability measure whose density satisfies
`IsRosenblattRegular k f` is the pushforward of $\mathcal{N}(\boldsymbol{0}, \boldsymbol{I})$ by a
global $C^k$ diffeomorphism. -/
theorem universality_contDiff_of_rosenblattRegular {d k : ℕ} (hk : 1 ≤ k)
    {p : Measure (EuclideanSpaceD d)}
    {f : EuclideanSpaceD d → ℝ}
    (hf : IsRosenblattRegular (k : ℕ∞ω) f)
    (hp : p = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ∃ φ : Diffeomorph (EuclideanModel d) (EuclideanModel d)
        (EuclideanSpaceD d) (EuclideanSpaceD d) (k : ℕ∞ω),
      p = (gaussianApprox 0 1).map φ := by
  have hk_ne : (k : ℕ∞ω) ≠ 0 := by
    have hk0 : k ≠ 0 := by omega
    exact_mod_cast hk0
  have hk_le : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by
    change ((k : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top
  have hstd : IsRosenblattRegular (k : ℕ∞ω)
      (TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpaceD d) 1) :=
    (isRosenblattRegular_stdGaussianPDF d).of_le hk_le
  refine ⟨rosenblattBetweenContDiffDiffeomorph hstd hf hk_ne hk_le, ?_⟩
  rw [hp, gaussianApprox_eq_withDensity_ofReal 0 Matrix.PosDef.one]
  exact (map_rosenblattBetweenContDiffDiffeomorph hstd hf hk_ne hk_le).symm

/-! ### Part C: Non-Uniqueness via Orthogonal Transformations and Arbitrary Base Distributions -/

/-- An orthogonal linear transformation $Q \in O(d)$ viewed as a global smooth diffeomorphism
$\mathbb{R}^d \to \mathbb{R}^d$ (`main.tex:183`). -/
def orthogonalDiffeomorph {d : ℕ} (Q : EuclideanSpaceD d ≃ₗᵢ[ℝ] EuclideanSpaceD d) :
    EuclideanDiffeomorph d :=
  Q.toContinuousLinearEquiv.toDiffeomorph

/-- The underlying function of `orthogonalDiffeomorph Q` is `Q`. -/
theorem coe_orthogonalDiffeomorph {d : ℕ} (Q : EuclideanSpaceD d ≃ₗᵢ[ℝ] EuclideanSpaceD d) :
    ⇑(orthogonalDiffeomorph Q) = ⇑Q := by
  rfl

/-- Pointwise evaluation of `orthogonalDiffeomorph Q`. -/
@[simp]
theorem orthogonalDiffeomorph_apply {d : ℕ} (Q : EuclideanSpaceD d ≃ₗᵢ[ℝ] EuclideanSpaceD d)
    (x : EuclideanSpaceD d) :
    orthogonalDiffeomorph Q x = Q x := by
  rfl

/-- Pointwise evaluation of the inverse of `orthogonalDiffeomorph Q`. -/
@[simp]
theorem orthogonalDiffeomorph_symm_apply {d : ℕ} (Q : EuclideanSpaceD d ≃ₗᵢ[ℝ] EuclideanSpaceD d)
    (x : EuclideanSpaceD d) :
    (orthogonalDiffeomorph Q).symm x = Q.symm x := by
  rfl

private theorem matrix_mul_transpose_of_linearIsometryEquiv {d : ℕ}
    (Q : EuclideanSpaceD d ≃ₗᵢ[ℝ] EuclideanSpaceD d) :
    let L : Matrix (Fin d) (Fin d) ℝ := Matrix.toEuclideanLin.symm Q.toLinearMap
    L * L.transpose = 1 := by
  intro L
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.toEuclideanLin.symm Q.symm.toLinearMap
  have hL_lin : L.toEuclideanLin = Q.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hM_lin : M.toEuclideanLin = Q.symm.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hcoord : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d),
      A i j = inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))) := by
    intro A i j
    rw [EuclideanSpace.inner_single_left]
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]
  have htranspose : L.transpose = M := by
    ext i j
    rw [Matrix.transpose_apply, hcoord L j i, hcoord M i j, hL_lin, hM_lin]
    change inner ℝ (EuclideanSpace.single j (1 : ℝ)) (Q (EuclideanSpace.single i (1 : ℝ))) =
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (Q.symm (EuclideanSpace.single j (1 : ℝ)))
    rw [← Q.symm.inner_map_map, Q.symm_apply_apply, real_inner_comm]
  rw [htranspose]
  apply Matrix.toEuclideanLin.injective
  ext x i
  have hmul : (L * M).toEuclideanLin x = L.toEuclideanLin (M.toEuclideanLin x) := by
    ext j
    simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  rw [hmul, hL_lin, hM_lin]
  change (Q (Q.symm x)) i = ((1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x) i
  rw [Q.apply_symm_apply]
  simp [Matrix.toEuclideanLin]

/-- Rotational invariance of the standard Gaussian $\mathcal{N}(\boldsymbol{0}, \boldsymbol{I})$:
pushing forward by any orthogonal transformation $Q \in O(d)$ fixes
$\mathcal{N}(\boldsymbol{0}, \boldsymbol{I})$ (`main.tex:183`). -/
theorem map_orthogonal_gaussianApprox_zero_one {d : ℕ}
    (Q : EuclideanSpaceD d ≃ₗᵢ[ℝ] EuclideanSpaceD d) :
    (gaussianApprox (0 : EuclideanSpaceD d) 1).map Q = gaussianApprox 0 1 := by
  let L : Matrix (Fin d) (Fin d) ℝ := Matrix.toEuclideanLin.symm Q.toLinearMap
  have hQ_eq : (⇑Q : EuclideanSpaceD d → EuclideanSpaceD d) = fun x ↦ L.toEuclideanLin x + 0 := by
    funext x
    have hL : L.toEuclideanLin = Q.toLinearMap := LinearEquiv.apply_symm_apply _ _
    rw [add_zero, hL]
    rfl
  rw [hQ_eq, map_affine_gaussianApprox 0 Matrix.PosDef.one.posSemidef L 0, map_zero, add_zero,
    mul_one, matrix_mul_transpose_of_linearIsometryEquiv Q]

/-- Pre-composing $\boldsymbol{\varphi}$ with any orthogonal transformation $Q \in O(d)$ leaves
the ReparamGA $\boldsymbol{\varphi}_*\mathcal{N}(\boldsymbol{0}, \boldsymbol{I})$ unchanged
(`main.tex:183`). -/
theorem reparamGA_orthogonal_trans {d : ℕ}
    (Q : EuclideanSpaceD d ≃ₗᵢ[ℝ] EuclideanSpaceD d) (φ : EuclideanDiffeomorph d) :
    reparamGA ((orthogonalDiffeomorph Q).trans φ) 0 1 = reparamGA φ 0 1 := by
  rw [reparamGA_def, reparamGA_def, Diffeomorph.coe_trans,
    ← Measure.map_map φ.continuous.measurable (orthogonalDiffeomorph Q).continuous.measurable,
    coe_orthogonalDiffeomorph, map_orthogonal_gaussianApprox_zero_one Q]

/-- Non-uniqueness in Theorem 3 (`main.tex:183`): in every dimension $d \ge 1$, any probability
measure $p$ with a smooth strictly positive density is represented by at least two distinct
diffeomorphisms $\boldsymbol{\varphi}_1 \neq \boldsymbol{\varphi}_2$ pushing
$\mathcal{N}(\boldsymbol{0}, \boldsymbol{I})$ forward to $p$. -/
theorem universality_nonunique {d : ℕ} (hd : 1 ≤ d)
    {p : Measure (EuclideanSpaceD d)} [IsProbabilityMeasure p]
    {f : EuclideanSpaceD d → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hp : p = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ∃ φ₁ φ₂ : EuclideanDiffeomorph d,
      φ₁ ≠ φ₂ ∧ p = reparamGA φ₁ 0 1 ∧ p = reparamGA φ₂ 0 1 := by
  obtain ⟨φ, hφ⟩ := universality_reparamGA hf_smooth hf_pos hp
  let Q : EuclideanSpaceD d ≃ₗᵢ[ℝ] EuclideanSpaceD d := LinearIsometryEquiv.neg ℝ
  refine ⟨φ, (orthogonalDiffeomorph Q).trans φ, ?_, hφ, ?_⟩
  · intro heq
    let e₀ : EuclideanSpaceD d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have hval : φ e₀ = ((orthogonalDiffeomorph Q).trans φ) e₀ :=
      DFunLike.congr_fun heq e₀
    have hval' : φ e₀ = φ (-e₀) := by
      simpa only [Diffeomorph.coe_trans, Function.comp_apply, orthogonalDiffeomorph_apply, Q,
        LinearIsometryEquiv.coe_neg, Pi.neg_apply] using hval
    have he₀ : e₀ = -e₀ := φ.injective hval'
    have h0 : e₀ ⟨0, hd⟩ = (-e₀) ⟨0, hd⟩ := congrFun (congrArg WithLp.ofLp he₀) ⟨0, hd⟩
    simp [e₀] at h0
    linarith
  · rw [reparamGA_orthogonal_trans Q φ, hφ]

/-- Arbitrary nondegenerate Gaussian base distribution (`main.tex:185`): any nondegenerate Gaussian
$\mathcal{N}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ ($\boldsymbol{\Sigma} \succ 0$) can be pushed
forward by a global smooth diffeomorphism to any probability measure with a smooth strictly
positive density. -/
theorem exists_diffeomorph_map_nondegenerateGaussian {d : ℕ}
    (μ : EuclideanSpaceD d) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {p : Measure (EuclideanSpaceD d)} [IsProbabilityMeasure p]
    {f : EuclideanSpaceD d → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hp : p = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ∃ φ : EuclideanDiffeomorph d, p = reparamGA φ μ S := by
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_map_eq
    (contDiff_multivariateGaussianPDFReal μ S)
    (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos μ x)
    (gaussianApprox_eq_withDensity_ofReal μ hS)
    hf_smooth hf_pos hp
  exact ⟨φ, by rw [reparamGA_def, hφ]⟩

/-! ### Part D: Section 5 — Families of ReparamGAs and Information Geometry -/

/-- The $i$-th component of the score function $\partial_{\theta_i} \log p(\boldsymbol{x};
\boldsymbol{\theta})$ for a parametrized family of densities $p\colon \mathbb{R}^k \to
(\mathbb{R}^d \to \mathbb{R})$ (`main.tex:192`). -/
def logDensityScore {k d : ℕ} (p : EuclideanSpaceD k → EuclideanSpaceD d → ℝ)
    (θ : EuclideanSpaceD k) (x : EuclideanSpaceD d) (i : Fin k) : ℝ :=
  fderiv ℝ (fun θ' ↦ Real.log (p θ' x)) θ (EuclideanSpace.single i 1)

/-- Unfolding lemma for `logDensityScore`. -/
theorem logDensityScore_def {k d : ℕ} (p : EuclideanSpaceD k → EuclideanSpaceD d → ℝ)
    (θ : EuclideanSpaceD k) (x : EuclideanSpaceD d) (i : Fin k) :
    logDensityScore p θ x i =
      fderiv ℝ (fun θ' ↦ Real.log (p θ' x)) θ (EuclideanSpace.single i 1) := by
  rfl

/-- The Fisher information matrix $g_F(\boldsymbol{\theta})_{ij} = \int_{\mathbb{R}^d}
(\partial_{\theta_i} \log p_{\boldsymbol{\theta}})
(\partial_{\theta_j} \log p_{\boldsymbol{\theta}})\, p_{\boldsymbol{\theta}}\, d\boldsymbol{x}$
of a parametrized family of densities (`main.tex:192`). -/
def fisherInfoMatrix {k d : ℕ} (p : EuclideanSpaceD k → EuclideanSpaceD d → ℝ)
    (θ : EuclideanSpaceD k) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    ∫ x : EuclideanSpaceD d, logDensityScore p θ x i * logDensityScore p θ x j * p θ x

/-- Unfolding lemma for `fisherInfoMatrix`. -/
theorem fisherInfoMatrix_def {k d : ℕ} (p : EuclideanSpaceD k → EuclideanSpaceD d → ℝ)
    (θ : EuclideanSpaceD k) :
    fisherInfoMatrix p θ =
      Matrix.of fun i j ↦
        ∫ x : EuclideanSpaceD d, logDensityScore p θ x i * logDensityScore p θ x j * p θ x := by
  rfl

/-- Entrywise evaluation of `fisherInfoMatrix`. -/
@[simp]
theorem fisherInfoMatrix_apply {k d : ℕ} (p : EuclideanSpaceD k → EuclideanSpaceD d → ℝ)
    (θ : EuclideanSpaceD k) (i j : Fin k) :
    fisherInfoMatrix p θ i j =
      ∫ x : EuclideanSpaceD d, logDensityScore p θ x i * logDensityScore p θ x j * p θ x := by
  rfl

private theorem det_fderiv_diffeomorph_ne_zero {d : ℕ} (φ : EuclideanDiffeomorph d)
    (x : EuclideanSpaceD d) :
    (fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x).det ≠ 0 := by
  have h1 : HasFDerivAt (fun z ↦ φ.symm (φ z))
      ((fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) (φ x)).comp
        (fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x)) x :=
    ((contMDiff_iff_contDiff.1 φ.symm.contMDiff).differentiable (by simp) (φ x)).hasFDerivAt.comp x
      ((contMDiff_iff_contDiff.1 φ.contMDiff).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun z ↦ φ.symm (φ z))
      (ContinuousLinearMap.id ℝ (EuclideanSpaceD d)) x := by
    have hEq : (fun z ↦ φ.symm (φ z)) = id := funext fun z ↦ φ.symm_apply_apply z
    rw [hEq]
    exact hasFDerivAt_id x
  have hcomp := h1.unique h2
  have hmul : (fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) (φ x)).det *
      (fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x).det = 1 := by
    have hL : (fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) (φ x) ∘L
        fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x).det = 1 := by
      rw [hcomp]
      exact LinearMap.det_id
    rw [← hL]
    exact (LinearMap.det_comp _ _).symm
  intro h0
  rw [h0, mul_zero] at hmul
  exact zero_ne_one hmul

/-- Invariance of the log-density score under diffeomorphism pushforward: the Jacobian determinant
factor depends only on $\boldsymbol{y}$ and drops out upon differentiating in $\boldsymbol{\theta}$
(`main.tex:192`). -/
theorem logDensityScore_pushforwardDensity_eq {k d : ℕ}
    (φ : EuclideanDiffeomorph d) (p : EuclideanSpaceD k → EuclideanSpaceD d → ℝ)
    (θ : EuclideanSpaceD k) (y : EuclideanSpaceD d) (i : Fin k)
    (hdiff : DifferentiableAt ℝ (fun θ' ↦ p θ' (φ.symm y)) θ)
    (hpos : 0 < p θ (φ.symm y)) :
    logDensityScore (fun θ' ↦ pushforwardDensity φ (p θ')) θ y i =
      logDensityScore p θ (φ.symm y) i := by
  set c : ℝ := |(fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) y).det|
  have hc_pos : 0 < c := abs_pos.2 (det_fderiv_diffeomorph_ne_zero φ.symm y)
  have hev : (fun θ' ↦ Real.log (pushforwardDensity φ (p θ') y)) =ᶠ[𝓝 θ]
      fun θ' ↦ Real.log (p θ' (φ.symm y)) + Real.log c := by
    filter_upwards [hdiff.continuousAt.eventually (Ioi_mem_nhds hpos)] with θ' hθ'
    rw [pushforwardDensity_def, Real.log_mul hθ'.ne' hc_pos.ne']
  have hfd_add : HasFDerivAt (fun θ' ↦ Real.log (p θ' (φ.symm y)) + Real.log c)
      (fderiv ℝ (fun θ' ↦ Real.log (p θ' (φ.symm y))) θ) θ :=
    ((hdiff.log hpos.ne').hasFDerivAt).add_const (Real.log c)
  rw [logDensityScore_def, logDensityScore_def, hev.fderiv_eq, hfd_add.fderiv]

/-- **Diffeomorphism invariance of the Fisher information metric (`main.tex:192`)**: Pushing a
parametrized family of positive densities forward by a fixed global diffeomorphism
$\boldsymbol{\varphi}\colon \mathbb{R}^d \to \mathbb{R}^d$ preserves the Fisher information matrix
$g_F(\boldsymbol{\theta})$ identically. -/
theorem fisherInfoMatrix_pushforwardDensity_eq {k d : ℕ}
    (φ : EuclideanDiffeomorph d) (p : EuclideanSpaceD k → EuclideanSpaceD d → ℝ)
    (θ : EuclideanSpaceD k)
    (hdiff : ∀ x, DifferentiableAt ℝ (fun θ' ↦ p θ' x) θ)
    (hpos : ∀ x, 0 < p θ x) :
    fisherInfoMatrix (fun θ' ↦ pushforwardDensity φ (p θ')) θ =
      fisherInfoMatrix p θ := by
  ext i j
  simp only [fisherInfoMatrix_apply]
  have hcongr : (fun y : EuclideanSpaceD d ↦
      logDensityScore (fun θ' ↦ pushforwardDensity φ (p θ')) θ y i *
        logDensityScore (fun θ' ↦ pushforwardDensity φ (p θ')) θ y j *
        pushforwardDensity φ (p θ) y) =
      fun y ↦ |(fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) y).det| •
        (logDensityScore p θ (φ.symm y) i * logDensityScore p θ (φ.symm y) j *
          p θ (φ.symm y)) := by
    funext y
    rw [logDensityScore_pushforwardDensity_eq φ p θ y i (hdiff (φ.symm y)) (hpos (φ.symm y)),
      logDensityScore_pushforwardDensity_eq φ p θ y j (hdiff (φ.symm y)) (hpos (φ.symm y)),
      pushforwardDensity_def, smul_eq_mul]
    ring
  rw [hcongr]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure (EuclideanSpaceD d)))
    (s := (univ : Set (EuclideanSpaceD d)))
    (f := (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d))
    (f' := fun y ↦ fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) y)
    MeasurableSet.univ
    (fun y _ ↦
      ((contMDiff_iff_contDiff.1 φ.symm.contMDiff).differentiable (by simp) y).hasFDerivAt
        |>.hasFDerivWithinAt)
    φ.symm.injective.injOn
    (fun x ↦ logDensityScore p θ x i * logDensityScore p θ x j * p θ x)
  have hrange : Set.range (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) = univ :=
    φ.symm.surjective.range_eq
  rw [image_univ, hrange, Measure.restrict_univ] at hcov
  exact hcov.symm

/-- Pointwise intersection with the Gaussian family (`main.tex:196-199`): given any nondegenerate
Gaussian $p_1 \in \mathcal{G}$ and any target probability measure $p_2$ with a smooth strictly
positive density, there exists a diffeomorphism $\boldsymbol{\varphi}$ such that
$\boldsymbol{\varphi}_* p_1 = p_2$. -/
theorem exists_diffeomorph_intersect_gaussianFamily {d : ℕ}
    {p₁ p₂ : Measure (EuclideanSpaceD d)} [IsProbabilityMeasure p₂]
    (hp₁ : IsNondegenerateGaussianApprox p₁)
    {f₂ : EuclideanSpaceD d → ℝ}
    (hf₂_smooth : ContDiff ℝ ∞ f₂) (hf₂_pos : ∀ x, 0 < f₂ x)
    (hp₂ : p₂ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x))) :
    ∃ φ : EuclideanDiffeomorph d, p₁.map φ = p₂ := by
  rw [isNondegenerateGaussianApprox_iff] at hp₁
  rcases hp₁ with ⟨μ, S, hS, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_map_nondegenerateGaussian μ hS hf₂_smooth hf₂_pos hp₂
  exact ⟨φ, by rw [← reparamGA_def, hφ]⟩

/-- When $\boldsymbol{\varphi}_* \mathcal{G}$ intersects $p_2$ at $\boldsymbol{\varphi}_* p_1 = p_2$
and the divergence $D$ vanishes on the diagonal ($D(p_2, p_2) = 0$), the infimum divergence
$\inf_{q \in \mathcal{G}} D(p_2, \boldsymbol{\varphi}_* q)$ vanishes (`main.tex:196`). -/
theorem inf_divergence_eq_zero_of_intersect {d : ℕ}
    (D : Measure (EuclideanSpaceD d) → Measure (EuclideanSpaceD d) → ℝ≥0∞)
    {p₁ p₂ : Measure (EuclideanSpaceD d)}
    (hp₁ : IsNondegenerateGaussianApprox p₁)
    (φ : EuclideanDiffeomorph d) (hφ : p₁.map φ = p₂)
    (hD_diag : D p₂ p₂ = 0) :
    (⨅ q ∈ {q : Measure (EuclideanSpaceD d) | IsNondegenerateGaussianApprox q},
      D p₂ (q.map φ)) = 0 :=
  le_antisymm
    (le_trans (biInf_le (fun q : Measure (EuclideanSpaceD d) ↦ D p₂ (q.map φ)) hp₁)
      (by rw [hφ, hD_diag]))
    bot_le

private theorem lintegral_dirac_le {α : Type*} [MeasurableSpace α] (a : α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂Measure.dirac a ≤ f a := by
  obtain ⟨g, hg_meas, hgle, heq⟩ := exists_measurable_le_lintegral_eq (μ := Measure.dirac a) f
  rw [heq, MeasureTheory.lintegral_dirac' a hg_meas]
  exact hgle a

/-- For any divergence $D$ with $D(p_2, p_2) = 0$ and diffeomorphism $\boldsymbol{\varphi}$ with
$\boldsymbol{\varphi}_* p_1 = p_2$ ($p_1 \in \mathcal{G}$), the expected infimum divergence under
the Dirac distribution $Q = \delta_{p_2}$ vanishes (`main.tex:196`). -/
theorem lintegral_dirac_inf_divergence_eq_zero {d : ℕ}
    (D : Measure (EuclideanSpaceD d) → Measure (EuclideanSpaceD d) → ℝ≥0∞)
    {p₁ p₂ : Measure (EuclideanSpaceD d)}
    (hp₁ : IsNondegenerateGaussianApprox p₁)
    (φ : EuclideanDiffeomorph d) (hφ : p₁.map φ = p₂)
    (hD_diag : D p₂ p₂ = 0) :
    ∫⁻ ν, (⨅ q ∈ {q : Measure (EuclideanSpaceD d) | IsNondegenerateGaussianApprox q},
      D ν (q.map φ)) ∂Measure.dirac p₂ = 0 := by
  refine le_antisymm ?_ bot_le
  calc
    ∫⁻ ν, (⨅ q ∈ {q : Measure (EuclideanSpaceD d) | IsNondegenerateGaussianApprox q},
        D ν (q.map φ)) ∂Measure.dirac p₂
      ≤ ⨅ q ∈ {q : Measure (EuclideanSpaceD d) | IsNondegenerateGaussianApprox q},
          D p₂ (q.map φ) := lintegral_dirac_le p₂ _
    _ = 0 := inf_divergence_eq_zero_of_intersect D hp₁ φ hφ hD_diag

/-- Existence of a diffeomorphism achieving zero Dirac expected divergence (`main.tex:196`): for
any target probability measure $p_2$ with a smooth strictly positive density and any divergence $D$
with $D(p_2, p_2) = 0$, there exists $\boldsymbol{\varphi}$ minimizing
$\mathbb{E}_{\nu \sim \delta_{p_2}}[\inf_{q \in \mathcal{G}} D(\nu, \boldsymbol{\varphi}_* q)]$
to $0$. -/
theorem exists_diffeomorph_dirac_divergence_eq_zero {d : ℕ}
    (D : Measure (EuclideanSpaceD d) → Measure (EuclideanSpaceD d) → ℝ≥0∞)
    {p₁ p₂ : Measure (EuclideanSpaceD d)} [IsProbabilityMeasure p₂]
    (hp₁ : IsNondegenerateGaussianApprox p₁)
    {f₂ : EuclideanSpaceD d → ℝ}
    (hf₂_smooth : ContDiff ℝ ∞ f₂) (hf₂_pos : ∀ x, 0 < f₂ x)
    (hp₂ : p₂ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x)))
    (hD_diag : D p₂ p₂ = 0) :
    ∃ φ : EuclideanDiffeomorph d,
      p₁.map φ = p₂ ∧
      (⨅ q ∈ {q : Measure (EuclideanSpaceD d) | IsNondegenerateGaussianApprox q},
        D p₂ (q.map φ)) = 0 ∧
      ∫⁻ ν, (⨅ q ∈ {q : Measure (EuclideanSpaceD d) | IsNondegenerateGaussianApprox q},
        D ν (q.map φ)) ∂Measure.dirac p₂ = 0 := by
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_intersect_gaussianFamily hp₁ hf₂_smooth hf₂_pos hp₂
  exact ⟨φ, hφ, inf_divergence_eq_zero_of_intersect D hp₁ φ hφ hD_diag,
    lintegral_dirac_inf_divergence_eq_zero D hp₁ φ hφ hD_diag⟩

end

end Papers.arxiv_2507_00616
