module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Kastis, Derek Kitson, "The
   Rigid Unit Mode spectrum for symmetric frameworks", arXiv:2503.22457,
   https://arxiv.org/abs/2503.22457. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22457.ScalarAlmostPeriodic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UrysohnsLemma

/-!
# Vector Almost Periodic Functions and Bochner–Fejér Approximation

This module formalizes Section 4.2 and Section 4.3 of the paper under standard Lean axioms,
building vector-valued almost periodic functions $\mathrm{AP}(\Gamma, X)$, the isometric
identification with $C(\Gamma_B, X)$, the vector mean, mean inner products and convolutions,
Bohr–Fourier coefficients and spectra, the Bochner–Fejér kernel net, uniform approximation by
Bochner–Fejér trigonometric polynomials, and Fourier uniqueness.

## Main declarations

- `Papers.arxiv_2503_22457.vecTrigPolySubmodule`,
  `Papers.arxiv_2503_22457.almostPeriodicSubmodule`,
  `Papers.arxiv_2503_22457.bohrVecLiftEquiv`,
  `Papers.arxiv_2503_22457.scalarTensorVec`,
  `Papers.arxiv_2503_22457.apVecMean`,
  `Papers.arxiv_2503_22457.apMeanInner`,
  `Papers.arxiv_2503_22457.apMeanConv`,
  `Papers.arxiv_2503_22457.apFourierCoeff`,
  `Papers.arxiv_2503_22457.bohrFourierSpectrum`: vector-valued almost periodic functions
  $\mathrm{AP}(\Gamma, X)$, Bohr continuous lift, vector mean, mean inner product, mean
  convolution, Fourier coefficients $\widehat{h}(\chi)$, and Bohr–Fourier spectrum $\Lambda(h)$.
- `Papers.arxiv_2503_22457.BochnerFejerIndex`,
  `Papers.arxiv_2503_22457.bochnerFejerKernel`,
  `Papers.arxiv_2503_22457.bochnerFejerPoly`,
  `Papers.arxiv_2503_22457.tendsto_bochnerFejerPoly`,
  `Papers.arxiv_2503_22457.eq_zero_of_bohrFourierSpectrum_empty`,
  `Papers.arxiv_2503_22457.sum_charTensor_of_bohrFourierSpectrum_subset`: Bochner–Fejér kernel
  net $(p_\lambda)_{\lambda \in L}$, Bochner–Fejér trigonometric polynomials $\sigma_\lambda(h)$,
  uniform convergence $\sigma_\lambda(h) \to h$, and Fourier uniqueness.

## Source correspondence

In `The_Rigid_Unit_Mode_spectrum_for_symmetric_frameworks.tex`
(`\label{s:ap}`, Sections 4.2–4.3, lines 1049–1108):
- Section 4.2 (lines 1049–1071): `vecTrigPolySubmodule`, `IsVecTrigPoly`,
  `almostPeriodicSubmodule`, `IsVecAlmostPeriodic`, `bohrVecLiftEquiv`, `scalarTensorVec`,
  `apVecMean`, `tendsto_bohrBochner_avg_apVecMean`, `apMeanInner`, `apMeanConv`,
  `apFourierCoeff`, `apFourierCoeff_charTensor`, `bohrFourierSpectrum`.
- Section 4.3 (`\label{CesApprox}`, lines 1074–1108): `BochnerFejerIndex`, `bochnerFejerKernel`,
  `bochnerFejerKernel_re_nonneg`, `bochnerFejerKernel_im_eq_zero`, `apMean_bochnerFejerKernel`,
  `tendsto_sSup_bochnerFejerKernel_compl`, `bochnerFejerPoly`, `bochnerFejerPoly_eq_sum`,
  `bohrFourierSpectrum_bochnerFejerPoly_subset`, `tendsto_bochnerFejerPoly`,
  `eq_zero_of_bohrFourierSpectrum_empty`, `sum_charTensor_of_bohrFourierSpectrum_subset`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped ComplexConjugate InnerProductSpace Pointwise symmDiff

namespace Papers.arxiv_2503_22457

/-! ### 1. Vector-Valued Almost Periodic Functions, Mean Inner Product, and Fourier Spectrum -/

section VectorAlmostPeriodicBasic

variable (Γ : Type*) [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The $\mathbb{C}$-submodule of $X$-valued trigonometric polynomials inside
$\ell^\infty(\Gamma, X)$. -/
def vecTrigPolySubmodule : Submodule ℂ (Γ →ᵇ X) :=
  Submodule.span ℂ
    {p : Γ →ᵇ X | ∃ (χ : PontryaginDual (Multiplicative Γ)) (a : X), p = charTensor χ a}

theorem vecTrigPolySubmodule_def :
    vecTrigPolySubmodule Γ X =
      Submodule.span ℂ
        {p : Γ →ᵇ X | ∃ (χ : PontryaginDual (Multiplicative Γ)) (a : X), p = charTensor χ a} := rfl

/-- The space $\mathrm{AP}(\Gamma, X)$ of $X$-valued almost periodic functions on $\Gamma$, defined
as the norm closure of $X$-valued trigonometric polynomials in $\ell^\infty(\Gamma, X)$. -/
def almostPeriodicSubmodule : Submodule ℂ (Γ →ᵇ X) :=
  (vecTrigPolySubmodule Γ X).topologicalClosure

theorem almostPeriodicSubmodule_def :
    almostPeriodicSubmodule Γ X = (vecTrigPolySubmodule Γ X).topologicalClosure := rfl

instance [CompleteSpace X] : CompleteSpace (almostPeriodicSubmodule Γ X) :=
  isClosed_closure.completeSpace_coe

variable {Γ X}

/-- Predicate stating that $p \in \ell^\infty(\Gamma, X)$ is an $X$-valued trigonometric
polynomial. -/
abbrev IsVecTrigPoly (p : Γ →ᵇ X) : Prop := p ∈ vecTrigPolySubmodule Γ X

theorem isVecTrigPoly_def (p : Γ →ᵇ X) : IsVecTrigPoly p ↔ p ∈ vecTrigPolySubmodule Γ X := Iff.rfl

/-- Predicate stating that $h \in \ell^\infty(\Gamma, X)$ is an $X$-valued almost periodic
function. -/
abbrev IsVecAlmostPeriodic (h : Γ →ᵇ X) : Prop := h ∈ almostPeriodicSubmodule Γ X

theorem isVecAlmostPeriodic_def (h : Γ →ᵇ X) :
    IsVecAlmostPeriodic h ↔ h ∈ almostPeriodicSubmodule Γ X := Iff.rfl

theorem charTensor_mem_vecTrigPoly (χ : PontryaginDual (Multiplicative Γ)) (a : X) :
    IsVecTrigPoly (charTensor χ a) :=
  Submodule.subset_span ⟨χ, a, rfl⟩

theorem charTensor_mem_almostPeriodic (χ : PontryaginDual (Multiplicative Γ)) (a : X) :
    IsVecAlmostPeriodic (charTensor χ a) :=
  Submodule.le_topologicalClosure _ (charTensor_mem_vecTrigPoly χ a)

theorem IsVecTrigPoly.isVecAlmostPeriodic {p : Γ →ᵇ X} (hp : IsVecTrigPoly p) :
    IsVecAlmostPeriodic p :=
  Submodule.le_topologicalClosure _ hp

/-- Bundled pure frequency $\chi \otimes a$ in $\mathrm{AP}(\Gamma, X)$. -/
def charVecAP (χ : PontryaginDual (Multiplicative Γ)) (a : X) : almostPeriodicSubmodule Γ X :=
  ⟨charTensor χ a, charTensor_mem_almostPeriodic χ a⟩

theorem charVecAP_def (χ : PontryaginDual (Multiplicative Γ)) (a : X) :
    (charVecAP χ a).1 = charTensor χ a := rfl

@[simp, grind =]
theorem charVecAP_apply (χ : PontryaginDual (Multiplicative Γ)) (a : X) (γ : Γ) :
    (charVecAP χ a).1 γ = (χ (Multiplicative.ofAdd γ) : ℂ) • a := rfl

/-- Explicit finite-sum characterization $p(\gamma) = \sum_{k=1}^n \chi_k(\gamma) a_k$. -/
theorem isVecTrigPoly_iff_exists_sum (p : Γ →ᵇ X) :
    IsVecTrigPoly p ↔
      ∃ (n : ℕ) (χ : Fin n → PontryaginDual (Multiplicative Γ)) (a : Fin n → X),
        p = ∑ k, charTensor (χ k) (a k) := by
  constructor
  · intro hp
    rw [isVecTrigPoly_def, vecTrigPolySubmodule_def] at hp
    induction hp using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨χ₀, a₀, rfl⟩; exact ⟨1, fun _ ↦ χ₀, fun _ ↦ a₀, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    | add u v _ _ hu hv =>
      rcases hu with ⟨m, χ, a, rfl⟩; rcases hv with ⟨n, ψ, b, rfl⟩
      refine ⟨m + n, Fin.addCases χ ψ, Fin.addCases a b, ?_⟩
      rw [Fin.sum_univ_add]; simp [Fin.addCases_left, Fin.addCases_right]
    | smul c u _ hu =>
      rcases hu with ⟨n, χ, a, rfl⟩
      refine ⟨n, χ, fun k ↦ c • a k, ?_⟩
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (charTensor_smul (χ k) c (a k)).symm
  · rintro ⟨n, χ, a, rfl⟩
    exact sum_mem fun k _ ↦ charTensor_mem_vecTrigPoly (χ k) (a k)

/-- Uniform approximation characterization of $\mathrm{AP}(\Gamma, X)$. -/
theorem isVecAlmostPeriodic_iff_forall_approx (h : Γ →ᵇ X) :
    IsVecAlmostPeriodic h ↔ ∀ ε : ℝ, 0 < ε → ∃ p : Γ →ᵇ X, IsVecTrigPoly p ∧ ‖h - p‖ < ε := by
  change h ∈ closure (vecTrigPolySubmodule Γ X : Set (Γ →ᵇ X)) ↔ _
  rw [Metric.mem_closure_iff]; simp_rw [dist_eq_norm]; rfl

/-- Tensor-product action $f \otimes a \mapsto (\gamma \mapsto f(\gamma) \cdot a)$ embedding
$\mathrm{AP}(\Gamma, \mathbb{C}) \times X$ into $\mathrm{AP}(\Gamma, X)$. -/
def scalarTensorVec (f : almostPeriodicScalarSubalgebra Γ) (a : X) :
    almostPeriodicSubmodule Γ X :=
  ⟨ofNormedAddCommGroupDiscrete (fun γ ↦ f.1 γ • a) (‖f‖ * ‖a‖) fun γ ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_coe_le_norm f.1 γ) (norm_nonneg a),
   by
    change IsVecAlmostPeriodic _
    rw [isVecAlmostPeriodic_iff_forall_approx]
    intro ε hε
    obtain ⟨p, hp, hfp⟩ := (isScalarAlmostPeriodic_iff_forall_approx f.1).mp f.2
      (ε / (‖a‖ + 1)) (div_pos hε (by positivity))
    rcases (isScalarTrigPoly_iff_exists_sum p).mp hp with ⟨n, c, χ, rfl⟩
    refine ⟨∑ k, charTensor (χ k) (c k • a), sum_mem fun k _ ↦ charTensor_mem_vecTrigPoly _ _, ?_⟩
    have hpt : ∀ γ : Γ,
        ‖f.1 γ • a - (∑ k, charTensor (χ k) (c k • a)) γ‖ ≤
          ‖f.1 - ∑ k, c k • charTensor (χ k) (1 : ℂ)‖ * ‖a‖ := fun γ ↦ by
      have hsum_eq : (∑ k, charTensor (χ k) (c k • a)) γ =
          ((∑ k, c k • charTensor (χ k) (1 : ℂ)) γ) • a := by
        simp only [bcf_sum_apply, charTensor_apply, smul_apply, smul_eq_mul, mul_one,
          Finset.sum_smul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_comm, ← smul_assoc, smul_eq_mul, mul_comm]
      rw [hsum_eq, ← sub_smul, norm_smul]
      exact mul_le_mul_of_nonneg_right
        (norm_coe_le_norm (f.1 - ∑ k, c k • charTensor (χ k) (1 : ℂ)) γ) (norm_nonneg a)
    refine lt_of_le_of_lt ((norm_le (by positivity)).mpr hpt) ?_
    calc ‖f.1 - ∑ k, c k • charTensor (χ k) (1 : ℂ)‖ * ‖a‖
        ≤ (ε / (‖a‖ + 1)) * ‖a‖ := mul_le_mul_of_nonneg_right hfp.le (norm_nonneg a)
      _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith⟩

theorem scalarTensorVec_def (f : almostPeriodicScalarSubalgebra Γ) (a : X) :
    (scalarTensorVec f a).1 =
      ofNormedAddCommGroupDiscrete (fun γ ↦ f.1 γ • a) (‖f‖ * ‖a‖) fun γ ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_coe_le_norm f.1 γ) (norm_nonneg a) := rfl

@[simp, grind =]
theorem scalarTensorVec_apply (f : almostPeriodicScalarSubalgebra Γ) (a : X) (γ : Γ) :
    (scalarTensorVec f a).1 γ = f.1 γ • a := rfl

@[simp]
theorem scalarTensorVec_charScalarAP (χ : PontryaginDual (Multiplicative Γ)) (a : X) :
    scalarTensorVec (charScalarAP χ) a = charVecAP χ a := by
  ext γ; simp [charScalarAP_def, charVecAP_def]

omit [NormedSpace ℂ X] in
/-- Uniqueness of continuous $X$-valued extensions to $\Gamma_B$ along $i_B$. -/
theorem eq_of_bohrVecEmbed_eq {G₁ G₂ : C(BohrCompactification Γ, X)}
    (h : ∀ γ : Γ, G₁ (bohrEmbed (Multiplicative.ofAdd γ)) =
      G₂ (bohrEmbed (Multiplicative.ofAdd γ))) :
    G₁ = G₂ := by
  ext x
  refine (isClosed_eq G₁.continuous G₂.continuous).closure_subset_iff.mpr ?_
    (denseRange_bohrEmbed x)
  rintro _ ⟨m, rfl⟩
  exact h (Multiplicative.toAdd m)

/-- Isometric pullback $G \mapsto G \circ i_B$ from $C(\Gamma_B, X)$ into
$\ell^\infty(\Gamma, X)$. -/
def bohrVecPullbackLI : C(BohrCompactification Γ, X) →ₗᵢ[ℂ] (Γ →ᵇ X) where
  toFun G := ofNormedAddCommGroupDiscrete (fun γ ↦ G (bohrEmbed (Multiplicative.ofAdd γ))) ‖G‖
    fun _ ↦ ContinuousMap.norm_coe_le_norm G _
  map_add' G₁ G₂ := by ext γ; simp
  map_smul' c G := by ext γ; simp
  norm_map' G := by
    refine le_antisymm
      ((norm_le (norm_nonneg G)).mpr fun γ ↦ ContinuousMap.norm_coe_le_norm G _) ?_
    refine (ContinuousMap.norm_le G (norm_nonneg _)).mpr fun x ↦ ?_
    refine (isClosed_le G.continuous.norm continuous_const).closure_subset_iff.mpr ?_
      (denseRange_bohrEmbed x)
    rintro _ ⟨m, rfl⟩
    simpa using norm_coe_le_norm
      (ofNormedAddCommGroupDiscrete (fun γ ↦ G (bohrEmbed (Multiplicative.ofAdd γ))) ‖G‖
        (fun _ ↦ ContinuousMap.norm_coe_le_norm G _)) (Multiplicative.toAdd m)

end VectorAlmostPeriodicBasic

section VectorAlmostPeriodicHilbert

variable {Γ : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- Coordinate projection $\gamma \mapsto \langle u, h(\gamma) \rangle_{\mathbb{C}}$ maps
$\mathrm{AP}(\Gamma, X)$ into $\mathrm{AP}(\Gamma, \mathbb{C})$. -/
def innerCoordScalarAP {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (u : X) (h : almostPeriodicSubmodule Γ X) : almostPeriodicScalarSubalgebra Γ :=
  ⟨ofNormedAddCommGroupDiscrete (fun γ ↦ ⟪u, h.1 γ⟫_ℂ) (‖u‖ * ‖h‖) fun γ ↦
      (norm_inner_le_norm u (h.1 γ)).trans
        (mul_le_mul_of_nonneg_left (show ‖h.1 γ‖ ≤ ‖h‖ from norm_coe_le_norm h.1 γ)
          (norm_nonneg u)),
   by
    change IsScalarAlmostPeriodic _
    rw [isScalarAlmostPeriodic_iff_forall_approx]
    intro ε hε
    obtain ⟨p, hp, hhp⟩ := (isVecAlmostPeriodic_iff_forall_approx h.1).mp h.2
      (ε / (‖u‖ + 1)) (div_pos hε (by positivity))
    rcases (isVecTrigPoly_iff_exists_sum p).mp hp with ⟨n, χ, a, rfl⟩
    refine ⟨∑ k, ⟪u, a k⟫_ℂ • charTensor (χ k) (1 : ℂ),
      sum_mem fun k _ ↦ Subalgebra.smul_mem (scalarTrigPolySubalgebra Γ).toSubalgebra
        (charTensor_one_mem_scalarTrigPoly (χ k)) _, ?_⟩
    have hpt : ∀ γ : Γ,
        ‖⟪u, h.1 γ⟫_ℂ - (∑ k, ⟪u, a k⟫_ℂ • charTensor (χ k) (1 : ℂ)) γ‖ ≤
          ‖u‖ * ‖h.1 - ∑ k, charTensor (χ k) (a k)‖ := fun γ ↦ by
      have hsum_eq : (∑ k, ⟪u, a k⟫_ℂ • charTensor (χ k) (1 : ℂ)) γ =
          ⟪u, (∑ k, charTensor (χ k) (a k)) γ⟫_ℂ := by
        simp only [bcf_sum_apply, smul_apply, charTensor_apply, smul_eq_mul, mul_one, inner_sum,
          inner_smul_right]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hsum_eq, ← inner_sub_right]
      exact (norm_inner_le_norm u _).trans
        (mul_le_mul_of_nonneg_left
          (norm_coe_le_norm (h.1 - ∑ k, charTensor (χ k) (a k)) γ) (norm_nonneg u))
    refine lt_of_le_of_lt ((norm_le (by positivity)).mpr hpt) ?_
    calc ‖u‖ * ‖h.1 - ∑ k, charTensor (χ k) (a k)‖
        ≤ ‖u‖ * (ε / (‖u‖ + 1)) := mul_le_mul_of_nonneg_left hhp.le (norm_nonneg u)
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith⟩

@[simp, grind =]
theorem innerCoordScalarAP_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (u : X) (h : almostPeriodicSubmodule Γ X) (γ : Γ) :
    (innerCoordScalarAP u h).1 γ = ⟪u, h.1 γ⟫_ℂ := rfl

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

instance instCompleteSpaceAlmostPeriodicSubmodule :
    CompleteSpace (almostPeriodicSubmodule Γ X) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  infer_instance

/-- Orthonormal basis decomposition of $h \in \mathrm{AP}(\Gamma, X)$ into scalar almost periodic
coordinate functions tensored with basis vectors, realizing $\mathrm{AP}(\Gamma, X) \cong
\mathrm{AP}(\Gamma, \mathbb{C}) \otimes X$. -/
theorem eq_sum_stdOrthonormalBasis_scalarTensorVec (h : almostPeriodicSubmodule Γ X) :
    h = ∑ i : Fin (Module.finrank ℂ X),
      scalarTensorVec (innerCoordScalarAP (stdOrthonormalBasis ℂ X i) h)
        (stdOrthonormalBasis ℂ X i) := by
  ext γ
  simp only [Submodule.coe_sum, bcf_sum_apply, scalarTensorVec_apply, innerCoordScalarAP_apply]
  exact ((stdOrthonormalBasis ℂ X).sum_repr' (h.1 γ)).symm

lemma bohrVecPullback_mem_almostPeriodic (G : C(BohrCompactification Γ, X)) :
    IsVecAlmostPeriodic (bohrVecPullbackLI G) := by
  let b := stdOrthonormalBasis ℂ X
  let coord (i : Fin (Module.finrank ℂ X)) : C(BohrCompactification Γ, ℂ) :=
    ⟨fun x ↦ ⟪b i, G x⟫_ℂ, continuous_const.inner G.continuous⟩
  have hsum : bohrVecPullbackLI G =
      ∑ i, (scalarTensorVec ⟨bohrPullback (coord i),
        bohrPullback_mem_almostPeriodic (coord i)⟩ (b i)).1 := by
    ext γ
    simp only [bohrVecPullbackLI, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      coe_ofNormedAddCommGroupDiscrete, bcf_sum_apply, scalarTensorVec_apply, bohrPullback_apply,
      coord, ContinuousMap.coe_mk]
    exact (b.sum_repr' (G (bohrEmbed (Multiplicative.ofAdd γ)))).symm
  rw [hsum]; exact sum_mem fun i _ ↦ (scalarTensorVec _ _).2

/-- **Bohr compactification characterization of $\mathrm{AP}(\Gamma, X)$**: $h \in
\ell^\infty(\Gamma, X)$ is almost periodic if and only if $h = G \circ i_B$ for some continuous
map $G \in C(\Gamma_B, X)$. -/
theorem isVecAlmostPeriodic_iff_exists_bohrLift (h : Γ →ᵇ X) :
    IsVecAlmostPeriodic h ↔
      ∃ G : C(BohrCompactification Γ, X),
        ∀ γ : Γ, h γ = G (bohrEmbed (Multiplicative.ofAdd γ)) := by
  constructor
  · intro hh
    let b := stdOrthonormalBasis ℂ X
    let G : C(BohrCompactification Γ, X) :=
      ⟨fun x ↦ ∑ i, (bohrLiftStarAlgEquiv (innerCoordScalarAP (b i) ⟨h, hh⟩) x) • b i,
       continuous_finsetSum _ fun i _ ↦
        (bohrLiftStarAlgEquiv (innerCoordScalarAP (b i) ⟨h, hh⟩)).continuous.smul continuous_const⟩
    refine ⟨G, fun γ ↦ ?_⟩
    simp only [G, ContinuousMap.coe_mk, bohrLiftStarAlgEquiv_bohrEmbed, innerCoordScalarAP_apply]
    exact (b.sum_repr' (h γ)).symm
  · rintro ⟨G, hG⟩
    have hheq : h = bohrVecPullbackLI G := BoundedContinuousFunction.ext hG
    rw [hheq]; exact bohrVecPullback_mem_almostPeriodic G

/-- Isometric linear isomorphism $\mathrm{AP}(\Gamma, X) \simeq C(\Gamma_B, X)$ extending vector
almost periodic functions continuously to the Bohr compactification $\Gamma_B$. -/
def bohrVecLiftEquiv : almostPeriodicSubmodule Γ X ≃ₗᵢ[ℂ] C(BohrCompactification Γ, X) :=
  let φ : C(BohrCompactification Γ, X) →ₗᵢ[ℂ] almostPeriodicSubmodule Γ X :=
    { toFun := fun G ↦ ⟨bohrVecPullbackLI G, bohrVecPullback_mem_almostPeriodic G⟩
      map_add' := fun G₁ G₂ ↦ Subtype.ext (map_add bohrVecPullbackLI G₁ G₂)
      map_smul' := fun c G ↦ Subtype.ext (map_smul bohrVecPullbackLI c G)
      norm_map' := fun G ↦ (bohrVecPullbackLI (Γ := Γ) (X := X)).norm_map G }
  (LinearIsometryEquiv.ofSurjective φ fun h ↦ by
    rcases (isVecAlmostPeriodic_iff_exists_bohrLift h.1).mp h.2 with ⟨G, hG⟩
    exact ⟨G, Subtype.ext (BoundedContinuousFunction.ext fun γ ↦ (hG γ).symm)⟩).symm

@[simp, grind =]
theorem bohrVecLiftEquiv_bohrEmbed (h : almostPeriodicSubmodule Γ X) (γ : Γ) :
    bohrVecLiftEquiv h (bohrEmbed (Multiplicative.ofAdd γ)) = h.1 γ := by
  have heq := (bohrVecLiftEquiv (Γ := Γ) (X := X)).symm_apply_apply h
  exact congrArg (fun k : almostPeriodicSubmodule Γ X ↦ k.1 γ) heq

@[grind =]
theorem norm_bohrVecLiftEquiv (h : almostPeriodicSubmodule Γ X) :
    ‖bohrVecLiftEquiv h‖ = ‖h‖ :=
  (bohrVecLiftEquiv (Γ := Γ) (X := X)).norm_map h

@[simp]
theorem bohrVecLiftEquiv_scalarTensorVec (f : almostPeriodicScalarSubalgebra Γ) (a : X) :
    bohrVecLiftEquiv (scalarTensorVec f a) =
      ⟨fun x ↦ bohrLiftStarAlgEquiv f x • a,
       (bohrLiftStarAlgEquiv f).continuous.smul continuous_const⟩ :=
  eq_of_bohrVecEmbed_eq fun γ ↦ by simp

private lemma norm_integral_bohrVecLift_le [MeasurableSpace (BohrCompactification Γ)]
    [BorelSpace (BohrCompactification Γ)] (h : almostPeriodicSubmodule Γ X) :
    ‖∫ x : BohrCompactification Γ, bohrVecLiftEquiv h x
      ∂TauCeti.haarProb (BohrCompactification Γ)‖ ≤ ‖h‖ :=
  calc ‖∫ x : BohrCompactification Γ, bohrVecLiftEquiv h x
        ∂TauCeti.haarProb (BohrCompactification Γ)‖
      ≤ ∫ x : BohrCompactification Γ, ‖bohrVecLiftEquiv h x‖
        ∂TauCeti.haarProb (BohrCompactification Γ) := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : BohrCompactification Γ, ‖bohrVecLiftEquiv h‖
        ∂TauCeti.haarProb (BohrCompactification Γ) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm _ x)
    _ = ‖h‖ := by simp

/-- The vector-valued invariant mean $M : \mathrm{AP}(\Gamma, X) \to X$, defined via Bochner Haar
integration on $\Gamma_B$ and satisfying $M(f \otimes a) = M(f) a$. -/
def apVecMean : almostPeriodicSubmodule Γ X →L[ℂ] X :=
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  LinearMap.mkContinuous
    { toFun := fun h ↦
        ∫ x : BohrCompactification Γ, bohrVecLiftEquiv h x
          ∂TauCeti.haarProb (BohrCompactification Γ)
      map_add' := fun h₁ h₂ ↦ by
        rw [map_add]
        exact integral_add (integrable_bohr (bohrVecLiftEquiv h₁))
          (integrable_bohr (bohrVecLiftEquiv h₂))
      map_smul' := fun c h ↦ by rw [map_smul]; exact integral_smul c _ }
    1 fun h ↦ by rw [one_mul]; exact norm_integral_bohrVecLift_le h

theorem apVecMean_def (h : almostPeriodicSubmodule Γ X) :
    apVecMean h =
      (let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
       have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
       ∫ x : BohrCompactification Γ, bohrVecLiftEquiv h x
         ∂TauCeti.haarProb (BohrCompactification Γ)) := rfl

theorem apVecMean_eq_integral_bohrVecLift [m : MeasurableSpace (BohrCompactification Γ)]
    [hb : BorelSpace (BohrCompactification Γ)] (h : almostPeriodicSubmodule Γ X) :
    apVecMean h =
      ∫ x : BohrCompactification Γ, bohrVecLiftEquiv h x
        ∂TauCeti.haarProb (BohrCompactification Γ) := by
  rcases hb with ⟨rfl⟩; rfl

theorem norm_apVecMean_le (h : almostPeriodicSubmodule Γ X) : ‖apVecMean h‖ ≤ ‖h‖ := by
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  rw [apVecMean_eq_integral_bohrVecLift]; exact norm_integral_bohrVecLift_le h

/-- Compatibility $M(f \otimes a) = M(f) \cdot a$ of the vector mean with the scalar mean. -/
@[simp, grind =]
theorem apVecMean_scalarTensorVec (f : almostPeriodicScalarSubalgebra Γ) (a : X) :
    apVecMean (scalarTensorVec f a) = apMean f • a := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  rw [apVecMean_eq_integral_bohrVecLift, apMean_eq_integral_bohrLift,
    bohrVecLiftEquiv_scalarTensorVec]
  exact integral_smul_const (fun x ↦ bohrLiftStarAlgEquiv f x) a

@[simp, grind =]
theorem apVecMean_charVecAP (χ : PontryaginDual (Multiplicative Γ)) (a : X) [Decidable (χ = 1)] :
    apVecMean (charVecAP χ a) = if χ = 1 then a else 0 := by
  rw [← scalarTensorVec_charScalarAP, apVecMean_scalarTensorVec, apMean_charTensor]
  split_ifs <;> simp

/-- **Bohr–Bochner limit formula for the vector mean $M(h)$** along any Bohr–Bochner sequence. -/
theorem tendsto_bohrBochner_avg_apVecMean {H : ℕ → Finset Γ} (hH : IsBohrBochnerSeq H)
    (h : almostPeriodicSubmodule Γ X) :
    Tendsto (fun n : ℕ ↦ ((H n).card : ℝ)⁻¹ • ∑ γ ∈ H n, h.1 γ)
      atTop (nhds (apVecMean h)) := by
  let b := stdOrthonormalBasis ℂ X
  have h_eq := eq_sum_stdOrthonormalBasis_scalarTensorVec h
  have havg_eq : (fun n : ℕ ↦ ((H n).card : ℝ)⁻¹ • ∑ γ ∈ H n, h.1 γ) =
      fun n : ℕ ↦ ∑ i,
        (((H n).card : ℝ)⁻¹ • ∑ γ ∈ H n, (innerCoordScalarAP (b i) h).1 γ) • b i := by
    ext n
    conv_lhs => rw [h_eq]
    simp only [Submodule.coe_sum, bcf_sum_apply, scalarTensorVec_apply]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul, Complex.real_smul, ← smul_assoc, ← Complex.real_smul]
  have hmean_eq : apVecMean h = ∑ i, apMean (innerCoordScalarAP (b i) h) • b i := by
    conv_lhs => rw [h_eq, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ apVecMean_scalarTensorVec _ (b i)
  rw [havg_eq, hmean_eq]
  exact tendsto_finsetSum _ fun i _ ↦
    (tendsto_bohrBochner_avg_apMean hH (innerCoordScalarAP (b i) h)).smul_const (b i)

/-- Pointwise multiplication $(f \cdot h)(\gamma) = f(\gamma) \cdot h(\gamma)$ of
$f \in \mathrm{AP}(\Gamma, \mathbb{C})$ and $h \in \mathrm{AP}(\Gamma, X)$. -/
def apScalarSMul (f : almostPeriodicScalarSubalgebra Γ) (h : almostPeriodicSubmodule Γ X) :
    almostPeriodicSubmodule Γ X :=
  ⟨ofNormedAddCommGroupDiscrete (fun γ ↦ f.1 γ • h.1 γ) (‖f‖ * ‖h‖) fun γ ↦ by
      rw [norm_smul]
      exact mul_le_mul (norm_coe_le_norm f.1 γ) (norm_coe_le_norm h.1 γ)
        (norm_nonneg _) (norm_nonneg f),
   (isVecAlmostPeriodic_iff_exists_bohrLift _).mpr
    ⟨⟨fun x ↦ bohrLiftStarAlgEquiv f x • bohrVecLiftEquiv h x,
      (bohrLiftStarAlgEquiv f).continuous.smul (bohrVecLiftEquiv h).continuous⟩,
     fun γ ↦ by simp⟩⟩

theorem apScalarSMul_def (f : almostPeriodicScalarSubalgebra Γ) (h : almostPeriodicSubmodule Γ X) :
    (apScalarSMul f h).1 =
      ofNormedAddCommGroupDiscrete (fun γ ↦ f.1 γ • h.1 γ) (‖f‖ * ‖h‖) fun γ ↦ by
        rw [norm_smul]
        exact mul_le_mul (norm_coe_le_norm f.1 γ) (norm_coe_le_norm h.1 γ)
          (norm_nonneg _) (norm_nonneg f) := rfl

@[simp, grind =]
theorem apScalarSMul_apply (f : almostPeriodicScalarSubalgebra Γ)
    (h : almostPeriodicSubmodule Γ X) (γ : Γ) :
    (apScalarSMul f h).1 γ = f.1 γ • h.1 γ := rfl

@[simp]
theorem bohrVecLiftEquiv_apScalarSMul (f : almostPeriodicScalarSubalgebra Γ)
    (h : almostPeriodicSubmodule Γ X) :
    bohrVecLiftEquiv (apScalarSMul f h) =
      ⟨fun x ↦ bohrLiftStarAlgEquiv f x • bohrVecLiftEquiv h x,
       (bohrLiftStarAlgEquiv f).continuous.smul (bohrVecLiftEquiv h).continuous⟩ :=
  eq_of_bohrVecEmbed_eq fun γ ↦ by simp

theorem norm_apScalarSMul_le (f : almostPeriodicScalarSubalgebra Γ)
    (h : almostPeriodicSubmodule Γ X) :
    ‖apScalarSMul f h‖ ≤ ‖f‖ * ‖h‖ := by
  refine (norm_le (mul_nonneg (norm_nonneg f) (norm_nonneg h))).mpr fun γ ↦ ?_
  change ‖(apScalarSMul f h).1 γ‖ ≤ ‖f‖ * ‖h‖
  rw [apScalarSMul_apply, norm_smul]
  exact mul_le_mul (norm_coe_le_norm f.1 γ) (norm_coe_le_norm h.1 γ) (norm_nonneg _) (norm_nonneg f)

/-- The mean inner product $[f, h] := M(\overline{f} h) \in X$ for
$f \in \mathrm{AP}(\Gamma, \mathbb{C})$ and $h \in \mathrm{AP}(\Gamma, X)$. -/
def apMeanInner (f : almostPeriodicScalarSubalgebra Γ) (h : almostPeriodicSubmodule Γ X) : X :=
  apVecMean (apScalarSMul (star f) h)

theorem apMeanInner_def (f : almostPeriodicScalarSubalgebra Γ) (h : almostPeriodicSubmodule Γ X) :
    apMeanInner f h = apVecMean (apScalarSMul (star f) h) := rfl

theorem norm_apMeanInner_le (f : almostPeriodicScalarSubalgebra Γ)
    (h : almostPeriodicSubmodule Γ X) : ‖apMeanInner f h‖ ≤ ‖f‖ * ‖h‖ := by
  have hstar : ‖(star f : almostPeriodicScalarSubalgebra Γ)‖ = ‖f‖ :=
    norm_star (f : almostPeriodicScalarSubalgebra Γ)
  exact (norm_apVecMean_le _).trans ((norm_apScalarSMul_le (star f) h).trans (by rw [hstar]))

@[simp]
theorem apMeanInner_add_right (f : almostPeriodicScalarSubalgebra Γ)
    (h₁ h₂ : almostPeriodicSubmodule Γ X) :
    apMeanInner f (h₁ + h₂) = apMeanInner f h₁ + apMeanInner f h₂ := by
  rw [apMeanInner_def, apMeanInner_def, apMeanInner_def, ← map_add]
  congr 1; ext γ; simp [smul_add]

@[simp]
theorem apMeanInner_smul_right (f : almostPeriodicScalarSubalgebra Γ) (c : ℂ)
    (h : almostPeriodicSubmodule Γ X) :
    apMeanInner f (c • h) = c • apMeanInner f h := by
  rw [apMeanInner_def, apMeanInner_def, ← map_smul]
  congr 1; ext γ
  change (star f).1 γ • (c • h.1 γ) = c • ((star f).1 γ • h.1 γ)
  rw [smul_comm]

/-- **Bohr–Bochner limit formula for the mean inner product $[f, h]$**, independent of the choice
of Bohr–Bochner sequence $(H_n)$. -/
theorem tendsto_bohrBochner_apMeanInner {H : ℕ → Finset Γ} (hH : IsBohrBochnerSeq H)
    (f : almostPeriodicScalarSubalgebra Γ) (h : almostPeriodicSubmodule Γ X) :
    Tendsto (fun n : ℕ ↦ ((H n).card : ℝ)⁻¹ • ∑ γ ∈ H n, star (f.1 γ) • h.1 γ)
      atTop (nhds (apMeanInner f h)) :=
  tendsto_bohrBochner_avg_apVecMean hH (apScalarSMul (star f) h)

private lemma exists_open_nhds_one_norm_mul_sub_lt {G Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SeminormedAddCommGroup Y] (F : C(G, Y))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧ ∀ u ∈ W, ∀ z : G, ‖F (u * z) - F z‖ < ε := by
  let s : Set (G × G) := {p : G × G | ‖F (p.1 * p.2) - F p.2‖ < ε}
  have hs_open : IsOpen s :=
    isOpen_lt ((F.continuous.comp (continuous_fst.mul continuous_snd)).sub
      (F.continuous.comp continuous_snd)).norm continuous_const
  have hmem : ∀ z : G, (1, z) ∈ s := fun z ↦ by change ‖F (1 * z) - F z‖ < ε; simpa using hε
  choose U V hU_open hV_open h1U hzV hUV using fun z : G ↦ isOpen_prod_iff.mp hs_open 1 z (hmem z)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV_open
    fun z _ ↦ Set.mem_iUnion.mpr ⟨z, hzV z⟩
  refine ⟨⋂ z ∈ t, U z, isOpen_biInter_finset fun z _ ↦ hU_open z,
    Set.mem_iInter₂.mpr fun z _ ↦ h1U z, fun u hu z ↦ ?_⟩
  obtain ⟨z₀, hz₀t, hzV₀⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
  exact @hUV z₀ (u, z) ⟨Set.mem_iInter₂.mp hu z₀ hz₀t, hzV₀⟩

/-- Continuous convolution $(F_1 \ast F_2)(x) = \int_{\Gamma_B} F_1(x y^{-1}) \cdot F_2(y)\,d\mu(y)$
on the Bohr compactification $\Gamma_B$. -/
def bohrConvContinuousMap (F₁ : C(BohrCompactification Γ, ℂ))
    (F₂ : C(BohrCompactification Γ, X)) : C(BohrCompactification Γ, X) :=
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  ⟨fun x ↦ ∫ y : BohrCompactification Γ, F₁ (x * y⁻¹) • F₂ y
      ∂TauCeti.haarProb (BohrCompactification Γ),
   continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
    obtain ⟨W, hW_open, h1W, hW⟩ :=
      exists_open_nhds_one_norm_mul_sub_lt F₁ (div_pos (half_pos hε) (by positivity : 0 < ‖F₂‖ + 1))
    have hnhds : (fun x : BohrCompactification Γ ↦ x * x₀⁻¹) ⁻¹' W ∈ nhds x₀ :=
      (hW_open.preimage (continuous_id.mul continuous_const)).mem_nhds
        (by change x₀ * x₀⁻¹ ∈ W; rwa [mul_inv_cancel])
    refine Eventually.mono hnhds fun x huW ↦ ?_
    rw [dist_eq_norm]
    have hi1 : Integrable (fun y : BohrCompactification Γ ↦ F₁ (x * y⁻¹) • F₂ y)
        (TauCeti.haarProb (BohrCompactification Γ)) :=
      integrable_bohr ⟨_, (F₁.continuous.comp (continuous_const.mul continuous_inv)).smul
        F₂.continuous⟩
    have hi2 : Integrable (fun y : BohrCompactification Γ ↦ F₁ (x₀ * y⁻¹) • F₂ y)
        (TauCeti.haarProb (BohrCompactification Γ)) :=
      integrable_bohr ⟨_, (F₁.continuous.comp (continuous_const.mul continuous_inv)).smul
        F₂.continuous⟩
    rw [← integral_sub hi1 hi2]
    calc ‖∫ y : BohrCompactification Γ, (F₁ (x * y⁻¹) • F₂ y - F₁ (x₀ * y⁻¹) • F₂ y)
          ∂TauCeti.haarProb (BohrCompactification Γ)‖
        ≤ ∫ y : BohrCompactification Γ, ‖F₁ (x * y⁻¹) • F₂ y - F₁ (x₀ * y⁻¹) • F₂ y‖
          ∂TauCeti.haarProb (BohrCompactification Γ) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : BohrCompactification Γ, ε / 2
          ∂TauCeti.haarProb (BohrCompactification Γ) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun y ↦ ?_)
          change ‖F₁ (x * y⁻¹) • F₂ y - F₁ (x₀ * y⁻¹) • F₂ y‖ ≤ ε / 2
          rw [← sub_smul, norm_smul]
          have hmul_eq : x * y⁻¹ = (x * x₀⁻¹) * (x₀ * y⁻¹) := by group
          rw [hmul_eq]
          have hFy : ‖F₂ y‖ ≤ ‖F₂‖ + 1 :=
            (ContinuousMap.norm_coe_le_norm F₂ y).trans (by linarith)
          calc ‖F₁ ((x * x₀⁻¹) * (x₀ * y⁻¹)) - F₁ (x₀ * y⁻¹)‖ * ‖F₂ y‖
              ≤ ((ε / 2) / (‖F₂‖ + 1)) * (‖F₂‖ + 1) :=
                mul_le_mul (hW _ huW _).le hFy (norm_nonneg _) (by positivity)
            _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
      _ = ε / 2 := by simp
      _ < ε := half_lt_self hε⟩

/-- Mean convolution $f \ast h \in \mathrm{AP}(\Gamma, X)$ of
$f \in \mathrm{AP}(\Gamma, \mathbb{C})$ with $h \in \mathrm{AP}(\Gamma, X)$. -/
def apMeanConv (f : almostPeriodicScalarSubalgebra Γ) (h : almostPeriodicSubmodule Γ X) :
    almostPeriodicSubmodule Γ X :=
  bohrVecLiftEquiv.symm (bohrConvContinuousMap (bohrLiftStarAlgEquiv f) (bohrVecLiftEquiv h))

theorem apMeanConv_def (f : almostPeriodicScalarSubalgebra Γ) (h : almostPeriodicSubmodule Γ X) :
    apMeanConv f h =
      bohrVecLiftEquiv.symm
        (bohrConvContinuousMap (bohrLiftStarAlgEquiv f) (bohrVecLiftEquiv h)) := rfl

theorem bohrVecLiftEquiv_apMeanConv_apply [m : MeasurableSpace (BohrCompactification Γ)]
    [hb : BorelSpace (BohrCompactification Γ)] (f : almostPeriodicScalarSubalgebra Γ)
    (h : almostPeriodicSubmodule Γ X) (x : BohrCompactification Γ) :
    bohrVecLiftEquiv (apMeanConv f h) x =
      ∫ y : BohrCompactification Γ, bohrLiftStarAlgEquiv f (x * y⁻¹) • bohrVecLiftEquiv h y
        ∂TauCeti.haarProb (BohrCompactification Γ) := by
  rcases hb with ⟨rfl⟩
  rw [apMeanConv_def, LinearIsometryEquiv.apply_symm_apply]; rfl

/-- Reflected translation $\gamma' \mapsto f(\gamma - \gamma')$ in $\mathrm{AP}(\Gamma,
\mathbb{C})$. -/
def reflectedTranslateScalar (γ : Γ) (f : almostPeriodicScalarSubalgebra Γ) :
    almostPeriodicScalarSubalgebra Γ :=
  let Gf := bohrLiftStarAlgEquiv f
  let Gγ : C(BohrCompactification Γ, ℂ) :=
    ⟨fun y ↦ Gf (bohrEmbed (Multiplicative.ofAdd γ) * y⁻¹),
     Gf.continuous.comp (continuous_const.mul continuous_inv)⟩
  ⟨bohrPullback Gγ, bohrPullback_mem_almostPeriodic Gγ⟩

@[simp, grind =]
theorem reflectedTranslateScalar_apply (γ : Γ) (f : almostPeriodicScalarSubalgebra Γ) (γ' : Γ) :
    (reflectedTranslateScalar γ f).1 γ' = f.1 (γ - γ') := by
  change bohrLiftStarAlgEquiv f
    (bohrEmbed (Multiplicative.ofAdd γ) * (bohrEmbed (Multiplicative.ofAdd γ'))⁻¹) = f.1 (γ - γ')
  rw [← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg,
    bohrLiftStarAlgEquiv_bohrEmbed]

/-- Pointwise identity $(f \ast h)(\gamma) = M(\gamma' \mapsto f(\gamma - \gamma') h(\gamma'))$. -/
theorem apMeanConv_apply_eq_apVecMean (f : almostPeriodicScalarSubalgebra Γ)
    (h : almostPeriodicSubmodule Γ X) (γ : Γ) :
    (apMeanConv f h).1 γ = apVecMean (apScalarSMul (reflectedTranslateScalar γ f) h) := by
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  rw [← bohrVecLiftEquiv_bohrEmbed, bohrVecLiftEquiv_apMeanConv_apply,
    apVecMean_eq_integral_bohrVecLift, bohrVecLiftEquiv_apScalarSMul]
  have hlift : bohrLiftStarAlgEquiv (reflectedTranslateScalar γ f) =
      ⟨fun y ↦ bohrLiftStarAlgEquiv f (bohrEmbed (Multiplicative.ofAdd γ) * y⁻¹),
       (bohrLiftStarAlgEquiv f).continuous.comp (continuous_const.mul continuous_inv)⟩ :=
    bohrLiftStarAlgEquiv_bohrPullback _
  rw [hlift]; rfl

/-- **Bohr–Bochner limit formula for the mean convolution $(f \ast h)(\gamma)$**, independent of
the choice of Bohr–Bochner sequence $(H_n)$. -/
theorem tendsto_bohrBochner_apMeanConv {H : ℕ → Finset Γ} (hH : IsBohrBochnerSeq H)
    (f : almostPeriodicScalarSubalgebra Γ) (h : almostPeriodicSubmodule Γ X) (γ : Γ) :
    Tendsto (fun n : ℕ ↦ ((H n).card : ℝ)⁻¹ • ∑ γ' ∈ H n, f.1 (γ - γ') • h.1 γ')
      atTop (nhds ((apMeanConv f h).1 γ)) := by
  rw [apMeanConv_apply_eq_apVecMean]
  simpa using tendsto_bohrBochner_avg_apVecMean hH (apScalarSMul (reflectedTranslateScalar γ f) h)

@[simp]
theorem apMeanConv_add_left (f₁ f₂ : almostPeriodicScalarSubalgebra Γ)
    (h : almostPeriodicSubmodule Γ X) :
    apMeanConv (f₁ + f₂) h = apMeanConv f₁ h + apMeanConv f₂ h := by
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  apply bohrVecLiftEquiv.injective; ext x
  rw [map_add, ContinuousMap.add_apply, bohrVecLiftEquiv_apMeanConv_apply,
    bohrVecLiftEquiv_apMeanConv_apply, bohrVecLiftEquiv_apMeanConv_apply, map_add]
  have hi1 : Integrable (fun y : BohrCompactification Γ ↦
      bohrLiftStarAlgEquiv f₁ (x * y⁻¹) • bohrVecLiftEquiv h y)
      (TauCeti.haarProb (BohrCompactification Γ)) :=
    integrable_bohr ⟨_, ((bohrLiftStarAlgEquiv f₁).continuous.comp
      (continuous_const.mul continuous_inv)).smul (bohrVecLiftEquiv h).continuous⟩
  have hi2 : Integrable (fun y : BohrCompactification Γ ↦
      bohrLiftStarAlgEquiv f₂ (x * y⁻¹) • bohrVecLiftEquiv h y)
      (TauCeti.haarProb (BohrCompactification Γ)) :=
    integrable_bohr ⟨_, ((bohrLiftStarAlgEquiv f₂).continuous.comp
      (continuous_const.mul continuous_inv)).smul (bohrVecLiftEquiv h).continuous⟩
  simp_rw [ContinuousMap.add_apply, add_smul]
  exact integral_add hi1 hi2

@[simp]
theorem apMeanConv_smul_left (c : ℂ) (f : almostPeriodicScalarSubalgebra Γ)
    (h : almostPeriodicSubmodule Γ X) :
    apMeanConv (c • f) h = c • apMeanConv f h := by
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  apply bohrVecLiftEquiv.injective; ext x
  rw [map_smul, ContinuousMap.smul_apply, bohrVecLiftEquiv_apMeanConv_apply,
    bohrVecLiftEquiv_apMeanConv_apply, map_smul]
  simp_rw [ContinuousMap.smul_apply, smul_assoc]
  exact integral_smul c _

/-- The Bohr–Fourier coefficient $\widehat{h}(\chi) := [\chi, h] = M(\overline{\chi} h) \in X$ of
$h \in \mathrm{AP}(\Gamma, X)$ at $\chi \in \widehat{\Gamma}$. -/
def apFourierCoeff (h : almostPeriodicSubmodule Γ X)
    (χ : PontryaginDual (Multiplicative Γ)) : X :=
  apMeanInner (charScalarAP χ) h

theorem apFourierCoeff_def (h : almostPeriodicSubmodule Γ X)
    (χ : PontryaginDual (Multiplicative Γ)) :
    apFourierCoeff h χ = apMeanInner (charScalarAP χ) h := rfl

/-- Contractive norm bound $\|\widehat{h}(\chi)\| \le \|h\|_\infty$. -/
theorem norm_apFourierCoeff_le (h : almostPeriodicSubmodule Γ X)
    (χ : PontryaginDual (Multiplicative Γ)) : ‖apFourierCoeff h χ‖ ≤ ‖h‖ := by
  refine (norm_apMeanInner_le _ h).trans ?_
  have hn : ‖charScalarAP χ‖ = 1 := by change ‖charTensor χ (1 : ℂ)‖ = 1; simp
  rw [hn, one_mul]

@[simp, grind =]
theorem apFourierCoeff_zero (χ : PontryaginDual (Multiplicative Γ)) :
    apFourierCoeff (0 : almostPeriodicSubmodule Γ X) χ = 0 := by
  rw [apFourierCoeff_def, apMeanInner_def]
  have h0 : apScalarSMul (star (charScalarAP χ)) (0 : almostPeriodicSubmodule Γ X) = 0 := by
    ext γ; simp
  rw [h0, map_zero]

@[simp]
theorem apFourierCoeff_add (h₁ h₂ : almostPeriodicSubmodule Γ X)
    (χ : PontryaginDual (Multiplicative Γ)) :
    apFourierCoeff (h₁ + h₂) χ = apFourierCoeff h₁ χ + apFourierCoeff h₂ χ :=
  apMeanInner_add_right _ h₁ h₂

@[simp]
theorem apFourierCoeff_smul (c : ℂ) (h : almostPeriodicSubmodule Γ X)
    (χ : PontryaginDual (Multiplicative Γ)) :
    apFourierCoeff (c • h) χ = c • apFourierCoeff h χ :=
  apMeanInner_smul_right _ c h

@[simp]
theorem apFourierCoeff_sub (h₁ h₂ : almostPeriodicSubmodule Γ X)
    (χ : PontryaginDual (Multiplicative Γ)) :
    apFourierCoeff (h₁ - h₂) χ = apFourierCoeff h₁ χ - apFourierCoeff h₂ χ := by
  have hneg : apFourierCoeff (-h₂) χ = -apFourierCoeff h₂ χ := by
    have hs := apFourierCoeff_smul (-1 : ℂ) h₂ χ
    simpa only [neg_one_smul] using hs
  rw [sub_eq_add_neg, apFourierCoeff_add, hneg, sub_eq_add_neg]

/-- **Bohr–Bochner limit formula for $\widehat{h}(\chi)$**:
$\widehat{h}(\chi) = \lim_{n \to \infty} \frac{1}{|H_n|} \sum_{\gamma \in H_n}
\overline{\chi(\gamma)} h(\gamma)$. -/
theorem tendsto_bohrBochner_apFourierCoeff {H : ℕ → Finset Γ} (hH : IsBohrBochnerSeq H)
    (h : almostPeriodicSubmodule Γ X) (χ : PontryaginDual (Multiplicative Γ)) :
    Tendsto
      (fun n : ℕ ↦ ((H n).card : ℝ)⁻¹ •
        ∑ γ ∈ H n, star (χ (Multiplicative.ofAdd γ) : ℂ) • h.1 γ)
      atTop (nhds (apFourierCoeff h χ)) := by
  rw [apFourierCoeff_def]
  simpa using tendsto_bohrBochner_apMeanInner hH (charScalarAP χ) h

/-- Pure-frequency Fourier coefficient orthogonality:
$\widehat{\chi' \otimes a}(\chi) = a$ if $\chi' = \chi$ and $0$ otherwise. -/
@[simp, grind =]
theorem apFourierCoeff_charVecAP (χ' χ : PontryaginDual (Multiplicative Γ)) (a : X)
    [Decidable (χ' = χ)] :
    apFourierCoeff (charVecAP χ' a) χ = if χ' = χ then a else 0 := by
  classical
  rw [apFourierCoeff_def, apMeanInner_def]
  have hprod : apScalarSMul (star (charScalarAP χ)) (charVecAP χ' a) =
      charVecAP (χ⁻¹ * χ') a := by
    ext γ
    change star ((charScalarAP χ).1 γ) • (charVecAP χ' a).1 γ = (charVecAP (χ⁻¹ * χ') a).1 γ
    rw [charScalarAP_apply, charVecAP_apply, charVecAP_apply, ← smul_assoc, smul_eq_mul,
      PontryaginDual.mul_apply, Circle.coe_mul, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj]
    rfl
  rw [hprod, apVecMean_charVecAP]
  have hiff : χ⁻¹ * χ' = 1 ↔ χ' = χ := by rw [inv_mul_eq_one, eq_comm]
  by_cases h : χ' = χ <;> simp [h, hiff]

@[simp, grind =]
theorem apFourierCoeff_charTensor (χ' χ : PontryaginDual (Multiplicative Γ)) (a : X)
    [Decidable (χ' = χ)] :
    apFourierCoeff ⟨charTensor χ' a, charTensor_mem_almostPeriodic χ' a⟩ χ =
      if χ' = χ then a else 0 :=
  apFourierCoeff_charVecAP χ' χ a

/-- Mean convolution with a pure character: $(\chi \otimes 1) \ast h = \chi \otimes
\widehat{h}(\chi)$. -/
@[simp, grind =]
theorem apMeanConv_charScalarAP (χ : PontryaginDual (Multiplicative Γ))
    (h : almostPeriodicSubmodule Γ X) :
    apMeanConv (charScalarAP χ) h = charVecAP χ (apFourierCoeff h χ) := by
  ext γ
  rw [apMeanConv_apply_eq_apVecMean, charVecAP_apply, apFourierCoeff_def, apMeanInner_def,
    ← map_smul]
  congr 1; ext γ'
  change (reflectedTranslateScalar γ (charScalarAP χ)).1 γ' • h.1 γ' =
    (χ (Multiplicative.ofAdd γ) : ℂ) • (star ((charScalarAP χ).1 γ') • h.1 γ')
  rw [reflectedTranslateScalar_apply, charScalarAP_apply, charScalarAP_apply, ofAdd_sub, map_div,
    div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, ← smul_assoc, smul_eq_mul]
  rfl

/-- The Bohr–Fourier spectrum $\Lambda(h) = \{\chi \in \widehat{\Gamma} \mid \widehat{h}(\chi) \ne
0\}$ of $h \in \mathrm{AP}(\Gamma, X)$. -/
def bohrFourierSpectrum (h : almostPeriodicSubmodule Γ X) :
    Set (PontryaginDual (Multiplicative Γ)) :=
  {χ | apFourierCoeff h χ ≠ 0}

theorem bohrFourierSpectrum_def (h : almostPeriodicSubmodule Γ X) :
    bohrFourierSpectrum h = {χ | apFourierCoeff h χ ≠ 0} := rfl

@[simp, grind =]
theorem mem_bohrFourierSpectrum_iff (h : almostPeriodicSubmodule Γ X)
    (χ : PontryaginDual (Multiplicative Γ)) :
    χ ∈ bohrFourierSpectrum h ↔ apFourierCoeff h χ ≠ 0 := Iff.rfl

@[simp, grind =]
theorem bohrFourierSpectrum_zero :
    bohrFourierSpectrum (0 : almostPeriodicSubmodule Γ X) = ∅ := by ext χ; simp

theorem mem_bohrFourierSpectrum_charVecAP {χ : PontryaginDual (Multiplicative Γ)} {a : X}
    (ha : a ≠ 0) : χ ∈ bohrFourierSpectrum (charVecAP χ a) := by
  classical simpa using ha

theorem bohrFourierSpectrum_charVecAP_eq_singleton {χ : PontryaginDual (Multiplicative Γ)} {a : X}
    (ha : a ≠ 0) : bohrFourierSpectrum (charVecAP χ a) = {χ} := by
  classical
  ext ψ
  rw [mem_bohrFourierSpectrum_iff, apFourierCoeff_charVecAP, Set.mem_singleton_iff]
  by_cases h : χ = ψ
  · subst h; simp [ha]
  · simp [h, Ne.symm h]

end VectorAlmostPeriodicHilbert

/-! ### 2. Bochner–Fejér Kernel Net and Uniform Approximation -/

section BochnerFejer

variable (Γ : Type*) [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- Directed index type $L = \mathcal{U} \times (0, 1)$ for the Bochner–Fejér kernel net, consisting
of an open neighborhood $U$ of the identity in $\Gamma_B$ and an error tolerance
$\varepsilon \in (0, 1)$, ordered by $(U_1, \varepsilon_1) \le (U_2, \varepsilon_2) \iff
U_2 \subseteq U_1 \land \varepsilon_2 \le \varepsilon_1$. -/
@[ext]
structure BochnerFejerIndex where
  /-- Open neighborhood of the identity in $\Gamma_B$. -/
  nhd : Set (BohrCompactification Γ)
  /-- Openness of `nhd`. -/
  isOpen_nhd : IsOpen nhd
  /-- Membership $1 \in U$. -/
  one_mem_nhd : (1 : BohrCompactification Γ) ∈ nhd
  /-- Approximation tolerance $\varepsilon \in (0, 1)$. -/
  eps : ℝ
  /-- Positivity $0 < \varepsilon$. -/
  eps_pos : 0 < eps
  /-- Upper bound $\varepsilon < 1$. -/
  eps_lt_one : eps < 1

namespace BochnerFejerIndex

variable {Γ}

instance : SemilatticeSup (BochnerFejerIndex Γ) where
  le i₁ i₂ := i₂.nhd ⊆ i₁.nhd ∧ i₂.eps ≤ i₁.eps
  le_refl _ := ⟨Subset.rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₂₃.1.trans h₁₂.1, h₂₃.2.trans h₁₂.2⟩
  le_antisymm _ _ h₁₂ h₂₁ :=
    BochnerFejerIndex.ext (Subset.antisymm h₂₁.1 h₁₂.1) (le_antisymm h₂₁.2 h₁₂.2)
  sup i₁ i₂ :=
    { nhd := i₁.nhd ∩ i₂.nhd
      isOpen_nhd := i₁.isOpen_nhd.inter i₂.isOpen_nhd
      one_mem_nhd := ⟨i₁.one_mem_nhd, i₂.one_mem_nhd⟩
      eps := min i₁.eps i₂.eps
      eps_pos := lt_min i₁.eps_pos i₂.eps_pos
      eps_lt_one := (min_le_left _ _).trans_lt i₁.eps_lt_one }
  le_sup_left _ _ := ⟨Set.inter_subset_left, min_le_left _ _⟩
  le_sup_right _ _ := ⟨Set.inter_subset_right, min_le_right _ _⟩
  sup_le _ _ _ h₁ h₂ := ⟨Set.subset_inter h₁.1 h₂.1, le_min h₁.2 h₂.2⟩

omit [DiscreteTopology Γ] in
@[simp, grind =]
theorem le_iff (i₁ i₂ : BochnerFejerIndex Γ) :
    i₁ ≤ i₂ ↔ i₂.nhd ⊆ i₁.nhd ∧ i₂.eps ≤ i₁.eps := Iff.rfl

instance : Inhabited (BochnerFejerIndex Γ) :=
  ⟨⟨Set.univ, isOpen_univ, Set.mem_univ 1, 1 / 2, by norm_num, by norm_num⟩⟩

end BochnerFejerIndex

variable {Γ}

/-- Existence of a real, non-negative scalar trigonometric polynomial $p$ on $\Gamma$ with
$M(p) = 1$ and $\|i_B(p)(x)\| < \varepsilon$ outside $U$, constructed via Urysohn's lemma and
Stone–Weierstrass approximation. -/
theorem exists_bochnerFejerKernel (idx : BochnerFejerIndex Γ) :
    ∃ p : almostPeriodicScalarSubalgebra Γ, IsScalarTrigPoly p.1 ∧
      (∀ x : BohrCompactification Γ,
        0 ≤ (bohrLiftStarAlgEquiv p x).re ∧ (bohrLiftStarAlgEquiv p x).im = 0) ∧
      apMean p = 1 ∧
      ∀ x : BohrCompactification Γ, x ∉ idx.nhd →
        ‖bohrLiftStarAlgEquiv p x‖ < idx.eps := by
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  obtain ⟨u, hu0, hu1, hu_Icc⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_compl_iff.mpr idx.isOpen_nhd) isClosed_singleton
    (Set.disjoint_singleton_right.mpr fun h : (1 : BohrCompactification Γ) ∈ idx.nhdᶜ ↦
      h idx.one_mem_nhd)
  have hu_int : Integrable u (TauCeti.haarProb (BohrCompactification Γ)) := integrable_bohr u
  set I : ℝ := ∫ x : BohrCompactification Γ, u x ∂TauCeti.haarProb (BohrCompactification Γ)
  have hI_pos : 0 < I := by
    let W : Set (BohrCompactification Γ) := {x | (1 / 2 : ℝ) < u x}
    have hW_open : IsOpen W := isOpen_lt continuous_const u.continuous
    have h1W : (1 : BohrCompactification Γ) ∈ W := by
      change (1 / 2 : ℝ) < u 1; rw [hu1 (Set.mem_singleton 1)]; norm_num
    have hμW_pos : 0 < (TauCeti.haarProb (BohrCompactification Γ)) W :=
      hW_open.measure_pos _ ⟨1, h1W⟩
    have hμW_ne_top : (TauCeti.haarProb (BohrCompactification Γ)) W ≠ ⊤ := measure_ne_top _ _
    have hcW_pos : 0 < ((TauCeti.haarProb (BohrCompactification Γ)) W).toReal :=
      ENNReal.toReal_pos hμW_pos.ne' hμW_ne_top
    calc (0 : ℝ)
        < ((TauCeti.haarProb (BohrCompactification Γ)) W).toReal * (1 / 2) := by positivity
      _ = ∫ _ in W, (1 / 2 : ℝ) ∂TauCeti.haarProb (BohrCompactification Γ) := by
          rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ ∫ x in W, u x ∂TauCeti.haarProb (BohrCompactification Γ) :=
          setIntegral_mono_on (integrableOn_const hμW_ne_top) hu_int.integrableOn
            hW_open.measurableSet fun _ hx ↦ le_of_lt hx
      _ ≤ I := setIntegral_le_integral hu_int (Eventually.of_forall fun x ↦ (hu_Icc x).1)
  let gU : C(BohrCompactification Γ, ℂ) :=
    ⟨fun x ↦ ((I⁻¹ * u x : ℝ) : ℂ),
     Complex.continuous_ofReal.comp (continuous_const.mul u.continuous)⟩
  have hgU_re_nonneg : ∀ x, 0 ≤ (gU x).re := fun x ↦
    mul_nonneg (inv_nonneg.mpr hI_pos.le) (hu_Icc x).1
  have hgU_int : ∫ x : BohrCompactification Γ, (gU x).re
      ∂TauCeti.haarProb (BohrCompactification Γ) = 1 := by
    change ∫ x : BohrCompactification Γ, I⁻¹ * u x
      ∂TauCeti.haarProb (BohrCompactification Γ) = 1
    rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne']
  set δ : ℝ := idx.eps / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith [idx.eps_pos]
  obtain ⟨q₀, hq₀_trig, hq₀_err⟩ :=
    (isScalarAlmostPeriodic_iff_forall_approx (bohrPullback gU)).mp
      (bohrPullback_mem_almostPeriodic gU) δ hδ_pos
  let q₀_ap : almostPeriodicScalarSubalgebra Γ := ⟨q₀, hq₀_trig.isScalarAlmostPeriodic⟩
  let Q₀ : C(BohrCompactification Γ, ℂ) := bohrLiftStarAlgEquiv q₀_ap
  have hQ₀_err : ‖gU - Q₀‖ < δ := by
    rw [← norm_bohrPullback, map_sub, bohrPullback_bohrLiftStarAlgEquiv]; exact hq₀_err
  have hre_diff : ∀ x : BohrCompactification Γ, |(gU x).re - (Q₀ x).re| < δ := fun x ↦
    calc |(gU x).re - (Q₀ x).re|
        = |((gU - Q₀) x).re| := by rw [ContinuousMap.sub_apply, Complex.sub_re]
      _ ≤ ‖(gU - Q₀) x‖ := Complex.abs_re_le_norm _
      _ ≤ ‖gU - Q₀‖ := ContinuousMap.norm_coe_le_norm _ x
      _ < δ := hQ₀_err
  let cHalf : ℂ := ((1 / 2 : ℝ) : ℂ)
  let cDelta : ℂ := (δ : ℂ)
  let q₁ : Γ →ᵇ ℂ := cHalf • (q₀ + star q₀) + cDelta • 1
  have hq₁_trig : IsScalarTrigPoly q₁ := by
    have hsum_trig : q₀ + star q₀ ∈ scalarTrigPolySubalgebra Γ :=
      add_mem hq₀_trig (star_mem hq₀_trig)
    refine add_mem (Subalgebra.smul_mem (scalarTrigPolySubalgebra Γ).toSubalgebra hsum_trig cHalf)
      ?_
    rw [← Algebra.algebraMap_eq_smul_one]; exact algebraMap_mem _ _
  let q₁_ap : almostPeriodicScalarSubalgebra Γ := ⟨q₁, hq₁_trig.isScalarAlmostPeriodic⟩
  have hq₁_eq : q₁_ap = cHalf • (q₀_ap + star q₀_ap) + cDelta • 1 := by ext γ; rfl
  let Q₁ : C(BohrCompactification Γ, ℂ) := bohrLiftStarAlgEquiv q₁_ap
  have hQ₁_val : ∀ x : BohrCompactification Γ, Q₁ x = (((Q₀ x).re + δ : ℝ) : ℂ) := fun x ↦ by
    change bohrLiftStarAlgEquiv q₁_ap x = _
    rw [hq₁_eq, map_add, map_smul, map_smul, map_add, map_star, map_one]
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.star_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one, cHalf, cDelta]
    apply Complex.ext
    · simp; ring
    · simp
  have hQ₁_nonneg : ∀ x : BohrCompactification Γ, 0 ≤ (Q₀ x).re + δ := fun x ↦ by
    have hlt := (abs_sub_lt_iff.mp (hre_diff x)).1
    linarith [hgU_re_nonneg x]
  set m₁ : ℝ := ∫ x : BohrCompactification Γ, ((Q₀ x).re + δ)
      ∂TauCeti.haarProb (BohrCompactification Γ)
  have hm₁_ge_one : 1 ≤ m₁ := by
    rw [← hgU_int]
    refine integral_mono
      (integrable_bohr ⟨_, Complex.continuous_re.comp gU.continuous⟩)
      (integrable_bohr ⟨_, (Complex.continuous_re.comp Q₀.continuous).add continuous_const⟩)
      fun x ↦ ?_
    have hlt := (abs_sub_lt_iff.mp (hre_diff x)).1
    change (gU x).re ≤ (Q₀ x).re + δ
    linarith
  have hm₁_pos : 0 < m₁ := lt_of_lt_of_le one_pos hm₁_ge_one
  have hm₁_inv_le : m₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm₁_ge_one
  have hmean_q₁ : apMean q₁_ap = (m₁ : ℂ) := by
    rw [apMean_eq_integral_bohrLift]
    change ∫ x : BohrCompactification Γ, Q₁ x ∂TauCeti.haarProb (BohrCompactification Γ) = (m₁ : ℂ)
    simp_rw [hQ₁_val]; exact integral_ofReal
  let cmInv : ℂ := ((m₁⁻¹ : ℝ) : ℂ)
  let p : almostPeriodicScalarSubalgebra Γ := cmInv • q₁_ap
  have hp_val : ∀ x : BohrCompactification Γ,
      bohrLiftStarAlgEquiv p x = ((m₁⁻¹ * ((Q₀ x).re + δ) : ℝ) : ℂ) := fun x ↦ by
    change bohrLiftStarAlgEquiv (cmInv • q₁_ap) x = _
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    change cmInv * Q₁ x = _
    rw [hQ₁_val x]; dsimp [cmInv]; rw [← Complex.ofReal_mul]
  refine ⟨p, Subalgebra.smul_mem (scalarTrigPolySubalgebra Γ).toSubalgebra hq₁_trig cmInv,
    fun x ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · rw [hp_val x, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_nonneg (inv_nonneg.mpr hm₁_pos.le) (hQ₁_nonneg x), rfl⟩
  · change apMean (cmInv • q₁_ap) = 1
    rw [map_smul, hmean_q₁, smul_eq_mul]
    dsimp [cmInv]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hm₁_pos.ne', Complex.ofReal_one]
  · rw [hp_val x, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hm₁_pos.le) (hQ₁_nonneg x))]
    have hux : u x = 0 := hu0 hx
    have hgU0 : (gU x).re = 0 := by change I⁻¹ * u x = 0; rw [hux, mul_zero]
    have hlt2 : (Q₀ x).re + δ < 2 * δ := by
      have hlt := (abs_sub_lt_iff.mp (hre_diff x)).2
      linarith [hgU0]
    calc m₁⁻¹ * ((Q₀ x).re + δ)
        ≤ 1 * ((Q₀ x).re + δ) := mul_le_mul_of_nonneg_right hm₁_inv_le (hQ₁_nonneg x)
      _ < 2 * δ := by linarith
      _ < idx.eps := by dsimp [δ]; linarith [idx.eps_pos]

/-- The Bochner–Fejér scalar trigonometric polynomial kernel $p_\lambda \in
\mathrm{AP}(\Gamma, \mathbb{C})$ indexed by $\lambda \in L$. -/
def bochnerFejerKernel (idx : BochnerFejerIndex Γ) : almostPeriodicScalarSubalgebra Γ :=
  (exists_bochnerFejerKernel idx).choose

theorem bochnerFejerKernel_def (idx : BochnerFejerIndex Γ) :
    bochnerFejerKernel idx = (exists_bochnerFejerKernel idx).choose := rfl

theorem bochnerFejerKernel_isScalarTrigPoly (idx : BochnerFejerIndex Γ) :
    IsScalarTrigPoly (bochnerFejerKernel idx).1 :=
  (exists_bochnerFejerKernel idx).choose_spec.1

theorem bohrLift_bochnerFejerKernel_re_nonneg (idx : BochnerFejerIndex Γ)
    (x : BohrCompactification Γ) :
    0 ≤ (bohrLiftStarAlgEquiv (bochnerFejerKernel idx) x).re :=
  ((exists_bochnerFejerKernel idx).choose_spec.2.1 x).1

@[simp, grind =]
theorem bohrLift_bochnerFejerKernel_im_eq_zero (idx : BochnerFejerIndex Γ)
    (x : BohrCompactification Γ) :
    (bohrLiftStarAlgEquiv (bochnerFejerKernel idx) x).im = 0 :=
  ((exists_bochnerFejerKernel idx).choose_spec.2.1 x).2

/-- Kernel property (i): $p_\lambda(\gamma)$ is real and non-negative for all $\gamma \in
\Gamma$. -/
theorem bochnerFejerKernel_re_nonneg (idx : BochnerFejerIndex Γ) (γ : Γ) :
    0 ≤ ((bochnerFejerKernel idx).1 γ).re := by
  rw [← bohrLiftStarAlgEquiv_bohrEmbed]; exact bohrLift_bochnerFejerKernel_re_nonneg idx _

@[simp, grind =]
theorem bochnerFejerKernel_im_eq_zero (idx : BochnerFejerIndex Γ) (γ : Γ) :
    ((bochnerFejerKernel idx).1 γ).im = 0 := by
  rw [← bohrLiftStarAlgEquiv_bohrEmbed]; exact bohrLift_bochnerFejerKernel_im_eq_zero idx _

/-- Kernel property (ii): $M(p_\lambda) = 1$ for every $\lambda \in L$. -/
@[simp, grind =]
theorem apMean_bochnerFejerKernel (idx : BochnerFejerIndex Γ) :
    apMean (bochnerFejerKernel idx) = 1 :=
  (exists_bochnerFejerKernel idx).choose_spec.2.2.1

theorem norm_bohrLift_bochnerFejerKernel_lt_of_not_mem (idx : BochnerFejerIndex Γ)
    {x : BohrCompactification Γ} (hx : x ∉ idx.nhd) :
    ‖bohrLiftStarAlgEquiv (bochnerFejerKernel idx) x‖ < idx.eps :=
  (exists_bochnerFejerKernel idx).choose_spec.2.2.2 x hx

/-- Kernel property (iii): for every open neighborhood $U$ of the identity in $\Gamma_B$,
$\lim_{\lambda \in L} \sup \{i_B(p_\lambda)(x) \mid x \notin U\} = 0$. -/
theorem tendsto_sSup_bochnerFejerKernel_compl {U : Set (BohrCompactification Γ)}
    (hU_open : IsOpen U) (h1U : (1 : BohrCompactification Γ) ∈ U) :
    Tendsto
      (fun idx : BochnerFejerIndex Γ ↦
        sSup ((fun x ↦ (bohrLiftStarAlgEquiv (bochnerFejerKernel idx) x).re) '' Uᶜ))
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  let idx₀ : BochnerFejerIndex Γ :=
    ⟨U, hU_open, h1U, δ, lt_min (half_pos hε) (by norm_num),
     (min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨idx₀, fun idx hidx ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  rcases Uᶜ.eq_empty_or_nonempty with hemp | hne
  · simp [hemp, hε]
  · let S := (fun x ↦ (bohrLiftStarAlgEquiv (bochnerFejerKernel idx) x).re) '' Uᶜ
    have hbdd : BddAbove S := ⟨idx.eps, by
      rintro _ ⟨x, hx, rfl⟩
      exact (Complex.re_le_norm _).trans
        (norm_bohrLift_bochnerFejerKernel_lt_of_not_mem idx fun hmem ↦ hx (hidx.1 hmem)).le⟩
    have hsSup_nonneg : 0 ≤ sSup S := by
      obtain ⟨x₀, hx₀⟩ := hne
      exact (bohrLift_bochnerFejerKernel_re_nonneg idx x₀).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
    have hsSup_le : sSup S ≤ idx.eps := csSup_le (hne.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (Complex.re_le_norm _).trans
        (norm_bohrLift_bochnerFejerKernel_lt_of_not_mem idx fun hmem ↦ hx (hidx.1 hmem)).le)
    change |sSup S| < ε
    rw [abs_of_nonneg hsSup_nonneg]
    have h1 : idx.eps ≤ δ := hidx.2
    have h2 : δ ≤ ε / 2 := min_le_left _ _
    linarith

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

/-- The Bochner–Fejér polynomial $\sigma_\lambda(h) := p_\lambda \ast h \in \mathrm{AP}(\Gamma, X)$
associated to $h \in \mathrm{AP}(\Gamma, X)$ and $\lambda \in L$. -/
def bochnerFejerPoly (idx : BochnerFejerIndex Γ) (h : almostPeriodicSubmodule Γ X) :
    almostPeriodicSubmodule Γ X :=
  apMeanConv (bochnerFejerKernel idx) h

theorem bochnerFejerPoly_def (idx : BochnerFejerIndex Γ) (h : almostPeriodicSubmodule Γ X) :
    bochnerFejerPoly idx h = apMeanConv (bochnerFejerKernel idx) h := rfl

/-- Explicit finite-sum Fourier expansion
$\sigma_\lambda(h)(\gamma) = \sum_{k=1}^{N_\lambda} a_k^{(\lambda)} \chi_k(\gamma)
\widehat{h}(\chi_k)$, where $a_k^{(\lambda)}$ and $\chi_k$ depend only on $\lambda \in L$. -/
theorem bochnerFejerPoly_eq_sum (idx : BochnerFejerIndex Γ) :
    ∃ (N : ℕ) (a : Fin N → ℂ) (χ : Fin N → PontryaginDual (Multiplicative Γ)),
      (bochnerFejerKernel idx).1 = ∑ k, a k • charTensor (χ k) (1 : ℂ) ∧
        ∀ {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
          (h : almostPeriodicSubmodule Γ Y),
          (bochnerFejerPoly idx h).1 =
            ∑ k, a k • charTensor (χ k) (apFourierCoeff h (χ k)) := by
  obtain ⟨N, a, χ, hker⟩ :=
    (isScalarTrigPoly_iff_exists_sum (bochnerFejerKernel idx).1).mp
      (bochnerFejerKernel_isScalarTrigPoly idx)
  refine ⟨N, a, χ, hker, fun {Y} _ _ _ h ↦ ?_⟩
  have hker_sub : bochnerFejerKernel idx = ∑ k, a k • charScalarAP (χ k) := by
    ext γ
    simpa [charScalarAP_def] using congrArg (fun f : Γ →ᵇ ℂ ↦ f γ) hker
  have hconv : bochnerFejerPoly idx h =
      ∑ k, a k • charVecAP (χ k) (apFourierCoeff h (χ k)) := by
    rw [bochnerFejerPoly_def, hker_sub]
    have hsum_conv : ∀ s : Finset (Fin N),
        apMeanConv (∑ k ∈ s, a k • charScalarAP (χ k)) h =
        ∑ k ∈ s, a k • charVecAP (χ k) (apFourierCoeff h (χ k)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        simpa using apMeanConv_smul_left (0 : ℂ) 1 h
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, apMeanConv_add_left, apMeanConv_smul_left,
          apMeanConv_charScalarAP, ih, Finset.sum_insert hk]
    exact hsum_conv Finset.univ
  rw [hconv]
  ext γ; simp [charVecAP_def]

/-- Every Bochner–Fejér polynomial $\sigma_\lambda(h)$ is an $X$-valued trigonometric polynomial. -/
theorem bochnerFejerPoly_mem_vecTrigPoly (idx : BochnerFejerIndex Γ)
    (h : almostPeriodicSubmodule Γ X) :
    IsVecTrigPoly (bochnerFejerPoly idx h).1 := by
  obtain ⟨N, a, χ, -, hpoly⟩ := bochnerFejerPoly_eq_sum idx
  rw [hpoly h]
  refine sum_mem fun k _ ↦ ?_
  rw [← charTensor_smul]; exact charTensor_mem_vecTrigPoly (χ k) _

/-- Every Bochner–Fejér polynomial $\sigma_\lambda(h)$ lies in the $\mathbb{C}$-linear span of
$\{\chi \otimes \widehat{h}(\chi) \mid \chi \in \Lambda(h)\}$. -/
theorem bochnerFejerPoly_mem_span_fourierTerms (idx : BochnerFejerIndex Γ)
    (h : almostPeriodicSubmodule Γ X) :
    (bochnerFejerPoly idx h).1 ∈
      Submodule.span ℂ
        {f : Γ →ᵇ X | ∃ χ ∈ bohrFourierSpectrum h, f = charTensor χ (apFourierCoeff h χ)} := by
  obtain ⟨N, a, χ, -, hpoly⟩ := bochnerFejerPoly_eq_sum idx
  rw [hpoly h]
  refine sum_mem fun k _ ↦ ?_
  by_cases hmem : χ k ∈ bohrFourierSpectrum h
  · exact Submodule.smul_mem _ (a k) (Submodule.subset_span ⟨χ k, hmem, rfl⟩)
  · rw [mem_bohrFourierSpectrum_iff, not_not] at hmem
    rw [hmem, charTensor_zero, smul_zero]; exact zero_mem _

/-- Spectral containment: $\Lambda(\sigma_\lambda(h)) \subseteq \Lambda(h)$ for every
$\lambda \in L$ and $h \in \mathrm{AP}(\Gamma, X)$. -/
theorem bohrFourierSpectrum_bochnerFejerPoly_subset (idx : BochnerFejerIndex Γ)
    (h : almostPeriodicSubmodule Γ X) :
    bohrFourierSpectrum (bochnerFejerPoly idx h) ⊆ bohrFourierSpectrum h := by
  classical
  intro ψ hψ
  rw [mem_bohrFourierSpectrum_iff] at hψ ⊢
  obtain ⟨N, a, χ, -, hpoly⟩ := bochnerFejerPoly_eq_sum idx
  have hsub : bochnerFejerPoly idx h =
      ∑ k, a k • charVecAP (χ k) (apFourierCoeff h (χ k)) := by
    ext γ; simpa [charVecAP_def] using congrArg (fun f : Γ →ᵇ X ↦ f γ) (hpoly h)
  have hfour : apFourierCoeff (bochnerFejerPoly idx h) ψ =
      ∑ k, a k • (if χ k = ψ then apFourierCoeff h (χ k) else 0) := by
    rw [hsub]
    have hsum_four : ∀ s : Finset (Fin N),
        apFourierCoeff (∑ k ∈ s, a k • charVecAP (χ k) (apFourierCoeff h (χ k))) ψ =
        ∑ k ∈ s, a k • (if χ k = ψ then apFourierCoeff h (χ k) else 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, apFourierCoeff_add, apFourierCoeff_smul,
          apFourierCoeff_charVecAP, ih, Finset.sum_insert hk]
    exact hsum_four Finset.univ
  intro hzero; apply hψ; rw [hfour]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with hk
  · rw [hk, hzero, smul_zero]
  · exact smul_zero (a k)

/-- **Bochner–Fejér uniform approximation theorem**: for every $h \in \mathrm{AP}(\Gamma, X)$, the
net $\sigma_\lambda(h) = p_\lambda \ast h$ converges uniformly to $h$ along the directed set $L$. -/
theorem tendsto_bochnerFejerPoly (h : almostPeriodicSubmodule Γ X) :
    Tendsto (fun idx : BochnerFejerIndex Γ ↦ bochnerFejerPoly idx h) atTop (nhds h) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  let _ : MeasurableSpace (BohrCompactification Γ) := borel (BohrCompactification Γ)
  have _ : BorelSpace (BohrCompactification Γ) := ⟨rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let F : C(BohrCompactification Γ, X) := bohrVecLiftEquiv h
  obtain ⟨W, hW_open, h1W, hW⟩ := exists_open_nhds_one_norm_mul_sub_lt F (by positivity : 0 < ε / 3)
  let U : Set (BohrCompactification Γ) := Inv.inv ⁻¹' W
  set δ : ℝ := min ((ε / 3) / (2 * ‖F‖ + 1)) (1 / 2)
  let idx₀ : BochnerFejerIndex Γ :=
    ⟨U, hW_open.preimage continuous_inv, by change (1 : BohrCompactification Γ)⁻¹ ∈ W; simpa,
     δ, lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨idx₀, fun idx hidx ↦ ?_⟩
  rw [dist_eq_norm, ← (bohrVecLiftEquiv (Γ := Γ) (X := X)).norm_map, map_sub]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by linarith)).mpr fun x ↦ ?_)
    (show (2 / 3 : ℝ) * ε < ε by linarith)
  let P : C(BohrCompactification Γ, ℂ) := bohrLiftStarAlgEquiv (bochnerFejerKernel idx)
  have hP_real : ∀ z : BohrCompactification Γ, P z = ((P z).re : ℂ) := fun z ↦
    Complex.ext (Complex.ofReal_re _)
      ((bohrLift_bochnerFejerKernel_im_eq_zero idx z).trans (Complex.ofReal_im _).symm)
  have hP_int1 : ∫ y : BohrCompactification Γ, P (x * y⁻¹)
      ∂TauCeti.haarProb (BohrCompactification Γ) = 1 := by
    have hinv := integral_inv_eq_self (μ := TauCeti.haarProb (BohrCompactification Γ))
      (fun y : BohrCompactification Γ ↦ P (x * y))
    have hmul := integral_mul_left_eq_self (μ := TauCeti.haarProb (BohrCompactification Γ))
      (fun y : BohrCompactification Γ ↦ P y) x
    have hmean := apMean_bochnerFejerKernel idx
    rw [apMean_eq_integral_bohrLift] at hmean
    exact hinv.trans (hmul.trans hmean)
  have hi1 : Integrable (fun y : BohrCompactification Γ ↦ P (x * y⁻¹) • F y)
      (TauCeti.haarProb (BohrCompactification Γ)) :=
    integrable_bohr ⟨_, (P.continuous.comp (continuous_const.mul continuous_inv)).smul F.continuous⟩
  have hi2 : Integrable (fun y : BohrCompactification Γ ↦ P (x * y⁻¹) • F x)
      (TauCeti.haarProb (BohrCompactification Γ)) :=
    integrable_bohr ⟨_, (P.continuous.comp (continuous_const.mul continuous_inv)).smul
      continuous_const⟩
  have hFx_eq : F x = ∫ y : BohrCompactification Γ, P (x * y⁻¹) • F x
      ∂TauCeti.haarProb (BohrCompactification Γ) := by
    rw [integral_smul_const, hP_int1, one_smul]
  change ‖bohrVecLiftEquiv (bochnerFejerPoly idx h) x - F x‖ ≤ (2 / 3 : ℝ) * ε
  rw [bochnerFejerPoly_def, bohrVecLiftEquiv_apMeanConv_apply]
  change ‖(∫ y : BohrCompactification Γ, P (x * y⁻¹) • F y
    ∂TauCeti.haarProb (BohrCompactification Γ)) - F x‖ ≤ (2 / 3 : ℝ) * ε
  conv_lhs => rw [hFx_eq, ← integral_sub hi1 hi2]
  have hpt_bound : ∀ y : BohrCompactification Γ,
      ‖P (x * y⁻¹) • F y - P (x * y⁻¹) • F x‖ ≤
        (P (x * y⁻¹)).re * (ε / 3) + ε / 3 := fun y ↦ by
    rw [← smul_sub, norm_smul, hP_real (x * y⁻¹), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (bohrLift_bochnerFejerKernel_re_nonneg idx _)]
    change (P (x * y⁻¹)).re * ‖F y - F x‖ ≤ (P (x * y⁻¹)).re * (ε / 3) + ε / 3
    by_cases hyU : x * y⁻¹ ∈ U
    · have hyx : y = (x * y⁻¹)⁻¹ * x := by group
      have hdiff_lt : ‖F y - F x‖ < ε / 3 := by rw [hyx]; exact hW _ hyU x
      have hmul_le := mul_le_mul_of_nonneg_left hdiff_lt.le
        (bohrLift_bochnerFejerKernel_re_nonneg idx (x * y⁻¹))
      change (P (x * y⁻¹)).re * ‖F y - F x‖ ≤ (P (x * y⁻¹)).re * (ε / 3) at hmul_le
      linarith
    · have hP_lt : (P (x * y⁻¹)).re < idx.eps := by
        have hn := norm_bohrLift_bochnerFejerKernel_lt_of_not_mem idx
          (fun hmem ↦ hyU (hidx.1 hmem))
        change ‖P (x * y⁻¹)‖ < idx.eps at hn
        rwa [hP_real (x * y⁻¹), Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (bohrLift_bochnerFejerKernel_re_nonneg idx _)] at hn
      have hdiff_2F : ‖F y - F x‖ ≤ 2 * ‖F‖ + 1 := by
        linarith [ContinuousMap.norm_coe_le_norm F y, ContinuousMap.norm_coe_le_norm F x,
          norm_sub_le (F y) (F x)]
      have heps_le : idx.eps ≤ (ε / 3) / (2 * ‖F‖ + 1) := hidx.2.trans (min_le_left _ _)
      have hprod_le : (P (x * y⁻¹)).re * ‖F y - F x‖ ≤ ε / 3 :=
        calc (P (x * y⁻¹)).re * ‖F y - F x‖
            ≤ ((ε / 3) / (2 * ‖F‖ + 1)) * (2 * ‖F‖ + 1) :=
              mul_le_mul (hP_lt.le.trans heps_le) hdiff_2F (norm_nonneg _) (by positivity)
          _ = ε / 3 := div_mul_cancel₀ _ (by positivity)
      have hnonneg : 0 ≤ (P (x * y⁻¹)).re * (ε / 3) :=
        mul_nonneg (bohrLift_bochnerFejerKernel_re_nonneg idx (x * y⁻¹)) (by positivity)
      change 0 ≤ (P (x * y⁻¹)).re * (ε / 3) at hnonneg
      linarith
  have hi_re1 : Integrable (fun y : BohrCompactification Γ ↦ (P (x * y⁻¹)).re * (ε / 3))
      (TauCeti.haarProb (BohrCompactification Γ)) :=
    integrable_bohr ⟨_, (Complex.continuous_re.comp
      (P.continuous.comp (continuous_const.mul continuous_inv))).mul continuous_const⟩
  have hint_re1 : ∫ y : BohrCompactification Γ, (P (x * y⁻¹)).re
      ∂TauCeti.haarProb (BohrCompactification Γ) = 1 := by
    have hre := (Complex.reCLM.integral_comp_comm
      (integrable_bohr
        ⟨fun y : BohrCompactification Γ ↦ P (x * y⁻¹),
          P.continuous.comp (continuous_const.mul continuous_inv)⟩)).symm
    change (∫ y : BohrCompactification Γ, P (x * y⁻¹)
      ∂TauCeti.haarProb (BohrCompactification Γ)).re =
      ∫ y : BohrCompactification Γ, (P (x * y⁻¹)).re
      ∂TauCeti.haarProb (BohrCompactification Γ) at hre
    rw [← hre, hP_int1, Complex.one_re]
  have hconst_int : ∫ _ : BohrCompactification Γ, (ε / 3 : ℝ)
      ∂TauCeti.haarProb (BohrCompactification Γ) = ε / 3 := by simp
  calc ‖∫ y : BohrCompactification Γ, (P (x * y⁻¹) • F y - P (x * y⁻¹) • F x)
        ∂TauCeti.haarProb (BohrCompactification Γ)‖
      ≤ ∫ y : BohrCompactification Γ, ‖P (x * y⁻¹) • F y - P (x * y⁻¹) • F x‖
        ∂TauCeti.haarProb (BohrCompactification Γ) := norm_integral_le_integral_norm _
    _ ≤ ∫ y : BohrCompactification Γ, ((P (x * y⁻¹)).re * (ε / 3) + ε / 3)
        ∂TauCeti.haarProb (BohrCompactification Γ) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hi_re1.add (integrable_const _)) (Eventually.of_forall hpt_bound)
    _ = (2 / 3 : ℝ) * ε := by
        rw [integral_add hi_re1 (integrable_const _), integral_mul_const, hint_re1, hconst_int]
        ring

/-- Every $h \in \mathrm{AP}(\Gamma, X)$ belongs to the norm closure of the $\mathbb{C}$-linear
span of $\{\chi \otimes \widehat{h}(\chi) \mid \chi \in \Lambda(h)\}$ in $\ell^\infty(\Gamma,
X)$. -/
theorem mem_closure_span_fourierTerms (h : almostPeriodicSubmodule Γ X) :
    h.1 ∈ closure
      (Submodule.span ℂ
        {f : Γ →ᵇ X | ∃ χ ∈ bohrFourierSpectrum h, f = charTensor χ (apFourierCoeff h χ)} :
        Set (Γ →ᵇ X)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨idx, hidx⟩ := Metric.tendsto_atTop.mp (tendsto_bochnerFejerPoly h) ε hε
  refine ⟨(bochnerFejerPoly idx h).1, bochnerFejerPoly_mem_span_fourierTerms idx h, ?_⟩
  rw [dist_comm]; exact hidx idx le_rfl

/-- **Bohr–Fourier uniqueness**: if $\Lambda(h) = \emptyset$, then $h = 0$. -/
theorem eq_zero_of_bohrFourierSpectrum_empty {h : almostPeriodicSubmodule Γ X}
    (hempty : bohrFourierSpectrum h = ∅) : h = 0 := by
  have hzero_net : (fun idx : BochnerFejerIndex Γ ↦ bochnerFejerPoly idx h) = fun _ ↦ 0 := by
    ext idx γ
    have hmem := bochnerFejerPoly_mem_span_fourierTerms idx h
    rw [hempty] at hmem
    have hset0 : {f : Γ →ᵇ X | ∃ χ ∈ (∅ : Set (PontryaginDual (Multiplicative Γ))),
        f = charTensor χ (apFourierCoeff h χ)} = ∅ := by ext f; simp
    rw [hset0, Submodule.span_empty, Submodule.mem_bot] at hmem
    rw [hmem]; rfl
  have htend := tendsto_bochnerFejerPoly h
  rw [hzero_net] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Two $X$-valued almost periodic functions with identical Bohr–Fourier coefficients at every
character $\chi \in \widehat{\Gamma}$ are equal. -/
theorem eq_of_forall_apFourierCoeff_eq {h₁ h₂ : almostPeriodicSubmodule Γ X}
    (heq : ∀ χ : PontryaginDual (Multiplicative Γ), apFourierCoeff h₁ χ = apFourierCoeff h₂ χ) :
    h₁ = h₂ := by
  refine sub_eq_zero.mp (eq_zero_of_bohrFourierSpectrum_empty ?_)
  ext χ; simp [heq χ]

/-- Finite-spectrum Fourier inversion: if $\Lambda(h) \subseteq S$ for a finite set $S \subseteq
\widehat{\Gamma}$, then $h = \sum_{\chi \in S} \chi \otimes \widehat{h}(\chi)$. -/
theorem sum_charTensor_of_bohrFourierSpectrum_subset {h : almostPeriodicSubmodule Γ X}
    {S : Finset (PontryaginDual (Multiplicative Γ))}
    (hS : bohrFourierSpectrum h ⊆ (S : Set (PontryaginDual (Multiplicative Γ)))) :
    h.1 = ∑ χ ∈ S, charTensor χ (apFourierCoeff h χ) := by
  classical
  let hSum : almostPeriodicSubmodule Γ X :=
    ∑ χ ∈ S, charVecAP χ (apFourierCoeff h χ)
  suffices hh : h = hSum by
    conv_lhs => rw [hh]
    ext γ; simp [hSum, charVecAP_def]
  refine eq_of_forall_apFourierCoeff_eq fun ψ ↦ ?_
  have hfour_sum : ∀ T : Finset (PontryaginDual (Multiplicative Γ)),
      apFourierCoeff (∑ χ ∈ T, charVecAP χ (apFourierCoeff h χ)) ψ =
      ∑ χ ∈ T, if χ = ψ then apFourierCoeff h χ else 0 := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp
    | insert χ T hχ ih =>
      rw [Finset.sum_insert hχ, apFourierCoeff_add, apFourierCoeff_charVecAP, ih,
        Finset.sum_insert hχ]
  dsimp [hSum]; rw [hfour_sum S]
  by_cases hψS : ψ ∈ S
  · simp [hψS]
  · rw [Finset.sum_eq_zero fun χ hχ ↦
      ite_eq_right_iff.mpr fun (heq : χ = ψ) ↦ False.elim (hψS (heq.symm ▸ hχ))]
    by_contra hne; exact hψS (hS hne)

end BochnerFejer

end Papers.arxiv_2503_22457
