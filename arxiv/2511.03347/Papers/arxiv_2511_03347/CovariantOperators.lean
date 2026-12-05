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

public import Papers.arxiv_2511_03347.RiemannianMetric
public import Papers.arxiv_2511_03347.SymmetricFlux
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric

/-!
# Covariant Operators, Row Divergence, and Laplace–Beltrami Generator

Formalization of Sections 2.2, 2.4, and Section 3 (Steps 1–3) of Ayala, Dirr, Pavliotis, and
Zimmer (`arXiv:2511.03347v1`) under standard Lean axioms:

1. **Coordinate covariant derivatives** (`prop.cov-deriv`): `christoffelCoord`, `covDerivScalar`,
   `covDerivVec`, `covDerivTwoZero`, `tensorCovDivTwoZero` ($(\nabla \cdot_{\mathrm{ten}} M)^i =
   0$), and `covHessian`.
2. **Row covariant divergence** (`def: cov div`, `prop:row-div-compat`, `eq.cov.div.contract`):
   `rowCovDiv`, `rowCovDiv_sub_mulVec_transpose_eq_noiseDriftCorrection`, and
   `rowCovDiv_diffusionMatrix_eq_neg_sum_christoffel`.
3. **Laplace–Beltrami and Langevin/Gibbs generators** (`eq: def DeltaM`, `eq: inf_gen_geo`,
   `eq:L_G_coord`): `laplaceBeltramiCoord`,
   `laplaceBeltrami_withMetric_eq_laplaceBeltramiCoord`, coordinate and Hessian expansions,
   `langevinCorrectedDrift`, `gibbsGenerator`, and `isReversibleFor_gibbsGenerator`.

## Main declarations

* `Papers.arxiv_2511_03347.christoffelCoord`, `Papers.arxiv_2511_03347.covDerivScalar`,
  `Papers.arxiv_2511_03347.covDerivVec`, `Papers.arxiv_2511_03347.covDerivTwoZero`,
  `Papers.arxiv_2511_03347.tensorCovDivTwoZero`, `Papers.arxiv_2511_03347.covHessian`
* `Papers.arxiv_2511_03347.rowCovDiv`,
  `Papers.arxiv_2511_03347.rowCovDiv_sub_mulVec_transpose_eq_noiseDriftCorrection`,
  `Papers.arxiv_2511_03347.rowCovDiv_diffusionMatrix_eq_neg_sum_christoffel`
* `Papers.arxiv_2511_03347.laplaceBeltramiCoord`,
  `Papers.arxiv_2511_03347.laplaceBeltrami_withMetric_eq_laplaceBeltramiCoord`,
  `Papers.arxiv_2511_03347.langevinCorrectedDrift`,
  `Papers.arxiv_2511_03347.langevinLambdaGenerator_eq_laplaceBeltrami_add`,
  `Papers.arxiv_2511_03347.gibbsGenerator`,
  `Papers.arxiv_2511_03347.isReversibleFor_gibbsGenerator`

## Source correspondence

Corresponds to `main.tex`: Section 2.2 (`main.tex:318-338`),
Section 2.4 (`main.tex:410-520`), and Section 3 Steps 1–3 (`main.tex:551-607`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03347

open Bundle Filter MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold Matrix

/-! ### Private analytic and algebraic helpers -/

private lemma coordPartial_mul_at {d : ℕ} (i : Fin d) {F G : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    coordPartial i (fun y ↦ F y * G y) x = coordPartial i F x * G x + F x * coordPartial i G x := by
  simpa [coordPartial_apply, vecFieldAct_apply] using
    vecFieldAct_mul (fun _ ↦ Pi.single i (1 : ℝ)) hF hG

private lemma coordPartial_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι) (i : Fin d)
    {F : ι → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    coordPartial i (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, coordPartial i (F k) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [coordPartial_const]
  | @insert a s ha ih =>
    have hadd := vecFieldAct_add_of_lineDifferentiableAt (fun _ : Fin d → ℝ ↦ Pi.single i (1 : ℝ))
      (hF a (Finset.mem_insert_self a s)).lineDifferentiableAt
      (DifferentiableAt.fun_sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)).lineDifferentiableAt
    simp only [Finset.sum_insert ha, vecFieldAct_apply, ← coordPartial_apply] at hadd ⊢
    rw [hadd, ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]

private lemma isSymm_diffusionMatrix_entry {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) (i j : Fin d) :
    diffusionMatrix σ x i j = diffusionMatrix σ x j i := by
  simpa [Matrix.transpose_apply] using congrFun (congrFun (diffusionMatrix_isSymm σ x).eq j) i

private lemma differentiableAt_diffusionMatrix_entry {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x) (i j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ diffusionMatrix σ y i j) x := by
  simp_rw [diffusionMatrix_entry]
  exact DifferentiableAt.fun_sum fun ℓ _ ↦ (hσ i ℓ).mul (hσ j ℓ)

private lemma contDiff_diffusionMatrix_entry {d m : ℕ} {n : ℕ∞ω}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), ContDiff ℝ n (fun y ↦ σ y i ℓ)) (i j : Fin d) :
    ContDiff ℝ n (fun y ↦ diffusionMatrix σ y i j) := by
  simp_rw [diffusionMatrix_entry]
  exact ContDiff.sum fun ℓ _ ↦ (hσ i ℓ).mul (hσ j ℓ)

private lemma coordPartial_eventuallyEq_fderiv {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (j : Fin d) :
    coordPartial j f =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y (Pi.single j 1) :=
  ((hf.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by simp)).mono
    fun _ hy ↦ by rw [coordPartial_apply, hy.lineDeriv_eq_fderiv]

private lemma differentiableAt_coordPartial_of_contDiffAt_two {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hf : ContDiffAt ℝ 2 f x) (j : Fin d) :
    DifferentiableAt ℝ (coordPartial j f) x :=
  (((hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (Pi.single j (1 : ℝ)))).congr_of_eventuallyEq
    (coordPartial_eventuallyEq_fderiv hf j)

private lemma coordPartial_coordPartial_eq_snd_fderiv {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    coordPartial i (coordPartial j f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  rw [coordPartial_apply,
    (differentiableAt_coordPartial_of_contDiffAt_two hf j).lineDeriv_eq_fderiv,
    (coordPartial_eventuallyEq_fderiv hf j).fderiv_eq, fderiv_clm_apply_const_apply hfd]

/-! ### Christoffel coordinates and coordinate covariant derivatives -/

/-- Christoffel symbol of the second kind $\Gamma^k_{ij}(x)$ associated with `invMetricBilin σ`.
-/
noncomputable def christoffelCoord {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) (i j k : Fin d) : ℝ :=
  christoffelSecondKind (invMetricBilin σ) x (Pi.single i 1) (Pi.single j 1) k

/-- Definitional equality for `christoffelCoord`. -/
theorem christoffelCoord_def {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    christoffelCoord σ = fun x i j k ↦
      christoffelSecondKind (invMetricBilin σ) x (Pi.single i 1) (Pi.single j 1) k := by rfl

/-- Pointwise evaluation of `christoffelCoord`. -/
@[simp, grind =] theorem christoffelCoord_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) (i j k : Fin d) :
    christoffelCoord σ x i j k =
      christoffelSecondKind (invMetricBilin σ) x (Pi.single i 1) (Pi.single j 1) k := by rfl

/-- Lower-index symmetry (torsion-freeness) $\Gamma^k_{ij}(x) = \Gamma^k_{ji}(x)$. -/
theorem christoffelCoord_comm {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) (i j k : Fin d) :
    christoffelCoord σ x i j k = christoffelCoord σ x j i k := by
  simp only [christoffelCoord_apply]; rw [christoffelSecondKind_invMetricBilin_comm]

/-- Coordinate formula $\Gamma^k_{ij}(x) = \frac{1}{2}\sum_\ell M^{k\ell}(\partial_i g_{j\ell}
+ \partial_j g_{i\ell} - \partial_\ell g_{ij})$. -/
theorem christoffelCoord_eq_coord {d m : ℕ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {x : Fin d → ℝ} (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) (i j k : Fin d) :
    christoffelCoord σ x i j k = (1 / 2 : ℝ) * ∑ l : Fin d, diffusionMatrix σ x k l *
      (coordPartial i (fun y ↦ invMetricMatrix σ y j l) x +
        coordPartial j (fun y ↦ invMetricMatrix σ y i l) x -
        coordPartial l (fun y ↦ invMetricMatrix σ y i j) x) :=
  christoffelSecondKind_invMetricBilin_coord hσ hpos i j k

/-- All Christoffel symbols vanish identically for any constant volatility matrix $C$. -/
theorem christoffelCoord_const_vol {d m : ℕ} (C : Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) (i j k : Fin d) :
    christoffelCoord (fun _ : Fin d → ℝ ↦ C) x i j k = 0 := by
  have hconst : invMetricBilin (fun _ : Fin d → ℝ ↦ C) =
      fun _ ↦ invMetricBilin (fun _ : Fin d → ℝ ↦ C) 0 := by
    ext y v w; simp [invMetricBilin_apply, invMetricMatrix_apply, diffusionMatrix_apply]
  rw [christoffelCoord_apply, christoffelSecondKind_def, hconst, fderiv_const_apply]
  simp [christoffelSecondKindOfJet_apply]

/-- Contracted Christoffel trace identity (log-determinant form):
$\sum_i \Gamma^i_{ij}(x) = \frac{1}{2}\partial_j \log \omega_M(x)$. -/
theorem christoffelCoord_trace_eq_half_coordPartial_log_omegaM {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) (j : Fin d) :
    ∑ i : Fin d, christoffelCoord σ x i j i =
      (1 / 2 : ℝ) * coordPartial j (fun y ↦ Real.log (omegaM σ y)) x :=
  christoffelSecondKind_invMetricBilin_trace_eq_half_coordPartial_log_omegaM hσ hpos j

/-- Contracted Christoffel trace identity (volume-density form):
$\sum_i \Gamma^i_{ij}(x) = (\sqrt{\omega_M(x)})^{-1}\,\partial_j(\sqrt{\omega_M(x)})$. -/
theorem christoffelCoord_trace_eq_inv_sqrt_mul_coordPartial {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) (j : Fin d) :
    ∑ i : Fin d, christoffelCoord σ x i j i =
      (riemannianVolDensity σ x)⁻¹ * coordPartial j (riemannianVolDensity σ) x :=
  christoffelSecondKind_invMetricBilin_trace_eq_inv_sqrt_mul_coordPartial hσ hpos j

/-- Coordinate covariant derivative of a scalar function: $\nabla_k f(x) := \partial_k f(x)$. -/
noncomputable def covDerivScalar {d : ℕ} (k : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  coordPartial k f x

/-- Definitional equality for `covDerivScalar`. -/
theorem covDerivScalar_def {d : ℕ} (k : Fin d) (f : (Fin d → ℝ) → ℝ) :
    covDerivScalar k f = fun x ↦ coordPartial k f x := by rfl

/-- Pointwise evaluation of `covDerivScalar`. -/
@[simp, grind =] theorem covDerivScalar_apply {d : ℕ} (k : Fin d) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : covDerivScalar k f x = coordPartial k f x := by rfl

/-- `covDerivScalar` agrees with the $k$-th entry of `euclidGrad`. -/
theorem covDerivScalar_eq_euclidGrad {d : ℕ} (k : Fin d) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : covDerivScalar k f x = euclidGrad f x k := by
  rw [covDerivScalar_apply, euclidGrad_apply]

/-- Coordinate covariant derivative of a $(1,0)$-vector field (`eq.cov-tens10`):
$(\nabla_k X)^j(x) := \partial_k X^j(x) + \sum_{\ell=1}^d \Gamma^j_{k\ell}(x)\,X^\ell(x)$. -/
noncomputable def covDerivVec {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (k : Fin d) (X : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (j : Fin d) : ℝ :=
  coordPartial k (fun y ↦ X y j) x + ∑ l : Fin d, christoffelCoord σ x k l j * X x l

/-- Definitional equality for `covDerivVec`. -/
theorem covDerivVec_def {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (k : Fin d) (X : (Fin d → ℝ) → Fin d → ℝ) : covDerivVec σ k X = fun x j ↦
      coordPartial k (fun y ↦ X y j) x + ∑ l : Fin d, christoffelCoord σ x k l j * X x l := by rfl

/-- Pointwise evaluation of `covDerivVec`. -/
@[simp, grind =] theorem covDerivVec_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (k : Fin d) (X : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) (j : Fin d) : covDerivVec σ k X x j =
      coordPartial k (fun y ↦ X y j) x + ∑ l : Fin d, christoffelCoord σ x k l j * X x l := by rfl

/-- For constant volatility, `covDerivVec` reduces to coordinate partial differentiation. -/
theorem covDerivVec_const_vol {d m : ℕ} (C : Matrix (Fin d) (Fin m) ℝ)
    (k : Fin d) (X : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (j : Fin d) :
    covDerivVec (fun _ : Fin d → ℝ ↦ C) k X x j = coordPartial k (fun y ↦ X y j) x := by
  simp only [covDerivVec_apply, christoffelCoord_const_vol, zero_mul, Finset.sum_const_zero,
    add_zero]

private lemma coord_expand_fderiv_add_christoffel {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) {W : (Fin d → ℝ) → Fin d → ℝ}
    {x : Fin d → ℝ} (hW : DifferentiableAt ℝ W x) (k j : Fin d) :
    (fderiv ℝ W x (Pi.single k 1) +
        christoffelSecondKind (invMetricBilin σ) x (Pi.single k 1) (W x)) j =
      coordPartial k (fun y ↦ W y j) x + ∑ l : Fin d, christoffelCoord σ x k l j * W x l := by
  have h1 : fderiv ℝ W x (Pi.single k 1) j = coordPartial k (fun y ↦ W y j) x := by
    have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ)
      j).hasFDerivAt.comp x hW.hasFDerivAt).fderiv
    rw [coordPartial_apply, ((differentiableAt_pi.mp hW) j).lineDeriv_eq_fderiv]
    exact congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k 1)) hproj.symm
  have h2 : (christoffelSecondKind (invMetricBilin σ) x (Pi.single k 1) (W x)) j =
      ∑ l : Fin d, christoffelCoord σ x k l j * W x l := by
    conv_lhs => rw [← (Pi.basisFun ℝ (Fin d)).sum_repr (W x)]
    simp only [map_sum, Pi.basisFun_repr, Pi.basisFun_apply, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, christoffelCoord_apply]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  simp only [Pi.add_apply, h1, h2]

/-- Pairing of `covDerivVec` with `CovariantDerivative.leviCivitaConnection` on
`TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)`. -/
theorem covDerivVec_eq_leviCivitaConnection_withMetric {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ σ x i j))
    (hell : IsUniformlyElliptic σ) {X : (Fin d → ℝ) → Fin d → ℝ}
    {x : TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)}
    (hX : DifferentiableAt ℝ X x.ofWithMetric) (k j : Fin d) :
    (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin d → ℝ)
          (TauCeti.WithMetric (diffusionRiemannianMetric hσ hell))
          (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) y).symm (X y.ofWithMetric)) x
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm (Pi.single k 1)))) j =
      covDerivVec σ k X x.ofWithMetric j := by
  let g := diffusionRiemannianMetric hσ hell
  let V : Π y : TauCeti.WithMetric g, TangentSpace 𝓘(ℝ, Fin d → ℝ) y :=
    fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) y).symm (X y.ofWithMetric)
  have hV_diff : DifferentiableAt ℝ
      (fun y : Fin d → ℝ ↦ V (TauCeti.WithMetric.toWithMetric g y)) x.ofWithMetric := by
    change DifferentiableAt ℝ X x.ofWithMetric
    exact hX
  have hconn := leviCivitaConnection_withMetric_eq_fderiv_add_christoffelSecondKind
    hσ hell (V := V) (x := x) hV_diff (Pi.single k 1)
  change (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin d → ℝ) (TauCeti.WithMetric g) V x
      ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm (Pi.single k 1)))) j = _
  rw [hconn, show tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x (V x) = X x.ofWithMetric from rfl]
  change (fderiv ℝ X x.ofWithMetric (Pi.single k 1) +
    christoffelSecondKind (invMetricBilin σ) x.ofWithMetric (Pi.single k 1)
      (X x.ofWithMetric)) j = covDerivVec σ k X x.ofWithMetric j
  simpa only [covDerivVec_apply] using coord_expand_fderiv_add_christoffel σ hX k j

/-- Coordinate covariant derivative of a $(2,0)$-tensor field (`eq.cov-tens20`):
$(\nabla_k A)^{ij}(x) := \partial_k A^{ij}(x) + \sum_\ell \Gamma^i_{k\ell}(x)\,A^{\ell j}(x)
+ \sum_\ell \Gamma^j_{k\ell}(x)\,A^{i\ell}(x)$. -/
noncomputable def covDerivTwoZero {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (k : Fin d) (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (i j : Fin d) : ℝ :=
  coordPartial k (fun y ↦ A y i j) x +
    ∑ l : Fin d, christoffelCoord σ x k l i * A x l j +
    ∑ l : Fin d, christoffelCoord σ x k l j * A x i l

/-- Definitional equality for `covDerivTwoZero`. -/
theorem covDerivTwoZero_def {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (k : Fin d) (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    covDerivTwoZero σ k A = fun x i j ↦ coordPartial k (fun y ↦ A y i j) x +
      ∑ l : Fin d, christoffelCoord σ x k l i * A x l j +
      ∑ l : Fin d, christoffelCoord σ x k l j * A x i l := by rfl

/-- Pointwise evaluation of `covDerivTwoZero`. -/
@[simp, grind =] theorem covDerivTwoZero_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (k : Fin d)
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (i j : Fin d) :
    covDerivTwoZero σ k A x i j = coordPartial k (fun y ↦ A y i j) x +
      ∑ l : Fin d, christoffelCoord σ x k l i * A x l j +
      ∑ l : Fin d, christoffelCoord σ x k l j * A x i l := by rfl

/-- For constant volatility, `covDerivTwoZero` reduces to entrywise coordinate partial
differentiation. -/
theorem covDerivTwoZero_const_vol {d m : ℕ} (C : Matrix (Fin d) (Fin m) ℝ) (k : Fin d)
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (i j : Fin d) :
    covDerivTwoZero (fun _ : Fin d → ℝ ↦ C) k A x i j = coordPartial k (fun y ↦ A y i j) x := by
  simp only [covDerivTwoZero_apply, christoffelCoord_const_vol, zero_mul, Finset.sum_const_zero,
    add_zero]

/-- Inverse metric compatibility (`eq: inv metric comp`): $\nabla_k M^{ij}(x) = 0$. -/
theorem covDerivTwoZero_diffusionMatrix_eq_zero {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) (k i j : Fin d) :
    covDerivTwoZero σ k (diffusionMatrix σ) x i j = 0 :=
  coordPartial_diffusionMatrix_add_christoffel hσ hpos k i j

/-- Standard $(2,0)$-tensor covariant divergence (`eq:def.covdiv.marsden`):
$(\nabla \cdot_{\mathrm{ten}} A)^i(x) := \sum_{k=1}^d (\nabla_k A)^{ik}(x)$. -/
noncomputable def tensorCovDivTwoZero {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ k : Fin d, covDerivTwoZero σ k A x i k

/-- Definitional equality for `tensorCovDivTwoZero`. -/
theorem tensorCovDivTwoZero_def {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    tensorCovDivTwoZero σ A = fun x i ↦ ∑ k : Fin d, covDerivTwoZero σ k A x i k := by rfl

/-- Pointwise evaluation of `tensorCovDivTwoZero`. -/
@[simp, grind =] theorem tensorCovDivTwoZero_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) :
    tensorCovDivTwoZero σ A x i = ∑ k : Fin d, covDerivTwoZero σ k A x i k := by rfl

/-- The standard $(2,0)$ covariant divergence of $M = \sigma\sigma^\top$ vanishes identically. -/
theorem tensorCovDivTwoZero_diffusionMatrix_eq_zero {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) (i : Fin d) :
    tensorCovDivTwoZero σ (diffusionMatrix σ) x i = 0 := by
  rw [tensorCovDivTwoZero_apply]
  exact Finset.sum_eq_zero fun k _ ↦ covDerivTwoZero_diffusionMatrix_eq_zero hσ hpos k i k

/-- Coordinate Riemannian Hessian $(\nabla_i \nabla_j f)(x) := \partial_i \partial_j f(x) -
\sum_{k=1}^d \Gamma^k_{ij}(x)\,\partial_k f(x)$. -/
noncomputable def covHessian {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i j : Fin d) : ℝ :=
  coordPartial i (coordPartial j f) x -
    ∑ k : Fin d, christoffelCoord σ x i j k * coordPartial k f x

/-- Definitional equality for `covHessian`. -/
theorem covHessian_def {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (f : (Fin d → ℝ) → ℝ) : covHessian σ f = fun x i j ↦ coordPartial i (coordPartial j f) x -
      ∑ k : Fin d, christoffelCoord σ x i j k * coordPartial k f x := by rfl

/-- Pointwise evaluation of `covHessian`. -/
@[simp, grind =] theorem covHessian_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (i j : Fin d) : covHessian σ f x i j =
      coordPartial i (coordPartial j f) x -
        ∑ k : Fin d, christoffelCoord σ x i j k * coordPartial k f x := by rfl

/-- Pairing of `covHessian` with `TauCeti.Manifold.hessian` on
`TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)`. -/
theorem covHessian_eq_hessian_withMetric {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ σ x i j))
    (hell : IsUniformlyElliptic σ) {f : (Fin d → ℝ) → ℝ}
    {x : TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)}
    (hf : ContDiffAt ℝ 2 f x.ofWithMetric) (i j : Fin d) :
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℝ) 1 (Fin d → ℝ)
        (fun y : TauCeti.WithMetric (diffusionRiemannianMetric hσ hell) ↦
          TangentSpace 𝓘(ℝ, Fin d → ℝ) y) :=
      IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
    hessian 𝓘(ℝ, Fin d → ℝ) (f ∘ TauCeti.WithMetric.ofWithMetric) x
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm (Pi.single i 1))
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm (Pi.single j 1)) =
      covHessian σ f x.ofWithMetric i j := by
  intro _
  let g := diffusionRiemannianMetric hσ hell
  let _ : RiemannianBundle (fun y : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) y) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun y : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℝ) 1 (Fin d → ℝ)
      (fun y : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) y) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcomp := TauCeti.WithMetric.hessian_comp_ofWithMetric (g := g)
    (WithTop.coe_le_coe.mpr le_top) (u := f) (x := x.ofWithMetric)
    hf.contMDiffAt
    ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x.ofWithMetric).symm (Pi.single i 1))
    ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x.ofWithMetric).symm (Pi.single j 1))
  have hhess := hessian_model_space_eq_fderiv_sub_christoffelSecondKind
    (F := Fin d → ℝ) (g := invMetricBilin σ)
    (fun y v w ↦ by
      rw [Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle, diffusionRiemannianMetric_inner]
      rfl)
    hf (Pi.single i 1) (Pi.single j 1)
  have h2 : fderiv ℝ f x.ofWithMetric (christoffelSecondKind (invMetricBilin σ) x.ofWithMetric
      (Pi.single i 1) (Pi.single j 1)) =
      ∑ k : Fin d, christoffelCoord σ x.ofWithMetric i j k * coordPartial k f x.ofWithMetric := by
    have hdf : DifferentiableAt ℝ f x.ofWithMetric := hf.differentiableAt (by simp)
    conv_lhs => rw [← (Pi.basisFun ℝ (Fin d)).sum_repr
      (christoffelSecondKind (invMetricBilin σ) x.ofWithMetric (Pi.single i 1) (Pi.single j 1))]
    simp only [map_sum, Pi.basisFun_repr, Pi.basisFun_apply, map_smul, smul_eq_mul,
      christoffelCoord_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← hdf.lineDeriv_eq_fderiv, ← coordPartial_apply]
  have hcast : hessian 𝓘(ℝ, Fin d → ℝ) (f ∘ TauCeti.WithMetric.ofWithMetric) x
      ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm (Pi.single i 1))
      ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm (Pi.single j 1)) =
      hessian 𝓘(ℝ, Fin d → ℝ) (f ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric g x.ofWithMetric)
        (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (TauCeti.WithMetric.toWithMetric g) x.ofWithMetric
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x.ofWithMetric).symm (Pi.single i 1)))
        (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (TauCeti.WithMetric.toWithMetric g) x.ofWithMetric
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x.ofWithMetric).symm (Pi.single j 1))) := by
    congr 1 <;> rw [TauCeti.WithMetric.mfderiv_toWithMetric_apply] <;> rfl
  rw [hcast]
  convert hcomp.trans (hhess.trans _) using 1
  rw [(coordPartial_coordPartial_eq_snd_fderiv hf i j).symm, h2, covHessian_apply]

/-! ### Row covariant divergence and Christoffel cancellation -/

/-- Row covariant divergence of a matrix field (`eq: def cov div`):
$(\nabla^c \cdot A)_j(x) := (\nabla \cdot A)_j(x) +
\sum_{k=1}^d \bigl(\sum_{i=1}^d \Gamma^i_{ik}(x)\bigr)\,A^{jk}(x)$. -/
noncomputable def rowCovDiv {d m : ℕ} {r : Type*}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (A : (Fin d → ℝ) → Matrix r (Fin d) ℝ) (x : Fin d → ℝ) (j : r) : ℝ :=
  euclideanRowDiv A x j + ∑ k : Fin d, (∑ i : Fin d, christoffelCoord σ x i k i) * A x j k

/-- Definitional equality for `rowCovDiv`. -/
theorem rowCovDiv_def {d m : ℕ} {r : Type*}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (A : (Fin d → ℝ) → Matrix r (Fin d) ℝ) :
    rowCovDiv σ A = fun x j ↦ euclideanRowDiv A x j +
      ∑ k : Fin d, (∑ i : Fin d, christoffelCoord σ x i k i) * A x j k := by rfl

/-- Pointwise evaluation of `rowCovDiv`. -/
@[simp, grind =] theorem rowCovDiv_apply {d m : ℕ} {r : Type*}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (A : (Fin d → ℝ) → Matrix r (Fin d) ℝ) (x : Fin d → ℝ) (j : r) :
    rowCovDiv σ A x j = euclideanRowDiv A x j +
      ∑ k : Fin d, (∑ i : Fin d, christoffelCoord σ x i k i) * A x j k := by rfl

/-- `rowCovDiv` agrees with the covariant divergence $\sum_i (\nabla_i A^{j\cdot})^i$. -/
theorem rowCovDiv_eq_sum_covDerivVec {d m : ℕ} {r : Type*}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (A : (Fin d → ℝ) → Matrix r (Fin d) ℝ) (x : Fin d → ℝ) (j : r) :
    ∑ i : Fin d, covDerivVec σ i (fun y l ↦ A y j l) x i = rowCovDiv σ A x j := by
  simp only [covDerivVec_apply, Finset.sum_add_distrib, rowCovDiv_apply, euclideanRowDiv_apply]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul ..).symm

/-- For constant volatility, `rowCovDiv` reduces to the Euclidean row-wise divergence. -/
theorem rowCovDiv_const_vol {d m : ℕ} {r : Type*} (C : Matrix (Fin d) (Fin m) ℝ)
    (A : (Fin d → ℝ) → Matrix r (Fin d) ℝ) (x : Fin d → ℝ) (j : r) :
    rowCovDiv (fun _ : Fin d → ℝ ↦ C) A x j = euclideanRowDiv A x j := by
  simp only [rowCovDiv_apply, christoffelCoord_const_vol, Finset.sum_const_zero, zero_mul,
    add_zero]

/-- Proposition `prop:row-div-compat` (`eq:correction`): all Christoffel trace terms cancel
between $\nabla^c \cdot (\sigma\sigma^\top)$ and $\sigma (\nabla^c \cdot \sigma^\top)$,
yielding the Euclidean noise drift correction. -/
theorem rowCovDiv_sub_mulVec_transpose_eq_noiseDriftCorrection {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    rowCovDiv σ (diffusionMatrix σ) x - σ x *ᵥ rowCovDiv σ (fun y ↦ (σ y).transpose) x =
      noiseDriftCorrection σ x := by
  ext j
  simp only [Pi.sub_apply, rowCovDiv_apply, Matrix.mulVec, dotProduct, mul_add,
    Finset.sum_add_distrib, noiseDriftCorrection_apply]
  have hcancel : (∑ k : Fin d, (∑ i : Fin d, christoffelCoord σ x i k i) *
        diffusionMatrix σ x j k) = ∑ l : Fin m, σ x j l *
        ∑ k : Fin d, (∑ i : Fin d, christoffelCoord σ x i k i) * (σ x).transpose l k := by
    simp only [diffusionMatrix_entry, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcancel]; ring

/-- Inverse metric compatibility contraction (`eq.cov.div.contract`):
$(\nabla^c \cdot (\sigma\sigma^\top))_j(x) = -\sum_{i, k} \Gamma^j_{ik}(x)\,M^{ik}(x)$. -/
theorem rowCovDiv_diffusionMatrix_eq_neg_sum_christoffel {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) (j : Fin d) :
    rowCovDiv σ (diffusionMatrix σ) x j =
      -∑ i : Fin d, ∑ k : Fin d, christoffelCoord σ x i k j * diffusionMatrix σ x i k := by
  have hsum : ∑ i : Fin d, (coordPartial i (fun y ↦ diffusionMatrix σ y i j) x +
      ∑ k : Fin d, christoffelCoord σ x i k i * diffusionMatrix σ x k j +
      ∑ k : Fin d, christoffelCoord σ x i k j * diffusionMatrix σ x i k) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ coordPartial_diffusionMatrix_add_christoffel hσ hpos i i j
  simp only [Finset.sum_add_distrib] at hsum
  have h1 : (∑ i : Fin d, coordPartial i (fun y ↦ diffusionMatrix σ y i j) x) =
      euclideanRowDiv (diffusionMatrix σ) x j := by
    rw [euclideanRowDiv_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show (fun y ↦ diffusionMatrix σ y i j) = fun y ↦ diffusionMatrix σ y j i from
        funext fun y ↦ isSymm_diffusionMatrix_entry σ y i j]
  have h2 : (∑ i : Fin d, ∑ k : Fin d, christoffelCoord σ x i k i * diffusionMatrix σ x k j) =
      ∑ k : Fin d, (∑ i : Fin d, christoffelCoord σ x i k i) * diffusionMatrix σ x j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.sum_mul, isSymm_diffusionMatrix_entry σ x k j]
  rw [h1, h2] at hsum; rw [rowCovDiv_apply]; linarith

/-! ### Laplace–Beltrami operator and Langevin / Gibbs generators -/

/-- Laplace–Beltrami operator in global Euclidean coordinates (`eq: def DeltaM`):
$(\Delta_M f)(x) := \omega_M(x)^{-1/2} \sum_{i=1}^d \partial_i\bigl(\sqrt{\omega_M(x)}
\sum_{j=1}^d M^{ij}(x)\,\partial_j f(x)\bigr)$. -/
noncomputable def laplaceBeltramiCoord {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (riemannianVolDensity σ x)⁻¹ * ∑ i : Fin d, coordPartial i
    (fun y ↦ riemannianVolDensity σ y * ∑ j : Fin d, diffusionMatrix σ y i j * coordPartial j f y) x

/-- Definitional equality for `laplaceBeltramiCoord`. -/
theorem laplaceBeltramiCoord_def {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (f : (Fin d → ℝ) → ℝ) : laplaceBeltramiCoord σ f = fun x ↦ (riemannianVolDensity σ x)⁻¹ *
      ∑ i : Fin d, coordPartial i (fun y ↦ riemannianVolDensity σ y *
        ∑ j : Fin d, diffusionMatrix σ y i j * coordPartial j f y) x := by rfl

/-- Pointwise evaluation of `laplaceBeltramiCoord`. -/
@[simp, grind =] theorem laplaceBeltramiCoord_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    laplaceBeltramiCoord σ f x = (riemannianVolDensity σ x)⁻¹ *
      ∑ i : Fin d, coordPartial i (fun y ↦ riemannianVolDensity σ y *
        ∑ j : Fin d, diffusionMatrix σ y i j * coordPartial j f y) x := by rfl

/-- `laplaceBeltramiCoord` annihilates constant functions. -/
@[simp] theorem laplaceBeltramiCoord_const {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (c : ℝ) :
    laplaceBeltramiCoord σ (fun _ ↦ c) = 0 := by
  ext x; simp [laplaceBeltramiCoord_apply, coordPartial_const]

/-- `laplaceBeltramiCoord σ` coincides with `symmetricFluxGenerator` at density
`riemannianVolDensity σ` and diffusion tensor `diffusionMatrix σ`. -/
theorem laplaceBeltramiCoord_eq_symmetricFluxGenerator {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (f : (Fin d → ℝ) → ℝ) :
    laplaceBeltramiCoord σ f =
      symmetricFluxGenerator (riemannianVolDensity σ) (diffusionMatrix σ) f := by
  ext x; rw [laplaceBeltramiCoord_apply, symmetricFluxGenerator_apply, vecDiv_apply]

/-- On `TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)`, the Riemannian gradient of
`f ∘ ofWithMetric` at `x` equals $M(x)\,\nabla f(x)$ in Euclidean coordinates. -/
theorem mgradient_withMetric_comp_ofWithMetric {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ σ x i j))
    (hell : IsUniformlyElliptic σ) {f : (Fin d → ℝ) → ℝ}
    (x : TauCeti.WithMetric (diffusionRiemannianMetric hσ hell))
    (hf : DifferentiableAt ℝ f x.ofWithMetric) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x
        (mgradient 𝓘(ℝ, Fin d → ℝ) (f ∘ TauCeti.WithMetric.ofWithMetric) x) =
      diffusionMatrix σ x.ofWithMetric *ᵥ euclidGrad f x.ofWithMetric := by
  let u : Fin d → ℝ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x
    (mgradient 𝓘(ℝ, Fin d → ℝ) (f ∘ TauCeti.WithMetric.ofWithMetric) x)
  have hinner : ∀ w : Fin d → ℝ, dotProduct u (invMetricMatrix σ x.ofWithMetric *ᵥ w) =
      dotProduct (euclidGrad f x.ofWithMetric) w := fun w ↦ by
    have hm := inner_mgradient (I := 𝓘(ℝ, Fin d → ℝ)) (f := f ∘ TauCeti.WithMetric.ofWithMetric)
      (x := x) ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm w)
    rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at hm
    have hdm : (diffusionRiemannianMetric hσ hell).inner x.ofWithMetric
        (mgradient 𝓘(ℝ, Fin d → ℝ) (f ∘ TauCeti.WithMetric.ofWithMetric) x)
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm w) = invMetricBilin σ x.ofWithMetric u w :=
      diffusionRiemannianMetric_inner hσ hell x.ofWithMetric _ _
    rw [hdm, invMetricBilin_apply] at hm
    have hmv : mvfderiv 𝓘(ℝ, Fin d → ℝ) (f ∘ TauCeti.WithMetric.ofWithMetric) x
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm w) = fderiv ℝ f x.ofWithMetric w := by
      rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
        TauCeti.WithMetric.mfderiv_ofWithMetric_apply, mvfderiv_eq_fderiv]; rfl
    rw [hmv] at hm; refine hm.trans ?_
    conv_lhs => rw [← (Pi.basisFun ℝ (Fin d)).sum_repr w]
    simp only [map_sum, Pi.basisFun_repr, Pi.basisFun_apply, map_smul, smul_eq_mul,
      dotProduct, euclidGrad_apply, coordPartial_apply, hf.lineDeriv_eq_fderiv]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hgu : invMetricMatrix σ x.ofWithMetric *ᵥ u = euclidGrad f x.ofWithMetric := by
    ext i; have hi := hinner (Pi.single i 1)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (invMetricMatrix_isSymm σ x.ofWithMetric).eq] at hi
    simpa [dotProduct_single] using hi
  calc
    u = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
    _ = _ := by
      rw [← diffusionMatrix_mul_invMetricMatrix (hell.posDef x.ofWithMetric),
        (Matrix.mulVec_mulVec _ _ _).symm, hgu]

/-- On `TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)`, the Riemannian divergence of a
vector field equals $\sum_i \partial_i W^i + \sum_{i,k} \Gamma^i_{ik} W^k$ in Euclidean
coordinates. -/
theorem divergence_withMetric_eq_sum {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ σ x i j))
    (hell : IsUniformlyElliptic σ)
    {V : Π y : TauCeti.WithMetric (diffusionRiemannianMetric hσ hell),
      TangentSpace 𝓘(ℝ, Fin d → ℝ) y}
    {x : TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)}
    (hV : DifferentiableAt ℝ
      (fun y : Fin d → ℝ ↦
        V (TauCeti.WithMetric.toWithMetric (diffusionRiemannianMetric hσ hell) y))
      x.ofWithMetric) :
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℝ) 1 (Fin d → ℝ)
        (fun y : TauCeti.WithMetric (diffusionRiemannianMetric hσ hell) ↦
          TangentSpace 𝓘(ℝ, Fin d → ℝ) y) :=
      IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
    divergence 𝓘(ℝ, Fin d → ℝ) V x =
      ∑ i : Fin d, coordPartial i (fun y ↦
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ)
          (TauCeti.WithMetric.toWithMetric (diffusionRiemannianMetric hσ hell) y)
          (V (TauCeti.WithMetric.toWithMetric (diffusionRiemannianMetric hσ hell) y))) i)
        x.ofWithMetric +
      ∑ i : Fin d, ∑ k : Fin d, christoffelCoord σ x.ofWithMetric i k i *
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x (V x)) k := by
  intro _
  let g := diffusionRiemannianMetric hσ hell
  let e := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x
  let A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := e.toLinearEquiv.conj
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin d → ℝ) (TauCeti.WithMetric g) V
      x).toLinearMap
  have htr : divergence 𝓘(ℝ, Fin d → ℝ) V x = LinearMap.trace ℝ (Fin d → ℝ) A := by
    rw [divergence_def]
    exact (LinearMap.trace_conj' (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin d → ℝ)
      (TauCeti.WithMetric g) V x).toLinearMap e.toLinearEquiv).symm
  rw [htr, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin d)) A]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply]
  let W : (Fin d → ℝ) → Fin d → ℝ := fun y ↦ tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ)
    (TauCeti.WithMetric.toWithMetric g y) (V (TauCeti.WithMetric.toWithMetric g y))
  have hdiag : ∀ i : Fin d, A (Pi.single i 1) i = coordPartial i (fun y ↦ W y i) x.ofWithMetric +
      ∑ k : Fin d, christoffelCoord σ x.ofWithMetric i k i * W x.ofWithMetric k := fun i ↦ by
    have hA : A (Pi.single i 1) = e (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin d → ℝ)
        (TauCeti.WithMetric g) V x (e.symm (Pi.single i 1))) := by
      simp [A, LinearEquiv.conj_apply_apply]
    rw [hA, leviCivitaConnection_withMetric_eq_fderiv_add_christoffelSecondKind
      hσ hell (V := V) (x := x) hV (Pi.single i 1)]
    exact coord_expand_fderiv_add_christoffel σ hV i i
  simp_rw [hdiag, Finset.sum_add_distrib]; rfl

/-- Exact equivalence between `TauCeti.Manifold.laplaceBeltrami` on
`TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)` and `laplaceBeltramiCoord`
(`eq: def DeltaM`). -/
theorem laplaceBeltrami_withMetric_eq_laplaceBeltramiCoord {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ σ x i j))
    (hell : IsUniformlyElliptic σ) {f : (Fin d → ℝ) → ℝ}
    (x : TauCeti.WithMetric (diffusionRiemannianMetric hσ hell))
    (hf : ContDiffAt ℝ 2 f x.ofWithMetric) :
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℝ) 1 (Fin d → ℝ)
        (fun y : TauCeti.WithMetric (diffusionRiemannianMetric hσ hell) ↦
          TangentSpace 𝓘(ℝ, Fin d → ℝ) y) :=
      IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Fin d → ℝ)
        (f ∘ TauCeti.WithMetric.ofWithMetric) x =
      laplaceBeltramiCoord σ f x.ofWithMetric := by
  intro _
  let toW := TauCeti.WithMetric.toWithMetric (diffusionRiemannianMetric hσ hell)
  let V : Π y : TauCeti.WithMetric (diffusionRiemannianMetric hσ hell),
      TangentSpace 𝓘(ℝ, Fin d → ℝ) y :=
    mgradient 𝓘(ℝ, Fin d → ℝ) (f ∘ TauCeti.WithMetric.ofWithMetric)
  let W : (Fin d → ℝ) → Fin d → ℝ := fun y ↦ diffusionMatrix σ y *ᵥ euclidGrad f y
  have hσ_diff : ∀ y i ℓ, DifferentiableAt ℝ (fun z ↦ σ z i ℓ) y :=
    fun y i ℓ ↦ (hσ i ℓ).differentiable (by simp) y
  have hev_cast : (fun y : Fin d → ℝ ↦
      tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (toW y) (V (toW y))) =ᶠ[𝓝 x.ofWithMetric] W := by
    filter_upwards [(hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by simp)]
      with y hy
    simpa [V, W, toW] using mgradient_withMetric_comp_ofWithMetric hσ hell (toW y) hy
  have hW_diff : DifferentiableAt ℝ W x.ofWithMetric := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    simp only [W, Matrix.mulVec, dotProduct, euclidGrad_apply]
    exact DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_diffusionMatrix_entry (hσ_diff x.ofWithMetric) i j).mul
        (differentiableAt_coordPartial_of_contDiffAt_two hf j)
  have hdiv := divergence_withMetric_eq_sum hσ hell (V := V) (x := x)
    (hW_diff.congr_of_eventuallyEq hev_cast)
  have hsum_cp : (∑ i : Fin d, coordPartial i (fun y ↦
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (toW y) (V (toW y))) i) x.ofWithMetric) =
      ∑ i : Fin d, coordPartial i (fun y ↦ W y i) x.ofWithMetric := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (toW y) (V (toW y))) i)
        =ᶠ[𝓝 x.ofWithMetric] fun y ↦ W y i := hev_cast.mono fun y hy ↦ congrFun hy i
    rw [coordPartial_apply, hi.lineDeriv_eq, ← coordPartial_apply]
  rw [laplaceBeltrami_def]
  change divergence 𝓘(ℝ, Fin d → ℝ) V x = laplaceBeltramiCoord σ f x.ofWithMetric
  rw [hdiv, hev_cast.eq_of_nhds, hsum_cp, laplaceBeltramiCoord_apply]
  have hρ_pos := riemannianVolDensity_pos (hell.posDef x.ofWithMetric)
  have hρ_diff := differentiableAt_riemannianVolDensity (hσ_diff x.ofWithMetric)
    (hell.posDef x.ofWithMetric)
  have hW_entry : ∀ i y, riemannianVolDensity σ y *
      ∑ j : Fin d, diffusionMatrix σ y i j * coordPartial j f y =
      riemannianVolDensity σ y * W y i :=
    fun i y ↦ by simp [W, Matrix.mulVec, dotProduct, euclidGrad_apply]
  have hprod : ∀ i : Fin d,
      coordPartial i (fun y ↦ riemannianVolDensity σ y * W y i) x.ofWithMetric =
      coordPartial i (riemannianVolDensity σ) x.ofWithMetric * W x.ofWithMetric i +
        riemannianVolDensity σ x.ofWithMetric * coordPartial i (fun y ↦ W y i) x.ofWithMetric :=
    fun i ↦ coordPartial_mul_at i hρ_diff ((differentiableAt_pi.mp hW_diff) i)
  simp_rw [hW_entry, hprod, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  have hc1 : (∑ k : Fin d, (riemannianVolDensity σ x.ofWithMetric)⁻¹ *
        (coordPartial k (riemannianVolDensity σ) x.ofWithMetric * W x.ofWithMetric k)) =
      ∑ i : Fin d, ∑ k : Fin d, christoffelCoord σ x.ofWithMetric i k i * W x.ofWithMetric k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc, ← christoffelCoord_trace_eq_inv_sqrt_mul_coordPartial
      (hσ_diff x.ofWithMetric) (hell.posDef x.ofWithMetric) k]
  have hc2 : (∑ i : Fin d, (riemannianVolDensity σ x.ofWithMetric)⁻¹ *
        (riemannianVolDensity σ x.ofWithMetric * coordPartial i (fun y ↦ W y i) x.ofWithMetric)) =
      ∑ i : Fin d, coordPartial i (fun y ↦ W y i) x.ofWithMetric :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hρ_pos.ne', one_mul]
  rw [hc1, hc2, add_comm]

/-- Row-covariant-divergence form of `laplaceBeltramiCoord`:
$\Delta_M f = \sum_{i,j} M^{ij}\,\partial_i\partial_j f +
\sum_j (\nabla^c \cdot M)_j\,\partial_j f$. -/
theorem laplaceBeltramiCoord_eq_add_rowCovDiv {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    laplaceBeltramiCoord σ f x =
      ∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x +
        ∑ j : Fin d, rowCovDiv σ (diffusionMatrix σ) x j * coordPartial j f x := by
  have hρ_pos := riemannianVolDensity_pos hpos
  have hρ_diff := differentiableAt_riemannianVolDensity hσ hpos
  have hM_diff := differentiableAt_diffusionMatrix_entry hσ
  have hgrad_diff := differentiableAt_coordPartial_of_contDiffAt_two hf
  have hterm : ∀ i : Fin d, (riemannianVolDensity σ x)⁻¹ *
        coordPartial i (fun y ↦ riemannianVolDensity σ y *
          ∑ j : Fin d, diffusionMatrix σ y i j * coordPartial j f y) x =
        (∑ k : Fin d, christoffelCoord σ x k i k) *
            (∑ j : Fin d, diffusionMatrix σ x i j * coordPartial j f x) +
          ∑ j : Fin d, coordPartial i (fun y ↦ diffusionMatrix σ y i j) x * coordPartial j f x +
          ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x := by
    intro i
    have hMgrad : ∀ j : Fin d,
        DifferentiableAt ℝ (fun y ↦ diffusionMatrix σ y i j * coordPartial j f y) x :=
      fun j ↦ (hM_diff i j).mul (hgrad_diff j)
    rw [coordPartial_mul_at i hρ_diff
        (G := fun y ↦ ∑ j : Fin d, diffusionMatrix σ y i j * coordPartial j f y)
        (DifferentiableAt.fun_sum fun j _ ↦ hMgrad j),
      coordPartial_finset_sum Finset.univ i
        (F := fun j y ↦ diffusionMatrix σ y i j * coordPartial j f y) (fun j _ ↦ hMgrad j),
      show (∑ j : Fin d, coordPartial i (fun y ↦ diffusionMatrix σ y i j * coordPartial j f y) x) =
          ∑ j : Fin d, (coordPartial i (fun y ↦ diffusionMatrix σ y i j) x * coordPartial j f x +
            diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x) from
        Finset.sum_congr rfl fun j _ ↦ coordPartial_mul_at i (hM_diff i j) (hgrad_diff j),
      Finset.sum_add_distrib]
    simp_rw [mul_add]
    rw [← mul_assoc (riemannianVolDensity σ x)⁻¹ (coordPartial i (riemannianVolDensity σ) x),
      ← christoffelCoord_trace_eq_inv_sqrt_mul_coordPartial hσ hpos i]
    simp_rw [← mul_assoc (riemannianVolDensity σ x)⁻¹ (riemannianVolDensity σ x),
      inv_mul_cancel₀ hρ_pos.ne', one_mul]
    ring
  rw [laplaceBeltramiCoord_apply, Finset.mul_sum]; simp_rw [hterm, Finset.sum_add_distrib]
  have hS1 : (∑ i : Fin d, (∑ k : Fin d, christoffelCoord σ x k i k) *
        ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial j f x) =
      ∑ j : Fin d, (∑ k : Fin d, (∑ i : Fin d, christoffelCoord σ x i k i) *
        diffusionMatrix σ x j k) * coordPartial j f x := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ by rw [isSymm_diffusionMatrix_entry σ x i j]; ring
  have hS2 : (∑ i : Fin d, ∑ j : Fin d,
        coordPartial i (fun y ↦ diffusionMatrix σ y i j) x * coordPartial j f x) =
      ∑ j : Fin d, euclideanRowDiv (diffusionMatrix σ) x j * coordPartial j f x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [euclideanRowDiv_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show (fun y ↦ diffusionMatrix σ y i j) = fun y ↦ diffusionMatrix σ y j i from
        funext fun y ↦ isSymm_diffusionMatrix_entry σ y i j]
  rw [hS1, hS2]; simp_rw [rowCovDiv_apply, add_mul, Finset.sum_add_distrib]; ring

/-- Expanded coordinate formula for `laplaceBeltramiCoord`:
$\Delta_M f = \sum_{i,j} M^{ij}\,\partial_i\partial_j f -
\sum_{k,j,i} M^{kj}\,\Gamma^i_{kj}\,\partial_i f$. -/
theorem laplaceBeltramiCoord_eq_coord_sum {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    laplaceBeltramiCoord σ f x =
      ∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x -
        ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
          diffusionMatrix σ x k j * christoffelCoord σ x k j i * coordPartial i f x := by
  rw [laplaceBeltramiCoord_eq_add_rowCovDiv hσ hpos hf]
  have hswap : (∑ i : Fin d, rowCovDiv σ (diffusionMatrix σ) x i * coordPartial i f x) =
      -∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
        diffusionMatrix σ x k j * christoffelCoord σ x k j i * coordPartial i f x := by
    simp_rw [rowCovDiv_diffusionMatrix_eq_neg_sum_christoffel hσ hpos, neg_mul,
      Finset.sum_neg_distrib, Finset.sum_mul]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap, sub_eq_add_neg]

/-- Representation of `laplaceBeltramiCoord` as the metric trace of `covHessian`:
$\Delta_M f = \sum_{i,j} M^{ij}\,\nabla_i\nabla_j f$. -/
theorem laplaceBeltramiCoord_eq_sum_diffusionMatrix_mul_covHessian {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    laplaceBeltramiCoord σ f x =
      ∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * covHessian σ f x i j := by
  rw [laplaceBeltramiCoord_eq_coord_sum hσ hpos hf]
  simp_rw [covHessian_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- Geometrically corrected drift $B$ (`eq.drift`) in the Riemannian generator decomposition
$\mathcal{L}_M f = \Delta_M f + B \cdot \nabla f$. -/
noncomputable def langevinCorrectedDrift {d m : ℕ} (lam : ℝ) (V : (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  -(diffusionMatrix σ x *ᵥ euclidGrad V x) + (2 * lam) • noiseDriftCorrection σ x +
    fun i ↦ ∑ k : Fin d, ∑ j : Fin d, diffusionMatrix σ x k j * christoffelCoord σ x k j i

/-- Definitional equality for `langevinCorrectedDrift`. -/
theorem langevinCorrectedDrift_def {d m : ℕ} (lam : ℝ) (V : (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) : langevinCorrectedDrift lam V σ = fun x ↦
      -(diffusionMatrix σ x *ᵥ euclidGrad V x) + (2 * lam) • noiseDriftCorrection σ x +
        fun i ↦ ∑ k : Fin d, ∑ j : Fin d,
          diffusionMatrix σ x k j * christoffelCoord σ x k j i := by rfl

/-- Pointwise evaluation of `langevinCorrectedDrift`. -/
@[simp, grind =] theorem langevinCorrectedDrift_apply {d m : ℕ} (lam : ℝ) (V : (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    langevinCorrectedDrift lam V σ x = -(diffusionMatrix σ x *ᵥ euclidGrad V x) +
      (2 * lam) • noiseDriftCorrection σ x + fun i ↦ ∑ k : Fin d, ∑ j : Fin d,
        diffusionMatrix σ x k j * christoffelCoord σ x k j i := by rfl

/-- Covariant form of `langevinCorrectedDrift`:
$B = -M\nabla V + (2\lambda - 1)(\nabla^c \cdot (\sigma\sigma^\top)) -
2\lambda\,\sigma(\nabla^c \cdot \sigma^\top)$. -/
theorem langevinCorrectedDrift_eq_rowCovDiv {d m : ℕ} (lam : ℝ) (V : (Fin d → ℝ) → ℝ)
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) :
    langevinCorrectedDrift lam V σ x = -(diffusionMatrix σ x *ᵥ euclidGrad V x) +
      (2 * lam - 1) • rowCovDiv σ (diffusionMatrix σ) x -
      (2 * lam) • (σ x *ᵥ rowCovDiv σ (fun y ↦ (σ y).transpose) x) := by
  ext i
  have hcompat := congrFun (rowCovDiv_sub_mulVec_transpose_eq_noiseDriftCorrection σ x) i
  have hcomm_sum : (∑ k : Fin d, ∑ j : Fin d,
        diffusionMatrix σ x k j * christoffelCoord σ x k j i) =
      -rowCovDiv σ (diffusionMatrix σ) x i := by
    rw [rowCovDiv_diffusionMatrix_eq_neg_sum_christoffel hσ hpos i, neg_neg]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  simp only [langevinCorrectedDrift_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ← hcompat, hcomm_sum]
  ring

/-- Geometric generator decomposition (`eq: inf_gen_geo`):
$\mathcal{L}_\lambda f(x) = \Delta_M f(x) + B(x) \cdot \nabla f(x)$. -/
theorem langevinLambdaGenerator_eq_laplaceBeltrami_add {d m : ℕ} (lam : ℝ)
    (V : (Fin d → ℝ) → ℝ) {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    langevinLambdaGenerator lam V σ f x = laplaceBeltramiCoord σ f x +
      dotProduct (langevinCorrectedDrift lam V σ x) (euclidGrad f x) := by
  rw [langevinLambdaGenerator_eq_coord_sum, laplaceBeltramiCoord_eq_coord_sum hσ hpos hf]
  have hdrift : ∀ i : Fin d, langevinLambdaDrift lam V σ x i =
      (-(diffusionMatrix σ x *ᵥ euclidGrad V x) + (2 * lam) • noiseDriftCorrection σ x) i :=
    fun i ↦ by simp [langevinLambdaDrift_apply, noiseConvertedDrift_apply]
  simp_rw [hdrift, dotProduct, langevinCorrectedDrift_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, euclidGrad_apply, add_mul, Finset.sum_add_distrib]
  have hcancel : (∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
        diffusionMatrix σ x k j * christoffelCoord σ x k j i * coordPartial i f x) =
      ∑ i : Fin d, (∑ k : Fin d, ∑ j : Fin d,
        diffusionMatrix σ x k j * christoffelCoord σ x k j i) * coordPartial i f x := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [hcancel]; ring

/-- Reversible Gibbs generator $\mathcal{L}_G f := \Delta_M f - (M\nabla V)\cdot\nabla f$
associated with the Riemannian Gibbs measure $G(dx) = Z_V^{-1} e^{-V(x)}\sqrt{\omega_M(x)}\,dx$. -/
noncomputable def gibbsGenerator {d m : ℕ} (V : (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  laplaceBeltramiCoord σ f x - dotProduct (diffusionMatrix σ x *ᵥ euclidGrad V x) (euclidGrad f x)

/-- Definitional equality for `gibbsGenerator`. -/
theorem gibbsGenerator_def {d m : ℕ} (V : (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (f : (Fin d → ℝ) → ℝ) :
    gibbsGenerator V σ f = fun x ↦ laplaceBeltramiCoord σ f x -
      dotProduct (diffusionMatrix σ x *ᵥ euclidGrad V x) (euclidGrad f x) := by rfl

/-- Pointwise evaluation of `gibbsGenerator`. -/
@[simp, grind =] theorem gibbsGenerator_apply {d m : ℕ} (V : (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    gibbsGenerator V σ f x = laplaceBeltramiCoord σ f x -
      dotProduct (diffusionMatrix σ x *ᵥ euclidGrad V x) (euclidGrad f x) := by rfl

/-- `gibbsGenerator` annihilates constant observables. -/
@[simp] theorem gibbsGenerator_const {d m : ℕ} (V : (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (c : ℝ) :
    gibbsGenerator V σ (fun _ ↦ c) = 0 := by
  ext x; simp [gibbsGenerator_apply, dotProduct, euclidGrad_apply, coordPartial_const]

private lemma dotProduct_diffusionMatrix_euclidGrad {d m : ℕ} (V f : (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    dotProduct (diffusionMatrix σ x *ᵥ euclidGrad V x) (euclidGrad f x) =
      ∑ i : Fin d, ∑ j : Fin d,
        diffusionMatrix σ x i j * coordPartial i V x * coordPartial j f x := by
  simp only [dotProduct, Matrix.mulVec, euclidGrad_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [isSymm_diffusionMatrix_entry σ x i j]

/-- Carré du champ representation $\mathcal{L}_G f = \Delta_M f + \Gamma(-V, f)$. -/
theorem gibbsGenerator_eq_laplaceBeltrami_add_carreDuChamp {d m : ℕ} (lam : ℝ)
    {V f : (Fin d → ℝ) → ℝ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 2 f) (x : Fin d → ℝ) :
    gibbsGenerator V σ f x = laplaceBeltramiCoord σ f x +
      bilinearCarreDuChamp (langevinLambdaGenerator lam V σ) (-V) f x := by
  have hnegV : ContDiff ℝ 2 (-V) := hV.neg
  rw [gibbsGenerator_apply, bilinearCarreDuChamp_langevinLambdaGenerator lam V σ hnegV hf x]
  have hdV := hV.differentiable two_ne_zero x
  have hneg : ∀ i : Fin d, coordPartial i (-V) x = -coordPartial i V x := fun i ↦ by
    rw [coordPartial_apply, hdV.neg.lineDeriv_eq_fderiv, fderiv_neg, neg_apply,
      ← hdV.lineDeriv_eq_fderiv, ← coordPartial_apply]
  simp_rw [hneg, mul_neg, neg_mul, Finset.sum_neg_distrib]
  rw [dotProduct_diffusionMatrix_euclidGrad V f σ x, sub_eq_add_neg]

/-- Coordinate representation of `gibbsGenerator` (`eq:L_G_coord`):
$\mathcal{L}_G f = \sum_{i,j} M^{ij}\partial_i\partial_j f -
\sum_{i,k,j} \Gamma^j_{ik} M^{ik} \partial_j f - \sum_{i,j} M^{ij} (\partial_i V)(\partial_j f)$.
-/
theorem gibbsGenerator_eq_coord_sum {d m : ℕ} {V : (Fin d → ℝ) → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    gibbsGenerator V σ f x =
      ∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x -
        ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d,
          christoffelCoord σ x i k j * diffusionMatrix σ x i k * coordPartial j f x -
        ∑ i : Fin d, ∑ j : Fin d,
          diffusionMatrix σ x i j * coordPartial i V x * coordPartial j f x := by
  rw [gibbsGenerator_apply, laplaceBeltramiCoord_eq_coord_sum hσ hpos hf,
    dotProduct_diffusionMatrix_euclidGrad V f σ x, show (∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
        diffusionMatrix σ x k j * christoffelCoord σ x k j i * coordPartial i f x) =
      ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d,
        christoffelCoord σ x i k j * diffusionMatrix σ x i k * coordPartial j f x from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring]

/-- Row-covariant-divergence representation of `gibbsGenerator` (`eq:L_G_coord_cov`). -/
theorem gibbsGenerator_eq_rowCovDiv {d m : ℕ} {V : (Fin d → ℝ) → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    gibbsGenerator V σ f x =
      ∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x +
        ∑ j : Fin d, rowCovDiv σ (diffusionMatrix σ) x j * coordPartial j f x -
        ∑ i : Fin d, ∑ j : Fin d,
          diffusionMatrix σ x i j * coordPartial i V x * coordPartial j f x := by
  rw [gibbsGenerator_apply, laplaceBeltramiCoord_eq_add_rowCovDiv hσ hpos hf,
    dotProduct_diffusionMatrix_euclidGrad V f σ x]

/-- Identification of `gibbsGenerator` with `symmetricFluxGenerator` at the unnormalized Gibbs
density $e^{-V(x)}\sqrt{\omega_M(x)}$. -/
theorem gibbsGenerator_eq_symmetricFluxGenerator {d m : ℕ} {V : (Fin d → ℝ) → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hV : DifferentiableAt ℝ V x)
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    symmetricFluxGenerator (fun y ↦ Real.exp (-V y) * riemannianVolDensity σ y)
        (diffusionMatrix σ) f x = gibbsGenerator V σ f x := by
  have hρ_pos := riemannianVolDensity_pos hpos
  have hexp_pos := Real.exp_pos (-V x)
  have hρ_diff := differentiableAt_riemannianVolDensity hσ hpos
  have hM_diff := differentiableAt_diffusionMatrix_entry hσ
  have hgrad_diff := differentiableAt_coordPartial_of_contDiffAt_two hf
  have hexp_diff : DifferentiableAt ℝ (fun y ↦ Real.exp (-V y)) x := hV.neg.exp
  have hcp_exp : ∀ i : Fin d, coordPartial i (fun y ↦ Real.exp (-V y)) x =
      -Real.exp (-V x) * coordPartial i V x := fun i ↦ by
    have hcomp := (Real.hasDerivAt_exp (-V x)).hasFDerivAt.comp x hV.neg.hasFDerivAt
    rw [coordPartial_apply, hexp_diff.lineDeriv_eq_fderiv]
    change (fderiv ℝ (Real.exp ∘ (-V)) x) (Pi.single i 1) = _
    rw [hcomp.fderiv]; simp [coordPartial_apply, hV.lineDeriv_eq_fderiv, fderiv_neg, mul_comm]
  let G : Fin d → (Fin d → ℝ) → ℝ := fun i y ↦
    riemannianVolDensity σ y * ∑ j : Fin d, diffusionMatrix σ y i j * coordPartial j f y
  have hprod : ∀ i : Fin d, coordPartial i (fun y ↦ (Real.exp (-V y) * riemannianVolDensity σ y) *
        ∑ j : Fin d, diffusionMatrix σ y i j * coordPartial j f y) x =
      coordPartial i (fun y ↦ Real.exp (-V y)) x * G i x +
        Real.exp (-V x) * coordPartial i (G i) x := fun i ↦ by
    rw [show (fun y ↦ (Real.exp (-V y) * riemannianVolDensity σ y) *
          ∑ j : Fin d, diffusionMatrix σ y i j * coordPartial j f y) =
        fun y ↦ Real.exp (-V y) * G i y from funext fun y ↦ by simp [G, mul_assoc]]
    exact coordPartial_mul_at i hexp_diff
      (hρ_diff.mul (DifferentiableAt.fun_sum fun j _ ↦ (hM_diff i j).mul (hgrad_diff j)))
  rw [symmetricFluxGenerator_apply, vecDiv_apply]; simp_rw [hprod, hcp_exp, Finset.sum_add_distrib,
    mul_add]
  have h1 : (Real.exp (-V x) * riemannianVolDensity σ x)⁻¹ *
      ∑ i : Fin d, -Real.exp (-V x) * coordPartial i V x * G i x =
      -dotProduct (diffusionMatrix σ x *ᵥ euclidGrad V x) (euclidGrad f x) := by
    rw [dotProduct_diffusionMatrix_euclidGrad V f σ x, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [G, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hexp_pos.ne', hρ_pos.ne']
  have h2 : (Real.exp (-V x) * riemannianVolDensity σ x)⁻¹ *
      ∑ i : Fin d, Real.exp (-V x) * coordPartial i (G i) x = laplaceBeltramiCoord σ f x := by
    rw [laplaceBeltramiCoord_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [G]; field_simp [hexp_pos.ne', hρ_pos.ne']
  rw [h1, h2, gibbsGenerator_apply]; ring

/-- Reversibility of `gibbsGenerator V σ` on $C_c^\infty(\mathbb{R}^d)$ with respect to
`diffusionGibbsMeasure Z_V V σ`. -/
theorem isReversibleFor_gibbsGenerator {d m : ℕ} {Z_V : ℝ}
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 1 V)
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ 1 (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) :
    IsReversibleFor (gibbsGenerator V σ) (smoothCompactSupport d)
      (diffusionGibbsMeasure Z_V V σ) := by
  let p : (Fin d → ℝ) → ℝ := fun x ↦ Real.exp (-V x) * riemannianVolDensity σ x
  have hp_cd : ContDiff ℝ 1 p :=
    (Real.contDiff_exp.comp hV.neg).mul (contDiff_riemannianVolDensity hσ hpos)
  have hrev_sym := isReversibleFor_symmetricFluxGenerator hp_cd
    (fun x ↦ mul_pos (Real.exp_pos _) (riemannianVolDensity_pos (hpos x)))
    (contDiff_diffusionMatrix_entry hσ) (diffusionMatrix_isSymm σ)
  have hμ_eq : diffusionGibbsMeasure Z_V V σ =
      ENNReal.ofReal Z_V⁻¹ • volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
    ext s hs
    rw [diffusionGibbsMeasure_def, withDensity_apply _ hs, smul_apply, withDensity_apply _ hs,
      smul_eq_mul, ← lintegral_const_mul' (ENNReal.ofReal Z_V⁻¹) _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun hs fun x _ ↦ by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), mul_assoc]
  have heq_on : ∀ f ∈ smoothCompactSupport d, ∀ x,
      gibbsGenerator V σ f x = symmetricFluxGenerator p (diffusionMatrix σ) f x := fun f hf x ↦
    (gibbsGenerator_eq_symmetricFluxGenerator (hV.differentiable one_ne_zero x)
      (fun i ℓ ↦ (hσ i ℓ).differentiable one_ne_zero x) (hpos x)
      (((mem_smoothCompactSupport_iff.mp hf).1).of_le (by simp)).contDiffAt).symm
  have hmul_eq : ∀ (f g : (Fin d → ℝ) → ℝ), g ∈ smoothCompactSupport d →
      (fun x ↦ f x * gibbsGenerator V σ g x) =
        fun x ↦ f x * symmetricFluxGenerator p (diffusionMatrix σ) g x :=
    fun f g hg ↦ funext fun x ↦ by rw [heq_on g hg x]
  rw [hμ_eq, isReversibleFor_iff]; rw [isReversibleFor_iff] at hrev_sym
  refine ⟨fun f hf g hg ↦ ?_, fun f hf g hg ↦ ?_⟩
  · rw [hmul_eq f g hg]; exact (hrev_sym.1 f hf g hg).smul_measure ENNReal.ofReal_ne_top
  · simp_rw [integral_smul_measure, hmul_eq f g hg, hmul_eq g f hf]
    congr 1; exact hrev_sym.2 f hf g hg

end Papers.arxiv_2511_03347
end
