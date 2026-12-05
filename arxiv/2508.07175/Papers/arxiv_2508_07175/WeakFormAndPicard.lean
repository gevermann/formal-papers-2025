module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dambaru Bhatta, Saugata Ghosh, S. M.
   Mallikarjunaiah, "Computational investigation of crack-tip fields in a compressed nonlinear
   strain-limiting material", arXiv:2508.07175, https://arxiv.org/abs/2508.07175. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dambaru Bhatta, Saugata Ghosh, and
S. M. Mallikarjunaiah, "Computational investigation of crack-tip fields in a compressed nonlinear
strain-limiting material", arXiv:2508.07175 (v1), https://arxiv.org/abs/2508.07175. Original paper
copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2508_07175/README.md.
-/

public import PaperLib.Analysis.Variational.BrowderMinty
public import Papers.arxiv_2508_07175.ConstitutiveLaw
public import Papers.arxiv_2508_07175.CrackDomainAndEnergy

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Continuous and Discrete Weak Formulations, Well-Posedness, and Picard Iteration

This module formalizes the continuous and discrete Galerkin weak formulations, the pure-traction
equilibrium compatibility condition, finite element cell-by-cell assembly, existence and uniqueness
of weak and discrete solutions via the Browder–Minty theorem, a priori stability estimates, the
Picard iterative linearization scheme with geometric contraction convergence, and the crack-tip
`H²`-regularity counterexample for `arXiv:2508.07175v1`.

## Main declarations

- **Spatial weak forms, pure-traction compatibility, and finite element assembly**:
  `Papers.arxiv_2508_07175.dispSymmStrain`,
  `Papers.arxiv_2508_07175.dispSymmStrain_add_const`,
  `Papers.arxiv_2508_07175.spatialSemilinearForm`,
  `Papers.arxiv_2508_07175.clampedSpatialSemilinearForm`,
  `Papers.arxiv_2508_07175.spatialLoadFunctional`,
  `Papers.arxiv_2508_07175.pureTractionEquilibrium_of_spatialWeakSol`,
  `Papers.arxiv_2508_07175.spatialSemilinearForm_sum_cells`,
  `Papers.arxiv_2508_07175.spatialLoadFunctional_sum_cells`,
  `Papers.arxiv_2508_07175.storedEnergy_crackedPlateDomain_uniformCompression_isotropic`.
- **Hilbert-space and conforming Galerkin well-posedness (`Theorem 3.1`, `Section 4.2`)**:
  `Papers.arxiv_2508_07175.IsStrainCoerciveOn`,
  `Papers.arxiv_2508_07175.clampedWeakFormOp`,
  `Papers.arxiv_2508_07175.lipschitzWith_clampedWeakFormOp`,
  `Papers.arxiv_2508_07175.isStronglyMonotoneDualOn_clampedWeakFormOp`,
  `Papers.arxiv_2508_07175.existsUnique_clampedWeakFormSol`,
  `Papers.arxiv_2508_07175.norm_sub_le_of_clampedWeakFormSol`,
  `Papers.arxiv_2508_07175.clampedWeakFormOp_apply_eq_integral_hyperelasticStress`.
- **Picard's iterative scheme and geometric convergence (`Algorithm 5.1`)**:
  `Papers.arxiv_2508_07175.weakFormResidual`,
  `Papers.arxiv_2508_07175.frozenSecantStress`,
  `Papers.arxiv_2508_07175.picardLinearOp`,
  `Papers.arxiv_2508_07175.existsUnique_picardStep`,
  `Papers.arxiv_2508_07175.picardStep`,
  `Papers.arxiv_2508_07175.picardInitialGuess`,
  `Papers.arxiv_2508_07175.picardStep_eq_self_iff_weakFormSol`,
  `Papers.arxiv_2508_07175.picardStep_iterate_tendsto`.
- **Crack-tip `H²`-regularity counterexample (`Section 4.1`)**:
  `Papers.arxiv_2508_07175.crackTipRadialFirstDeriv_integral`,
  `Papers.arxiv_2508_07175.not_crackTipRadialSecondDeriv_tendsto_nhdsWithin_zero`.

## Source correspondence

- `compression_draft.tex` (`arXiv:2508.07175v1`):
  - Section 3, Assumption A2 (lines 311–315), weak formulation `\label{eq:weak_form}`
    (lines 331–335), and Theorem 3.1 `\label{thm:existence}` (lines 338–341):
    `spatialSemilinearForm`, `spatialLoadFunctional`, `pureTractionEquilibrium_of_spatialWeakSol`,
    `clampedWeakFormOp`, `existsUnique_clampedWeakFormSol`, and
    `clampedWeakFormOp_apply_eq_integral_hyperelasticStress`.
  - Section 4.1, `\label{def:A-L}` (lines 356–368), and stability
    estimate `\label{eq:stability_estimate}` (lines 371–375): `norm_sub_le_of_clampedWeakFormSol`,
    `crackTipRadialFirstDeriv_integral`, and
    `not_crackTipRadialSecondDeriv_tendsto_nhdsWithin_zero`.
  - Section 4.2, discrete weak formulation `\label{eq:discrete_wf}`,
    `\label{eq:discrete_L}` (lines 393–404): `spatialSemilinearForm_sum_cells`,
    `spatialLoadFunctional_sum_cells`, and `existsUnique_clampedWeakFormSol` (applied to a
    conforming finite-dimensional Galerkin subspace `V_{h,0}`).
  - Section 5, residual `\label{eq:residual}` (line 415) and Algorithm 5.1 `\label{alg:picard}`
    (lines 422–456): `weakFormResidual`, `picardLinearOp`, `existsUnique_picardStep`,
    `picardStep`, `picardInitialGuess`, `picardStep_eq_self_iff_weakFormSol`, and
    `picardStep_iterate_tendsto`.

## Formalization Notes

Formalization notes on `arXiv:2508.07175v1`:
- Section 3, Theorem 3.1 (`\label{thm:existence}`, line 340) assumes the inverted stress law
  $\boldsymbol{\sigma}(\boldsymbol{\epsilon})$ satisfies global continuity, monotonicity, and
  coercivity on $(H^1(\Lambda))^2$; because $(1 - (\beta s)^\alpha)^{-1/\alpha}$ blows up at
  $s = 1/\beta$, global well-posedness holds for the $\delta$-clamped regularization
  (`existsUnique_clampedWeakFormSol`) and agrees with the unclamped law whenever
  $\beta \|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}(\mathbf{u})]\| \le 1 - \delta$ almost
  everywhere (`clampedWeakFormOp_apply_eq_integral_hyperelasticStress`).
- Section 4.1 (`\label{eq:stability_estimate}`, lines 371–375) asserts global $H^2(\Lambda)$
  regularity up to the boundary of a cracked domain $\Lambda$; near a crack tip, the singular
  displacement mode $r^{1/2}$ has finite $H^1$ radial gradient energy
  (`crackTipRadialFirstDeriv_integral`) but diverging $H^2$ radial Hessian energy
  (`not_crackTipRadialSecondDeriv_tendsto_nhdsWithin_zero`).
- Section 5 (`\label{eq:residual}`, line 415, and Algorithm 5.1 `\label{alg:picard}`, line 439)
  writes $\mathcal{R}(\mathbf{u}_h^n; \boldsymbol{\varphi}_h) := a(\mathbf{u}_h^n;
  \boldsymbol{\varphi}_h)$ omitting $- L(\boldsymbol{\varphi}_h)$, and writes the linear system
  as $\mathbf{A}(\mathbf{u}_h^n) = \mathbf{0}$ instead of $\mathbf{A}(\mathbf{u}_h^{n-1})
  \mathbf{u}_h^n = \mathbf{b}$; `weakFormResidual` and `picardStep` formalize the inhomogeneous
  linearized residual equations.
-/

public section

open Filter MeasureTheory NonlinearAnalysis Set
open scoped InnerProductSpace Matrix.Norms.Frobenius MeasureTheory Topology

namespace Papers.arxiv_2508_07175

/-! ### Spatial weak forms, pure-traction compatibility, and finite element assembly -/

section SpatialWeakForm

/-- Pointwise symmetric linearized strain tensor `ε(u)(x) ∈ SymmTensor 2` of a planar
displacement field `u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def dispSymmStrain
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : SymmTensor 2 :=
  strainToSymm (linearizedStrainField u x)

theorem dispSymmStrain_def
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    dispSymmStrain u x = strainToSymm (linearizedStrainField u x) := by rfl

@[simp, grind =] theorem dispSymmStrain_zero (x : EuclideanSpace ℝ (Fin 2)) :
    dispSymmStrain 0 x = 0 := by
  ext i j
  simp [dispSymmStrain_def, linearizedStrainField_def, Matrix.infinitesimalStrain_def,
    Matrix.displacementMatrix_def, Matrix.deformationMatrix_def, deformedPosition_def,
    Continuum.displacement_def]

/-- Rigid-body translation invariance `dispSymmStrain (fun x ↦ u x + c) = dispSymmStrain u`. -/
theorem dispSymmStrain_add_const
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    dispSymmStrain (fun x ↦ u x + c) = dispSymmStrain u := by
  ext x i j
  have hfderiv : fderiv ℝ (fun y ↦ u y + c) x = fderiv ℝ u x := fderiv_add_const c
  simp [dispSymmStrain_def, linearizedStrainField_def, Matrix.infinitesimalStrain_def,
    Matrix.displacementMatrix_def, Matrix.deformationMatrix_def, deformedPosition_def,
    Continuum.displacement_def, hfderiv]

/-- Continuous and discrete internal virtual work semilinear form
`a(u; v) = ∫ x in Λ, ⟨σ(ε(u)(x)), ε(v)(x)⟩`. -/
noncomputable def spatialSemilinearForm
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β : ℝ) (Λ : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x in Λ, ⟪hyperelasticStress EOp hPD α β (dispSymmStrain u x), dispSymmStrain v x⟫_ℝ

theorem spatialSemilinearForm_def
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β : ℝ) (Λ : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    spatialSemilinearForm EOp hPD α β Λ u v =
      ∫ x in Λ, ⟪hyperelasticStress EOp hPD α β (dispSymmStrain u x), dispSymmStrain v x⟫_ℝ := by
  rfl

/-- External virtual work linear functional
`L(v) = ∫ x in Λ, ⟨f(x), v(x)⟩ + ∫ x in ΓN, ⟨g(x), v(x)⟩ dμN`. -/
noncomputable def spatialLoadFunctional
    (Λ ΓN : Set (EuclideanSpace ℝ (Fin 2))) (μN : Measure (EuclideanSpace ℝ (Fin 2)))
    (f g v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∫ x in Λ, ⟪f x, v x⟫_ℝ) + (∫ x in ΓN, ⟪g x, v x⟫_ℝ ∂μN)

theorem spatialLoadFunctional_def
    (Λ ΓN : Set (EuclideanSpace ℝ (Fin 2))) (μN : Measure (EuclideanSpace ℝ (Fin 2)))
    (f g v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    spatialLoadFunctional Λ ΓN μN f g v =
      (∫ x in Λ, ⟪f x, v x⟫_ℝ) + (∫ x in ΓN, ⟪g x, v x⟫_ℝ ∂μN) := by rfl

/-- Translation invariance of the internal virtual work `a(u; v + c) = a(u; v)` under rigid
translations `c : EuclideanSpace ℝ (Fin 2)`. -/
theorem spatialSemilinearForm_add_const_right
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β : ℝ) (Λ : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    spatialSemilinearForm EOp hPD α β Λ u (fun x ↦ v x + c) =
      spatialSemilinearForm EOp hPD α β Λ u v := by
  simp only [spatialSemilinearForm_def, dispSymmStrain_add_const]

/-- **Assumption A2 (Pure-Traction Static Equilibrium Compatibility).** If `u` solves the weak
formulation `a(u; w) = L(w)` on a pure-traction test space closed under constant translations,
then the net external virtual work vanishes on every constant translation `c`:
`∫_Λ ⟨f, c⟩ dx + ∫_{Γ_N} ⟨g, c⟩ dμ_N = 0`. -/
theorem pureTractionEquilibrium_of_spatialWeakSol
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β : ℝ) (Λ ΓN : Set (EuclideanSpace ℝ (Fin 2)))
    (μN : Measure (EuclideanSpace ℝ (Fin 2)))
    (f g u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hsol : ∀ c : EuclideanSpace ℝ (Fin 2),
      spatialSemilinearForm EOp hPD α β Λ u (fun _ ↦ c) =
        spatialLoadFunctional Λ ΓN μN f g (fun _ ↦ c))
    (c : EuclideanSpace ℝ (Fin 2)) :
    (∫ x in Λ, ⟪f x, c⟫_ℝ) + (∫ x in ΓN, ⟪g x, c⟫_ℝ ∂μN) = 0 := by
  have h0 : spatialSemilinearForm EOp hPD α β Λ u 0 = 0 := by
    simp [spatialSemilinearForm_def]
  have hc := hsol c
  have htr : spatialSemilinearForm EOp hPD α β Λ u (fun _ ↦ c) =
      spatialSemilinearForm EOp hPD α β Λ u 0 := by
    simpa using spatialSemilinearForm_add_const_right EOp hPD α β Λ u 0 c
  rw [htr, h0, spatialLoadFunctional_def] at hc
  exact hc.symm

/-- **Finite Element Cell Assembly for `a(u_h; v_h)`.** Over any finite
partition of `Λ` into pairwise disjoint measurable cells `K i` (`i ∈ s`), the global internal
virtual work equals the sum of element integrals. -/
theorem spatialSemilinearForm_sum_cells
    {ι : Type*} (s : Finset ι)
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β : ℝ) (K : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hmeas : ∀ i ∈ s, MeasurableSet (K i))
    (hdisj : (s : Set ι).PairwiseDisjoint K)
    (hint : ∀ i ∈ s, IntegrableOn
      (fun x ↦ ⟪hyperelasticStress EOp hPD α β (dispSymmStrain u x), dispSymmStrain v x⟫_ℝ)
      (K i) volume) :
    spatialSemilinearForm EOp hPD α β (⋃ i ∈ s, K i) u v =
      ∑ i ∈ s, spatialSemilinearForm EOp hPD α β (K i) u v := by
  simp only [spatialSemilinearForm_def]
  exact integral_biUnion_finset s hmeas hdisj hint

/-- **Finite Element Cell and Edge Assembly for `L(v_h)`.** Over finite
disjoint partitions `{K_i}_{i ∈ s}` of the domain and `{e_j}_{j ∈ t}` of the Neumann boundary,
the external load functional decomposes into element and boundary-edge integrals. -/
theorem spatialLoadFunctional_sum_cells
    {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (K : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (e : κ → Set (EuclideanSpace ℝ (Fin 2)))
    (μN : Measure (EuclideanSpace ℝ (Fin 2)))
    (f g v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hK_meas : ∀ i ∈ s, MeasurableSet (K i))
    (hK_disj : (s : Set ι).PairwiseDisjoint K)
    (he_meas : ∀ j ∈ t, MeasurableSet (e j))
    (he_disj : (t : Set κ).PairwiseDisjoint e)
    (hf_int : ∀ i ∈ s, IntegrableOn (fun x ↦ ⟪f x, v x⟫_ℝ) (K i) volume)
    (hg_int : ∀ j ∈ t, IntegrableOn (fun x ↦ ⟪g x, v x⟫_ℝ) (e j) μN) :
    spatialLoadFunctional (⋃ i ∈ s, K i) (⋃ j ∈ t, e j) μN f g v =
      (∑ i ∈ s, ∫ x in K i, ⟪f x, v x⟫_ℝ) +
        (∑ j ∈ t, ∫ x in e j, ⟪g x, v x⟫_ℝ ∂μN) := by
  simp only [spatialLoadFunctional_def]
  rw [integral_biUnion_finset s hK_meas hK_disj hf_int,
    integral_biUnion_finset t he_meas he_disj hg_int]

/-- Pointwise symmetric strain of the smooth uniform vertical compression field
`uniformCompressionDisp c ν` (`(x, y) ↦ (ν * c * x, -c * y)`). -/
theorem dispSymmStrain_uniformCompressionDisp (c ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dispSymmStrain (uniformCompressionDisp c ν) x = mkSymm (isSymm_of_fin2 (ν * c) (-c) 0) := by
  let Llin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ pt2 (ν * c * v 0) (-c * v 1)
      map_add' := fun v w ↦ by
        ext i; fin_cases i <;> simp [pt2_def] <;> ring
      map_smul' := fun r v ↦ by
        ext i; fin_cases i <;> simp [pt2_def] <;> ring }
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Llin.toContinuousLinearMap
  have hfun : uniformCompressionDisp c ν = fun y ↦ L y := by
    ext y i
    fin_cases i <;> simp [L, Llin, pt2_def]
  have hfderiv : fderiv ℝ (uniformCompressionDisp c ν) x = L := by
    rw [hfun]; exact L.fderiv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dispSymmStrain_def, linearizedStrainField_def, Matrix.infinitesimalStrain_def,
      displacementMatrix_deformedPosition, deformationMatrix_apply_eq_fderiv,
      hfderiv, L, Llin, pt2_def, mkSymm_def] <;> ring

/-- Exact total elastic strain energy `(1 / 2) * (2 * μ + lam) * c ^ 2` of the linear-elastic
(`β = 0`) laterally constrained (`ν = 0`) uniform vertical compression displacement
`uniformCompressionDisp c 0` on the unit-area cracked plate `crackedPlateDomain`. -/
theorem storedEnergy_crackedPlateDomain_uniformCompression_isotropic
    {μ lam α c : ℝ} (hPD : IsSymmPosDefOp (orthotropicElasticity (d := 2) μ lam 0 0)) :
    (∫ x in crackedPlateDomain,
        hyperelasticStoredEnergy (orthotropicElasticity (d := 2) μ lam 0 0) hPD α 0
          (dispSymmStrain (uniformCompressionDisp c 0) x)) =
      (1 / 2 : ℝ) * (2 * μ + lam) * c ^ 2 := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      hyperelasticStoredEnergy (orthotropicElasticity (d := 2) μ lam 0 0) hPD α 0
        (dispSymmStrain (uniformCompressionDisp c 0) x) =
        (1 / 2 : ℝ) * (2 * μ + lam) * c ^ 2 := by
    intro x
    rw [dispSymmStrain_uniformCompressionDisp, hyperelasticStoredEnergy_zero_beta,
      inner_orthotropicElasticity_self]
    have hnorm : ‖mkSymm (isSymm_of_fin2 (0 * c) (-c) 0)‖ ^ 2 = c ^ 2 := by
      rw [norm_sq_symmTensor_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
      simp
    rw [hnorm]
    simp [symmTrace_mkSymm, Matrix.trace, Fin.sum_univ_two]
    ring
  simp_rw [hpt]
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_crackedPlateDomain,
    ENNReal.toReal_one, one_mul]

end SpatialWeakForm

/-! ### Hilbert-space and conforming Galerkin well-posedness via Browder–Minty -/

section WeakFormWellPosedness

/-- Strain coercivity (Korn-type inequality) of a linear strain operator `εOp : H →L[ℝ] W` on a
test subspace `V₀ : Submodule ℝ H` with coercivity modulus `cK > 0`. -/
def IsStrainCoerciveOn {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (εOp : H →L[ℝ] W) (V₀ : Submodule ℝ H) (cK : ℝ) : Prop :=
  0 < cK ∧ ∀ v ∈ V₀, cK * ‖v‖ ^ 2 ≤ ‖εOp v‖ ^ 2

theorem isStrainCoerciveOn_def {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (εOp : H →L[ℝ] W) (V₀ : Submodule ℝ H) (cK : ℝ) :
    IsStrainCoerciveOn εOp V₀ cK = (0 < cK ∧ ∀ v ∈ V₀, cK * ‖v‖ ^ 2 ≤ ‖εOp v‖ ^ 2) := by rfl

/-- Nemytskii `L²` stress operator mapping a square-integrable symmetric strain field
`φ ∈ Lp (SymmTensor 2) 2 μ` to `x ↦ clampedHyperelasticStress EOp hPD α β δ (φ x)`. -/
noncomputable def clampedStressL2
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (φ : Lp (SymmTensor 2) 2 μ) : Lp (SymmTensor 2) 2 μ :=
  MemLp.toLp (fun x ↦ clampedHyperelasticStress EOp hPD α β δ (φ x)) <| by
    let L : ℝ := maxEig EOp hPD * (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α))
    have hcont : Continuous (clampedHyperelasticStress EOp hPD α β δ) :=
      (lipschitzWith_clampedHyperelasticStress EOp hPD hα hβ hδ₀ hδ₁).continuous
    have haesm : AEStronglyMeasurable
        (fun x ↦ clampedHyperelasticStress EOp hPD α β δ (φ x)) μ :=
      hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable φ)
    refine (Lp.memLp φ).of_le_mul (c := L) haesm (ae_of_all μ fun x ↦ ?_)
    have hlip := norm_clampedHyperelasticStress_sub_le EOp hPD hα hβ hδ₀ hδ₁ (φ x) 0
    simpa only [clampedHyperelasticStress_zero_right, sub_zero] using hlip

/-- Pointwise a.e. evaluation of `clampedStressL2`. -/
theorem clampedStressL2_ae_eq
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (φ : Lp (SymmTensor 2) 2 μ) :
    clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ =ᵐ[μ]
      fun x ↦ clampedHyperelasticStress EOp hPD α β δ (φ x) :=
  MemLp.coeFn_toLp _

/-- Global Lipschitz bound for `clampedStressL2` on `Lp (SymmTensor 2) 2 μ`. -/
theorem norm_clampedStressL2_sub_le
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (φ₁ φ₂ : Lp (SymmTensor 2) 2 μ) :
    ‖clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₁ -
        clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₂‖ ≤
      maxEig EOp hPD * (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α)) * ‖φ₁ - φ₂‖ := by
  let L : ℝ := maxEig EOp hPD * (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α))
  have hae_diff := (Lp.coeFn_sub
    (clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₁)
    (clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₂)).symm
  have hae_le : ∀ᵐ x ∂μ,
      ‖(clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₁ -
        clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₂) x‖ ≤ L * ‖(φ₁ - φ₂) x‖ := by
    filter_upwards [hae_diff, clampedStressL2_ae_eq EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₁,
      clampedStressL2_ae_eq EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₂, Lp.coeFn_sub φ₁ φ₂] with
      x hsub h1 h2 hφ
    rw [← hsub, Pi.sub_apply, h1, h2, hφ, Pi.sub_apply]
    exact norm_clampedHyperelasticStress_sub_le EOp hPD hα hβ hδ₀ hδ₁ (φ₁ x) (φ₂ x)
  exact Lp.norm_le_mul_norm_of_ae_le_mul hae_le

/-- Strong monotonicity of `clampedStressL2` on `Lp (SymmTensor 2) 2 μ`:
`minEig EOp hPD * ‖φ₁ - φ₂‖ ^ 2 ≤ ⟪clampedStressL2 φ₁ - clampedStressL2 φ₂, φ₁ - φ₂⟫_ℝ`. -/
theorem minEig_mul_norm_sq_le_inner_clampedStressL2
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (φ₁ φ₂ : Lp (SymmTensor 2) 2 μ) :
    minEig EOp hPD * ‖φ₁ - φ₂‖ ^ 2 ≤
      ⟪clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₁ -
        clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₂, φ₁ - φ₂⟫_ℝ := by
  have hae_le : ∀ᵐ x ∂μ,
      minEig EOp hPD * ‖(φ₁ - φ₂) x‖ ^ 2 ≤
        ⟪(clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₁ -
          clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₂) x, (φ₁ - φ₂) x⟫_ℝ := by
    filter_upwards [Lp.coeFn_sub
      (clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₁)
      (clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₂),
      clampedStressL2_ae_eq EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₁,
      clampedStressL2_ae_eq EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₂, Lp.coeFn_sub φ₁ φ₂] with
      x hsub h1 h2 hφ
    rw [hsub, Pi.sub_apply, h1, h2, hφ, Pi.sub_apply]
    exact minEig_mul_norm_sq_le_inner_clampedHyperelasticStress EOp hPD hα hβ hδ₀ hδ₁ (φ₁ x) (φ₂ x)
  have hint_lhs : Integrable (fun x ↦ minEig EOp hPD * ‖(φ₁ - φ₂) x‖ ^ 2) μ :=
    (MeasureTheory.MemLp.integrable_sq (Lp.memLp (φ₁ - φ₂)).norm).const_mul _
  have hint_rhs : Integrable
      (fun x ↦ ⟪(clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₁ -
        clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ φ₂) x, (φ₁ - φ₂) x⟫_ℝ) μ :=
    L2.integrable_inner _ _
  rw [L2.inner_def]
  have hmono := integral_mono_ae hint_lhs hint_rhs hae_le
  rw [integral_const_mul] at hmono
  have hnorm_sq : ∫ x, ‖(φ₁ - φ₂) x‖ ^ 2 ∂μ = ‖φ₁ - φ₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
    exact (real_inner_self_eq_norm_sq _).symm
  rwa [hnorm_sq] at hmono

/-- Dual-valued nonlinear weak-form operator `A_δ : H → StrongDual ℝ H` defined by
`A_δ(u)(w) = ∫_Λ ⟨σ_δ(ε(u)(x)), ε(w)(x)⟩ dx`. -/
noncomputable def clampedWeakFormOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ))
    (u : H) : StrongDual ℝ H :=
  (innerSL ℝ (clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u))).comp εOp

/-- Integral formula for `clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u w`. -/
theorem clampedWeakFormOp_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ))
    (u w : H) :
    clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u w =
      ∫ x in Λ, ⟪clampedHyperelasticStress EOp hPD α β δ (εOp u x), εOp w x⟫_ℝ := by
  change ⟪clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u), εOp w⟫_ℝ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [clampedStressL2_ae_eq EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u)] with x hx
  rw [hx]

/-- Sub-limiting exactness: whenever `β * ‖𝔼^{1/2}[ε(u)(x)]‖ ≤ 1 - δ` for a.e. `x ∈ Λ`,
`clampedWeakFormOp` coincides identically with the unclamped hyperelastic integral weak form. -/
theorem clampedWeakFormOp_apply_eq_integral_hyperelasticStress
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ))
    {u : H}
    (hsub : ∀ᵐ x ∂(volume.restrict Λ), β * ‖sqrtOp EOp hPD (εOp u x)‖ ≤ 1 - δ)
    (w : H) :
    clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u w =
      ∫ x in Λ, ⟪hyperelasticStress EOp hPD α β (εOp u x), εOp w x⟫_ℝ := by
  rw [clampedWeakFormOp_apply]
  refine integral_congr_ae ?_
  filter_upwards [hsub] with x hx
  rw [clampedHyperelasticStress_eq_hyperelasticStress EOp hPD α hβ hx]

/-- Global Lipschitz continuity of `clampedWeakFormOp : H → StrongDual ℝ H`. -/
theorem lipschitzWith_clampedWeakFormOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ)) :
    LipschitzWith
      (Real.toNNReal (maxEig EOp hPD * (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α)) * ‖εOp‖ ^ 2))
      (clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp) := by
  let L : ℝ := maxEig EOp hPD * (1 - (1 - δ) ^ α) ^ (-(1 + 1 / α))
  have h1m_pos : 0 < 1 - (1 - δ) ^ α := by
    have hpow : (1 - δ) ^ α < 1 := Real.rpow_lt_one (by linarith) (by linarith) hα
    linarith
  have hL_nn : 0 ≤ L := mul_nonneg (maxEig_pos EOp hPD).le (Real.rpow_nonneg h1m_pos.le _)
  have hC_nn : 0 ≤ L * ‖εOp‖ ^ 2 := mul_nonneg hL_nn (sq_nonneg _)
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [Real.coe_toNNReal _ hC_nn, dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_nn (norm_nonneg _)) fun w ↦ ?_
  have hdiff : (clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₁ -
      clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₂) w =
      ⟪clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u₁) -
        clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u₂), εOp w⟫_ℝ := by
    simp [clampedWeakFormOp, inner_sub_left]
  rw [hdiff, Real.norm_eq_abs]
  calc |⟪clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u₁) -
          clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u₂), εOp w⟫_ℝ|
      ≤ ‖clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u₁) -
          clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u₂)‖ * ‖εOp w‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (L * ‖εOp u₁ - εOp u₂‖) * (‖εOp‖ * ‖w‖) :=
        mul_le_mul (norm_clampedStressL2_sub_le EOp hPD α β δ hα hβ hδ₀ hδ₁ _ _)
          (εOp.le_opNorm w) (norm_nonneg _) (mul_nonneg hL_nn (norm_nonneg _))
    _ = (L * ‖εOp (u₁ - u₂)‖) * (‖εOp‖ * ‖w‖) := by rw [map_sub]
    _ ≤ (L * (‖εOp‖ * ‖u₁ - u₂‖)) * (‖εOp‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (εOp.le_opNorm _) hL_nn)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = L * ‖εOp‖ ^ 2 * ‖u₁ - u₂‖ * ‖w‖ := by ring

/-- Global hemicontinuity of `clampedWeakFormOp`. -/
theorem isHemicontinuousDual_clampedWeakFormOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ)) :
    IsHemicontinuousDual (clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp) :=
  isHemicontinuousDual_of_continuous
    (lipschitzWith_clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp).continuous

/-- Strong monotonicity of `clampedWeakFormOp` on the affine trial manifold `{u : H | u - u₀ ∈ V₀}`
with modulus `minEig EOp hPD * cK > 0`. -/
theorem isStronglyMonotoneDualOn_clampedWeakFormOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ))
    {V₀ : Submodule ℝ H} {cK : ℝ} (hcoerc : IsStrainCoerciveOn εOp V₀ cK) (u₀ : H) :
    IsStronglyMonotoneDualOn (clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp)
      {u : H | u - u₀ ∈ V₀} (minEig EOp hPD * cK) := by
  rw [isStronglyMonotoneDualOn_iff]
  intro u₁ hu₁ u₂ hu₂
  have hmem : u₁ - u₂ ∈ V₀ := by
    have hrew : u₁ - u₂ = (u₁ - u₀) - (u₂ - u₀) := by abel
    exact hrew ▸ V₀.sub_mem hu₁ hu₂
  have hdiff : (clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₁ -
      clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₂) (u₁ - u₂) =
      ⟪clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u₁) -
        clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u₂), εOp u₁ - εOp u₂⟫_ℝ := by
    simp only [sub_apply, clampedWeakFormOp, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, map_sub, inner_sub_left, inner_sub_right]
  rw [hdiff]
  calc minEig EOp hPD * cK * ‖u₁ - u₂‖ ^ 2
      = minEig EOp hPD * (cK * ‖u₁ - u₂‖ ^ 2) := by ring
    _ ≤ minEig EOp hPD * ‖εOp (u₁ - u₂)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hcoerc.2 (u₁ - u₂) hmem) (minEig_pos EOp hPD).le
    _ = minEig EOp hPD * ‖εOp u₁ - εOp u₂‖ ^ 2 := by rw [map_sub]
    _ ≤ ⟪clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u₁) -
          clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u₂), εOp u₁ - εOp u₂⟫_ℝ :=
        minEig_mul_norm_sq_le_inner_clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ _ _

/-- **Existence and Uniqueness of Continuous and Discrete Weak Solutions (`Theorem 3.1`,
`\label{thm:existence}` & `Section 4.2`).** On any real Hilbert space
`H` (representing `(H¹(Λ))²` or a conforming finite-dimensional Galerkin subspace `V_h`), closed
test subspace `V₀` satisfying strain coercivity (`IsStrainCoerciveOn`), Dirichlet lift `u₀ : H`,
and load functional `ℓ : StrongDual ℝ V₀`, there exists a unique solution `u ∈ u₀ + V₀` to the
variational equation `∀ w : V₀, clampedWeakFormOp ... u w = ℓ w`. -/
theorem existsUnique_clampedWeakFormSol
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ))
    {V₀ : Submodule ℝ H} (hV₀ : IsClosed (V₀ : Set H))
    {cK : ℝ} (hcoerc : IsStrainCoerciveOn εOp V₀ cK)
    (u₀ : H) (ℓ : StrongDual ℝ V₀) :
    ∃! u : H, u - u₀ ∈ V₀ ∧
      ∀ w : V₀, clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u (w : H) = ℓ w := by
  have hmod : 0 < minEig EOp hPD * cK := mul_pos (minEig_pos EOp hPD) hcoerc.1
  have hhemi :=
    (isHemicontinuousDual_clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp).isHemicontinuousDualOn
      {u : H | u - u₀ ∈ V₀}
  have hstrong :=
    isStronglyMonotoneDualOn_clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hcoerc u₀
  have hcoercDual := hstrong.isDualCoerciveOn hmod (by simp : u₀ ∈ {u : H | u - u₀ ∈ V₀})
  exact existsUnique_hilbert_affine_subspace_variational_eq hV₀ u₀ hhemi
    (hstrong.isStrictlyMonotoneDualOn hmod) hcoercDual ℓ

/-- **A Priori Stability Estimate.** Every solution `u ∈ u₀ + V₀`
of `clampedWeakFormOp ... u w = ℓ w` satisfies
`(minEig EOp hPD * cK) * ‖u - u₀‖ ≤ ‖ℓ‖ + ‖clampedWeakFormOp ... u₀‖`. -/
theorem norm_sub_le_of_clampedWeakFormSol
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ))
    {V₀ : Submodule ℝ H} {cK : ℝ} (hcoerc : IsStrainCoerciveOn εOp V₀ cK)
    {u₀ u : H} {ℓ : StrongDual ℝ V₀}
    (hu_mem : u - u₀ ∈ V₀)
    (hu_sol : ∀ w : V₀, clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u (w : H) = ℓ w) :
    minEig EOp hPD * cK * ‖u - u₀‖ ≤
      ‖ℓ‖ + ‖clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₀‖ := by
  let w : V₀ := ⟨u - u₀, hu_mem⟩
  have hstrong :=
    isStronglyMonotoneDualOn_clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hcoerc u₀
  have hsm := (isStronglyMonotoneDualOn_iff.mp hstrong) hu_mem
    (by simp : u₀ ∈ {v : H | v - u₀ ∈ V₀})
  have heq : (clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u -
      clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₀) (u - u₀) =
      ℓ w - clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₀ (u - u₀) := by
    simp [w, hu_sol w]
  rw [heq] at hsm
  have hrhs : ℓ w - clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₀ (u - u₀) ≤
      (‖ℓ‖ + ‖clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₀‖) * ‖u - u₀‖ := by
    have h1 : ℓ w ≤ ‖ℓ‖ * ‖u - u₀‖ := (le_abs_self _).trans (ℓ.le_opNorm w)
    have h2 : -clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₀ (u - u₀) ≤
        ‖clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₀‖ * ‖u - u₀‖ :=
      (neg_le_abs _).trans ((clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₀).le_opNorm _)
    linarith
  rcases eq_or_ne (u - u₀) 0 with h0 | hne
  · simp only [h0, norm_zero, mul_zero]; positivity
  · have hpos : 0 < ‖u - u₀‖ := norm_pos_iff.mpr hne
    have hquad : minEig EOp hPD * cK * ‖u - u₀‖ * ‖u - u₀‖ ≤
        (‖ℓ‖ + ‖clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₀‖) * ‖u - u₀‖ := by
      calc minEig EOp hPD * cK * ‖u - u₀‖ * ‖u - u₀‖
          = minEig EOp hPD * cK * ‖u - u₀‖ ^ 2 := by ring
        _ ≤ ℓ w - clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₀ (u - u₀) := hsm
        _ ≤ (‖ℓ‖ + ‖clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u₀‖) * ‖u - u₀‖ := hrhs
    exact le_of_mul_le_mul_right hquad hpos

end WeakFormWellPosedness

/-! ### Picard's iterative scheme and geometric contraction convergence -/

section PicardIteration

/-- Residual functional `ℛ(u; w) = A(u)(w) - ℓ(w)`. -/
def weakFormResidual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {V₀ : Submodule ℝ H} (A : H → StrongDual ℝ H) (ℓ : StrongDual ℝ V₀)
    (u : H) (w : V₀) : ℝ :=
  A u (w : H) - ℓ w

theorem weakFormResidual_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {V₀ : Submodule ℝ H} (A : H → StrongDual ℝ H) (ℓ : StrongDual ℝ V₀)
    (u : H) (w : V₀) :
    weakFormResidual A ℓ u w = A u (w : H) - ℓ w := by rfl

/-- Frozen-secant linearized stress tensor `clampedSecant α β δ ‖𝔼^{1/2}[ζ]‖ • 𝔼[ε]`. -/
noncomputable def frozenSecantStress
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (ζ ε : SymmTensor 2) : SymmTensor 2 :=
  clampedSecant α β δ ‖sqrtOp EOp hPD ζ‖ • EOp ε

theorem frozenSecantStress_self
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (ε : SymmTensor 2) :
    frozenSecantStress EOp hPD α β δ ε ε = clampedHyperelasticStress EOp hPD α β δ ε :=
  (clampedHyperelasticStress_eq_smul_EOp EOp hPD α β δ ε).symm

theorem frozenSecantStress_zero_left
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    {α β δ : ℝ} (hβ : 0 ≤ β) (hδ₁ : δ ≤ 1) (ε : SymmTensor 2) :
    frozenSecantStress EOp hPD α β δ 0 ε = EOp ε := by
  have h0 : clampedSecant α β δ 0 = 1 := by
    rw [clampedSecant_def]
    split_ifs with hβ0
    · rfl
    · have hmin : min |0| ((1 - δ) / β) = 0 := by
        rw [abs_zero]
        exact min_eq_left (div_nonneg (sub_nonneg.mpr hδ₁) hβ)
      rw [hmin, hyperelasticSecant_zero_right]
  simp [frozenSecantStress, h0]

private lemma continuous_clampedSecant
    {α β δ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    Continuous (clampedSecant α β δ) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have heq : clampedSecant α 0 δ = fun _ ↦ 1 := by
      ext s; simp [clampedSecant_def]
    exact heq ▸ continuous_const
  · have hmin : Continuous (fun s : ℝ ↦ min |s| ((1 - δ) / β)) :=
      continuous_abs.min continuous_const
    have hbase : Continuous (fun s : ℝ ↦ 1 - (β * min |s| ((1 - δ) / β)) ^ α) :=
      continuous_const.sub ((continuous_const.mul hmin).rpow_const fun _ ↦ Or.inr hα.le)
    refine ((hbase.rpow_const (p := -(1 / α)) fun s ↦ Or.inl ?_).congr fun s ↦ ?_)
    · have hbm : β * min |s| ((1 - δ) / β) ≤ 1 - δ := by
        calc β * min |s| ((1 - δ) / β)
            ≤ β * ((1 - δ) / β) := mul_le_mul_of_nonneg_left (min_le_right _ _) hβ_pos.le
          _ = 1 - δ := mul_div_cancel₀ _ hβ_pos.ne'
      have hlt1 : β * min |s| ((1 - δ) / β) < 1 := lt_of_le_of_lt hbm (by linarith)
      have hpow : (β * min |s| ((1 - δ) / β)) ^ α < 1 :=
        Real.rpow_lt_one (mul_nonneg hβ_pos.le
          (le_min (abs_nonneg _) (div_nonneg (sub_nonneg.mpr hδ₁.le) hβ_pos.le)))
          hlt1 hα
      exact (sub_pos.mpr hpow).ne'
    · simp only [clampedSecant_def, hβ_pos.ne', ↓reduceIte,
        hyperelasticSecant_of_nonneg hα
          (le_min (abs_nonneg _) (div_nonneg (sub_nonneg.mpr hδ₁.le) hβ_pos.le))]

/-- Frozen-secant `L²` stress field at linearization state `ζ` applied to strain `φ`. -/
noncomputable def frozenSecantL2
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (ζ φ : Lp (SymmTensor 2) 2 μ) : Lp (SymmTensor 2) 2 μ :=
  MemLp.toLp (fun x ↦ frozenSecantStress EOp hPD α β δ (ζ x) (φ x)) <| by
    let M : ℝ := maxEig EOp hPD * (1 - (1 - δ) ^ α) ^ (-(1 / α))
    have h1m_pos : 0 < 1 - (1 - δ) ^ α := by
      have hpow : (1 - δ) ^ α < 1 := Real.rpow_lt_one (by linarith) (by linarith) hα
      linarith
    have hsec_cont :
        Continuous (fun η : SymmTensor 2 ↦ clampedSecant α β δ ‖sqrtOp EOp hPD η‖) :=
      (continuous_clampedSecant hα hβ hδ₀ hδ₁).comp (sqrtOp EOp hPD).continuous.norm
    have hEOp_cont : Continuous (fun η : SymmTensor 2 ↦ EOp η) :=
      EOp.toContinuousLinearMap.continuous
    have haesm : AEStronglyMeasurable
        (fun x ↦ frozenSecantStress EOp hPD α β δ (ζ x) (φ x)) μ :=
      (hsec_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ζ)).smul
        (hEOp_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable φ))
    refine (Lp.memLp φ).of_le_mul (c := M) haesm (ae_of_all μ fun x ↦ ?_)
    have hsec_nn : 0 ≤ clampedSecant α β δ ‖sqrtOp EOp hPD (ζ x)‖ :=
      zero_le_one.trans (one_le_clampedSecant hα hβ hδ₀ hδ₁ _)
    have hsec_le := clampedSecant_le hα hβ hδ₀ hδ₁ ‖sqrtOp EOp hPD (ζ x)‖
    calc ‖frozenSecantStress EOp hPD α β δ (ζ x) (φ x)‖
        = clampedSecant α β δ ‖sqrtOp EOp hPD (ζ x)‖ * ‖EOp (φ x)‖ := by
          rw [frozenSecantStress, norm_smul, Real.norm_of_nonneg hsec_nn]
      _ ≤ (1 - (1 - δ) ^ α) ^ (-(1 / α)) * (maxEig EOp hPD * ‖φ x‖) :=
          mul_le_mul hsec_le (norm_EOp_le EOp hPD (φ x)) (norm_nonneg _)
            (Real.rpow_nonneg h1m_pos.le _)
      _ = M * ‖φ x‖ := by dsimp only [M]; ring

private lemma frozenSecantL2_ae_eq
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (ζ φ : Lp (SymmTensor 2) 2 μ) :
    frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ ζ φ =ᵐ[μ]
      fun x ↦ frozenSecantStress EOp hPD α β δ (ζ x) (φ x) :=
  MemLp.coeFn_toLp _

/-- Frozen-secant linearized dual operator `A_lin(z; u) : StrongDual ℝ H` in Algorithm 5.1. -/
noncomputable def picardLinearOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ))
    (z u : H) : StrongDual ℝ H :=
  (innerSL ℝ (frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u))).comp εOp

/-- Consistency of the Picard linearization at `z = u`:
`picardLinearOp ... u u = clampedWeakFormOp ... u`. -/
theorem picardLinearOp_self
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ))
    (u : H) :
    picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u u =
      clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u := by
  ext w
  change ⟪frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u) (εOp u), εOp w⟫_ℝ =
    ⟪clampedStressL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u), εOp w⟫_ℝ
  congr 1
  apply Lp.ext
  filter_upwards [frozenSecantL2_ae_eq EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u) (εOp u),
    clampedStressL2_ae_eq EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp u)] with x h1 h2
  rw [h1, h2, frozenSecantStress_self]

/-- **Unique Solvability of Each Picard Linearization Step (`Algorithm 5.1`).** For every frozen
state `z : H`, Dirichlet lift `u₀ : H`, and load
functional `ℓ : StrongDual ℝ V₀`, the frozen-secant linear variational problem admits a unique
solution `u_next ∈ u₀ + V₀`. -/
theorem existsUnique_picardStep
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ))
    {V₀ : Submodule ℝ H} (hV₀ : IsClosed (V₀ : Set H))
    {cK : ℝ} (hcoerc : IsStrainCoerciveOn εOp V₀ cK)
    (u₀ : H) (ℓ : StrongDual ℝ V₀) (z : H) :
    ∃! u_next : H, u_next - u₀ ∈ V₀ ∧
      ∀ w : V₀, picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z u_next (w : H) = ℓ w := by
  let M : ℝ := maxEig EOp hPD * (1 - (1 - δ) ^ α) ^ (-(1 / α))
  have h1m_pos : 0 < 1 - (1 - δ) ^ α := by
    have hpow : (1 - δ) ^ α < 1 := Real.rpow_lt_one (by linarith) (by linarith) hα
    linarith
  have hM_nn : 0 ≤ M := mul_nonneg (maxEig_pos EOp hPD).le (Real.rpow_nonneg h1m_pos.le _)
  let A : H → StrongDual ℝ H := picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z
  have hA_lip : LipschitzWith (Real.toNNReal (M * ‖εOp‖ ^ 2)) A := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
    rw [Real.coe_toNNReal _ (mul_nonneg hM_nn (sq_nonneg _)), dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hM_nn (sq_nonneg _)) (norm_nonneg _)) fun w ↦ ?_
    have hdiff : (A u₁ - A u₂) w =
        ⟪frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₁) -
          frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₂), εOp w⟫_ℝ := by
      simp [A, picardLinearOp, inner_sub_left]
    have hae_le : ∀ᵐ x ∂(volume.restrict Λ),
        ‖(frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₁) -
          frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₂)) x‖ ≤
          M * ‖(εOp u₁ - εOp u₂) x‖ := by
      filter_upwards [Lp.coeFn_sub
        (frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₁))
        (frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₂)),
        frozenSecantL2_ae_eq EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₁),
        frozenSecantL2_ae_eq EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₂),
        Lp.coeFn_sub (εOp u₁) (εOp u₂)] with
        x hsub h1 h2 hφ
      rw [hsub, Pi.sub_apply, h1, h2, hφ, Pi.sub_apply]
      have hsec_nn : 0 ≤ clampedSecant α β δ ‖sqrtOp EOp hPD (εOp z x)‖ :=
        zero_le_one.trans (one_le_clampedSecant hα hβ hδ₀ hδ₁ _)
      have hsec_le := clampedSecant_le hα hβ hδ₀ hδ₁ ‖sqrtOp EOp hPD (εOp z x)‖
      have hlin : frozenSecantStress EOp hPD α β δ (εOp z x) (εOp u₁ x) -
          frozenSecantStress EOp hPD α β δ (εOp z x) (εOp u₂ x) =
          clampedSecant α β δ ‖sqrtOp EOp hPD (εOp z x)‖ • EOp (εOp u₁ x - εOp u₂ x) := by
        simp only [frozenSecantStress, map_sub, smul_sub]
      rw [hlin, norm_smul, Real.norm_of_nonneg hsec_nn]
      calc clampedSecant α β δ ‖sqrtOp EOp hPD (εOp z x)‖ * ‖EOp (εOp u₁ x - εOp u₂ x)‖
          ≤ (1 - (1 - δ) ^ α) ^ (-(1 / α)) * (maxEig EOp hPD * ‖εOp u₁ x - εOp u₂ x‖) :=
            mul_le_mul hsec_le (norm_EOp_le EOp hPD _) (norm_nonneg _)
              (Real.rpow_nonneg h1m_pos.le _)
        _ = M * ‖εOp u₁ x - εOp u₂ x‖ := by dsimp only [M]; ring
    have hnorm_L2 : ‖frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₁) -
        frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₂)‖ ≤ M * ‖εOp (u₁ - u₂)‖ := by
      rw [map_sub]
      exact Lp.norm_le_mul_norm_of_ae_le_mul hae_le
    rw [hdiff, Real.norm_eq_abs]
    calc |⟪frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₁) -
            frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₂), εOp w⟫_ℝ|
        ≤ ‖frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₁) -
            frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₂)‖ * ‖εOp w‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (M * ‖εOp (u₁ - u₂)‖) * (‖εOp‖ * ‖w‖) :=
          mul_le_mul hnorm_L2 (εOp.le_opNorm w) (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg _))
      _ ≤ (M * (‖εOp‖ * ‖u₁ - u₂‖)) * (‖εOp‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (εOp.le_opNorm _) hM_nn)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = M * ‖εOp‖ ^ 2 * ‖u₁ - u₂‖ * ‖w‖ := by ring
  have hstrong : IsStronglyMonotoneDualOn A {u : H | u - u₀ ∈ V₀} (minEig EOp hPD * cK) := by
    rw [isStronglyMonotoneDualOn_iff]
    intro u₁ hu₁ u₂ hu₂
    have hmem : u₁ - u₂ ∈ V₀ := by
      have hrew : u₁ - u₂ = (u₁ - u₀) - (u₂ - u₀) := by abel
      exact hrew ▸ V₀.sub_mem hu₁ hu₂
    have hdiff : (A u₁ - A u₂) (u₁ - u₂) =
        ⟪frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₁) -
          frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₂), εOp u₁ - εOp u₂⟫_ℝ := by
      simp only [sub_apply, A, picardLinearOp, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, map_sub, inner_sub_left, inner_sub_right]
    have hae_ge : ∀ᵐ x ∂(volume.restrict Λ),
        minEig EOp hPD * ‖(εOp u₁ - εOp u₂) x‖ ^ 2 ≤
          ⟪(frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₁) -
            frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₂)) x,
            (εOp u₁ - εOp u₂) x⟫_ℝ := by
      filter_upwards [Lp.coeFn_sub
        (frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₁))
        (frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₂)),
        frozenSecantL2_ae_eq EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₁),
        frozenSecantL2_ae_eq EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₂),
        Lp.coeFn_sub (εOp u₁) (εOp u₂)] with x hsub h1 h2 hφ
      rw [hsub, Pi.sub_apply, h1, h2, hφ, Pi.sub_apply]
      have hlin : frozenSecantStress EOp hPD α β δ (εOp z x) (εOp u₁ x) -
          frozenSecantStress EOp hPD α β δ (εOp z x) (εOp u₂ x) =
          clampedSecant α β δ ‖sqrtOp EOp hPD (εOp z x)‖ • EOp (εOp u₁ x - εOp u₂ x) := by
        simp only [frozenSecantStress, map_sub, smul_sub]
      rw [hlin, real_inner_smul_left]
      have hsec_ge : 1 ≤ clampedSecant α β δ ‖sqrtOp EOp hPD (εOp z x)‖ :=
        one_le_clampedSecant hα hβ hδ₀ hδ₁ _
      have hE_ge := minEig_mul_norm_sq_le_inner EOp hPD (εOp u₁ x - εOp u₂ x)
      calc minEig EOp hPD * ‖εOp u₁ x - εOp u₂ x‖ ^ 2
          = 1 * (minEig EOp hPD * ‖εOp u₁ x - εOp u₂ x‖ ^ 2) := by ring
        _ ≤ clampedSecant α β δ ‖sqrtOp EOp hPD (εOp z x)‖ *
              ⟪EOp (εOp u₁ x - εOp u₂ x), εOp u₁ x - εOp u₂ x⟫_ℝ :=
            mul_le_mul hsec_ge hE_ge
              (mul_nonneg (minEig_pos EOp hPD).le (sq_nonneg _)) (zero_le_one.trans hsec_ge)
    have hint_lhs : Integrable (fun x ↦ minEig EOp hPD * ‖(εOp u₁ - εOp u₂) x‖ ^ 2)
        (volume.restrict Λ) :=
      (MeasureTheory.MemLp.integrable_sq (Lp.memLp (εOp u₁ - εOp u₂)).norm).const_mul _
    have hint_rhs : Integrable
        (fun x ↦ ⟪(frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₁) -
          frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z) (εOp u₂)) x,
          (εOp u₁ - εOp u₂) x⟫_ℝ) (volume.restrict Λ) :=
      L2.integrable_inner _ _
    have hmono := integral_mono_ae hint_lhs hint_rhs hae_ge
    rw [integral_const_mul] at hmono
    have hnorm_sq : ∫ x in Λ, ‖(εOp u₁ - εOp u₂) x‖ ^ 2 = ‖εOp u₁ - εOp u₂‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      exact (real_inner_self_eq_norm_sq _).symm
    rw [hnorm_sq, ← L2.inner_def, ← hdiff] at hmono
    calc minEig EOp hPD * cK * ‖u₁ - u₂‖ ^ 2
        = minEig EOp hPD * (cK * ‖u₁ - u₂‖ ^ 2) := by ring
      _ ≤ minEig EOp hPD * ‖εOp (u₁ - u₂)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hcoerc.2 (u₁ - u₂) hmem) (minEig_pos EOp hPD).le
      _ = minEig EOp hPD * ‖εOp u₁ - εOp u₂‖ ^ 2 := by rw [map_sub]
      _ ≤ (A u₁ - A u₂) (u₁ - u₂) := hmono
  have hmod : 0 < minEig EOp hPD * cK := mul_pos (minEig_pos EOp hPD) hcoerc.1
  exact existsUnique_hilbert_affine_subspace_variational_eq hV₀ u₀
    ((isHemicontinuousDual_of_continuous hA_lip.continuous).isHemicontinuousDualOn
      {u : H | u - u₀ ∈ V₀})
    (hstrong.isStrictlyMonotoneDualOn hmod)
    (hstrong.isDualCoerciveOn hmod (by simp : u₀ ∈ {u : H | u - u₀ ∈ V₀})) ℓ

/-- Picard iteration operator `T_Picard : H → H` (`Algorithm 5.1`). -/
noncomputable def picardStep
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ))
    {V₀ : Submodule ℝ H} (hV₀ : IsClosed (V₀ : Set H))
    {cK : ℝ} (hcoerc : IsStrainCoerciveOn εOp V₀ cK)
    (u₀ : H) (ℓ : StrongDual ℝ V₀) (z : H) : H :=
  Classical.choose
    (existsUnique_picardStep EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ z)

/-- Specification of `picardStep`: `picardStep ... z - u₀ ∈ V₀` and
`∀ w : V₀, picardLinearOp ... z (picardStep ... z) w = ℓ w`. -/
theorem picardStep_spec
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ))
    {V₀ : Submodule ℝ H} (hV₀ : IsClosed (V₀ : Set H))
    {cK : ℝ} (hcoerc : IsStrainCoerciveOn εOp V₀ cK)
    (u₀ : H) (ℓ : StrongDual ℝ V₀) (z : H) :
    picardStep EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ z - u₀ ∈ V₀ ∧
      ∀ w : V₀,
        picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z
          (picardStep EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ z) (w : H) = ℓ w :=
  (Classical.choose_spec
    (existsUnique_picardStep EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ z)).1

/-- Linear-elastic initial guess `u⁰ = picardStep ... 0` (`Algorithm 5.1`, Step 1). -/
noncomputable def picardInitialGuess
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ))
    {V₀ : Submodule ℝ H} (hV₀ : IsClosed (V₀ : Set H))
    {cK : ℝ} (hcoerc : IsStrainCoerciveOn εOp V₀ cK)
    (u₀ : H) (ℓ : StrongDual ℝ V₀) : H :=
  picardStep EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ 0

/-- Fixed-point equivalence: `u` is a fixed point of `picardStep` if and only if `u ∈ u₀ + V₀`
solves the nonlinear weak formulation `∀ w : V₀, clampedWeakFormOp ... u w = ℓ w`. -/
theorem picardStep_eq_self_iff_weakFormSol
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ))
    {V₀ : Submodule ℝ H} (hV₀ : IsClosed (V₀ : Set H))
    {cK : ℝ} (hcoerc : IsStrainCoerciveOn εOp V₀ cK)
    (u₀ : H) (ℓ : StrongDual ℝ V₀) (u : H) :
    picardStep EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ u = u ↔
      u - u₀ ∈ V₀ ∧
        ∀ w : V₀, clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u (w : H) = ℓ w := by
  refine ⟨fun hfix ↦ ?_, fun hsol ↦ ?_⟩
  · have hsp := picardStep_spec EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ u
    rw [hfix] at hsp
    refine ⟨hsp.1, fun w ↦ ?_⟩
    rw [← picardLinearOp_self EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u]
    exact hsp.2 w
  · have hsol' : u - u₀ ∈ V₀ ∧
        ∀ w : V₀, picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u u (w : H) = ℓ w := by
      refine ⟨hsol.1, fun w ↦ ?_⟩
      rw [picardLinearOp_self EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u]
      exact hsol.2 w
    exact ((Classical.choose_spec
      (existsUnique_picardStep EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ u)).2 u hsol').symm

/-- **Geometric Contraction Convergence of Picard Iteration (`Algorithm 5.1`).** On any closed
invariant subset `S : Set H` on which the
frozen-secant operator varies Lipschitz-continuously in the linearization state with contraction
ratio `q < 1`, the Picard iterates `(picardStep^[n]) u_init` converge geometrically to the unique
nonlinear weak solution `u_star` at rate `q ^ n`. -/
theorem picardStep_iterate_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (EOp : SymmTensor 2 →ₗ[ℝ] SymmTensor 2) (hPD : IsSymmPosDefOp EOp)
    (α β δ : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (εOp : H →L[ℝ] Lp (SymmTensor 2) 2 (volume.restrict Λ))
    {V₀ : Submodule ℝ H} (hV₀ : IsClosed (V₀ : Set H))
    {cK : ℝ} (hcoerc : IsStrainCoerciveOn εOp V₀ cK)
    (u₀ : H) (ℓ : StrongDual ℝ V₀)
    {S : Set H} (hS_closed : IsClosed S)
    (hS_maps : MapsTo (picardStep EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ) S S)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hcontr : ∀ z₁ ∈ S, ∀ z₂ ∈ S,
      ‖picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁
          (picardStep EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ z₂) -
        picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₂
          (picardStep EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ z₂)‖ ≤
        q * (minEig EOp hPD * cK) * ‖z₁ - z₂‖)
    {u_init : H} (hu_init : u_init ∈ S) :
    ∃ u_star ∈ S,
      (u_star - u₀ ∈ V₀ ∧
        ∀ w : V₀, clampedWeakFormOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp u_star (w : H) = ℓ w) ∧
      (∀ n : ℕ,
        ‖(picardStep EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ)^[n] u_init - u_star‖ ≤
          q ^ n * ‖u_init - u_star‖) ∧
      Tendsto (fun n : ℕ ↦
        (picardStep EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ)^[n] u_init)
        atTop (𝓝 u_star) := by
  let T : H → H := picardStep EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ
  have hT_lip : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ‖T z₁ - T z₂‖ ≤ q * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have h1 := picardStep_spec EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ z₁
    have h2 := picardStep_spec EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc u₀ ℓ z₂
    have hmem : T z₁ - T z₂ ∈ V₀ := by
      have hrew : T z₁ - T z₂ = (T z₁ - u₀) - (T z₂ - u₀) := by abel
      exact hrew ▸ V₀.sub_mem h1.1 h2.1
    let w : V₀ := ⟨T z₁ - T z₂, hmem⟩
    have hmod_pos : 0 < minEig EOp hPD * cK := mul_pos (minEig_pos EOp hPD) hcoerc.1
    have hcoerc_z₁ : minEig EOp hPD * cK * ‖T z₁ - T z₂‖ ^ 2 ≤
        (picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₁) -
          picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₂)) (T z₁ - T z₂) := by
      have hae_ge : ∀ᵐ x ∂(volume.restrict Λ),
          minEig EOp hPD * ‖(εOp (T z₁) - εOp (T z₂)) x‖ ^ 2 ≤
            ⟪(frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z₁) (εOp (T z₁)) -
              frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z₁) (εOp (T z₂))) x,
              (εOp (T z₁) - εOp (T z₂)) x⟫_ℝ := by
        filter_upwards [Lp.coeFn_sub
          (frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z₁) (εOp (T z₁)))
          (frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z₁) (εOp (T z₂))),
          frozenSecantL2_ae_eq EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z₁) (εOp (T z₁)),
          frozenSecantL2_ae_eq EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z₁) (εOp (T z₂)),
          Lp.coeFn_sub (εOp (T z₁)) (εOp (T z₂))] with x hsub h1x h2x hφ
        rw [hsub, Pi.sub_apply, h1x, h2x, hφ, Pi.sub_apply]
        have hlin : frozenSecantStress EOp hPD α β δ (εOp z₁ x) (εOp (T z₁) x) -
            frozenSecantStress EOp hPD α β δ (εOp z₁ x) (εOp (T z₂) x) =
            clampedSecant α β δ ‖sqrtOp EOp hPD (εOp z₁ x)‖ •
              EOp (εOp (T z₁) x - εOp (T z₂) x) := by
          simp only [frozenSecantStress, map_sub, smul_sub]
        rw [hlin, real_inner_smul_left]
        have hsec_ge : 1 ≤ clampedSecant α β δ ‖sqrtOp EOp hPD (εOp z₁ x)‖ :=
          one_le_clampedSecant hα hβ hδ₀ hδ₁ _
        have hE_ge := minEig_mul_norm_sq_le_inner EOp hPD (εOp (T z₁) x - εOp (T z₂) x)
        calc minEig EOp hPD * ‖εOp (T z₁) x - εOp (T z₂) x‖ ^ 2
            = 1 * (minEig EOp hPD * ‖εOp (T z₁) x - εOp (T z₂) x‖ ^ 2) := by ring
          _ ≤ clampedSecant α β δ ‖sqrtOp EOp hPD (εOp z₁ x)‖ *
                ⟪EOp (εOp (T z₁) x - εOp (T z₂) x), εOp (T z₁) x - εOp (T z₂) x⟫_ℝ :=
              mul_le_mul hsec_ge hE_ge
                (mul_nonneg (minEig_pos EOp hPD).le (sq_nonneg _)) (zero_le_one.trans hsec_ge)
      have hint_lhs : Integrable (fun x ↦ minEig EOp hPD * ‖(εOp (T z₁) - εOp (T z₂)) x‖ ^ 2)
          (volume.restrict Λ) :=
        (MeasureTheory.MemLp.integrable_sq (Lp.memLp (εOp (T z₁) - εOp (T z₂))).norm).const_mul _
      have hint_rhs : Integrable
          (fun x ↦ ⟪(frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z₁) (εOp (T z₁)) -
            frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z₁) (εOp (T z₂))) x,
            (εOp (T z₁) - εOp (T z₂)) x⟫_ℝ) (volume.restrict Λ) :=
        L2.integrable_inner _ _
      have hmono := integral_mono_ae hint_lhs hint_rhs hae_ge
      rw [integral_const_mul] at hmono
      have hnorm_sq : ∫ x in Λ, ‖(εOp (T z₁) - εOp (T z₂)) x‖ ^ 2 =
          ‖εOp (T z₁) - εOp (T z₂)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        exact (real_inner_self_eq_norm_sq _).symm
      have hdiff : (picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₁) -
          picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₂)) (T z₁ - T z₂) =
          ⟪frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z₁) (εOp (T z₁)) -
            frozenSecantL2 EOp hPD α β δ hα hβ hδ₀ hδ₁ (εOp z₁) (εOp (T z₂)),
            εOp (T z₁) - εOp (T z₂)⟫_ℝ := by
        simp only [sub_apply, picardLinearOp, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, map_sub, inner_sub_left, inner_sub_right]
      rw [hnorm_sq, ← L2.inner_def, ← hdiff] at hmono
      calc minEig EOp hPD * cK * ‖T z₁ - T z₂‖ ^ 2
          = minEig EOp hPD * (cK * ‖T z₁ - T z₂‖ ^ 2) := by ring
        _ ≤ minEig EOp hPD * ‖εOp (T z₁ - T z₂)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hcoerc.2 (T z₁ - T z₂) hmem) (minEig_pos EOp hPD).le
        _ = minEig EOp hPD * ‖εOp (T z₁) - εOp (T z₂)‖ ^ 2 := by rw [map_sub]
        _ ≤ (picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₁) -
              picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₂)) (T z₁ - T z₂) := hmono
    have hgal : (picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₁) -
        picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₂)) (T z₁ - T z₂) =
        (picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₂ (T z₂) -
          picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₂)) (T z₁ - T z₂) := by
      have hw1 : picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₁) (w : H) = ℓ w := h1.2 w
      have hw2 : picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₂ (T z₂) (w : H) = ℓ w := h2.2 w
      simp only [sub_apply]
      change picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₁) (w : H) -
        picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₂) (w : H) =
        picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₂ (T z₂) (w : H) -
        picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₂) (w : H)
      rw [hw1, hw2]
    rw [hgal] at hcoerc_z₁
    have hupper : (picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₂ (T z₂) -
        picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₂)) (T z₁ - T z₂) ≤
        q * (minEig EOp hPD * cK) * ‖z₁ - z₂‖ * ‖T z₁ - T z₂‖ := by
      calc (picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₂ (T z₂) -
            picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₂)) (T z₁ - T z₂)
          ≤ ‖picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₂ (T z₂) -
              picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₂)‖ * ‖T z₁ - T z₂‖ :=
            (le_abs_self _).trans ((picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₂ (T z₂) -
              picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₂)).le_opNorm _)
        _ = ‖picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₁ (T z₂) -
              picardLinearOp EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp z₂ (T z₂)‖ * ‖T z₁ - T z₂‖ := by
            rw [norm_sub_rev]
        _ ≤ q * (minEig EOp hPD * cK) * ‖z₁ - z₂‖ * ‖T z₁ - T z₂‖ :=
            mul_le_mul_of_nonneg_right (hcontr z₁ hz₁ z₂ hz₂) (norm_nonneg _)
    rcases eq_or_ne (T z₁ - T z₂) 0 with h0 | hne
    · simp only [h0, norm_zero]; exact mul_nonneg hq₀ (norm_nonneg _)
    · have hpos : 0 < ‖T z₁ - T z₂‖ := norm_pos_iff.mpr hne
      have hquad : minEig EOp hPD * cK * ‖T z₁ - T z₂‖ * ‖T z₁ - T z₂‖ ≤
          (minEig EOp hPD * cK * (q * ‖z₁ - z₂‖)) * ‖T z₁ - T z₂‖ := by
        calc minEig EOp hPD * cK * ‖T z₁ - T z₂‖ * ‖T z₁ - T z₂‖
            = minEig EOp hPD * cK * ‖T z₁ - T z₂‖ ^ 2 := by ring
          _ ≤ q * (minEig EOp hPD * cK) * ‖z₁ - z₂‖ * ‖T z₁ - T z₂‖ :=
              hcoerc_z₁.trans hupper
          _ = (minEig EOp hPD * cK * (q * ‖z₁ - z₂‖)) * ‖T z₁ - T z₂‖ := by ring
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hquad hpos) hmod_pos
  let fS : S → S := hS_maps.restrict T S S
  have hcw : ContractingWith (Real.toNNReal q) fS := by
    refine ⟨by simpa [Real.toNNReal_lt_one] using hq₁, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ hq₀]
    simpa [fS, Subtype.dist_eq, dist_eq_norm] using hT_lip x.1 x.2 y.1 y.2
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have : Nonempty S := ⟨⟨u_init, hu_init⟩⟩
  let x_star : S := hcw.fixedPoint fS
  have hx_fix : fS x_star = x_star := hcw.fixedPoint_isFixedPt
  have hu_fix : T x_star.1 = x_star.1 := congrArg Subtype.val hx_fix
  have hsol := (picardStep_eq_self_iff_weakFormSol EOp hPD α β δ hα hβ hδ₀ hδ₁ εOp hV₀ hcoerc
    u₀ ℓ x_star.1).mp hu_fix
  have h_iter : ∀ n : ℕ, (fS^[n] ⟨u_init, hu_init⟩ : S).1 = T^[n] u_init := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg T ih
  have h_geom : ∀ n : ℕ, ‖T^[n] u_init - x_star.1‖ ≤ q ^ n * ‖u_init - x_star.1‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      conv_lhs => rw [Function.iterate_succ_apply', ← hu_fix]
      rw [pow_succ']
      calc ‖T (T^[n] u_init) - T x_star.1‖
          ≤ q * ‖T^[n] u_init - x_star.1‖ :=
            hT_lip (T^[n] u_init) (hS_maps.iterate n hu_init) x_star.1 x_star.2
        _ ≤ q * (q ^ n * ‖u_init - x_star.1‖) := mul_le_mul_of_nonneg_left ih hq₀
        _ = q * q ^ n * ‖u_init - x_star.1‖ := by ring
  refine ⟨x_star.1, x_star.2, hsol, h_geom, ?_⟩
  have htend := ContractingWith.tendsto_iterate_fixedPoint hcw ⟨u_init, hu_init⟩
  have htend_val : Tendsto (fun n : ℕ ↦ (fS^[n] ⟨u_init, hu_init⟩).1) atTop (𝓝 x_star.1) :=
    (continuous_subtype_val.tendsto x_star).comp htend
  simpa [Function.comp_def, h_iter] using htend_val

end PicardIteration

/-! ### Crack-tip `H²`-regularity counterexample (`Section 4.1`) -/

section CrackTipRegularityCounterexample

/-- Finite `H¹` radial gradient energy `∫_0^R ((1/2) r^{-1/2})² r dr = R / 4` of the singular
crack-tip mode `r^{1/2}` on `(0, R)` with planar area element `r dr`. -/
theorem crackTipRadialFirstDeriv_integral {R : ℝ} (hR : 0 < R) :
    (∫ r in (0 : ℝ)..R, ((1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ))) ^ 2 * r) = R / 4 := by
  have heq : EqOn (fun r : ℝ ↦ ((1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ))) ^ 2 * r)
      (fun _ ↦ (1 / 4 : ℝ)) (Ioc 0 R) := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    dsimp only
    rw [mul_pow, ← Real.rpow_natCast (r ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hr_pos.le]
    have hexp : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hr_pos.ne']
    ring
  have hcongr : (∫ r in (0 : ℝ)..R, ((1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ))) ^ 2 * r) =
      ∫ _ in (0 : ℝ)..R, (1 / 4 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
    rw [uIoc_of_le hR.le] at hr
    exact heq hr
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Diverging `H²` radial Hessian energy
`∫_ε^R ((-1/4) r^{-3/2})² r dr = (1/16) (ε⁻¹ - R⁻¹) → +∞` as `ε → 0⁺`, showing that
`r^{1/2} ∈ H¹ \ H²` near a crack tip. -/
theorem not_crackTipRadialSecondDeriv_tendsto_nhdsWithin_zero {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun ε : ℝ ↦ ∫ r in ε..R, ((-(1 / 4 : ℝ)) * r ^ (-(3 / 2 : ℝ))) ^ 2 * r)
      (𝓝[>] 0) atTop := by
  have hblow : Tendsto (fun ε : ℝ ↦ (1 / 16 : ℝ) * (ε⁻¹ - R⁻¹)) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
  refine hblow.congr' ?_
  have hlt_mem : {ε : ℝ | ε < R} ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds hR)
  filter_upwards [self_mem_nhdsWithin, hlt_mem] with ε (hε_pos : 0 < ε) (hε_lt : ε < R)
  have hcongr : (∫ r in ε..R, (1 / 16 : ℝ) * (r ^ (2 : ℕ))⁻¹) =
      ∫ r in ε..R, ((-(1 / 4 : ℝ)) * r ^ (-(3 / 2 : ℝ))) ^ 2 * r := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
    rw [uIoc_of_le hε_lt.le] at hr
    have hr_pos : 0 < r := hε_pos.trans hr.1
    rw [mul_pow, ← Real.rpow_natCast (r ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hr_pos.le]
    have hexp : -(3 / 2 : ℝ) * (2 : ℕ) = -3 := by norm_num
    have hr3 : r ^ (-3 : ℝ) * r = (r ^ (2 : ℕ))⁻¹ := by
      have hpow3 : r ^ (-3 : ℝ) = (r ^ (3 : ℕ))⁻¹ := by
        rw [← Real.rpow_natCast r 3, ← Real.rpow_neg hr_pos.le]; norm_num
      rw [hpow3]
      field_simp [hr_pos.ne']
    rw [hexp, mul_assoc, hr3]
    ring
  have hd : ∀ r ∈ uIcc ε R, HasDerivAt (fun t : ℝ ↦ -(1 / 16 : ℝ) * t⁻¹)
      ((1 / 16 : ℝ) * (r ^ (2 : ℕ))⁻¹) r := by
    intro r hr
    rw [uIcc_of_le hε_lt.le] at hr
    have hr_ne : r ≠ 0 := (hε_pos.trans_le hr.1).ne'
    convert ((hasDerivAt_inv hr_ne).const_mul (-(1 / 16 : ℝ))) using 1
    ring
  have hint : IntervalIntegrable (fun r : ℝ ↦ (1 / 16 : ℝ) * (r ^ (2 : ℕ))⁻¹) volume ε R := by
    refine ContinuousOn.intervalIntegrable (fun r hr ↦ ?_)
    rw [uIcc_of_le hε_lt.le] at hr
    have hr_ne : r ≠ 0 := (hε_pos.trans_le hr.1).ne'
    exact (continuousAt_const.mul
      ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hr_ne))).continuousWithinAt
  rw [← hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

end CrackTipRegularityCounterexample

end Papers.arxiv_2508_07175

end
