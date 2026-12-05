module
/- Source paper attribution (adapted work):
   Adapted from Alex Brown et al. (https://arxiv.org/abs/2505.15985v1); copyright (c) 2025 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2505_15985/README.md. -/
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Alex
Brown, Joscha Fregin, Thomas Bendall, Thomas Melvin, Daniel Ruprecht, and Jemma Shipton,
"Fast-wave slow-wave spectral deferred correction methods applied to the compressible Euler
equations", arXiv:2505.15985 (v1), https://arxiv.org/abs/2505.15985v1. Original paper copyright:
(c) Crown Copyright, Met Office; copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors, the Met
Office, or copyright holders is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.MimeticHistopolant.DeRham
public import PaperLib.NumericalAnalysis.FiniteElement.Piola
public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2505_15985.GoverningEquations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compatible Finite Element Spatial Discretisation for the Moist Compressible Euler Equations

Formalization under standard Lean axioms of the compatible tensor-product finite element spaces,
discrete de Rham divergence compatibility, Charney–Phillips vertical grid staggering, Piola and
identity element pushforwards, facet jump/average/upwind trace calculus, vertical Streamline Upwind
Petrov–Galerkin (SUPG) stabilization, weak variational residuals, discrete dry-mass conservation,
and three-dimensional hydrostatic equilibrium consistency presented in Section 2.2 of Alex Brown,
Joscha Fregin, Thomas Bendall, Thomas Melvin, Daniel Ruprecht, and Jemma Shipton, *Fast-wave
slow-wave spectral deferred correction methods applied to the compressible Euler equations*
(`arXiv:2505.15985v1`, <https://arxiv.org/abs/2505.15985v1>).

## Main declarations

* Anisotropic tensor-product polynomial spaces and compatible 2D/3D reference element spaces
  (`MoistCompressibleEuler`):
  `tensorPolySpace`, `instModuleFiniteTensorPolySpace`, `finrank_tensorPolySpace`, `polyAntideriv`,
  `pderiv_polyAntideriv`, `map_pderiv_tensorPolySpace`, `velSpace2D`, `rhoSpace2D`, `thetaSpace2D`,
  `velSpace3D`, `rhoSpace3D`, `thetaSpace3D`, `finrank_velSpace2D`, `finrank_rhoSpace2D`,
  `finrank_thetaSpace2D`, `finrank_velSpace2D_one`, `finrank_rhoSpace2D_one`,
  `finrank_thetaSpace2D_one`, `finrank_velSpace3D`, `finrank_rhoSpace3D`, `finrank_thetaSpace3D`,
  `finrank_velSpace3D_one`, `finrank_rhoSpace3D_one`, `finrank_thetaSpace3D_one`.
* Discrete de Rham divergence compatibility, Charney–Phillips vertical co-location, and reference
  cochain/Piola bridges (`MoistCompressibleEuler`):
  `map_polyDiv_velSpace2D`, `map_polyDiv_velSpace3D`, `velSpace2D_vert_mem_thetaSpace2D`,
  `vertLift2D_mem_velSpace2D`, `map_pderiv_vert_thetaSpace2D`, `velSpace3D_vert_mem_thetaSpace3D`,
  `vertLift3D_mem_velSpace3D`, `map_pderiv_vert_thetaSpace3D`,
  `card_tensorFaceIdx_eq_finrank_velSpace3D`, `card_tensorCellIdx_eq_finrank_rhoSpace3D`,
  `card_vertFaceIdx_eq_finrank_thetaSpace3D`, `compatible_cochain_div_surjective_and_split`,
  `scalar_weighted_contravariantPiola_normal_flux`.
* Facet jump, average, outer-product jump, and upwind trace calculus (`MoistCompressibleEuler`):
  `scalarJump`, `facetAvg`, `normalVecJump`, `tensorNormalJump`, `sub_mul_eq_scalarJump_facetAvg`,
  `normal_flux_diff_eq_normalVecJump_facetAvg`, `tensorNormalJump_of_neg_normal`,
  `tensorNormalJump_of_normal_continuous`, `normalVecJump_horiz_vert_eq_zero_of_extruded`,
  `exists_tilted_normal_normalVecJump_split_nonzero`, `upwind_scalar_jump_dissipation`,
  `tensorNormalJump_upwind_dissipation`.
* Vertical SUPG test-function modification (`MoistCompressibleEuler`):
  `supgTau`, `supgTau_pos`, `supgTau_sq`, `supgTest`, `supgTest_of_vert_wind_eq_zero`,
  `supgTest_of_vert_deriv_eq_zero`, `supgTest_supgTau_mul_vertAdvect`,
  `supgTest_supgTau_stabilization_nonneg`, `supgTest_supgTau_stabilization_pos`.
* Weak variational residuals, dry-mass conservation, and 3D hydrostatic consistency
  (`MoistCompressibleEuler`):
  `vecOuterDiv`, `dotProduct_vecOuterDiv_add_vecAdvect`, `split_continuity_integrand_eq`,
  `IntFacet3D`, `VertFacet3D`, `BdryFacet3D`, `HexahedralMesh3D`, `weakMomResidual`,
  `weakRhoResidual`, `weakThetaResidual`, `weakMvResidual`, `weakMcResidual`,
  `weakRhoResidual_const_one`, `singleHexMesh3D`, `twoLayerHexMesh3D`, `bubbleVelTest`,
  `hydrostatic_earth_weakResiduals_twoLayerHexMesh3D`,
  `hydrostatic_earth_weakResiduals_singleHexMesh3D`,
  `weakMomResidual_perturbed_theta_singleHexMesh3D_ne_zero`.

## Source correspondence

* `main_arxiv.tex`, lines 177–234 (Section 2.2 `\label{subsec:spatial_disc}`, *Spatial
  Discretisation*), plus higher-order spatial convergence orders `p = 1, 3, 5` in Section 3.2
  (lines 444–466):
  * Compatible quadrilateral and hexahedral tensor-product polynomial spaces `\mathbb{V}_u`,
    `\mathbb{V}_\rho`, `\mathbb{V}_\theta`, discrete de Rham divergence compatibility, and
    Charney–Phillips vertical grid staggering (`\label{tab:elements}`, lines 180–209):
    `tensorPolySpace`, `velSpace2D`, `rhoSpace2D`, `thetaSpace2D`, `velSpace3D`, `rhoSpace3D`,
    `thetaSpace3D`, `finrank_velSpace2D_one`, `finrank_rhoSpace2D_one`, `finrank_thetaSpace2D_one`,
    `finrank_velSpace3D_one`, `finrank_rhoSpace3D_one`, `finrank_thetaSpace3D_one`,
    `map_polyDiv_velSpace2D`, `map_polyDiv_velSpace3D`, `velSpace3D_vert_mem_thetaSpace3D`,
    `vertLift3D_mem_velSpace3D`, `map_pderiv_vert_thetaSpace3D`.
  * Weak spatial discretisation `\label{eqn:spatial_discretisation}` (lines 211–227):
    `weakMomResidual`, `weakRhoResidual`, `weakThetaResidual`, `weakMvResidual`, `weakMcResidual`,
    `split_continuity_integrand_eq`, `weakRhoResidual_const_one`,
    `hydrostatic_earth_weakResiduals_twoLayerHexMesh3D`.
  * Facet jump `[[a]]`, vector normal jump `[[\bm{x}]]_{\bm{n}}`, outer-product normal jump
    `[[\bm{x} \otimes \bm{y}]]_{\bm{n}}`, facet average `\langle a \rangle`, upwind traces
    `\bm{x}^*`, `a^*`, and contravariant Piola vs identity element mappings (lines 228–232):
    `scalarJump`, `facetAvg`, `normalVecJump`, `tensorNormalJump`, `upwind_scalar_jump_dissipation`,
    `tensorNormalJump_upwind_dissipation`, `scalar_weighted_contravariantPiola_normal_flux`.
  * Vertical SUPG test-function modification
    `\gamma^* = \gamma + \tau \bm{k} \cdot \bm{u} \partial_z \gamma` with `\tau = 1 / \sqrt{15}`
    (lines 233–234): `supgTau`, `supgTest`, `supgTest_supgTau_mul_vertAdvect`,
    `supgTest_supgTau_stabilization_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_15985

open Matrix MeasureTheory
open scoped BigOperators

/-! ### 1. Compatible Tensor-Product Polynomial Spaces on Quadrilaterals and Hexahedra -/

/-- Anisotropic tensor-product polynomial space `Q_{deg_0, ..., deg_{d-1}}` in `d` variables over
`ℝ`, consisting of multivariate polynomials with coordinate degree `≤ deg i` in each `i : Fin d`. -/
noncomputable def tensorPolySpace {d : ℕ} (deg : Fin d → ℕ) :
    Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.restrictSupport ℝ {m : Fin d →₀ ℕ | ∀ i : Fin d, m i ≤ deg i}

lemma tensorPolySpace_def {d : ℕ} (deg : Fin d → ℕ) :
    tensorPolySpace deg =
      MvPolynomial.restrictSupport ℝ {m : Fin d →₀ ℕ | ∀ i : Fin d, m i ≤ deg i} := rfl

@[simp, grind =]
lemma mem_tensorPolySpace_iff {d : ℕ} {deg : Fin d → ℕ} {q : MvPolynomial (Fin d) ℝ} :
    q ∈ tensorPolySpace deg ↔ ∀ m ∈ q.support, ∀ i : Fin d, m i ≤ deg i := Iff.rfl

/-- Monomial membership criterion for `tensorPolySpace deg`. -/
@[grind =]
theorem monomial_mem_tensorPolySpace_iff {d : ℕ} {deg : Fin d → ℕ} {m : Fin d →₀ ℕ} {c : ℝ} :
    MvPolynomial.monomial m c ∈ tensorPolySpace deg ↔ (∀ i : Fin d, m i ≤ deg i) ∨ c = 0 :=
  MvPolynomial.monomial_mem_restrictSupport ℝ

/-- Constant polynomials belong to `tensorPolySpace deg` for every multi-degree `deg`. -/
theorem const_mem_tensorPolySpace {d : ℕ} (deg : Fin d → ℕ) (c : ℝ) :
    MvPolynomial.C c ∈ tensorPolySpace deg := by
  rw [← MvPolynomial.monomial_zero', monomial_mem_tensorPolySpace_iff]
  exact Or.inl fun _ ↦ Nat.zero_le _

/-- The multiplicative identity `1` belongs to `tensorPolySpace deg` for every `deg`. -/
theorem one_mem_tensorPolySpace {d : ℕ} (deg : Fin d → ℕ) :
    (1 : MvPolynomial (Fin d) ℝ) ∈ tensorPolySpace deg := by
  simpa only [map_one] using const_mem_tensorPolySpace deg 1

/-- Monotonicity of `tensorPolySpace` with respect to coordinatewise degree bounds. -/
theorem tensorPolySpace_mono {d : ℕ} {deg₁ deg₂ : Fin d → ℕ}
    (hle : ∀ i : Fin d, deg₁ i ≤ deg₂ i) :
    tensorPolySpace deg₁ ≤ tensorPolySpace deg₂ := fun _ hq ↦
  mem_tensorPolySpace_iff.mpr fun m hm i ↦ (mem_tensorPolySpace_iff.mp hq m hm i).trans (hle i)

/-- Isotropic specialization: `tensorPolySpace (fun _ ↦ k)` equals `restrictDegree (Fin d) ℝ k`. -/
theorem tensorPolySpace_const_eq_restrictDegree (d k : ℕ) :
    tensorPolySpace (fun _ : Fin d ↦ k) = MvPolynomial.restrictDegree (Fin d) ℝ k := rfl

private noncomputable def tensorExponentEquiv {d : ℕ} (deg : Fin d → ℕ) :
    {m : Fin d →₀ ℕ | ∀ i : Fin d, m i ≤ deg i} ≃ ∀ i : Fin d, Fin (deg i + 1) where
  toFun m i := ⟨m.1 i, Nat.lt_succ_of_le (m.2 i)⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm fun i ↦ (f i).val,
    fun i ↦ by simp [Nat.le_of_lt_succ (f i).isLt]⟩
  left_inv m := by ext i; simp
  right_inv f := by ext i; simp

/-- Every anisotropic tensor-product polynomial space `tensorPolySpace deg` is finite-dimensional
over `ℝ`. -/
instance instModuleFiniteTensorPolySpace {d : ℕ} (deg : Fin d → ℕ) :
    Module.Finite ℝ (tensorPolySpace deg) :=
  let _ : Finite {m : Fin d →₀ ℕ | ∀ i : Fin d, m i ≤ deg i} :=
    Finite.of_equiv (∀ i : Fin d, Fin (deg i + 1)) (tensorExponentEquiv deg).symm
  Module.Finite.of_basis (MvPolynomial.basisRestrictSupport ℝ _)

/-- Exact dimension formula: `finrank ℝ (tensorPolySpace deg) = ∏ i : Fin d, (deg i + 1)`. -/
theorem finrank_tensorPolySpace {d : ℕ} (deg : Fin d → ℕ) :
    Module.finrank ℝ (tensorPolySpace deg) = ∏ i : Fin d, (deg i + 1) := by
  let _ : Fintype {m : Fin d →₀ ℕ | ∀ i : Fin d, m i ≤ deg i} :=
    Fintype.ofEquiv (∀ i : Fin d, Fin (deg i + 1)) (tensorExponentEquiv deg).symm
  rw [tensorPolySpace_def, Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℝ _),
    Fintype.card_congr (tensorExponentEquiv deg), Fintype.card_pi]
  simp

/-- Differentiating in coordinate `i` maps `tensorPolySpace deg` into
`tensorPolySpace (Function.update deg i (deg i - 1))`. -/
theorem pderiv_mem_tensorPolySpace {d : ℕ} {deg : Fin d → ℕ} (i : Fin d)
    {q : MvPolynomial (Fin d) ℝ} (hq : q ∈ tensorPolySpace deg) :
    MvPolynomial.pderiv i q ∈ tensorPolySpace (Function.update deg i (deg i - 1)) := by
  rw [mem_tensorPolySpace_iff] at hq ⊢
  intro m hm j
  have hcoeff : (MvPolynomial.pderiv i q).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hcoeff
  have hbound := hq (m + Finsupp.single i 1)
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)) j
  by_cases hji : j = i
  · subst hji
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Function.update_self] at hbound ⊢; omega
  · have hs : (Finsupp.single i 1 : Fin d →₀ ℕ) j = 0 := by simp [hji]
    rw [Finsupp.add_apply, hs, add_zero] at hbound
    simpa only [Function.update_of_ne hji] using hbound

/-- Formal polynomial antiderivative along coordinate `i`, mapping `monomial m c` to
`monomial (m + single i 1) (c / (m_i + 1))`. -/
noncomputable def polyAntideriv {d : ℕ} (i : Fin d) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  (MvPolynomial.basisMonomials (Fin d) ℝ).constr ℝ fun m ↦
    MvPolynomial.monomial (m + Finsupp.single i 1) (((m i : ℝ) + 1)⁻¹)

lemma polyAntideriv_def {d : ℕ} (i : Fin d) :
    polyAntideriv i = (MvPolynomial.basisMonomials (Fin d) ℝ).constr ℝ fun m ↦
      MvPolynomial.monomial (m + Finsupp.single i 1) (((m i : ℝ) + 1)⁻¹) := rfl

@[simp, grind =]
lemma polyAntideriv_monomial {d : ℕ} (i : Fin d) (m : Fin d →₀ ℕ) (c : ℝ) :
    polyAntideriv i (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (m + Finsupp.single i 1) (c / ((m i : ℝ) + 1)) := by
  have hm : MvPolynomial.monomial m c = c • MvPolynomial.basisMonomials (Fin d) ℝ m := by
    simp [MvPolynomial.smul_monomial]
  rw [hm, map_smul, polyAntideriv_def, Module.Basis.constr_basis, MvPolynomial.smul_monomial,
    smul_eq_mul, div_eq_mul_inv]

/-- `polyAntideriv i` is a right inverse to `MvPolynomial.pderiv i` on `MvPolynomial (Fin d) ℝ`. -/
@[simp, grind =]
theorem pderiv_polyAntideriv {d : ℕ} (i : Fin d) (q : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv i (polyAntideriv i q) = q := by
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m c =>
    rw [polyAntideriv_monomial, MvPolynomial.pderiv_monomial, add_tsub_cancel_right]
    have hpos : ((m i : ℝ) + 1) ≠ 0 := by positivity
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
    rw [div_mul_cancel₀ c hpos]

/-- `polyAntideriv i` increments the `i`-th coordinate degree bound by `1` while preserving all
other coordinate degree bounds. -/
theorem polyAntideriv_mem_tensorPolySpace {d : ℕ} {deg : Fin d → ℕ} (i : Fin d)
    {q : MvPolynomial (Fin d) ℝ} (hq : q ∈ tensorPolySpace deg) :
    polyAntideriv i q ∈ tensorPolySpace (Function.update deg i (deg i + 1)) := by
  rw [MvPolynomial.as_sum q, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [polyAntideriv_monomial, monomial_mem_tensorPolySpace_iff]
  refine Or.inl fun j ↦ ?_
  have hbound := mem_tensorPolySpace_iff.mp hq m hm j
  by_cases hji : j = i
  · subst hji; simp only [Finsupp.add_apply, Finsupp.single_eq_same, Function.update_self]; omega
  · have hs : (Finsupp.single i 1 : Fin d →₀ ℕ) j = 0 := by simp [hji]
    simpa only [Finsupp.add_apply, hs, add_zero, Function.update_of_ne hji] using hbound

/-- Surjectivity of `MvPolynomial.pderiv i` from `tensorPolySpace (Function.update deg i (k + 1))`
onto `tensorPolySpace (Function.update deg i k)`. -/
theorem map_pderiv_tensorPolySpace {d : ℕ} (deg : Fin d → ℕ) (i : Fin d) (k : ℕ) :
    (tensorPolySpace (Function.update deg i (k + 1))).map (MvPolynomial.pderiv i).toLinearMap =
      tensorPolySpace (Function.update deg i k) := by
  refine le_antisymm ?_ fun q hq ↦ ⟨polyAntideriv i q, ?_, pderiv_polyAntideriv i q⟩
  · rintro _ ⟨q, hq, rfl⟩; simpa [Function.update_idem] using pderiv_mem_tensorPolySpace i hq
  · simpa [Function.update_idem] using polyAntideriv_mem_tensorPolySpace i hq

private noncomputable def submodulePiEquiv {d : ℕ}
    (S : Fin d → Submodule ℝ (MvPolynomial (Fin d) ℝ)) :
    Submodule.pi Set.univ S ≃ₗ[ℝ] ∀ i : Fin d, S i where
  toFun u i := ⟨u.1 i, u.2 i trivial⟩
  invFun f := ⟨fun i ↦ (f i).1, fun i _ ↦ (f i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finrank_submodule_pi {d : ℕ}
    (S : Fin d → Submodule ℝ (MvPolynomial (Fin d) ℝ)) [∀ i, Module.Finite ℝ (S i)] :
    Module.finrank ℝ (Submodule.pi Set.univ S) = ∑ i : Fin d, Module.finrank ℝ (S i) := by
  rw [(submodulePiEquiv S).finrank_eq, Module.finrank_pi_fintype]

/-! #### 2D Quadrilateral and 3D Hexahedral Reference Element Spaces -/

/-- Compatible 2D quadrilateral Raviart–Thomas velocity space `Q_{p+1, p} × Q_{p, p+1}` of order
`p`. -/
noncomputable def velSpace2D (p : ℕ) : Submodule ℝ (Fin 2 → MvPolynomial (Fin 2) ℝ) :=
  Submodule.pi Set.univ fun i ↦ tensorPolySpace (![![p + 1, p], ![p, p + 1]] i)

/-- Discontinuous 2D quadrilateral scalar density polynomial space `Q_{p, p}` of order `p`. -/
noncomputable def rhoSpace2D (p : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
  tensorPolySpace ![p, p]

/-- Charney–Phillips 2D quadrilateral potential-temperature space `Q_{p, p+1}` of order `p`. -/
noncomputable def thetaSpace2D (p : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
  tensorPolySpace ![p, p + 1]

lemma velSpace2D_def (p : ℕ) :
    velSpace2D p =
      Submodule.pi Set.univ fun i ↦ tensorPolySpace (![![p + 1, p], ![p, p + 1]] i) := rfl
lemma rhoSpace2D_def (p : ℕ) : rhoSpace2D p = tensorPolySpace ![p, p] := rfl
lemma thetaSpace2D_def (p : ℕ) : thetaSpace2D p = tensorPolySpace ![p, p + 1] := rfl

@[simp, grind =]
lemma mem_velSpace2D_iff {p : ℕ} {u : Fin 2 → MvPolynomial (Fin 2) ℝ} :
    u ∈ velSpace2D p ↔
      u 0 ∈ tensorPolySpace ![p + 1, p] ∧ u 1 ∈ tensorPolySpace ![p, p + 1] := by
  rw [velSpace2D_def, Submodule.mem_pi]
  exact ⟨fun h ↦ ⟨h 0 trivial, h 1 trivial⟩, fun ⟨h0, h1⟩ i _ ↦ by fin_cases i <;> assumption⟩

/-- `rhoSpace2D p` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteRhoSpace2D (p : ℕ) : Module.Finite ℝ (rhoSpace2D p) :=
  instModuleFiniteTensorPolySpace ![p, p]

/-- `thetaSpace2D p` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteThetaSpace2D (p : ℕ) : Module.Finite ℝ (thetaSpace2D p) :=
  instModuleFiniteTensorPolySpace ![p, p + 1]

/-- `velSpace2D p` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteVelSpace2D (p : ℕ) : Module.Finite ℝ (velSpace2D p) :=
  Module.Finite.equiv
    (submodulePiEquiv fun i ↦ tensorPolySpace (![![p + 1, p], ![p, p + 1]] i)).symm

/-- Dimension of `velSpace2D p`: `2 (p + 2)(p + 1)` degrees of freedom per element. -/
theorem finrank_velSpace2D (p : ℕ) :
    Module.finrank ℝ (velSpace2D p) = 2 * (p + 2) * (p + 1) := by
  rw [velSpace2D_def, finrank_submodule_pi]
  simp_rw [finrank_tensorPolySpace, Fin.prod_univ_two]
  rw [Fin.sum_univ_two]
  simp only [cons_val_zero, cons_val_one]; ring

/-- Dimension of `rhoSpace2D p`: `(p + 1)^2` degrees of freedom per element. -/
theorem finrank_rhoSpace2D (p : ℕ) : Module.finrank ℝ (rhoSpace2D p) = (p + 1) ^ 2 := by
  rw [rhoSpace2D_def, finrank_tensorPolySpace, Fin.prod_univ_two]
  simp only [cons_val_zero, cons_val_one]; ring

/-- Dimension of `thetaSpace2D p`: `(p + 1)(p + 2)` degrees of freedom per element. -/
theorem finrank_thetaSpace2D (p : ℕ) : Module.finrank ℝ (thetaSpace2D p) = (p + 1) * (p + 2) := by
  rw [thetaSpace2D_def, finrank_tensorPolySpace, Fin.prod_univ_two]
  simp only [cons_val_zero, cons_val_one]

/-- Next-to-lowest-order (`p = 1`) 2D velocity space has `12` degrees of freedom per element. -/
theorem finrank_velSpace2D_one : Module.finrank ℝ (velSpace2D 1) = 12 :=
  (finrank_velSpace2D 1).trans (by norm_num)

/-- Next-to-lowest-order (`p = 1`) 2D density space has `4` degrees of freedom per element. -/
theorem finrank_rhoSpace2D_one : Module.finrank ℝ (rhoSpace2D 1) = 4 :=
  (finrank_rhoSpace2D 1).trans (by norm_num)

/-- Next-to-lowest-order (`p = 1`) 2D potential-temperature space has `6` degrees of freedom per
element. -/
theorem finrank_thetaSpace2D_one : Module.finrank ℝ (thetaSpace2D 1) = 6 :=
  (finrank_thetaSpace2D 1).trans (by norm_num)

/-- Compatible 3D hexahedral Raviart–Thomas velocity polynomial space
`Q_{p+1, p, p} × Q_{p, p+1, p} × Q_{p, p, p+1}` of order `p`. -/
noncomputable def velSpace3D (p : ℕ) : Submodule ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ) :=
  Submodule.pi Set.univ fun i ↦
    tensorPolySpace (![![p + 1, p, p], ![p, p + 1, p], ![p, p, p + 1]] i)

/-- Discontinuous 3D hexahedral scalar density polynomial space `Q_{p, p, p}` of order `p`. -/
noncomputable def rhoSpace3D (p : ℕ) : Submodule ℝ (MvPolynomial (Fin 3) ℝ) :=
  tensorPolySpace ![p, p, p]

/-- Charney–Phillips 3D hexahedral potential-temperature space `Q_{p, p, p+1}` of order `p`. -/
noncomputable def thetaSpace3D (p : ℕ) : Submodule ℝ (MvPolynomial (Fin 3) ℝ) :=
  tensorPolySpace ![p, p, p + 1]

lemma velSpace3D_def (p : ℕ) :
    velSpace3D p = Submodule.pi Set.univ fun i ↦
      tensorPolySpace (![![p + 1, p, p], ![p, p + 1, p], ![p, p, p + 1]] i) := rfl
lemma rhoSpace3D_def (p : ℕ) : rhoSpace3D p = tensorPolySpace ![p, p, p] := rfl
lemma thetaSpace3D_def (p : ℕ) : thetaSpace3D p = tensorPolySpace ![p, p, p + 1] := rfl

@[simp, grind =]
lemma mem_velSpace3D_iff {p : ℕ} {u : Fin 3 → MvPolynomial (Fin 3) ℝ} :
    u ∈ velSpace3D p ↔
      u 0 ∈ tensorPolySpace ![p + 1, p, p] ∧
        u 1 ∈ tensorPolySpace ![p, p + 1, p] ∧
        u 2 ∈ tensorPolySpace ![p, p, p + 1] := by
  rw [velSpace3D_def, Submodule.mem_pi]
  exact ⟨fun h ↦ ⟨h 0 trivial, h 1 trivial, h 2 trivial⟩,
    fun ⟨h0, h1, h2⟩ i _ ↦ by fin_cases i <;> assumption⟩

/-- `rhoSpace3D p` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteRhoSpace3D (p : ℕ) : Module.Finite ℝ (rhoSpace3D p) :=
  instModuleFiniteTensorPolySpace ![p, p, p]

/-- `thetaSpace3D p` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteThetaSpace3D (p : ℕ) : Module.Finite ℝ (thetaSpace3D p) :=
  instModuleFiniteTensorPolySpace ![p, p, p + 1]

/-- `velSpace3D p` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteVelSpace3D (p : ℕ) : Module.Finite ℝ (velSpace3D p) :=
  Module.Finite.equiv (submodulePiEquiv fun i ↦
    tensorPolySpace (![![p + 1, p, p], ![p, p + 1, p], ![p, p, p + 1]] i)).symm

/-- Dimension of `velSpace3D p`: `3 (p + 2)(p + 1)^2` degrees of freedom per element. -/
theorem finrank_velSpace3D (p : ℕ) :
    Module.finrank ℝ (velSpace3D p) = 3 * (p + 2) * (p + 1) ^ 2 := by
  rw [velSpace3D_def, finrank_submodule_pi]
  simp_rw [finrank_tensorPolySpace, Fin.prod_univ_three]
  rw [Fin.sum_univ_three]
  simp only [cons_val_zero, cons_val_one, cons_val]; ring

/-- Dimension of `rhoSpace3D p`: `(p + 1)^3` degrees of freedom per element. -/
theorem finrank_rhoSpace3D (p : ℕ) : Module.finrank ℝ (rhoSpace3D p) = (p + 1) ^ 3 := by
  rw [rhoSpace3D_def, finrank_tensorPolySpace, Fin.prod_univ_three]
  simp only [cons_val_zero, cons_val_one, cons_val]; ring

/-- Dimension of `thetaSpace3D p`: `(p + 1)^2 (p + 2)` degrees of freedom per element. -/
theorem finrank_thetaSpace3D (p : ℕ) :
    Module.finrank ℝ (thetaSpace3D p) = (p + 1) ^ 2 * (p + 2) := by
  rw [thetaSpace3D_def, finrank_tensorPolySpace, Fin.prod_univ_three]
  simp only [cons_val_zero, cons_val_one, cons_val]; ring

/-- Next-to-lowest-order (`p = 1`) 3D velocity space has `36` degrees of freedom per element. -/
theorem finrank_velSpace3D_one : Module.finrank ℝ (velSpace3D 1) = 36 :=
  (finrank_velSpace3D 1).trans (by norm_num)

/-- Next-to-lowest-order (`p = 1`) 3D density space has `8` degrees of freedom per element. -/
theorem finrank_rhoSpace3D_one : Module.finrank ℝ (rhoSpace3D 1) = 8 :=
  (finrank_rhoSpace3D 1).trans (by norm_num)

/-- Next-to-lowest-order (`p = 1`) 3D potential-temperature space has `12` degrees of freedom per
element. -/
theorem finrank_thetaSpace3D_one : Module.finrank ℝ (thetaSpace3D 1) = 12 :=
  (finrank_thetaSpace3D 1).trans (by norm_num)

/-! #### Discrete De Rham Divergence Compatibility, Charney–Phillips Staggering & Piola Bridge -/

/-- Discrete de Rham divergence compatibility on 2D quadrilaterals: `FiniteElement.polyDiv` maps
`velSpace2D p` onto `rhoSpace2D p` for every polynomial order `p : ℕ`. -/
theorem map_polyDiv_velSpace2D (p : ℕ) :
    (velSpace2D p).map FiniteElement.polyDiv = rhoSpace2D p := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    rcases mem_velSpace2D_iff.mp hu with ⟨hu0, hu1⟩
    rw [FiniteElement.polyDiv_apply, Fin.sum_univ_two, rhoSpace2D_def]
    have hup0 : Function.update (![p + 1, p] : Fin 2 → ℕ) 0 p = ![p, p] := by
      ext i; fin_cases i <;> rfl
    have hup1 : Function.update (![p, p + 1] : Fin 2 → ℕ) 1 p = ![p, p] := by
      ext i; fin_cases i <;> rfl
    exact Submodule.add_mem _ (by simpa [hup0] using pderiv_mem_tensorPolySpace 0 hu0)
      (by simpa [hup1] using pderiv_mem_tensorPolySpace 1 hu1)
  · intro q hq
    refine ⟨![0, polyAntideriv 1 q], ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_velSpace2D_iff]
      have hup : Function.update (![p, p] : Fin 2 → ℕ) 1 (p + 1) = ![p, p + 1] := by
        ext i; fin_cases i <;> rfl
      exact ⟨by simp, by simpa [hup] using polyAntideriv_mem_tensorPolySpace 1 hq⟩
    · rw [FiniteElement.polyDiv_apply, Fin.sum_univ_two]; simp [pderiv_polyAntideriv]

/-- Discrete de Rham divergence compatibility on 3D hexahedra: `FiniteElement.polyDiv` maps
`velSpace3D p` onto `rhoSpace3D p` for every polynomial order `p : ℕ`. -/
theorem map_polyDiv_velSpace3D (p : ℕ) :
    (velSpace3D p).map FiniteElement.polyDiv = rhoSpace3D p := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    rcases mem_velSpace3D_iff.mp hu with ⟨hu0, hu1, hu2⟩
    rw [FiniteElement.polyDiv_apply, Fin.sum_univ_three, rhoSpace3D_def]
    have hup0 : Function.update (![p + 1, p, p] : Fin 3 → ℕ) 0 p = ![p, p, p] := by
      ext i; fin_cases i <;> rfl
    have hup1 : Function.update (![p, p + 1, p] : Fin 3 → ℕ) 1 p = ![p, p, p] := by
      ext i; fin_cases i <;> rfl
    have hup2 : Function.update (![p, p, p + 1] : Fin 3 → ℕ) 2 p = ![p, p, p] := by
      ext i; fin_cases i <;> rfl
    exact Submodule.add_mem _
      (Submodule.add_mem _ (by simpa [hup0] using pderiv_mem_tensorPolySpace 0 hu0)
        (by simpa [hup1] using pderiv_mem_tensorPolySpace 1 hu1))
      (by simpa [hup2] using pderiv_mem_tensorPolySpace 2 hu2)
  · intro q hq
    refine ⟨![0, 0, polyAntideriv 2 q], ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_velSpace3D_iff]
      have hup : Function.update (![p, p, p] : Fin 3 → ℕ) 2 (p + 1) = ![p, p, p + 1] := by
        ext i; fin_cases i <;> rfl
      exact ⟨by simp, by simp, by simpa [hup] using polyAntideriv_mem_tensorPolySpace 2 hq⟩
    · rw [FiniteElement.polyDiv_apply, Fin.sum_univ_three]; simp [pderiv_polyAntideriv]

/-- Charney–Phillips 2D vertical co-location: `u ∈ velSpace2D p → u 1 ∈ thetaSpace2D p`. -/
theorem velSpace2D_vert_mem_thetaSpace2D {p : ℕ} {u : Fin 2 → MvPolynomial (Fin 2) ℝ}
    (hu : u ∈ velSpace2D p) : u 1 ∈ thetaSpace2D p := (mem_velSpace2D_iff.mp hu).2

/-- Charney–Phillips 2D vertical lift: `γ ∈ thetaSpace2D p → ![0, γ] ∈ velSpace2D p`. -/
theorem vertLift2D_mem_velSpace2D {p : ℕ} {γ : MvPolynomial (Fin 2) ℝ}
    (hγ : γ ∈ thetaSpace2D p) : (![0, γ] : Fin 2 → MvPolynomial (Fin 2) ℝ) ∈ velSpace2D p :=
  mem_velSpace2D_iff.mpr ⟨by simp, hγ⟩

/-- Charney–Phillips 2D vertical derivative surjectivity: `pderiv 1` maps `thetaSpace2D p` onto
`rhoSpace2D p`. -/
theorem map_pderiv_vert_thetaSpace2D (p : ℕ) :
    (thetaSpace2D p).map (MvPolynomial.pderiv 1).toLinearMap = rhoSpace2D p := by
  have h1 : Function.update (![p, p] : Fin 2 → ℕ) 1 (p + 1) = ![p, p + 1] := by
    ext i; fin_cases i <;> rfl
  have h0 : Function.update (![p, p] : Fin 2 → ℕ) 1 p = ![p, p] := by ext i; fin_cases i <;> rfl
  simpa only [thetaSpace2D_def, rhoSpace2D_def, h1, h0] using
    map_pderiv_tensorPolySpace ![p, p] 1 p

/-- Charney–Phillips 3D vertical co-location: `u ∈ velSpace3D p → u 2 ∈ thetaSpace3D p`. -/
theorem velSpace3D_vert_mem_thetaSpace3D {p : ℕ} {u : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hu : u ∈ velSpace3D p) : u 2 ∈ thetaSpace3D p := (mem_velSpace3D_iff.mp hu).2.2

/-- Charney–Phillips 3D vertical lift: `γ ∈ thetaSpace3D p → ![0, 0, γ] ∈ velSpace3D p`. -/
theorem vertLift3D_mem_velSpace3D {p : ℕ} {γ : MvPolynomial (Fin 3) ℝ}
    (hγ : γ ∈ thetaSpace3D p) : (![0, 0, γ] : Fin 3 → MvPolynomial (Fin 3) ℝ) ∈ velSpace3D p :=
  mem_velSpace3D_iff.mpr ⟨by simp, by simp, hγ⟩

/-- Charney–Phillips 3D vertical derivative surjectivity: `pderiv 2` maps `thetaSpace3D p` onto
`rhoSpace3D p`. -/
theorem map_pderiv_vert_thetaSpace3D (p : ℕ) :
    (thetaSpace3D p).map (MvPolynomial.pderiv 2).toLinearMap = rhoSpace3D p := by
  have h1 : Function.update (![p, p, p] : Fin 3 → ℕ) 2 (p + 1) = ![p, p, p + 1] := by
    ext i; fin_cases i <;> rfl
  have h0 : Function.update (![p, p, p] : Fin 3 → ℕ) 2 p = ![p, p, p] := by
    ext i; fin_cases i <;> rfl
  simpa only [thetaSpace3D_def, rhoSpace3D_def, h1, h0] using
    map_pderiv_tensorPolySpace ![p, p, p] 2 p

/-- Bridge to the 3D mimetic cochain complex: `card (TensorFaceIdx (p + 1) (p + 1) (p + 1))`
equals `finrank ℝ (velSpace3D p)`. -/
theorem card_tensorFaceIdx_eq_finrank_velSpace3D (p : ℕ) :
    Fintype.card (FiniteElement.TensorFaceIdx (p + 1) (p + 1) (p + 1)) =
      Module.finrank ℝ (velSpace3D p) := by
  rw [finrank_velSpace3D]; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- Bridge to the 3D mimetic cochain complex: `card (TensorCellIdx (p + 1) (p + 1) (p + 1))`
equals `finrank ℝ (rhoSpace3D p)`. -/
theorem card_tensorCellIdx_eq_finrank_rhoSpace3D (p : ℕ) :
    Fintype.card (FiniteElement.TensorCellIdx (p + 1) (p + 1) (p + 1)) =
      Module.finrank ℝ (rhoSpace3D p) := by
  rw [finrank_rhoSpace3D]; simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- Bridge to the 3D mimetic cochain complex: the `z`-normal horizontal-face index block has
cardinality `finrank ℝ (thetaSpace3D p)`. -/
theorem card_vertFaceIdx_eq_finrank_thetaSpace3D (p : ℕ) :
    Fintype.card (Fin (p + 1) × Fin (p + 1) × Fin (p + 2)) =
      Module.finrank ℝ (thetaSpace3D p) := by
  rw [finrank_thetaSpace3D]; simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- Cochain-level `(2 + 1)` horizontal–vertical divergence splitting and surjectivity on the
order-`p` hexahedral reference element `(p + 1, p + 1, p + 1)`. -/
theorem compatible_cochain_div_surjective_and_split (p : ℕ) :
    Function.Surjective (@FiniteElement.tensorDiv (p + 1) (p + 1) (p + 1)) ∧
      ∀ f : FiniteElement.Cochain2 (p + 1) (p + 1) (p + 1),
        FiniteElement.tensorDiv f =
          FiniteElement.tensorDivHoriz f + FiniteElement.tensorDivVert f :=
  ⟨FiniteElement.tensorDiv_surjective (p + 1) (p + 1) (p + 1),
    FiniteElement.tensorDiv_eq_horiz_add_vert⟩

/-- Compatibility of scalar identity pushforward (`idPushforward` on `V_ρ`, `V_θ`) with
contravariant Piola velocity pushforward (`contravariantPiolaPushforward` on `V_u`): pairing
`(q ∘ Φ⁻¹) • Piola_Φ(u)` against the Nanson normal recovers `q(x) (u(x) · n)`. -/
theorem scalar_weighted_contravariantPiola_normal_flux {d : ℕ}
    (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    (qRef : (Fin d → ℝ) → ℝ) (uRef : (Fin d → ℝ) → (Fin d → ℝ)) (x nRef : Fin d → ℝ) :
    dotProduct
      (FiniteElement.idPushforward (R := ℝ) Φ.toEquiv qRef (Φ x) •
        FiniteElement.contravariantPiolaPushforward Φ uRef (Φ x))
      ((LinearMap.toMatrix' Φ.linear.toLinearMap).det •
        (LinearMap.toMatrix' Φ.linear.symm.toLinearMap)ᵀ.mulVec nRef) =
      qRef x * dotProduct (uRef x) nRef := by
  have hid : FiniteElement.idPushforward (R := ℝ) Φ.toEquiv qRef (Φ x) = qRef x :=
    FiniteElement.idPushforward_apply_map Φ.toEquiv qRef x
  rw [hid, smul_dotProduct, smul_eq_mul, FiniteElement.dotProduct_contravariantPiolaPushforward]

/-! ### 2. Facet Jump, Average, Outer-Product Normal Jump, and Upwind Trace Calculus -/

/-- Scalar jump `[[a]] = a⁺ - a⁻` across an interior element facet. -/
def scalarJump (aPlus aMinus : ℝ) : ℝ := aPlus - aMinus

lemma scalarJump_def : scalarJump = fun aPlus aMinus ↦ aPlus - aMinus := rfl
@[simp, grind =] lemma scalarJump_apply (aPlus aMinus : ℝ) :
    scalarJump aPlus aMinus = aPlus - aMinus := rfl

/-- Arithmetic facet average `⟨a⟩ = (a⁺ + a⁻) / 2` across an interior element facet. -/
noncomputable def facetAvg (aPlus aMinus : ℝ) : ℝ := (aPlus + aMinus) / 2

lemma facetAvg_def : facetAvg = fun aPlus aMinus ↦ (aPlus + aMinus) / 2 := rfl
@[simp, grind =] lemma facetAvg_apply (aPlus aMinus : ℝ) :
    facetAvg aPlus aMinus = (aPlus + aMinus) / 2 := rfl

/-- Vector normal jump `[[x]]_n = (x⁺ - x⁻) · n` across an element facet with normal `n`. -/
def normalVecJump {d : ℕ} (n xPlus xMinus : Fin d → ℝ) : ℝ := dotProduct (xPlus - xMinus) n

lemma normalVecJump_def {d : ℕ} :
    normalVecJump (d := d) = fun n xPlus xMinus ↦ dotProduct (xPlus - xMinus) n := rfl
@[simp, grind =] lemma normalVecJump_apply {d : ℕ} (n xPlus xMinus : Fin d → ℝ) :
    normalVecJump n xPlus xMinus = dotProduct (xPlus - xMinus) n := rfl

/-- Two-sided outer-product normal jump `[[x ⊗ y]]_n = (n⁺ · x⁺) y⁺ + (n⁻ · x⁻) y⁻`. -/
def tensorNormalJump {d : ℕ} (nPlus nMinus xPlus xMinus yPlus yMinus : Fin d → ℝ) : Fin d → ℝ :=
  (dotProduct nPlus xPlus) • yPlus + (dotProduct nMinus xMinus) • yMinus

lemma tensorNormalJump_def {d : ℕ} :
    tensorNormalJump (d := d) = fun nPlus nMinus xPlus xMinus yPlus yMinus ↦
      (dotProduct nPlus xPlus) • yPlus + (dotProduct nMinus xMinus) • yMinus := rfl

@[simp, grind =]
lemma tensorNormalJump_apply {d : ℕ} (nPlus nMinus xPlus xMinus yPlus yMinus : Fin d → ℝ)
    (i : Fin d) :
    tensorNormalJump nPlus nMinus xPlus xMinus yPlus yMinus i =
      dotProduct nPlus xPlus * yPlus i + dotProduct nMinus xMinus * yMinus i := rfl

/-- Discrete Leibniz product rule: `a⁺ b⁺ - a⁻ b⁻ = [[a]] ⟨b⟩ + ⟨a⟩ [[b]]`. -/
theorem sub_mul_eq_scalarJump_facetAvg (aPlus aMinus bPlus bMinus : ℝ) :
    aPlus * bPlus - aMinus * bMinus =
      scalarJump aPlus aMinus * facetAvg bPlus bMinus +
        facetAvg aPlus aMinus * scalarJump bPlus bMinus := by
  simp only [scalarJump_apply, facetAvg_apply]; ring

/-- Two-sided normal flux jump-average decomposition:
`(q⁺ · n) b⁺ - (q⁻ · n) b⁻ = [[q]]_n ⟨b⟩ + ⟨q · n⟩ [[b]]`. -/
theorem normal_flux_diff_eq_normalVecJump_facetAvg {d : ℕ} (n qPlus qMinus : Fin d → ℝ)
    (bPlus bMinus : ℝ) :
    dotProduct qPlus n * bPlus - dotProduct qMinus n * bMinus =
      normalVecJump n qPlus qMinus * facetAvg bPlus bMinus +
        facetAvg (dotProduct qPlus n) (dotProduct qMinus n) * scalarJump bPlus bMinus := by
  rw [sub_mul_eq_scalarJump_facetAvg, scalarJump_apply, normalVecJump_apply, sub_dotProduct]

/-- Opposite-normal reduction: when `n⁻ = -n⁺`, `[[x ⊗ y]]_n = (n⁺ · x⁺) y⁺ - (n⁺ · x⁻) y⁻`. -/
theorem tensorNormalJump_of_neg_normal {d : ℕ} {nPlus nMinus : Fin d → ℝ}
    (hn : nMinus = -nPlus) (xPlus xMinus yPlus yMinus : Fin d → ℝ) :
    tensorNormalJump nPlus nMinus xPlus xMinus yPlus yMinus =
      (dotProduct nPlus xPlus) • yPlus - (dotProduct nPlus xMinus) • yMinus := by
  subst hn; ext i; simp [sub_eq_add_neg]

/-- Normal-continuous `H(div)` simplification: when `n⁻ = -n⁺` and `n⁺ · u⁺ = n⁺ · u⁻`,
`[[u ⊗ w]]_n = (n⁺ · u⁺) (w⁺ - w⁻)`. -/
theorem tensorNormalJump_of_normal_continuous {d : ℕ} {nPlus nMinus uPlus uMinus : Fin d → ℝ}
    (hn : nMinus = -nPlus) (hu : dotProduct nPlus uPlus = dotProduct nPlus uMinus)
    (wPlus wMinus : Fin d → ℝ) :
    tensorNormalJump nPlus nMinus uPlus uMinus wPlus wMinus =
      (dotProduct nPlus uPlus) • (wPlus - wMinus) := by
  rw [tensorNormalJump_of_neg_normal hn, ← hu, smul_sub]

/-- Additive splitting of the 3D vector normal jump into horizontal and vertical normal jumps. -/
theorem normalVecJump_eq_horiz_add_vert (n xPlus xMinus : Fin 3 → ℝ) :
    normalVecJump n xPlus xMinus =
      normalVecJump n (horizVec xPlus) (horizVec xMinus) +
        normalVecJump n (vertVec xPlus) (vertVec xMinus) := by
  simp only [normalVecJump_apply]
  conv_lhs => rw [← horizVec_add_vertVec xPlus, ← horizVec_add_vertVec xMinus]
  have hsub : horizVec xPlus + vertVec xPlus - (horizVec xMinus + vertVec xMinus) =
      (horizVec xPlus - horizVec xMinus) + (vertVec xPlus - vertVec xMinus) := by abel
  rw [hsub, add_dotProduct]

/-- On any horizontal or vertical facet of an extruded 3D mesh (`horizVec n = 0 ∨ vertVec n = 0`),
`[[u]]_n = 0` implies both `[[u_h]]_n = 0` and `[[u_v]]_n = 0`. -/
theorem normalVecJump_horiz_vert_eq_zero_of_extruded {n uPlus uMinus : Fin 3 → ℝ}
    (hExt : horizVec n = 0 ∨ vertVec n = 0) (hCont : normalVecJump n uPlus uMinus = 0) :
    normalVecJump n (horizVec uPlus) (horizVec uMinus) = 0 ∧
      normalVecJump n (vertVec uPlus) (vertVec uMinus) = 0 := by
  have hsplit := normalVecJump_eq_horiz_add_vert n uPlus uMinus
  rcases hExt with hh | hv
  · have hvn : n = vertVec n := by
      have h := horizVec_add_vertVec n; rw [hh, zero_add] at h; exact h.symm
    have h0 : normalVecJump n (horizVec uPlus) (horizVec uMinus) = 0 := by
      rw [normalVecJump_apply, hvn, sub_dotProduct, dotProduct_horizVec_vertVec,
        dotProduct_horizVec_vertVec, sub_self]
    exact ⟨h0, by linarith⟩
  · have hhn : n = horizVec n := by
      have h := horizVec_add_vertVec n; rw [hv, add_zero] at h; exact h.symm
    have h0 : normalVecJump n (vertVec uPlus) (vertVec uMinus) = 0 := by
      rw [normalVecJump_apply, hhn, sub_dotProduct, dotProduct_vertVec_horizVec,
        dotProduct_vertVec_horizVec, sub_self]
    exact ⟨by linarith, h0⟩

/-- Sharpness of extruded-facet alignment: on tilted normal `![1, 0, 1]`, `[[u]]_n = 0` alone does
not force `[[u_h]]_n ρ^* + [[u_v]]_n ⟨ρ⟩ = 0`. -/
theorem exists_tilted_normal_normalVecJump_split_nonzero :
    ∃ (n uPlus uMinus : Fin 3 → ℝ) (rhoPlus rhoMinus : ℝ),
      normalVecJump n uPlus uMinus = 0 ∧
        normalVecJump n (horizVec uPlus) (horizVec uMinus) *
            FiniteElement.upwindTrace (dotProduct uPlus n) rhoPlus rhoMinus +
          normalVecJump n (vertVec uPlus) (vertVec uMinus) * facetAvg rhoPlus rhoMinus ≠ 0 := by
  refine ⟨![1, 0, 1], ![1, 0, -1], 0, 2, 0, by simp [normalVecJump_apply], ?_⟩
  have hdot : dotProduct (![1, 0, -1] : Fin 3 → ℝ) ![1, 0, 1] = 0 := by simp
  rw [hdot, FiniteElement.upwindTrace_of_nonneg le_rfl]
  simp only [normalVecJump_apply, horizVec_eq_vec3, vertVec_eq_vec3, facetAvg_apply]
  norm_num

/-- Positive scalar jump dissipation of `FiniteElement.upwindTrace`:
`(u · n) [[a]] a^* - (1/2) (u · n) ((a⁺)^2 - (a⁻)^2) = (1/2) |u · n| [[a]]^2`. -/
theorem upwind_scalar_jump_dissipation {d : ℕ} (u n : Fin d → ℝ) (aPlus aMinus : ℝ) :
    dotProduct u n * scalarJump aPlus aMinus *
        FiniteElement.upwindTrace (dotProduct u n) aPlus aMinus -
      (1 / 2 : ℝ) * dotProduct u n * (aPlus ^ 2 - aMinus ^ 2) =
      (1 / 2 : ℝ) * |dotProduct u n| * (scalarJump aPlus aMinus) ^ 2 := by
  by_cases h : 0 ≤ dotProduct u n
  · rw [FiniteElement.upwindTrace_of_nonneg h, abs_of_nonneg h, scalarJump_apply]; ring
  · have hlt : dotProduct u n < 0 := not_le.mp h
    rw [FiniteElement.upwindTrace_of_neg hlt, abs_of_neg hlt, scalarJump_apply]; ring

/-- Non-negativity of the upwind scalar jump dissipation across any facet. -/
theorem upwind_scalar_jump_dissipation_nonneg {d : ℕ} (u n : Fin d → ℝ) (aPlus aMinus : ℝ) :
    0 ≤ dotProduct u n * scalarJump aPlus aMinus *
          FiniteElement.upwindTrace (dotProduct u n) aPlus aMinus -
        (1 / 2 : ℝ) * dotProduct u n * (aPlus ^ 2 - aMinus ^ 2) := by
  rw [upwind_scalar_jump_dissipation]; positivity

/-- Kinetic-energy facet jump dissipation for `H(div)` velocities (`n⁻ = -n⁺`, `n⁺ · u⁺ = n⁺ · u⁻`):
`[[u ⊗ u]]_n · u^* - (1/2) (n⁺ · u⁺) (‖u⁺‖² - ‖u⁻‖²) = (1/2) |u⁺ · n⁺| ‖u⁺ - u⁻‖²`. -/
theorem tensorNormalJump_upwind_dissipation {d : ℕ} {nPlus nMinus uPlus uMinus : Fin d → ℝ}
    (hn : nMinus = -nPlus) (hu : dotProduct nPlus uPlus = dotProduct nPlus uMinus) :
    dotProduct (tensorNormalJump nPlus nMinus uPlus uMinus uPlus uMinus)
        (FiniteElement.upwindTrace (dotProduct uPlus nPlus) uPlus uMinus) -
      (1 / 2 : ℝ) * dotProduct nPlus uPlus *
        (dotProduct uPlus uPlus - dotProduct uMinus uMinus) =
      (1 / 2 : ℝ) * |dotProduct uPlus nPlus| * dotProduct (uPlus - uMinus) (uPlus - uMinus) := by
  rw [tensorNormalJump_of_normal_continuous hn hu, smul_dotProduct, smul_eq_mul,
    dotProduct_comm uPlus nPlus]
  have hquad : dotProduct (uPlus - uMinus) (uPlus - uMinus) =
      dotProduct uPlus uPlus - 2 * dotProduct uPlus uMinus + dotProduct uMinus uMinus := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm uMinus uPlus]; ring
  by_cases h : 0 ≤ dotProduct nPlus uPlus
  · rw [FiniteElement.upwindTrace_of_nonneg h, abs_of_nonneg h, sub_dotProduct,
      dotProduct_comm uMinus uPlus, hquad]; ring
  · have hlt : dotProduct nPlus uPlus < 0 := not_le.mp h
    rw [FiniteElement.upwindTrace_of_neg hlt, abs_of_neg hlt, sub_dotProduct, hquad]; ring

/-! ### 3. Vertical Streamline Upwind Petrov–Galerkin (SUPG) Stabilization -/

/-- Vertical SUPG stabilization coefficient `τ = 1 / √15`. -/
noncomputable def supgTau : ℝ := 1 / Real.sqrt 15

lemma supgTau_def : supgTau = 1 / Real.sqrt 15 := rfl

/-- Strict positivity of `supgTau = 1 / √15`. -/
theorem supgTau_pos : 0 < supgTau := by rw [supgTau_def]; positivity

/-- Exact rational square `supgTau ^ 2 = 1 / 15`. -/
theorem supgTau_sq : supgTau ^ 2 = 1 / 15 := by
  rw [supgTau_def, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]

/-- Vertical SUPG-modified test function `γ^*(x) = γ(x) + τ (k̂ · u(x)) ∂_z γ(x)`. -/
noncomputable def supgTest (τ : ℝ) (u : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (γ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  γ x + τ * dotProduct verticalUnit (u x) * spatialPartial 2 γ x

lemma supgTest_def (τ : ℝ) (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (γ : (Fin 3 → ℝ) → ℝ) :
    supgTest τ u γ = fun x ↦ γ x + τ * dotProduct verticalUnit (u x) * spatialPartial 2 γ x := rfl

@[simp, grind =]
lemma supgTest_apply (τ : ℝ) (u : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (γ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    supgTest τ u γ x = γ x + τ * u x 2 * spatialPartial 2 γ x := by simp [supgTest_def]

/-- When `τ = 0`, `supgTest` reduces identically to `γ`. -/
theorem supgTest_zero_tau (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (γ : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) : supgTest 0 u γ x = γ x := by simp

/-- When the vertical wind `u_2(x)` vanishes, `supgTest` reduces to `γ(x)`. -/
theorem supgTest_of_vert_wind_eq_zero (τ : ℝ) {u : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (γ : (Fin 3 → ℝ) → ℝ) {x : Fin 3 → ℝ} (hu : u x 2 = 0) :
    supgTest τ u γ x = γ x := by simp [hu]

/-- When the vertical derivative `∂_z γ(x)` vanishes, `supgTest` reduces to `γ(x)`. -/
theorem supgTest_of_vert_deriv_eq_zero (τ : ℝ) (u : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {γ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hγ : spatialPartial 2 γ x = 0) :
    supgTest τ u γ x = γ x := by rw [supgTest_apply, hγ, mul_zero, add_zero]

/-- Constant test functions are unchanged by vertical SUPG modification. -/
theorem supgTest_const (τ : ℝ) (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (c : ℝ) (x : Fin 3 → ℝ) :
    supgTest τ u (fun _ ↦ c) x = c := by simp

/-- General-`τ` vertical streamline dissipation identity: testing `(u_v · ∇_v) θ` against
`supgTest τ u θ` adds `τ (u_2 ∂_z θ)^2` to `θ (u_v · ∇_v) θ`. -/
theorem supgTest_mul_vertAdvect (τ : ℝ) (u : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (θ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    supgTest τ u θ x * dotProduct (vertVec (u x)) (vertGrad θ x) =
      θ x * dotProduct (vertVec (u x)) (vertGrad θ x) + τ * (u x 2 * spatialPartial 2 θ x) ^ 2 := by
  have hvert : dotProduct (vertVec (u x)) (vertGrad θ x) = u x 2 * spatialPartial 2 θ x := by
    change dotProduct (vertVec (u x)) (vertVec (spatialGrad θ x)) = _
    rw [vertVec_eq_vec3, vertVec_eq_vec3]; simp
  rw [hvert, supgTest_apply]; ring

/-- Positive-semidefinite vertical streamline dissipation for `supgTau = 1 / √15`. -/
theorem supgTest_supgTau_mul_vertAdvect (u : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (θ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    supgTest supgTau u θ x * dotProduct (vertVec (u x)) (vertGrad θ x) =
      θ x * dotProduct (vertVec (u x)) (vertGrad θ x) +
        supgTau * (u x 2 * spatialPartial 2 θ x) ^ 2 :=
  supgTest_mul_vertAdvect supgTau u θ x

/-- Pointwise non-negativity of the vertical SUPG streamline stabilization increment. -/
theorem supgTest_supgTau_stabilization_nonneg (u : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (θ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    θ x * dotProduct (vertVec (u x)) (vertGrad θ x) ≤
      supgTest supgTau u θ x * dotProduct (vertVec (u x)) (vertGrad θ x) := by
  rw [supgTest_supgTau_mul_vertAdvect]
  nlinarith [supgTau_pos, sq_nonneg (u x 2 * spatialPartial 2 θ x)]

/-- Strict positivity of the vertical SUPG streamline stabilization increment whenever `u_2(x) ≠ 0`
and `∂_z θ(x) ≠ 0`. -/
theorem supgTest_supgTau_stabilization_pos {u : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {θ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hu : u x 2 ≠ 0) (hθ : spatialPartial 2 θ x ≠ 0) :
    θ x * dotProduct (vertVec (u x)) (vertGrad θ x) <
      supgTest supgTau u θ x * dotProduct (vertVec (u x)) (vertGrad θ x) := by
  rw [supgTest_supgTau_mul_vertAdvect]
  linarith [mul_pos supgTau_pos (sq_pos_of_ne_zero (mul_ne_zero hu hθ))]

/-! ### 4. Weak Variational Residuals, Mass Conservation, and 3D Hydrostatic Consistency -/

/-- Outer-product divergence `∇ · (u ⊗ w)` with `i`-th component `∇ · (w_i u)`. -/
noncomputable def vecOuterDiv (u w : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ spatialDiv (fun y ↦ w y i • u y) x

lemma vecOuterDiv_def (u w : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    vecOuterDiv u w = fun x i ↦ spatialDiv (fun y ↦ w y i • u y) x := rfl
@[simp, grind =] lemma vecOuterDiv_apply (u w : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ)
    (i : Fin 3) : vecOuterDiv u w x i = spatialDiv (fun y ↦ w y i • u y) x := rfl

/-- Pointwise vector-advection integration-by-parts identity: for differentiable `u` and `w` at `x`,
`(∇ · (u ⊗ w)) · u + w · ((u · ∇) u) = ∇ · ((w · u) u)`. -/
theorem dotProduct_vecOuterDiv_add_vecAdvect {u w : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : ∀ i, DifferentiableAt ℝ (fun y ↦ u y i) x)
    (hw : ∀ i, DifferentiableAt ℝ (fun y ↦ w y i) x) :
    dotProduct (vecOuterDiv u w x) (u x) + dotProduct (w x) (vecAdvect (u x) u x) =
      spatialDiv (fun y ↦ dotProduct (w y) (u y) • u y) x := by
  have hm : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ w y i * u y i) x := fun i ↦ (hw i).mul (hu i)
  have hwu_eq : (fun y ↦ dotProduct (w y) (u y)) =
      fun y ↦ (w y 0 * u y 0 + w y 1 * u y 1) + w y 2 * u y 2 := by
    ext y; simp [dotProduct, Fin.sum_univ_three]
  have hwu_diff : DifferentiableAt ℝ (fun y ↦ dotProduct (w y) (u y)) x := by
    rw [hwu_eq]; exact ((hm 0).add (hm 1)).add (hm 2)
  rw [← spatialDiv_smul_eq (fun y ↦ dotProduct (w y) (u y)) u x hwu_diff hu]
  have hcomp : ∀ i : Fin 3, spatialDiv (fun y ↦ w y i • u y) x =
      w x i * spatialDiv u x + dotProduct (u x) (spatialGrad (fun y ↦ w y i) x) :=
    fun i ↦ (spatialDiv_smul_eq (fun y ↦ w y i) u x (hw i) hu).symm
  have hfderiv : fderiv ℝ (fun y ↦ (w y 0 * u y 0 + w y 1 * u y 1) + w y 2 * u y 2) x =
      (w x 0 • fderiv ℝ (fun y ↦ u y 0) x + u x 0 • fderiv ℝ (fun y ↦ w y 0) x +
        (w x 1 • fderiv ℝ (fun y ↦ u y 1) x + u x 1 • fderiv ℝ (fun y ↦ w y 1) x)) +
      (w x 2 • fderiv ℝ (fun y ↦ u y 2) x + u x 2 • fderiv ℝ (fun y ↦ w y 2) x) := by
    rw [fderiv_fun_add ((hm 0).fun_add (hm 1)) (hm 2), fderiv_fun_add (hm 0) (hm 1),
      fderiv_fun_mul (hw 0) (hu 0), fderiv_fun_mul (hw 1) (hu 1), fderiv_fun_mul (hw 2) (hu 2)]
  rw [hwu_eq]
  simp only [dotProduct, vecOuterDiv_apply, vecAdvect_apply, hcomp, spatialGrad_apply,
    spatialPartial_apply, Fin.sum_univ_three, hfderiv, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Unconditional horizontal–vertical divergence decomposition: `∇ · u_h + ∇ · u_v = ∇ · u`. -/
theorem spatialDiv_horizVec_add_vertVec (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    spatialDiv (fun y ↦ horizVec (u y)) x + spatialDiv (fun y ↦ vertVec (u y)) x =
      spatialDiv u x := by
  simp only [spatialDiv_apply, Fin.sum_univ_three, horizVec_apply, vertVec_apply,
    verticalUnit_zero, verticalUnit_one, verticalUnit_two, mul_zero, sub_zero, mul_one, sub_self,
    fderiv_const_apply, zero_apply]
  ring

/-- Pointwise split-continuity cancellation identity: for differentiable `φ` and `u` at `x`,
`φ(x) ρ (∇ · u)(x) - ∇ · (φ u_h)(x) ρ - ∇ · (φ u_v)(x) ρ = -ρ (u(x) · ∇φ(x))`. -/
theorem split_continuity_integrand_eq {φ : (Fin 3 → ℝ) → ℝ} {u : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (ρ : ℝ) (hφ : DifferentiableAt ℝ φ x)
    (hu : ∀ i, DifferentiableAt ℝ (fun y ↦ u y i) x) :
    φ x * ρ * spatialDiv u x -
        spatialDiv (fun y ↦ φ y • horizVec (u y)) x * ρ -
        spatialDiv (fun y ↦ φ y • vertVec (u y)) x * ρ =
      -ρ * dotProduct (u x) (spatialGrad φ x) := by
  have huh : ∀ i, DifferentiableAt ℝ (fun y ↦ horizVec (u y) i) x := fun i ↦ by
    fin_cases i <;>
      [simpa [horizVec_apply] using hu 0; simpa [horizVec_apply] using hu 1; simp [horizVec_apply]]
  have huv : ∀ i, DifferentiableAt ℝ (fun y ↦ vertVec (u y) i) x := fun i ↦ by
    fin_cases i <;> [simp [vertVec_apply]; simp [vertVec_apply]; simpa [vertVec_apply] using hu 2]
  rw [← spatialDiv_smul_eq φ (fun y ↦ horizVec (u y)) x hφ huh,
    ← spatialDiv_smul_eq φ (fun y ↦ vertVec (u y)) x hφ huv,
    ← spatialDiv_horizVec_add_vertVec u x]
  have hdot : dotProduct (horizVec (u x)) (spatialGrad φ x) +
      dotProduct (vertVec (u x)) (spatialGrad φ x) = dotProduct (u x) (spatialGrad φ x) := by
    rw [← add_dotProduct, horizVec_add_vertVec]
  rw [← hdot]; ring

/-- Oriented interior facet between elements `elemPlus` (`+` side) and `elemMinus` (`-` side) of a
broken 3D mesh, equipped with surface measure `area` and outward unit normal `normal`. -/
@[ext]
structure IntFacet3D (numElems : ℕ) where
  /-- Element index on the `+` side of the interior facet. -/
  elemPlus : Fin numElems
  /-- Element index on the `-` side of the interior facet. -/
  elemMinus : Fin numElems
  /-- Surface measure `dS` supported on the interior facet in `ℝ³`. -/
  area : Measure (Fin 3 → ℝ)
  /-- Unit normal vector field `n = n⁺` pointing outward from `elemPlus`. -/
  normal : (Fin 3 → ℝ) → (Fin 3 → ℝ)

/-- Oriented vertical interior facet (`Γ_v`) between adjacent columns `elemPlus` and `elemMinus`
of an extruded 3D mesh, equipped with surface measure `area` and horizontal normal `normal`. -/
@[ext]
structure VertFacet3D (numElems : ℕ) where
  /-- Element index on the `+` side of the vertical facet. -/
  elemPlus : Fin numElems
  /-- Element index on the `-` side of the vertical facet. -/
  elemMinus : Fin numElems
  /-- Surface measure `dS` supported on the vertical facet in `ℝ³`. -/
  area : Measure (Fin 3 → ℝ)
  /-- Unit normal vector field `n = n⁺` pointing outward from `elemPlus`. -/
  normal : (Fin 3 → ℝ) → (Fin 3 → ℝ)

/-- Oriented exterior domain boundary facet (`∂Γ`) of element `elem`, equipped with surface measure
`area` and outward unit normal `normal`. -/
@[ext]
structure BdryFacet3D (numElems : ℕ) where
  /-- Interior element index adjacent to the boundary facet. -/
  elem : Fin numElems
  /-- Surface measure `dS` supported on the exterior boundary facet in `ℝ³`. -/
  area : Measure (Fin 3 → ℝ)
  /-- Outward unit normal vector field `n` along the exterior boundary facet. -/
  normal : (Fin 3 → ℝ) → (Fin 3 → ℝ)

/-- Measure-theoretic broken 3D hexahedral finite element mesh carrier with cell volume measures
`elemVol`, interior facets `intFacets` (`Γ`), vertical inter-column facets `vertFacets` (`Γ_v`),
and exterior boundary facets `bdryFacets` (`∂Γ`). -/
structure HexahedralMesh3D where
  /-- Number of 3D hexahedral elements in the mesh. -/
  numElems : ℕ
  /-- Number of interior facets (`Γ`) across the mesh. -/
  numIntFacets : ℕ
  /-- Number of vertical interior facets (`Γ_v`) between columns. -/
  numVertFacets : ℕ
  /-- Number of exterior domain boundary facets (`∂Γ`). -/
  numBdryFacets : ℕ
  /-- Element volume measure `dV` on each cell `K : Fin numElems`. -/
  elemVol : Fin numElems → Measure (Fin 3 → ℝ)
  /-- Interior facets `Γ` of the mesh. -/
  intFacets : Fin numIntFacets → IntFacet3D numElems
  /-- Vertical inter-column interior facets `Γ_v` of the mesh. -/
  vertFacets : Fin numVertFacets → VertFacet3D numElems
  /-- Exterior domain boundary facets `∂Γ` of the mesh. -/
  bdryFacets : Fin numBdryFacets → BdryFacet3D numElems

/-- Weak momentum residual functional for test velocity `w`, combining elementwise time derivative,
Coriolis acceleration, integrated-by-parts outer-product advection, Exner pressure gradient, and
gravity with boundary upwind momentum flux and interior-facet centered Exner pressure jump terms. -/
noncomputable def weakMomResidual (C : MoistGasConstants) (f : ℝ) (M : HexahedralMesh3D)
    (u : Fin M.numElems → ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (thetaVd mv mc exner : Fin M.numElems → ℝ → (Fin 3 → ℝ) → ℝ)
    (w : Fin M.numElems → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) : ℝ :=
  (∑ K : Fin M.numElems,
      ∫ x, (dotProduct (w K x) (vecTimePartial (u K) t x) +
        dotProduct (w K x) (coriolisVec f (u K t x)) -
        dotProduct (vecOuterDiv (u K t) (w K) x) (u K t x) -
        C.cpDry *
          spatialDiv (fun y ↦
            (thetaVd K t y / (1 + totalMoisture (mv K t y) (mc K t y))) • w K y) x *
          exner K t x +
        C.g * dotProduct verticalUnit (w K x)) ∂(M.elemVol K)) +
    (∑ F : Fin M.numBdryFacets,
      let bF := M.bdryFacets F
      ∫ x, dotProduct
        (tensorNormalJump (bF.normal x) (-bF.normal x) (u bF.elem t x) 0 (w bF.elem x) 0)
        (FiniteElement.upwindTrace (dotProduct (u bF.elem t x) (bF.normal x))
          (u bF.elem t x) 0) ∂bF.area) +
    (∑ F : Fin M.numIntFacets,
      let iF := M.intFacets F
      ∫ x, C.cpDry *
        normalVecJump (iF.normal x)
          ((thetaVd iF.elemPlus t x /
              (1 + totalMoisture (mv iF.elemPlus t x) (mc iF.elemPlus t x))) • w iF.elemPlus x)
          ((thetaVd iF.elemMinus t x /
              (1 + totalMoisture (mv iF.elemMinus t x) (mc iF.elemMinus t x))) • w iF.elemMinus x) *
        facetAvg (exner iF.elemPlus t x) (exner iF.elemMinus t x) ∂iF.area)

/-- Weak dry-density continuity residual functional for test scalar `phi`, combining horizontal
upwind facet fluxes `[[φ u_h]]_n ρ^*` with vertical centered facet fluxes `[[φ u_v]]_n ⟨ρ⟩`. -/
noncomputable def weakRhoResidual (M : HexahedralMesh3D)
    (u : Fin M.numElems → ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (rho : Fin M.numElems → ℝ → (Fin 3 → ℝ) → ℝ)
    (phi : Fin M.numElems → (Fin 3 → ℝ) → ℝ) (t : ℝ) : ℝ :=
  (∑ K : Fin M.numElems,
      ∫ x, (phi K x * timePartial (rho K) t x +
        phi K x * rho K t x * spatialDiv (u K t) x -
        spatialDiv (fun y ↦ phi K y • horizVec (u K t y)) x * rho K t x -
        spatialDiv (fun y ↦ phi K y • vertVec (u K t y)) x * rho K t x) ∂(M.elemVol K)) +
    (∑ F : Fin M.numIntFacets,
      let iF := M.intFacets F
      ∫ x, (normalVecJump (iF.normal x)
          (phi iF.elemPlus x • horizVec (u iF.elemPlus t x))
          (phi iF.elemMinus x • horizVec (u iF.elemMinus t x)) *
        FiniteElement.upwindTrace (dotProduct (u iF.elemPlus t x) (iF.normal x))
          (rho iF.elemPlus t x) (rho iF.elemMinus t x) +
        normalVecJump (iF.normal x)
          (phi iF.elemPlus x • vertVec (u iF.elemPlus t x))
          (phi iF.elemMinus x • vertVec (u iF.elemMinus t x)) *
        facetAvg (rho iF.elemPlus t x) (rho iF.elemMinus t x)) ∂iF.area)

/-- Weak virtual dry potential temperature residual functional for test function `gamma`, using
`supgTest supgTau` in transport terms and unmodified `gamma` in time-derivative, `μ`-divergence,
and source terms. -/
noncomputable def weakThetaResidual (C : MoistGasConstants) (M : HexahedralMesh3D)
    (u : Fin M.numElems → ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (thetaVd mv mc sourceTheta : Fin M.numElems → ℝ → (Fin 3 → ℝ) → ℝ)
    (gamma : Fin M.numElems → (Fin 3 → ℝ) → ℝ) (t : ℝ) : ℝ :=
  (∑ K : Fin M.numElems,
      ∫ x, (gamma K x * timePartial (thetaVd K) t x +
        thermoMu C (mv K t x) (mc K t x) * gamma K x * thetaVd K t x * spatialDiv (u K t) x -
        spatialDiv (fun y ↦ supgTest supgTau (u K t) (gamma K) y • horizVec (u K t y)) x *
          thetaVd K t x +
        supgTest supgTau (u K t) (gamma K) x *
          dotProduct (vertVec (u K t x)) (vertGrad (thetaVd K t) x) -
        gamma K x * sourceTheta K t x) ∂(M.elemVol K)) +
    (∑ F : Fin M.numVertFacets,
      let vF := M.vertFacets F
      ∫ x, normalVecJump (vF.normal x)
        (supgTest supgTau (u vF.elemPlus t) (gamma vF.elemPlus) x • horizVec (u vF.elemPlus t x))
        (supgTest supgTau (u vF.elemMinus t) (gamma vF.elemMinus) x •
          horizVec (u vF.elemMinus t x)) *
        FiniteElement.upwindTrace (dotProduct (u vF.elemPlus t x) (vF.normal x))
          (thetaVd vF.elemPlus t x) (thetaVd vF.elemMinus t x) ∂vF.area)

/-- Weak water-vapour mixing ratio residual functional for test function `gamma`, using
`supgTest supgTau` in transport terms and unmodified `gamma` in time-derivative and source terms. -/
noncomputable def weakMvResidual (M : HexahedralMesh3D)
    (u : Fin M.numElems → ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (mv sourceVap : Fin M.numElems → ℝ → (Fin 3 → ℝ) → ℝ)
    (gamma : Fin M.numElems → (Fin 3 → ℝ) → ℝ) (t : ℝ) : ℝ :=
  (∑ K : Fin M.numElems,
      ∫ x, (gamma K x * timePartial (mv K) t x -
        spatialDiv (fun y ↦ supgTest supgTau (u K t) (gamma K) y • u K t y) x * mv K t x -
        gamma K x * sourceVap K t x) ∂(M.elemVol K)) +
    (∑ F : Fin M.numVertFacets,
      let vF := M.vertFacets F
      ∫ x, normalVecJump (vF.normal x)
        (supgTest supgTau (u vF.elemPlus t) (gamma vF.elemPlus) x • u vF.elemPlus t x)
        (supgTest supgTau (u vF.elemMinus t) (gamma vF.elemMinus) x • u vF.elemMinus t x) *
        FiniteElement.upwindTrace (dotProduct (u vF.elemPlus t x) (vF.normal x))
          (mv vF.elemPlus t x) (mv vF.elemMinus t x) ∂vF.area)

/-- Weak cloud-water mixing ratio residual functional for test function `gamma`, using
`supgTest supgTau` in transport terms and unmodified `gamma` in time-derivative and source terms. -/
noncomputable def weakMcResidual (M : HexahedralMesh3D)
    (u : Fin M.numElems → ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (mc sourceCloud : Fin M.numElems → ℝ → (Fin 3 → ℝ) → ℝ)
    (gamma : Fin M.numElems → (Fin 3 → ℝ) → ℝ) (t : ℝ) : ℝ :=
  (∑ K : Fin M.numElems,
      ∫ x, (gamma K x * timePartial (mc K) t x -
        spatialDiv (fun y ↦ supgTest supgTau (u K t) (gamma K) y • u K t y) x * mc K t x -
        gamma K x * sourceCloud K t x) ∂(M.elemVol K)) +
    (∑ F : Fin M.numVertFacets,
      let vF := M.vertFacets F
      ∫ x, normalVecJump (vF.normal x)
        (supgTest supgTau (u vF.elemPlus t) (gamma vF.elemPlus) x • u vF.elemPlus t x)
        (supgTest supgTau (u vF.elemMinus t) (gamma vF.elemMinus) x • u vF.elemMinus t x) *
        FiniteElement.upwindTrace (dotProduct (u vF.elemPlus t x) (vF.normal x))
          (mc vF.elemPlus t x) (mc vF.elemMinus t x) ∂vF.area)

/-- Discrete dry-mass conservation: on any extruded 3D mesh whose interior facets are horizontal
or vertical, testing `weakRhoResidual` with `φ = 1` on any velocity field `u` with continuous
normal components across interior facets reduces `weakRhoResidual` identically to
`∑ K, ∫ x, ∂_t ρ_K(t, x) dV`. -/
theorem weakRhoResidual_const_one (M : HexahedralMesh3D)
    (u : Fin M.numElems → ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (rho : Fin M.numElems → ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ)
    (hExtruded : ∀ F : Fin M.numIntFacets, ∀ x : Fin 3 → ℝ,
      horizVec ((M.intFacets F).normal x) = 0 ∨ vertVec ((M.intFacets F).normal x) = 0)
    (hNormalCont : ∀ F : Fin M.numIntFacets, ∀ x : Fin 3 → ℝ,
      normalVecJump ((M.intFacets F).normal x)
        (u (M.intFacets F).elemPlus t x) (u (M.intFacets F).elemMinus t x) = 0) :
    weakRhoResidual M u rho (fun _ _ ↦ 1) t =
      ∑ K : Fin M.numElems, ∫ x, timePartial (rho K) t x ∂(M.elemVol K) := by
  dsimp only [weakRhoResidual]
  have hvol : ∀ K : Fin M.numElems, ∀ x : Fin 3 → ℝ,
      (1 : ℝ) * timePartial (rho K) t x + (1 : ℝ) * rho K t x * spatialDiv (u K t) x -
        spatialDiv (fun y ↦ (1 : ℝ) • horizVec (u K t y)) x * rho K t x -
        spatialDiv (fun y ↦ (1 : ℝ) • vertVec (u K t y)) x * rho K t x =
        timePartial (rho K) t x := fun K x ↦ by
    simp only [one_smul, one_mul, ← spatialDiv_horizVec_add_vertVec (u K t) x]; ring
  have hfacet :
      (∑ F : Fin M.numIntFacets,
        let iF := M.intFacets F
        ∫ x, (normalVecJump (iF.normal x) ((1 : ℝ) • horizVec (u iF.elemPlus t x))
              ((1 : ℝ) • horizVec (u iF.elemMinus t x)) *
            FiniteElement.upwindTrace (dotProduct (u iF.elemPlus t x) (iF.normal x))
              (rho iF.elemPlus t x) (rho iF.elemMinus t x) +
          normalVecJump (iF.normal x) ((1 : ℝ) • vertVec (u iF.elemPlus t x))
              ((1 : ℝ) • vertVec (u iF.elemMinus t x)) *
            facetAvg (rho iF.elemPlus t x) (rho iF.elemMinus t x)) ∂iF.area) = 0 := by
    refine Finset.sum_eq_zero fun F _ ↦ ?_
    have hhv := fun x ↦
      normalVecJump_horiz_vert_eq_zero_of_extruded (hExtruded F x) (hNormalCont F x)
    simp only [one_smul, fun x ↦ (hhv x).1, fun x ↦ (hhv x).2, zero_mul, add_zero, integral_zero]
  simp_rw [hvol]; rw [hfacet, add_zero]

/-! #### Concrete 3D Extruded Hexahedral Meshes and Hydrostatic Equilibrium Consistency -/

/-- Two-dimensional surface measure on `{x ∈ [a, b] | x_i = c}`, obtained by pushing forward
Lebesgue measure on `Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)` along `Fin.insertNth i c`. -/
noncomputable def hexFaceArea (a b : Fin 3 → ℝ) (i : Fin 3) (c : ℝ) : Measure (Fin 3 → ℝ) :=
  Measure.map (@Fin.insertNth 2 (fun _ ↦ ℝ) i c)
    (volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)))

private lemma continuous_insertNth3 (i : Fin 3) (c : ℝ) :
    Continuous (@Fin.insertNth 2 (fun _ ↦ ℝ) i c) := by
  refine continuous_pi fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hne
  · simpa only [Fin.insertNth_apply_same] using continuous_const
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
    simpa only [Fin.insertNth_apply_succAbove] using continuous_apply k

private lemma measurableEmbedding_insertNth3 (i : Fin 3) (c : ℝ) :
    MeasurableEmbedding (@Fin.insertNth 2 (fun _ ↦ ℝ) i c) := by
  have hcont_rem : Continuous (@Fin.removeNth 2 (fun _ ↦ ℝ) i) :=
    continuous_pi fun j ↦ continuous_apply (i.succAbove j)
  have hemb : Topology.IsEmbedding (@Fin.insertNth 2 (fun _ ↦ ℝ) i c) :=
    Function.LeftInverse.isEmbedding (@Fin.removeNth_insertNth 2 (fun _ ↦ ℝ) i c) hcont_rem
      (continuous_insertNth3 i c)
  have hrange : Set.range (@Fin.insertNth 2 (fun _ ↦ ℝ) i c) = {x : Fin 3 → ℝ | x i = c} := by
    ext x
    refine ⟨by rintro ⟨y, rfl⟩; exact @Fin.insertNth_apply_same 2 (fun _ ↦ ℝ) i c y, fun hx ↦ ?_⟩
    refine ⟨@Fin.removeNth 2 (fun _ ↦ ℝ) i x, ?_⟩
    have h := @Fin.insertNth_self_removeNth 2 (fun _ ↦ ℝ) i x
    rwa [hx] at h
  have hclosed : IsClosed (Set.range (@Fin.insertNth 2 (fun _ ↦ ℝ) i c)) := by
    rw [hrange]; exact isClosed_eq (continuous_apply i) continuous_const
  exact hemb.measurableEmbedding hclosed.measurableSet

private lemma integral_hexFaceArea (a b : Fin 3 → ℝ) (i : Fin 3) (c : ℝ)
    (g : (Fin 3 → ℝ) → ℝ) :
    ∫ x, g x ∂(hexFaceArea a b i c) =
      ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        g (@Fin.insertNth 2 (fun _ ↦ ℝ) i c y) :=
  (measurableEmbedding_insertNth3 i c).integral_map g

/-- Exterior boundary facet of hexahedral element `k` on `{x ∈ [a, b] | x_i = c}` with constant
outward normal `nrm`. -/
noncomputable def hexBdryFacet {n : ℕ} (k : Fin n) (a b : Fin 3 → ℝ) (i : Fin 3)
    (c : ℝ) (nrm : Fin 3 → ℝ) : BdryFacet3D n :=
  { elem := k, area := hexFaceArea a b i c, normal := fun _ ↦ nrm }

/-- Concrete single-cell 3D hexahedral mesh on `[0, Lx] × [0, Ly] × [z₁, z₂]`, equipped with
restricted 3D Lebesgue volume measure and all `6` oriented exterior boundary faces. -/
noncomputable def singleHexMesh3D (Lx Ly z₁ z₂ : ℝ) : HexahedralMesh3D :=
  let a : Fin 3 → ℝ := ![0, 0, z₁]
  let b : Fin 3 → ℝ := ![Lx, Ly, z₂]
  { numElems := 1, numIntFacets := 0, numVertFacets := 0, numBdryFacets := 6
    elemVol := fun _ ↦ volume.restrict (Set.Icc a b)
    intFacets := Fin.elim0, vertFacets := Fin.elim0
    bdryFacets := ![hexBdryFacet 0 a b 0 0 ![-1, 0, 0], hexBdryFacet 0 a b 0 Lx ![1, 0, 0],
      hexBdryFacet 0 a b 1 0 ![0, -1, 0], hexBdryFacet 0 a b 1 Ly ![0, 1, 0],
      hexBdryFacet 0 a b 2 z₁ ![0, 0, -1], hexBdryFacet 0 a b 2 z₂ ![0, 0, 1]] }

/-- Concrete two-layer vertically stacked 3D extruded hexahedral column mesh on
`[0, Lx] × [0, Ly] × [z₁, zₘ]` and `[0, Lx] × [0, Ly] × [zₘ, z₂]`, joined across the shared
horizontal interior facet `z = zₘ` with unit normal `verticalUnit` and `10` exterior boundary
faces. -/
noncomputable def twoLayerHexMesh3D (Lx Ly z₁ zₘ z₂ : ℝ) : HexahedralMesh3D :=
  let a₀ : Fin 3 → ℝ := ![0, 0, z₁]
  let b₀ : Fin 3 → ℝ := ![Lx, Ly, zₘ]
  let a₁ : Fin 3 → ℝ := ![0, 0, zₘ]
  let b₁ : Fin 3 → ℝ := ![Lx, Ly, z₂]
  { numElems := 2, numIntFacets := 1, numVertFacets := 0, numBdryFacets := 10
    elemVol := ![volume.restrict (Set.Icc a₀ b₀), volume.restrict (Set.Icc a₁ b₁)]
    intFacets := fun _ ↦
      { elemPlus := 0, elemMinus := 1, area := hexFaceArea a₀ b₀ 2 zₘ,
        normal := fun _ ↦ verticalUnit }
    vertFacets := Fin.elim0
    bdryFacets := ![hexBdryFacet 0 a₀ b₀ 0 0 ![-1, 0, 0], hexBdryFacet 0 a₀ b₀ 0 Lx ![1, 0, 0],
      hexBdryFacet 0 a₀ b₀ 1 0 ![0, -1, 0], hexBdryFacet 0 a₀ b₀ 1 Ly ![0, 1, 0],
      hexBdryFacet 0 a₀ b₀ 2 z₁ ![0, 0, -1], hexBdryFacet 1 a₁ b₁ 0 0 ![-1, 0, 0],
      hexBdryFacet 1 a₁ b₁ 0 Lx ![1, 0, 0], hexBdryFacet 1 a₁ b₁ 1 0 ![0, -1, 0],
      hexBdryFacet 1 a₁ b₁ 1 Ly ![0, 1, 0], hexBdryFacet 1 a₁ b₁ 2 z₂ ![0, 0, 1]] }

/-- Every interior point of `[0, Lx] × [0, Ly] × [z₁, z₂]` with `0 ≤ z₁` and `z₂ ≤ 10000` belongs
to the `10 km` tropospheric slab `hydrostaticDomain`. -/
theorem mem_hydrostaticDomain_of_mem_box {Lx Ly z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : z₂ ≤ 10000)
    {x : Fin 3 → ℝ}
    (hx : x ∈ Set.pi Set.univ fun i : Fin 3 ↦ Set.Ioo (![0, 0, z₁] i) (![Lx, Ly, z₂] i)) :
    x ∈ hydrostaticDomain := by
  have hx2 := hx 2 trivial
  simp only [cons_val, mem_hydrostaticDomain_iff] at hx2 ⊢
  exact ⟨lt_of_le_of_lt hz₁ hx2.1, lt_of_lt_of_le hx2.2 hz₂⟩

private lemma hydrostatic_cell_integral_eq_faces {a b : Fin 3 → ℝ} (hle : a ≤ b)
    {w : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hw : ContDiff ℝ 1 w) (θc t : ℝ) :
    (∫ x in Set.Icc a b,
        (-earthGasConstants.cpDry *
            spatialDiv (fun y ↦ θc • w y) x * hydrostaticExner earthGasConstants t x +
          earthGasConstants.g * dotProduct verticalUnit (w x))) =
      -earthGasConstants.cpDry *
        (∑ i : Fin 3,
          ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
              hydrostaticExner earthGasConstants t (i.insertNth (b i) y) *
                (θc * w (i.insertNth (b i) y) i)) -
            (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
              hydrostaticExner earthGasConstants t (i.insertNth (a i) y) *
                (θc * w (i.insertNth (a i) y) i)))) +
      (1 - θc / hydrostaticTheta0) * earthGasConstants.g * (∫ x in Set.Icc a b, w x 2) := by
  let exf : (Fin 3 → ℝ) → ℝ := hydrostaticExner earthGasConstants t
  have hexf_cd : ContDiff ℝ 1 exf := contDiff_const.sub
    (contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff)
  let F : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i y ↦ exf y * (θc * w y i)
  have hF_cd : ∀ i : Fin 3, ContDiff ℝ 1 (F i) := fun i ↦
    hexf_cd.mul (contDiff_const.mul ((contDiff_pi.mp hw) i))
  have hterm_cont : ∀ i : Fin 3, Continuous (fun x ↦ fderiv ℝ (F i) x (Pi.single i 1)) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
      ((hF_cd i).continuous_fderiv one_ne_zero)
  have hdiv_cont : Continuous (fun x ↦ ∑ i : Fin 3, fderiv ℝ (F i) x (Pi.single i 1)) := by
    have hsum : (fun x ↦ ∑ i : Fin 3, fderiv ℝ (F i) x (Pi.single i 1)) = fun x ↦
        (fderiv ℝ (F 0) x (Pi.single 0 1) + fderiv ℝ (F 1) x (Pi.single 1 1)) +
          fderiv ℝ (F 2) x (Pi.single 2 1) := by ext x; simp [Fin.sum_univ_three]
    rw [hsum]; exact ((hterm_cont 0).add (hterm_cont 1)).add (hterm_cont 2)
  have hdiv_int : IntegrableOn (fun x ↦ ∑ i : Fin 3, fderiv ℝ (F i) x (Pi.single i 1))
      (Set.Icc a b) := hdiv_cont.integrableOn_Icc
  have hw2_int : IntegrableOn (fun x ↦ w x 2) (Set.Icc a b) :=
    ((contDiff_pi.mp hw) 2).continuous.integrableOn_Icc
  have hpt : ∀ x : Fin 3 → ℝ,
      -earthGasConstants.cpDry * spatialDiv (fun y ↦ θc • w y) x * exf x +
          earthGasConstants.g * dotProduct verticalUnit (w x) =
        -earthGasConstants.cpDry * (∑ i : Fin 3, fderiv ℝ (F i) x (Pi.single i 1)) +
          (1 - θc / hydrostaticTheta0) * earthGasConstants.g * w x 2 := fun x ↦ by
    have hexf_diff : DifferentiableAt ℝ exf x := (hexf_cd.differentiable one_ne_zero) x
    have hθw_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ (θc • w y) i) x := fun i ↦
      (((contDiff_pi.mp hw) i).differentiable one_ne_zero x).const_mul θc
    have hsmul := spatialDiv_smul_eq exf (fun y ↦ θc • w y) x hexf_diff hθw_diff
    have hdivF : (∑ i : Fin 3, fderiv ℝ (F i) x (Pi.single i 1)) =
        spatialDiv (fun y ↦ exf y • (θc • w y)) x := rfl
    rw [hdivF, ← hsmul, show exf = hydrostaticExner earthGasConstants t from rfl,
      spatialGrad_hydrostaticExner]
    simp only [smul_dotProduct, dotProduct_smul, dotProduct_verticalUnit_right, smul_eq_mul]
    norm_num; ring
  simp_rw [show hydrostaticExner earthGasConstants t = exf from rfl, hpt]
  rw [integral_add (hdiv_int.const_mul _) (hw2_int.const_mul _),
    integral_const_mul, integral_const_mul]
  congr 1; congr 1
  exact integral_divergence_of_hasFDerivAt_off_countable' a b hle F
    (fun i x ↦ fderiv ℝ (F i) x) ∅ Set.countable_empty (fun i ↦ (hF_cd i).continuous.continuousOn)
    (fun x _ i ↦ ((hF_cd i).differentiable one_ne_zero x).hasFDerivAt) hdiv_int

private lemma zero_vel_weakScalarResiduals (M : HexahedralMesh3D) (t : ℝ)
    (phi gamma : Fin M.numElems → (Fin 3 → ℝ) → ℝ) :
    weakRhoResidual M (fun _ _ _ ↦ 0) (fun _ ↦ hydrostaticRho earthGasConstants) phi t = 0 ∧
      weakThetaResidual earthGasConstants M (fun _ _ _ ↦ 0)
        (fun _ _ _ ↦ hydrostaticTheta0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        gamma t = 0 ∧
      weakMvResidual M (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) gamma t = 0 ∧
      weakMcResidual M (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) gamma t = 0 := by
  dsimp only [weakRhoResidual, weakThetaResidual, weakMvResidual, weakMcResidual]
  exact ⟨by simp, by simp, by simp, by simp⟩

private lemma weakMomResidual_zero_vel_eq (f t θc : ℝ) (M : HexahedralMesh3D)
    (w : Fin M.numElems → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    weakMomResidual earthGasConstants f M (fun _ _ _ ↦ 0)
        (fun _ _ _ ↦ θc) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        (fun _ ↦ hydrostaticExner earthGasConstants) w t =
      (∑ K : Fin M.numElems,
        ∫ x, (-earthGasConstants.cpDry * spatialDiv (fun y ↦ θc • w K y) x *
            hydrostaticExner earthGasConstants t x +
          earthGasConstants.g * dotProduct verticalUnit (w K x)) ∂(M.elemVol K)) +
      (∑ F : Fin M.numIntFacets,
        let iF := M.intFacets F
        ∫ x, earthGasConstants.cpDry *
          normalVecJump (iF.normal x) (θc • w iF.elemPlus x) (θc • w iF.elemMinus x) *
          hydrostaticExner earthGasConstants t x ∂iF.area) := by
  dsimp only [weakMomResidual]
  have hvt : ∀ x, vecTimePartial (fun _ _ ↦ (0 : Fin 3 → ℝ)) t x = 0 := fun x ↦ by ext i; simp
  have hbdry : (∑ F : Fin M.numBdryFacets,
      let bF := M.bdryFacets F
      ∫ x, dotProduct (tensorNormalJump (bF.normal x) (-bF.normal x) 0 0 (w bF.elem x) 0)
        (FiniteElement.upwindTrace (dotProduct 0 (bF.normal x)) 0 0) ∂bF.area) = 0 := by simp
  have hvol : ∀ (K : Fin M.numElems) (x : Fin 3 → ℝ),
      dotProduct (w K x) (vecTimePartial (fun _ _ ↦ (0 : Fin 3 → ℝ)) t x) +
          dotProduct (w K x) (coriolisVec f 0) - dotProduct (vecOuterDiv (fun _ ↦ 0) (w K) x) 0 -
          earthGasConstants.cpDry *
            spatialDiv (fun y ↦ (θc / (1 + totalMoisture 0 0)) • w K y) x *
            hydrostaticExner earthGasConstants t x +
          earthGasConstants.g * dotProduct verticalUnit (w K x) =
        -earthGasConstants.cpDry * spatialDiv (fun y ↦ θc • w K y) x *
            hydrostaticExner earthGasConstants t x +
          earthGasConstants.g * dotProduct verticalUnit (w K x) := fun K x ↦ by rw [hvt x]; simp
  have hint : ∀ (F : Fin M.numIntFacets) (x : Fin 3 → ℝ),
      earthGasConstants.cpDry *
          normalVecJump ((M.intFacets F).normal x)
            ((θc / (1 + totalMoisture 0 0)) • w (M.intFacets F).elemPlus x)
            ((θc / (1 + totalMoisture 0 0)) • w (M.intFacets F).elemMinus x) *
          facetAvg (hydrostaticExner earthGasConstants t x)
            (hydrostaticExner earthGasConstants t x) =
        earthGasConstants.cpDry *
          normalVecJump ((M.intFacets F).normal x)
            (θc • w (M.intFacets F).elemPlus x) (θc • w (M.intFacets F).elemMinus x) *
          hydrostaticExner earthGasConstants t x := fun _ _ ↦ by
    simp only [totalMoisture_apply, add_zero, div_one, facetAvg_apply]; ring
  rw [hbdry, add_zero]; simp_rw [hvol, hint]

/-- Non-degenerate 3D hydrostatic equilibrium consistency across `twoLayerHexMesh3D`: on the smooth
Earth hydrostatic column (`u = 0`, `hydrostaticRho earthGasConstants`, `hydrostaticTheta0`,
`hydrostaticExner earthGasConstants`), `weakRhoResidual`, `weakThetaResidual`, `weakMvResidual`, and
`weakMcResidual` vanish identically for all broken test functions, and `weakMomResidual` vanishes
for every broken `C¹` velocity test field `w` with vanishing normal trace on the exterior domain
boundary (even when `w` jumps across the interior horizontal facet `z = zₘ`). -/
theorem hydrostatic_earth_weakResiduals_twoLayerHexMesh3D
    {Lx Ly z₁ zₘ z₂ : ℝ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hz₁ : z₁ ≤ zₘ) (hz₂ : zₘ ≤ z₂)
    (f t : ℝ) (phi gamma : Fin 2 → (Fin 3 → ℝ) → ℝ) (w : Fin 2 → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hw : ∀ K : Fin 2, ContDiff ℝ 1 (w K))
    (hwx0 : ∀ K : Fin 2, ∀ y, w K (@Fin.insertNth 2 (fun _ ↦ ℝ) 0 0 y) 0 = 0)
    (hwxL : ∀ K : Fin 2, ∀ y, w K (@Fin.insertNth 2 (fun _ ↦ ℝ) 0 Lx y) 0 = 0)
    (hwy0 : ∀ K : Fin 2, ∀ y, w K (@Fin.insertNth 2 (fun _ ↦ ℝ) 1 0 y) 1 = 0)
    (hwyL : ∀ K : Fin 2, ∀ y, w K (@Fin.insertNth 2 (fun _ ↦ ℝ) 1 Ly y) 1 = 0)
    (hwz₁ : ∀ y, w 0 (@Fin.insertNth 2 (fun _ ↦ ℝ) 2 z₁ y) 2 = 0)
    (hwz₂ : ∀ y, w 1 (@Fin.insertNth 2 (fun _ ↦ ℝ) 2 z₂ y) 2 = 0) :
    weakRhoResidual (twoLayerHexMesh3D Lx Ly z₁ zₘ z₂) (fun _ _ _ ↦ 0)
        (fun _ ↦ hydrostaticRho earthGasConstants) phi t = 0 ∧
      weakThetaResidual earthGasConstants (twoLayerHexMesh3D Lx Ly z₁ zₘ z₂) (fun _ _ _ ↦ 0)
        (fun _ _ _ ↦ hydrostaticTheta0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        gamma t = 0 ∧
      weakMvResidual (twoLayerHexMesh3D Lx Ly z₁ zₘ z₂) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        (fun _ _ _ ↦ 0) gamma t = 0 ∧
      weakMcResidual (twoLayerHexMesh3D Lx Ly z₁ zₘ z₂) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        (fun _ _ _ ↦ 0) gamma t = 0 ∧
      weakMomResidual earthGasConstants f (twoLayerHexMesh3D Lx Ly z₁ zₘ z₂) (fun _ _ _ ↦ 0)
        (fun _ _ _ ↦ hydrostaticTheta0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        (fun _ ↦ hydrostaticExner earthGasConstants) w t = 0 := by
  rcases zero_vel_weakScalarResiduals (twoLayerHexMesh3D Lx Ly z₁ zₘ z₂) t phi gamma with
    ⟨hrho, htheta, hmv, hmc⟩
  refine ⟨hrho, htheta, hmv, hmc,
    (weakMomResidual_zero_vel_eq f t hydrostaticTheta0
      (twoLayerHexMesh3D Lx Ly z₁ zₘ z₂) w).trans ?_⟩
  let a₀ : Fin 3 → ℝ := ![0, 0, z₁]; let b₀ : Fin 3 → ℝ := ![Lx, Ly, zₘ]
  let a₁ : Fin 3 → ℝ := ![0, 0, zₘ]; let b₁ : Fin 3 → ℝ := ![Lx, Ly, z₂]
  have hle₀ : a₀ ≤ b₀ := fun i ↦ by fin_cases i <;> simp [a₀, b₀, hLx, hLy, hz₁]
  have hle₁ : a₁ ≤ b₁ := fun i ↦ by fin_cases i <;> simp [a₁, b₁, hLx, hLy, hz₂]
  change (∑ K : Fin 2,
      ∫ x, (-earthGasConstants.cpDry * spatialDiv (fun y ↦ hydrostaticTheta0 • w K y) x *
          hydrostaticExner earthGasConstants t x +
        earthGasConstants.g * dotProduct verticalUnit (w K x))
        ∂((![volume.restrict (Set.Icc a₀ b₀), volume.restrict (Set.Icc a₁ b₁)] :
            Fin 2 → Measure (Fin 3 → ℝ)) K)) +
    (∑ _F : Fin 1,
      ∫ x, earthGasConstants.cpDry *
        normalVecJump verticalUnit (hydrostaticTheta0 • w 0 x) (hydrostaticTheta0 • w 1 x) *
        hydrostaticExner earthGasConstants t x ∂(hexFaceArea a₀ b₀ 2 zₘ)) = 0
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [cons_val_zero, cons_val_one]
  rw [hydrostatic_cell_integral_eq_faces hle₀ (hw 0) hydrostaticTheta0 t,
    hydrostatic_cell_integral_eq_faces hle₁ (hw 1) hydrostaticTheta0 t,
    show 1 - hydrostaticTheta0 / hydrostaticTheta0 = 0 by norm_num,
    zero_mul, zero_mul, add_zero, zero_mul, add_zero, Fin.sum_univ_three, Fin.sum_univ_three]
  have ha02 : a₀ ∘ (2 : Fin 3).succAbove = ![0, 0] := by ext j; fin_cases j <;> rfl
  have hb02 : b₀ ∘ (2 : Fin 3).succAbove = ![Lx, Ly] := by ext j; fin_cases j <;> rfl
  have ha12 : a₁ ∘ (2 : Fin 3).succAbove = ![0, 0] := by ext j; fin_cases j <;> rfl
  have hb12 : b₁ ∘ (2 : Fin 3).succAbove = ![Lx, Ly] := by ext j; fin_cases j <;> rfl
  simp only [a₀, b₀, a₁, b₁, cons_val_zero, cons_val_one, cons_val,
    hwx0, hwxL, hwy0, hwyL, hwz₁, hwz₂, mul_zero, integral_zero, sub_self, sub_zero, zero_sub,
    zero_add]
  rw [ha02, hb02, ha12, hb12, integral_hexFaceArea, ha02, hb02]
  have hint_face : ∀ x : Fin 3 → ℝ,
      earthGasConstants.cpDry *
          normalVecJump verticalUnit (hydrostaticTheta0 • w 0 x) (hydrostaticTheta0 • w 1 x) *
          hydrostaticExner earthGasConstants t x =
        earthGasConstants.cpDry *
          (hydrostaticExner earthGasConstants t x * (hydrostaticTheta0 * w 0 x 2) -
            hydrostaticExner earthGasConstants t x * (hydrostaticTheta0 * w 1 x 2)) := fun x ↦ by
    simp only [normalVecJump_apply, sub_dotProduct, smul_dotProduct, dotProduct_verticalUnit_right,
      smul_eq_mul]; ring
  simp_rw [hint_face]; rw [integral_const_mul]
  have hexf_cont : Continuous (hydrostaticExner earthGasConstants t) :=
    continuous_const.sub (continuous_const.mul (continuous_apply 2))
  have hintK : ∀ K : Fin 2, IntegrableOn
      (fun y : Fin 2 → ℝ ↦
        hydrostaticExner earthGasConstants t (@Fin.insertNth 2 (fun _ ↦ ℝ) 2 zₘ y) *
          (hydrostaticTheta0 * w K (@Fin.insertNth 2 (fun _ ↦ ℝ) 2 zₘ y) 2))
      (Set.Icc ![0, 0] ![Lx, Ly]) := fun K ↦ by
    have hwK : Continuous (fun y ↦ w K (@Fin.insertNth 2 (fun _ ↦ ℝ) 2 zₘ y) 2) :=
      ((contDiff_pi.mp (hw K)) 2).continuous.comp (continuous_insertNth3 2 zₘ)
    exact ((hexf_cont.comp (continuous_insertNth3 2 zₘ)).mul
      (continuous_const.mul hwK)).integrableOn_Icc
  rw [integral_sub (hintK 0) (hintK 1)]; ring

/-- Single-cell 3D hydrostatic equilibrium consistency on `singleHexMesh3D Lx Ly z₁ z₂` for any
smooth `C¹` test velocity `w` with vanishing normal trace on all `6` exterior faces. -/
theorem hydrostatic_earth_weakResiduals_singleHexMesh3D
    {Lx Ly z₁ z₂ : ℝ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hz : z₁ ≤ z₂) (f t : ℝ)
    (phi gamma : Fin 1 → (Fin 3 → ℝ) → ℝ) (w : Fin 1 → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hw : ContDiff ℝ 1 (w 0))
    (hwx0 : ∀ y, w 0 (@Fin.insertNth 2 (fun _ ↦ ℝ) 0 0 y) 0 = 0)
    (hwxL : ∀ y, w 0 (@Fin.insertNth 2 (fun _ ↦ ℝ) 0 Lx y) 0 = 0)
    (hwy0 : ∀ y, w 0 (@Fin.insertNth 2 (fun _ ↦ ℝ) 1 0 y) 1 = 0)
    (hwyL : ∀ y, w 0 (@Fin.insertNth 2 (fun _ ↦ ℝ) 1 Ly y) 1 = 0)
    (hwz₁ : ∀ y, w 0 (@Fin.insertNth 2 (fun _ ↦ ℝ) 2 z₁ y) 2 = 0)
    (hwz₂ : ∀ y, w 0 (@Fin.insertNth 2 (fun _ ↦ ℝ) 2 z₂ y) 2 = 0) :
    weakRhoResidual (singleHexMesh3D Lx Ly z₁ z₂) (fun _ _ _ ↦ 0)
        (fun _ ↦ hydrostaticRho earthGasConstants) phi t = 0 ∧
      weakThetaResidual earthGasConstants (singleHexMesh3D Lx Ly z₁ z₂) (fun _ _ _ ↦ 0)
        (fun _ _ _ ↦ hydrostaticTheta0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        gamma t = 0 ∧
      weakMvResidual (singleHexMesh3D Lx Ly z₁ z₂) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        (fun _ _ _ ↦ 0) gamma t = 0 ∧
      weakMcResidual (singleHexMesh3D Lx Ly z₁ z₂) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        (fun _ _ _ ↦ 0) gamma t = 0 ∧
      weakMomResidual earthGasConstants f (singleHexMesh3D Lx Ly z₁ z₂) (fun _ _ _ ↦ 0)
        (fun _ _ _ ↦ hydrostaticTheta0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        (fun _ ↦ hydrostaticExner earthGasConstants) w t = 0 := by
  rcases zero_vel_weakScalarResiduals (singleHexMesh3D Lx Ly z₁ z₂) t phi gamma with
    ⟨hrho, htheta, hmv, hmc⟩
  refine ⟨hrho, htheta, hmv, hmc,
    (weakMomResidual_zero_vel_eq f t hydrostaticTheta0 (singleHexMesh3D Lx Ly z₁ z₂) w).trans ?_⟩
  let a : Fin 3 → ℝ := ![0, 0, z₁]; let b : Fin 3 → ℝ := ![Lx, Ly, z₂]
  have hle : a ≤ b := fun i ↦ by fin_cases i <;> simp [a, b, hLx, hLy, hz]
  change (∑ K : Fin 1,
      ∫ x in Set.Icc a b, (-earthGasConstants.cpDry *
          spatialDiv (fun y ↦ hydrostaticTheta0 • w K y) x *
          hydrostaticExner earthGasConstants t x +
        earthGasConstants.g * dotProduct verticalUnit (w K x))) +
    (∑ F : Fin 0, Fin.elim0 F) = 0
  rw [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero,
    hydrostatic_cell_integral_eq_faces hle hw hydrostaticTheta0 t,
    show 1 - hydrostaticTheta0 / hydrostaticTheta0 = 0 by norm_num,
    zero_mul, zero_mul, add_zero, Fin.sum_univ_three]
  simp only [a, b, cons_val_zero, cons_val_one, cons_val, hwx0, hwxL, hwy0, hwyL, hwz₁, hwz₂,
    mul_zero, integral_zero, sub_self, add_zero]

/-- Smooth polynomial bubble test velocity field on `[0, Lx] × [0, Ly] × [z₁, z₂]`, purely
vertical and vanishing on all `6` boundary faces while strictly positive on the cell interior. -/
def bubbleVelTest (Lx Ly z₁ z₂ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, 0, x 0 * (Lx - x 0) * x 1 * (Ly - x 1) * (x 2 - z₁) * (z₂ - x 2)]

lemma bubbleVelTest_def (Lx Ly z₁ z₂ : ℝ) :
    bubbleVelTest Lx Ly z₁ z₂ =
      fun x ↦ ![0, 0, x 0 * (Lx - x 0) * x 1 * (Ly - x 1) * (x 2 - z₁) * (z₂ - x 2)] := rfl

/-- Non-degeneracy and hydrostatic sensitivity witness: on `singleHexMesh3D Lx Ly z₁ z₂`
(`0 < Lx`, `0 < Ly`, `z₁ < z₂`), perturbing potential temperature from `300 K` to `301 K` without
adjusting `hydrostaticExner` yields a strictly nonzero weak momentum residual against
`bubbleVelTest Lx Ly z₁ z₂`. -/
theorem weakMomResidual_perturbed_theta_singleHexMesh3D_ne_zero
    {Lx Ly z₁ z₂ : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hz : z₁ < z₂) (f t : ℝ) :
    weakMomResidual earthGasConstants f (singleHexMesh3D Lx Ly z₁ z₂)
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 301) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (fun _ ↦ hydrostaticExner earthGasConstants)
      (fun _ ↦ bubbleVelTest Lx Ly z₁ z₂) t ≠ 0 := by
  let a : Fin 3 → ℝ := ![0, 0, z₁]; let b : Fin 3 → ℝ := ![Lx, Ly, z₂]
  have hle : a ≤ b := fun i ↦ by fin_cases i <;> simp [a, b, hLx.le, hLy.le, hz.le]
  have hw : ContDiff ℝ 1 (bubbleVelTest Lx Ly z₁ z₂) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · change ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦
        x 0 * (Lx - x 0) * x 1 * (Ly - x 1) * (x 2 - z₁) * (z₂ - x 2))
      have c0 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ x 0) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
      have c1 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ x 1) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff
      have c2 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ x 2) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff
      exact (((((c0.mul (contDiff_const.sub c0)).mul c1).mul
        (contDiff_const.sub c1)).mul (c2.sub contDiff_const)).mul (contDiff_const.sub c2))
  have heq : weakMomResidual earthGasConstants f (singleHexMesh3D Lx Ly z₁ z₂)
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 301) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (fun _ ↦ hydrostaticExner earthGasConstants) (fun _ ↦ bubbleVelTest Lx Ly z₁ z₂) t =
      (1 - 301 / hydrostaticTheta0) * earthGasConstants.g *
        (∫ x in Set.Icc a b, bubbleVelTest Lx Ly z₁ z₂ x 2) := by
    refine (weakMomResidual_zero_vel_eq f t 301 (singleHexMesh3D Lx Ly z₁ z₂)
      (fun _ ↦ bubbleVelTest Lx Ly z₁ z₂)).trans ?_
    change (∑ _K : Fin 1,
        ∫ x in Set.Icc a b, (-earthGasConstants.cpDry *
            spatialDiv (fun y ↦ (301 : ℝ) • bubbleVelTest Lx Ly z₁ z₂ y) x *
            hydrostaticExner earthGasConstants t x +
          earthGasConstants.g * dotProduct verticalUnit (bubbleVelTest Lx Ly z₁ z₂ x))) +
      (∑ F : Fin 0, Fin.elim0 F) = _
    rw [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero,
      hydrostatic_cell_integral_eq_faces hle hw 301 t, Fin.sum_univ_three]
    simp [a, b, bubbleVelTest]
  rw [heq]
  have hint_pos : 0 < ∫ x in Set.Icc a b, bubbleVelTest Lx Ly z₁ z₂ x 2 := by
    have hnonneg :
        0 ≤ᵐ[volume.restrict (Set.Icc a b)] (fun x ↦ bubbleVelTest Lx Ly z₁ z₂ x 2) := by
      refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_
      have hx00 := hx.1 0; have hx01 := hx.2 0; have hx10 := hx.1 1; have hx11 := hx.2 1
      have hx20 := hx.1 2; have hx21 := hx.2 2
      simp only [a, b, cons_val_zero, cons_val_one, cons_val, bubbleVelTest]
        at hx00 hx01 hx10 hx11 hx20 hx21 ⊢
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg hx00 (sub_nonneg.mpr hx01)) hx10) (sub_nonneg.mpr hx11))
        (sub_nonneg.mpr hx20)) (sub_nonneg.mpr hx21)
    have hint : IntegrableOn (fun x ↦ bubbleVelTest Lx Ly z₁ z₂ x 2) (Set.Icc a b) :=
      ((contDiff_pi.mp hw) 2).continuous.integrableOn_Icc
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
    have hsub : (Set.pi Set.univ fun i : Fin 3 ↦ Set.Ioo (a i) (b i)) ⊆
        Function.support (fun x ↦ bubbleVelTest Lx Ly z₁ z₂ x 2) ∩ Set.Icc a b := by
      intro x hx
      have hx0 := hx 0 trivial; have hx1 := hx 1 trivial; have hx2 := hx 2 trivial
      refine ⟨?_, ⟨fun i ↦ (hx i trivial).1.le, fun i ↦ (hx i trivial).2.le⟩⟩
      rw [Function.mem_support]
      simp only [a, b, cons_val_zero, cons_val_one, cons_val, Set.mem_Ioo,
        bubbleVelTest] at hx0 hx1 hx2 ⊢
      exact ne_of_gt (mul_pos (mul_pos (mul_pos (mul_pos
        (mul_pos hx0.1 (sub_pos.mpr hx0.2)) hx1.1) (sub_pos.mpr hx1.2))
        (sub_pos.mpr hx2.1)) (sub_pos.mpr hx2.2))
    have hvol_pos : 0 < volume (Set.pi Set.univ fun i : Fin 3 ↦ Set.Ioo (a i) (b i)) := by
      rw [Real.volume_pi_Ioo, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        sub_nonneg.mpr (hle i)]
      refine ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ ↦ ?_)
      fin_cases i <;> simp [a, b, hLx, hLy, sub_pos.mpr hz]
    exact lt_of_lt_of_le hvol_pos (measure_mono hsub)
  have hcoef_neg : (1 - 301 / hydrostaticTheta0) * earthGasConstants.g < 0 := by norm_num
  exact ne_of_lt (mul_neg_of_neg_of_pos hcoef_neg hint_pos)

end Papers.arxiv_2505_15985
