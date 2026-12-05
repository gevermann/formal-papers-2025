module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, E. L. F. de Lima,
   "Symplectic realization of generalized Snyder-Poisson algebra", arXiv:2509.09568 (v1),
   https://arxiv.org/abs/2509.09568, DOI: https://doi.org/10.3390/universe11100339. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2509_09568.CanonicalTransformations
public import Papers.arxiv_2509_09568.DeSitterLimit
public import Papers.arxiv_2509_09568.LimitsAndGeometry
public import Papers.arxiv_2509_09568.NonlinearAndUVSolutions
public import Papers.arxiv_2509_09568.PoissonGaugeTheory
public import Papers.arxiv_2509_09568.SnyderDeSitterSolutions
public import Papers.arxiv_2509_09568.SymplecticRealization
public import Papers.arxiv_2509_09568.YangModel
public import TauCeti.Geometry.Symplectic.Cotangent.GeneratingFunction.Legendre
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples to Compiled Source Discrepancies and Joint Non-Vacuity Witnesses

This module constructs concrete four-dimensional (`Fin 4`, `minkowskiMetric4`) counterexamples to
every compiled typographical/mathematical discrepancy identified in `arXiv:2509.09568v1`, together
with joint intended-domain non-vacuity witnesses across all principal realizations and theorems of
the paper, under standard Lean axioms.

## Main declarations

### Formalization Notes Disproofs
1. **Section 1, Eq. (`\label{h}`, line 553)**: `erratum_sec1_yang_xx_ne_eta_h_diag` and
   `erratum_sec1_yang_xx_ne_eta_h_offdiag` refute the literal printed bracket
   `{x_\mu, x_\nu} = \eta_{\mu\nu} h` (a slip for `{x_\mu, p_\nu} = \eta_{\mu\nu} h`).
2. **Section 2.1, Possibility 3, Eq. (`\label{z}`, line 750) and line 763**:
   `erratum_sec2_zNonlin_neg_branch` refutes the unsigned formula
   `z = (m^2 - 4 \alpha^2 \beta^2)^{-1/2}` on the `z < 0` branch;
   `erratum_sec2_zNonlin_k1Printed` refutes the printed `k_1(m)` bracket.
3. **Section 2.2, lines 801–803 (`v`-dependent mixed bracket)**:
   `erratum_sec2_vDep_line801`, `erratum_sec2_vDep_line802`, and `erratum_sec2_vDep_line803`
   refute the three intermediate/final sign slips (`+\alpha\beta M_{\mu\nu}` and
   `+ 2 \alpha\beta x_\mu p_\nu`).
4. **Section 2.4, line 853 (`t_1`) and lines 867–881 (`\mathcal{F}_2^{(\beta, \Lambda)}`)**:
   `erratum_sec2_canTrans1_line853` refutes `\tilde{y} = x + (\beta/\alpha)\bar\xi`;
   `erratum_sec2_genFuncF2_euclid_rot` and `erratum_sec2_genFuncF2_lorentz_boost` show that
   Euclidean orthogonality `\Lambda^T \Lambda = I` diverges from Minkowski compatibility
   `\Lambda^T \eta \Lambda = \eta` and breaks `CotangentSecondKindRelated` for `genFuncF2Dual`.
5. **Section 2.5, Eq. (`\label{M7}`, line 904)**: `erratum_sec2_yang_M7_printed` refutes the
   printed argument `k_2(u, z)` in place of `k_2(v, z)`.
6. **Section 3, Eq. (`\label{aSn1}`, line 975)**: `erratum_sec3_snyderReduced_omitted_beta_sq`
   refutes the printed kinetic term missing the `\beta^2` prefactor.
7. **Section 4, Eq. (`\label{Gamma}`, lines 1041–1053) and line 1067**:
   `vDepGammaPrinted` (`erratum_sec4_vDepGammaPrinted_factorization`,
   `erratum_sec4_vDepGammaPrinted_extBracket`) refutes the covariant right-column index slip,
   and `erratum_sec4_vDepGamma_diag_limit` refutes `\Gamma \to I` along `\alpha = \beta \to 0`.
8. **Section 5, line 1087**: `erratum_sec5_fieldStrength_covariant_sign` refutes the printed sign
   `\{f, \mathcal{F}_{\mathcal{M}\mathcal{N}}\}` against
   `\{\mathcal{F}_{\mathcal{M}\mathcal{N}}, f\}`.

### Joint Non-Vacuity Witnesses (`Fin 4`, `minkowskiMetric4`)
- `nonvacuous_four_sds_realizations`: joint non-degenerate 4D witness where `zLin1`, `zLin2`,
  `vDep`, and `uDep` simultaneously satisfy `IsSnyderDeSitterBrackets` and correspondence maps.
- `nonvacuous_snyder_and_desitter_dynamics`: joint 4D witnesses for `IsSnyderBrackets`,
  `snyderStraightLine` free fall, `IsDeSitterBrackets`, and `deSitterRadialGeodesic` geodesics.
- `nonvacuous_poisson_gauge_theory`: joint 4D witness with nontrivial gauge field, nonzero
  field strength, nontrivial gauge algebra closure, and covariant variation.
-/

public section

namespace Papers.arxiv_2509_09568

open scoped BigOperators ContDiff InnerProductSpace Interval Topology

/-! ### 0. Concrete 4D Witness Points and Metric Matrices -/

section ConcreteWitnesses

/-- Standard 4D timelike unit basis vector `e_0` in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def ptE0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1 : ℝ)

/-- Standard 4D spacelike unit basis vector `e_1` in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def ptE1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 (1 : ℝ)

/-- Concrete 4D phase-space witness point `(e_0, e_0 + (1/2) e_1)` for Yang model errata. -/
noncomputable def wYangWitness : PhaseSpace (Fin 4) :=
  (ptE0, ptE0 + (1 / 2 : ℝ) • ptE1)

/-- Concrete 4D phase-space witness point `(e_0, e_1)`. -/
noncomputable def wE0E1 : PhaseSpace (Fin 4) := (ptE0, ptE1)

/-- Concrete 4D phase-space witness point `(e_1, e_1)` with `z = 1 > 0`. -/
noncomputable def wE1E1 : PhaseSpace (Fin 4) := (ptE1, ptE1)

/-- Concrete 4D phase-space witness point `(e_1, -e_1)` with `z = -1 < 0`. -/
noncomputable def wE1NegE1 : PhaseSpace (Fin 4) := (ptE1, -ptE1)

/-- Concrete 4D phase-space witness point `((1/2) e_0, 0)`. -/
noncomputable def wHalfE0Zero : PhaseSpace (Fin 4) := ((1 / 2 : ℝ) • ptE0, 0)

/-- Rational `0-1` Euclidean rotation matrix (`(3/5, -4/5; 4/5, 3/5) ⊕ I_2`). -/
noncomputable def euclidRot01 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 3 / 5
    else if i = 0 ∧ j = 1 then -(4 / 5)
    else if i = 1 ∧ j = 0 then 4 / 5
    else if i = 1 ∧ j = 1 then 3 / 5
    else if i = j then 1
    else 0

theorem euclidRot01_def :
    euclidRot01 = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then (3 / 5 : ℝ)
      else if i = 0 ∧ j = 1 then -(4 / 5 : ℝ)
      else if i = 1 ∧ j = 0 then (4 / 5 : ℝ)
      else if i = 1 ∧ j = 1 then (3 / 5 : ℝ)
      else if i = j then (1 : ℝ)
      else 0 := by
  rw [euclidRot01]

@[simp, grind =] theorem euclidRot01_apply (i j : Fin 4) :
    euclidRot01 i j =
      if i = 0 ∧ j = 0 then (3 / 5 : ℝ)
      else if i = 0 ∧ j = 1 then -(4 / 5 : ℝ)
      else if i = 1 ∧ j = 0 then (4 / 5 : ℝ)
      else if i = 1 ∧ j = 1 then (3 / 5 : ℝ)
      else if i = j then (1 : ℝ)
      else 0 := by
  rw [euclidRot01_def, Matrix.of_apply]

/-- Rational `0-1` Lorentz boost matrix (`(5/3, 4/3; 4/3, 5/3) ⊕ I_2`). -/
noncomputable def lorentzBoost01 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 5 / 3
    else if i = 0 ∧ j = 1 then 4 / 3
    else if i = 1 ∧ j = 0 then 4 / 3
    else if i = 1 ∧ j = 1 then 5 / 3
    else if i = j then 1
    else 0

theorem lorentzBoost01_def :
    lorentzBoost01 = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then (5 / 3 : ℝ)
      else if i = 0 ∧ j = 1 then (4 / 3 : ℝ)
      else if i = 1 ∧ j = 0 then (4 / 3 : ℝ)
      else if i = 1 ∧ j = 1 then (5 / 3 : ℝ)
      else if i = j then (1 : ℝ)
      else 0 := by
  rw [lorentzBoost01]

@[simp, grind =] theorem lorentzBoost01_apply (i j : Fin 4) :
    lorentzBoost01 i j =
      if i = 0 ∧ j = 0 then (5 / 3 : ℝ)
      else if i = 0 ∧ j = 1 then (4 / 3 : ℝ)
      else if i = 1 ∧ j = 0 then (4 / 3 : ℝ)
      else if i = 1 ∧ j = 1 then (5 / 3 : ℝ)
      else if i = j then (1 : ℝ)
      else 0 := by
  rw [lorentzBoost01_def, Matrix.of_apply]

/-- Literal printed realization matrix `\Gamma` (lines 1041–1053) using covariant
`(\alpha x_\nu + \beta p_\nu)` rather than contravariant `(\alpha x^\nu + \beta p^\nu)` in the
right column. -/
noncomputable def vDepGammaPrinted {ι : Type*} [DecidableEq ι] [Fintype ι] (η : Matrix ι ι ℝ)
    (α β : ℝ) (X : PhaseSpace ι) : Matrix (Sum ι ι) (Sum ι ι) ℝ :=
  let u := α • X.1 + β • X.2
  let R := Real.sqrt (1 + minkowskiNormSq η u)
  fun M N ↦ match M, N with
    | Sum.inl μ, Sum.inl ν => η μ ν / R
    | Sum.inl μ, Sum.inr ν => -β * X.1 μ * u ν * R
    | Sum.inr μ, Sum.inl ν => -(α / β) * η μ ν / R
    | Sum.inr μ, Sum.inr ν =>
        ((if μ = ν then 1 else 0) + (2 * α * X.1 μ + β * X.2 μ) * u ν) * R

theorem vDepGammaPrinted_def {ι : Type*} [DecidableEq ι] [Fintype ι] (η : Matrix ι ι ℝ)
    (α β : ℝ) (X : PhaseSpace ι) :
    vDepGammaPrinted η α β X =
      let u := α • X.1 + β • X.2
      let R := Real.sqrt (1 + minkowskiNormSq η u)
      fun M N ↦ match M, N with
        | Sum.inl μ, Sum.inl ν => η μ ν / R
        | Sum.inl μ, Sum.inr ν => -β * X.1 μ * u ν * R
        | Sum.inr μ, Sum.inl ν => -(α / β) * η μ ν / R
        | Sum.inr μ, Sum.inr ν =>
            ((if μ = ν then 1 else 0) + (2 * α * X.1 μ + β * X.2 μ) * u ν) * R := by
  ext M N; cases M <;> cases N <;> rfl

@[simp, grind =] theorem vDepGammaPrinted_inl_inl {ι : Type*} [DecidableEq ι] [Fintype ι]
    (η : Matrix ι ι ℝ) (α β : ℝ) (X : PhaseSpace ι) (μ ν : ι) :
    vDepGammaPrinted η α β X (Sum.inl μ) (Sum.inl ν) =
      η μ ν / Real.sqrt (1 + minkowskiNormSq η (α • X.1 + β • X.2)) := by
  rw [vDepGammaPrinted_def]

@[simp, grind =] theorem vDepGammaPrinted_inl_inr {ι : Type*} [DecidableEq ι] [Fintype ι]
    (η : Matrix ι ι ℝ) (α β : ℝ) (X : PhaseSpace ι) (μ ν : ι) :
    vDepGammaPrinted η α β X (Sum.inl μ) (Sum.inr ν) =
      -β * X.1 μ * (α • X.1 + β • X.2) ν *
        Real.sqrt (1 + minkowskiNormSq η (α • X.1 + β • X.2)) := by
  rw [vDepGammaPrinted_def]

@[simp, grind =] theorem vDepGammaPrinted_inr_inl {ι : Type*} [DecidableEq ι] [Fintype ι]
    (η : Matrix ι ι ℝ) (α β : ℝ) (X : PhaseSpace ι) (μ ν : ι) :
    vDepGammaPrinted η α β X (Sum.inr μ) (Sum.inl ν) =
      -(α / β) * η μ ν / Real.sqrt (1 + minkowskiNormSq η (α • X.1 + β • X.2)) := by
  rw [vDepGammaPrinted_def]

@[simp, grind =] theorem vDepGammaPrinted_inr_inr {ι : Type*} [DecidableEq ι] [Fintype ι]
    (η : Matrix ι ι ℝ) (α β : ℝ) (X : PhaseSpace ι) (μ ν : ι) :
    vDepGammaPrinted η α β X (Sum.inr μ) (Sum.inr ν) =
      ((if μ = ν then 1 else 0) +
        (2 * α * X.1 μ + β * X.2 μ) * (α • X.1 + β • X.2) ν) *
        Real.sqrt (1 + minkowskiNormSq η (α • X.1 + β • X.2)) := by
  rw [vDepGammaPrinted_def]

end ConcreteWitnesses

/-! ### 1. Disproofs of Compiled Source Discrepancies (Sections 1–5) -/

section ErrataSec1To3

/-- Erratum 1 (Section 1, line 553, diagonal): at `w = (e_0, e_0 + (1/2) e_1)` and
`\alpha = \beta = 1`, `{x_0, x_0} = 0 \ne \eta_{00} h`. -/
theorem erratum_sec1_yang_xx_ne_eta_h_diag :
    canonicalBracket (yangX minkowskiMetric4 1 1 0) (yangX minkowskiMetric4 1 1 0)
        wYangWitness ≠
      minkowskiMetric4 0 0 * yangH minkowskiMetric4 1 1 wYangWitness := by
  have hy := yang_nonvacuous_minkowskiMetric4 1 1
  dsimp only at hy
  have hH_pos : 0 < yangH minkowskiMetric4 1 1 wYangWitness :=
    yangH_pos minkowskiMetric4 1 1 wYangWitness hy.2.2.2.1.1 hy.2.2.2.1.2
  rw [canonicalBracket_self]
  have hm : minkowskiMetric4 0 0 = -1 := by simp [minkowskiMetric4_apply]
  rw [hm]
  linarith

/-- Erratum 1 (Section 1, line 553, off-diagonal): at `w = (e_0, e_0 + (1/2) e_1)`
and `\alpha = \beta = 1`, `{x_0, x_1} = \beta^2 M_{01} \ne 0 = \eta_{01} h`. -/
theorem erratum_sec1_yang_xx_ne_eta_h_offdiag :
    canonicalBracket (yangX minkowskiMetric4 1 1 0) (yangX minkowskiMetric4 1 1 1)
        wYangWitness ≠
      minkowskiMetric4 0 1 * yangH minkowskiMetric4 1 1 wYangWitness := by
  have hy := yang_nonvacuous_minkowskiMetric4 1 1
  dsimp only at hy
  have hxx : canonicalBracket (yangX minkowskiMetric4 1 1 0) (yangX minkowskiMetric4 1 1 1)
      wYangWitness = 1 ^ 2 * lorentzGen minkowskiMetric4 0 1 wYangWitness :=
    hy.2.2.2.2.xx 0 1
  have hm : minkowskiMetric4 0 1 = 0 := by simp [minkowskiMetric4_apply]
  rw [hxx, hm, one_pow, one_mul, zero_mul]
  exact hy.2.2.1

/-- Erratum 2a (Section 2.1, Possibility 3, line 750): when `z < 0`
(at `w = (e_1, -e_1)`, `\alpha = \beta = 1`), `z = -1 < 0` refutes the unsigned formula
`z = (m^2 - 4 \alpha^2 \beta^2)^{-1/2}`. -/
theorem erratum_sec2_zNonlin_neg_branch :
    let m := zNonlinM minkowskiMetric4 1 1
      (zNonlinXVec minkowskiMetric4 1 wE1NegE1) (zNonlinPVec minkowskiMetric4 1 1 wE1NegE1)
    minkowskiInner minkowskiMetric4
        (zNonlinXVec minkowskiMetric4 1 wE1NegE1) (zNonlinPVec minkowskiMetric4 1 1 wE1NegE1) ≠ 0 ∧
      invZ wE1NegE1 < 0 ∧
      invZ wE1NegE1 ≠ (Real.sqrt (m ^ 2 - 4 * 1 ^ 2 * 1 ^ 2))⁻¹ := by
  have hz : invZ wE1NegE1 = -1 := by
    simp [wE1NegE1, invZ_eq_inner, ptE1]
  have hrad_pos : 0 < zNonlinRad 1 1 wE1NegE1 := zNonlinRad_pos 1 1 wE1NegE1
  have hden_pos : 0 < 1 + zNonlinRad 1 1 wE1NegE1 := by linarith
  have hc_neg : zNonlinC 1 1 wE1NegE1 < 0 := by
    rw [zNonlinC_apply, hz]
    exact div_neg_of_neg_of_pos (by norm_num) hden_pos
  have hd_pos : 0 < zNonlinD 1 1 wE1NegE1 := by
    rw [zNonlinD_apply]; linarith
  have hx1 : zNonlinX minkowskiMetric4 1 1 wE1NegE1 = 2 := by
    rw [zNonlinX_apply, hz]
    simp [wE1NegE1, ptE1, coordYCov_eq_sum, coordY_apply, coordXi_apply,
      minkowskiMetric4_apply, PiLp.single_apply]
    norm_num
  have hp1_neg : zNonlinP minkowskiMetric4 1 1 1 wE1NegE1 < 0 := by
    have hv : coordYCov minkowskiMetric4 1 wE1NegE1 = 1 := by
      simp [wE1NegE1, ptE1, coordYCov_eq_sum, coordY_apply, minkowskiMetric4_apply,
        PiLp.single_apply]
    have hxi : coordXi 1 wE1NegE1 = -1 := by
      simp [wE1NegE1, ptE1, coordXi_apply]
    rw [zNonlinP_apply, hv, hxi]
    linarith
  have hzero : ∀ μ : Fin 4, μ ≠ 1 →
      zNonlinX minkowskiMetric4 1 μ wE1NegE1 = 0 ∧
      zNonlinP minkowskiMetric4 1 1 μ wE1NegE1 = 0 := fun μ hμ ↦ by
    have hy0 : coordYCov minkowskiMetric4 μ wE1NegE1 = 0 := by
      fin_cases μ <;> simp_all [wE1NegE1, ptE1, coordYCov_eq_sum, coordY_apply,
        minkowskiMetric4_apply, PiLp.single_apply]
    have hxi0 : coordXi μ wE1NegE1 = 0 := by
      fin_cases μ <;> simp_all [wE1NegE1, ptE1, coordXi_apply]
    simp [zNonlinX_apply, zNonlinP_apply, hy0, hxi0]
  have hxp_eq : minkowskiInner minkowskiMetric4
      (zNonlinXVec minkowskiMetric4 1 wE1NegE1) (zNonlinPVec minkowskiMetric4 1 1 wE1NegE1) =
      2 * zNonlinP minkowskiMetric4 1 1 1 wE1NegE1 := by
    rw [minkowskiInner_def, Fin.sum_univ_four]
    simp only [zNonlinXVec_apply, zNonlinPVec_apply, minkowskiMetric4_apply, hx1,
      (hzero 0 (by decide)).1, (hzero 2 (by decide)).1, (hzero 3 (by decide)).1]
    norm_num
  have hxp_ne : minkowskiInner minkowskiMetric4
      (zNonlinXVec minkowskiMetric4 1 wE1NegE1)
      (zNonlinPVec minkowskiMetric4 1 1 wE1NegE1) ≠ 0 := by
    rw [hxp_eq]; linarith
  have hnonneg : 0 ≤ (Real.sqrt
      ((zNonlinM minkowskiMetric4 1 1 (zNonlinXVec minkowskiMetric4 1 wE1NegE1)
        (zNonlinPVec minkowskiMetric4 1 1 wE1NegE1)) ^ 2 - 4 * 1 ^ 2 * 1 ^ 2))⁻¹ := by
    positivity
  exact ⟨hxp_ne, by linarith, by linarith⟩

/-- Erratum 2b (Section 2.1, Possibility 3, line 763): at `w = (e_1, e_1)`, `\alpha = \beta = 1`,
`(\mu, \nu) = (1, 1)`, the printed coefficient `zNonlinK1Printed` disagrees with the true
Possibility 3 Poisson bracket `{x_1, p_1}`. -/
theorem erratum_sec2_zNonlin_k1Printed :
    let x1 := zNonlinX minkowskiMetric4 1 1 wE1E1
    let p1 := zNonlinP minkowskiMetric4 1 1 1 wE1E1
    let m := zNonlinM minkowskiMetric4 1 1
      (zNonlinXVec minkowskiMetric4 1 wE1E1) (zNonlinPVec minkowskiMetric4 1 1 wE1E1)
    canonicalBracket (zNonlinX minkowskiMetric4 1 1) (zNonlinP minkowskiMetric4 1 1 1) wE1E1 ≠
      minkowskiMetric4 1 1 + zNonlinK1Printed 1 1 m * x1 * x1 +
        zNonlinK2 1 * p1 * p1 + zNonlinK3 1 1 m * x1 * p1 := by
  intro x1 p1 m
  have hz : invZ wE1E1 = 1 := by
    simp [wE1E1, invZ_eq_inner, ptE1]
  have hrad : zNonlinRad 1 1 wE1E1 = Real.sqrt 5 := by
    rw [zNonlinRad_apply, hz]; norm_num
  have hx1_eq : x1 = 2 := by
    dsimp only [x1]
    rw [zNonlinX_apply, hz]
    simp [wE1E1, ptE1, coordYCov_eq_sum, coordY_apply, coordXi_apply,
      minkowskiMetric4_apply, PiLp.single_apply]
    norm_num
  have hx1_pos : 0 < x1 := by rw [hx1_eq]; norm_num
  have hp1_pos : 0 < p1 := by
    have hc_pos : 0 < zNonlinC 1 1 wE1E1 := by
      rw [zNonlinC_apply, hz]
      exact div_pos (by norm_num) (one_add_zNonlinRad_pos 1 1 wE1E1)
    have hd_pos : 0 < zNonlinD 1 1 wE1E1 := by
      rw [zNonlinD_apply]; linarith [zNonlinRad_pos 1 1 wE1E1]
    have hv : coordYCov minkowskiMetric4 1 wE1E1 = 1 := by
      simp [wE1E1, ptE1, coordYCov_eq_sum, coordY_apply, minkowskiMetric4_apply, PiLp.single_apply]
    have hxi : coordXi 1 wE1E1 = 1 := by simp [wE1E1, ptE1, coordXi_apply]
    dsimp only [p1]
    rw [zNonlinP_apply, hv, hxi]
    linarith
  have hzero : ∀ μ : Fin 4, μ ≠ 1 →
      zNonlinX minkowskiMetric4 1 μ wE1E1 = 0 ∧
      zNonlinP minkowskiMetric4 1 1 μ wE1E1 = 0 := fun μ hμ ↦ by
    have hy0 : coordYCov minkowskiMetric4 μ wE1E1 = 0 := by
      fin_cases μ <;> simp_all [wE1E1, ptE1, coordYCov_eq_sum, coordY_apply,
        minkowskiMetric4_apply, PiLp.single_apply]
    have hxi0 : coordXi μ wE1E1 = 0 := by
      fin_cases μ <;> simp_all [wE1E1, ptE1, coordXi_apply]
    simp [zNonlinX_apply, zNonlinP_apply, hy0, hxi0]
  have hxp : minkowskiInner minkowskiMetric4
      (zNonlinXVec minkowskiMetric4 1 wE1E1) (zNonlinPVec minkowskiMetric4 1 1 wE1E1) ≠ 0 := by
    have heq : minkowskiInner minkowskiMetric4
        (zNonlinXVec minkowskiMetric4 1 wE1E1) (zNonlinPVec minkowskiMetric4 1 1 wE1E1) =
        x1 * p1 := by
      rw [minkowskiInner_def, Fin.sum_univ_four]
      simp only [zNonlinXVec_apply, zNonlinPVec_apply, minkowskiMetric4_apply,
        (hzero 0 (by decide)).1, (hzero 2 (by decide)).1, (hzero 3 (by decide)).1]
      dsimp only [x1, p1]
      norm_num
    rw [heq]
    exact (mul_pos hx1_pos hp1_pos).ne'
  have hm_eq : m = Real.sqrt 5 := by
    have h1 := zNonlinM_mul_invZ_eq_rad isMinkowskiMetric_minkowskiMetric4 1 1 wE1E1 hxp
    rw [hz, hrad, mul_one] at h1
    exact h1
  have hk_ne : zNonlinK1Printed 1 1 m ≠ zNonlinK1 1 := by
    rw [zNonlinK1Printed_apply, zNonlinK1_apply, hm_eq]
    have hsq : Real.sqrt 5 ^ 2 - 4 * 1 ^ 2 * 1 ^ 2 = 1 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq, Real.sqrt_one]
    have hs5 : 1 < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have htrue := canonicalBracket_zNonlinX_zNonlinP_m isMinkowskiMetric_minkowskiMetric4 1 1 1 1
    wE1E1 hxp
  dsimp only at htrue
  intro hprint
  have hdiff : (zNonlinK1Printed 1 1 m - zNonlinK1 1) * (x1 * x1) = 0 := by
    dsimp only [x1, p1, m] at hprint ⊢
    linarith
  rcases mul_eq_zero.mp hdiff with h | h
  · exact hk_ne (sub_eq_zero.mp h)
  · exact (mul_pos hx1_pos hx1_pos).ne' h

private lemma vDep_witness_domain :
    0 < 1 - (1 / 2 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4 wE0E1.2 := by
  have hn : minkowskiNormSq minkowskiMetric4 wE0E1.2 = 1 := by
    simp only [wE0E1, ptE1, minkowskiNormSq_def, minkowskiInner_def, Fin.sum_univ_four,
      minkowskiMetric4_apply, PiLp.single_apply]; norm_num
  rw [hn]; norm_num

private lemma vDep_witness_xp :
    vDepX minkowskiMetric4 (1 / 2) 0 wE0E1 * vDepP minkowskiMetric4 1 (1 / 2) 1 wE0E1 -
      vDepX minkowskiMetric4 (1 / 2) 1 wE0E1 * vDepP minkowskiMetric4 1 (1 / 2) 0 wE0E1 = -1 := by
  set S := Real.sqrt (1 - (1 / 2 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4 wE0E1.2)
  have hS : S ≠ 0 := (Real.sqrt_pos.mpr vDep_witness_domain).ne'
  have hx0 : vDepX minkowskiMetric4 (1 / 2) 0 wE0E1 = -S := by
    simp [vDepX_apply, wE0E1, ptE0, coordYCov_eq_sum, coordY_apply, minkowskiMetric4_apply,
      PiLp.single_apply, S]
  have hx1 : vDepX minkowskiMetric4 (1 / 2) 1 wE0E1 = 0 := by
    simp [vDepX_apply, wE0E1, ptE0, coordYCov_eq_sum, coordY_apply, minkowskiMetric4_apply,
      PiLp.single_apply]
  have hp1 : vDepP minkowskiMetric4 1 (1 / 2) 1 wE0E1 = 1 / S := by
    simp [vDepP_apply, wE0E1, ptE0, ptE1, coordYCov_eq_sum, coordY_apply, coordXi_apply,
      minkowskiMetric4_apply, PiLp.single_apply, S]
  rw [hx0, hx1, hp1]
  field_simp
  ring

/-- Erratum 3a (Section 2.2, line 801): at `w = (e_0, e_1)`, `\alpha = 1`, `\beta = 1/2`,
`(\mu, \nu) = (0, 1)`, the printed Darboux expansion with `+\alpha\beta (\bar y_0 \bar \xi_1 -
\bar \xi_0 \bar y_1)` disagrees with `{vDepX 0, vDepP 1} w`. -/
theorem erratum_sec2_vDep_line801 :
    canonicalBracket (vDepX minkowskiMetric4 (1 / 2) 0) (vDepP minkowskiMetric4 1 (1 / 2) 1)
        wE0E1 ≠
      minkowskiMetric4 0 1 +
        1 * (1 / 2) * (coordYCov minkowskiMetric4 0 wE0E1 * coordXi 1 wE0E1 -
          coordXi 0 wE0E1 * coordYCov minkowskiMetric4 1 wE0E1) +
        (1 / 2) ^ 2 * coordXi 0 wE0E1 * coordXi 1 wE0E1 /
          (1 - (1 / 2) ^ 2 * minkowskiNormSq minkowskiMetric4 wE0E1.2) := by
  have htrue := canonicalBracket_vDepX_vDepP_darboux isMinkowskiMetric_minkowskiMetric4
    (α := 1) (β := 1 / 2) (by norm_num) 0 1 wE0E1 vDep_witness_domain
  rw [htrue]
  simp only [wE0E1, ptE0, ptE1, coordYCov_eq_sum, coordY_apply, coordXi_apply, Fin.sum_univ_four,
    minkowskiMetric4_apply, PiLp.single_apply]
  norm_num

/-- Erratum 3b (Section 2.2, line 802): at `w = (e_0, e_1)`, `\alpha = 1`, `\beta = 1/2`,
`(\mu, \nu) = (0, 1)`, the printed factored identity with `+\alpha\beta (x_0 p_1 - x_1 p_0)`
disagrees with `{vDepX 0, vDepP 1} w`. -/
theorem erratum_sec2_vDep_line802 :
    canonicalBracket (vDepX minkowskiMetric4 (1 / 2) 0) (vDepP minkowskiMetric4 1 (1 / 2) 1)
        wE0E1 ≠
      minkowskiMetric4 0 1 +
        1 * (1 / 2) * (vDepX minkowskiMetric4 (1 / 2) 0 wE0E1 *
            vDepP minkowskiMetric4 1 (1 / 2) 1 wE0E1 -
          vDepX minkowskiMetric4 (1 / 2) 1 wE0E1 *
            vDepP minkowskiMetric4 1 (1 / 2) 0 wE0E1) +
        (1 / 2) ^ 2 * (vDepP minkowskiMetric4 1 (1 / 2) 0 wE0E1 +
            (1 / (1 / 2)) * vDepX minkowskiMetric4 (1 / 2) 0 wE0E1) *
          (vDepP minkowskiMetric4 1 (1 / 2) 1 wE0E1 +
            (1 / (1 / 2)) * vDepX minkowskiMetric4 (1 / 2) 1 wE0E1) := by
  have htrue := canonicalBracket_vDepX_vDepP_factored isMinkowskiMetric_minkowskiMetric4
    (α := 1) (β := 1 / 2) (by norm_num) 0 1 wE0E1 vDep_witness_domain
  rw [htrue]
  have hxp := vDep_witness_xp
  intro heq
  linarith

/-- Erratum 3c (Section 2.2, line 803): at `w = (e_0, e_1)`, `\alpha = 1`, `\beta = 1/2`,
`(\mu, \nu) = (0, 1)`, the printed expression with `+ 2 \alpha \beta x_0 p_1` disagrees with
`{vDepX 0, vDepP 1} w`. -/
theorem erratum_sec2_vDep_line803 :
    canonicalBracket (vDepX minkowskiMetric4 (1 / 2) 0) (vDepP minkowskiMetric4 1 (1 / 2) 1)
        wE0E1 ≠
      minkowskiMetric4 0 1 +
        1 ^ 2 * vDepX minkowskiMetric4 (1 / 2) 0 wE0E1 * vDepX minkowskiMetric4 (1 / 2) 1 wE0E1 +
        (1 / 2) ^ 2 * vDepP minkowskiMetric4 1 (1 / 2) 0 wE0E1 *
          vDepP minkowskiMetric4 1 (1 / 2) 1 wE0E1 +
        2 * 1 * (1 / 2) * vDepX minkowskiMetric4 (1 / 2) 0 wE0E1 *
          vDepP minkowskiMetric4 1 (1 / 2) 1 wE0E1 := by
  have htrue := canonicalBracket_vDepX_vDepP isMinkowskiMetric_minkowskiMetric4
    (α := 1) (β := 1 / 2) (by norm_num) 0 1 wE0E1 vDep_witness_domain
  rw [htrue]
  have hxp := vDep_witness_xp
  intro heq
  linarith

/-- Erratum 4a (Section 2.4, line 853): in `z`-linear Possibility 1 at `w = (e_0, e_1)`,
`\alpha = \beta = 1`, the printed formula `\tilde{y}_0 = x_0 + (\beta/\alpha) \bar\xi^0`
disagrees with the true transformed coordinate `(canTrans1 minkowskiMetric4 1 1 w).1 0`. -/
theorem erratum_sec2_canTrans1_line853 :
    let xCon0 := zLin1XCon minkowskiMetric4 1 0 wE0E1
    zLin2InvY 1 1 (WithLp.toLp 2 fun μ ↦ zLin1XCon minkowskiMetric4 1 μ wE0E1)
        (WithLp.toLp 2 fun μ ↦ zLin1PCon minkowskiMetric4 1 1 μ wE0E1) 0 ≠
      xCon0 + (1 / 1 : ℝ) * coordXiCon minkowskiMetric4 0 wE0E1 := by
  simp [wE0E1, ptE0, ptE1, zLin2InvY_apply, zLin1XCon_apply, zLin1PCon_apply,
    coordY_apply, coordXi_apply, coordXiCon_eq_sum, invZ_eq_inner, minkowskiMetric4_apply,
    PiLp.single_apply]

/-- Erratum 4b (Section 2.4, lines 867–881): the Euclidean rotation `euclidRot01` satisfies
`\Lambda^T \Lambda = 1`, yet violates Minkowski compatibility `\Lambda^T \eta \Lambda = \eta`
and breaks `TauCeti.CotangentSecondKindRelated` for `genFuncF2Dual` at `w = (e_0, e_1)`,
`\beta = 1/2`. -/
theorem erratum_sec2_genFuncF2_euclid_rot :
    euclidRot01.transpose * euclidRot01 = 1 ∧
      euclidRot01.transpose * minkowskiMetric4 * euclidRot01 ≠ minkowskiMetric4 ∧
      ¬ TauCeti.CotangentSecondKindRelated (genFuncF2Dual minkowskiMetric4 (1 / 2) euclidRot01)
          (wE0E1.1, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4)) wE0E1.2)
          (WithLp.toLp 2 fun μ ↦ (∑ ν, euclidRot01 μ ν *
              (coordY ν wE0E1 + (1 / 2) ^ 2 * invZ wE0E1 * coordXiCon minkowskiMetric4 ν wE0E1)) *
            Real.sqrt (1 + (1 / 2) ^ 2 * minkowskiNormSq minkowskiMetric4 wE0E1.2),
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))
              (WithLp.toLp 2 fun μ ↦ (∑ ν, euclidRot01 μ ν * coordXi ν wE0E1) /
                Real.sqrt (1 + (1 / 2) ^ 2 * minkowskiNormSq minkowskiMetric4 wE0E1.2))) := by
  have horth : euclidRot01.transpose * euclidRot01 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [euclidRot01_apply, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have heta : euclidRot01.transpose * minkowskiMetric4 * euclidRot01 ≠ minkowskiMetric4 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [euclidRot01_apply, minkowskiMetric4_apply, Matrix.mul_apply, Fin.sum_univ_four] at h00
    norm_num at h00
  refine ⟨horth, heta, ?_⟩
  set S := Real.sqrt (1 + (1 / 2 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4 wE0E1.2)
  set xiTilde : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun μ ↦
    (∑ ν, euclidRot01 μ ν * coordXi ν wE0E1) / S
  intro hrel
  have hn_e1 : minkowskiNormSq minkowskiMetric4 wE0E1.2 = 1 := by
    simp [wE0E1, ptE1, minkowskiNormSq_def, minkowskiInner_def, minkowskiMetric4_apply,
      PiLp.single_apply]
  have hS_sq : S ^ 2 = 5 / 4 := by
    dsimp only [S]; rw [hn_e1, Real.sq_sqrt (by norm_num)]; norm_num
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by rw [hn_e1]; norm_num)
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hxi_vals : xiTilde 0 = -(4 / 5) / S ∧ xiTilde 1 = (3 / 5) / S ∧
      xiTilde 2 = 0 ∧ xiTilde 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [xiTilde, wE0E1, ptE1, coordXi_apply, Fin.sum_univ_four, euclidRot01_apply,
        PiLp.single_apply]
      norm_num
  have hnorm_xi : minkowskiNormSq minkowskiMetric4 xiTilde = -(7 / 25) / S ^ 2 := by
    rw [minkowskiNormSq_def, minkowskiInner_def]
    simp [Fin.sum_univ_four, minkowskiMetric4_apply, hxi_vals.1, hxi_vals.2.1,
      hxi_vals.2.2.1, hxi_vals.2.2.2]
    ring
  have hdomT : 0 < 1 - (1 / 2 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4 xiTilde := by
    rw [hnorm_xi, hS_sq]; norm_num
  have hpY := partialY_genFuncF2 isMinkowskiMetric_minkowskiMetric4 (1 / 2) euclidRot01
    wE0E1.1 hdomT 1
  let eDual := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))
  let unDual : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) →L[ℝ]
      PhaseSpace (Fin 4) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (eDual.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ _ _))
  have hfderiv := (TauCeti.cotangentSecondKindRelated_iff_fderiv.mp hrel).2.1 ptE1
  have hcomp : genFuncF2Dual minkowskiMetric4 (1 / 2) euclidRot01 =
      (fun w : PhaseSpace (Fin 4) ↦ genFuncF2 minkowskiMetric4 (1 / 2) euclidRot01 w.1 w.2) ∘
        unDual := funext fun z ↦ genFuncF2Dual_apply minkowskiMetric4 (1 / 2) euclidRot01 z
  have hun : unDual (wE0E1.1, eDual xiTilde) = (wE0E1.1, xiTilde) :=
    Prod.ext rfl (eDual.symm_apply_apply xiTilde)
  have hF_diff : DifferentiableAt ℝ
      (fun w : PhaseSpace (Fin 4) ↦ genFuncF2 minkowskiMetric4 (1 / 2) euclidRot01 w.1 w.2)
      (wE0E1.1, xiTilde) := by
    have hrew_fn : (fun w : PhaseSpace (Fin 4) ↦
        genFuncF2 minkowskiMetric4 (1 / 2) euclidRot01 w.1 w.2) =
        fun u ↦ (∑ μ, ∑ ν, euclidRot01 μ ν * coordY ν u * coordXi μ u) /
          Real.sqrt (1 - (1 / 2 : ℝ) ^ 2 * (2 * invV minkowskiMetric4 u)) := by
      funext u
      rw [genFuncF2_apply, invV_eq_minkowskiNormSq, PiLp.inner_apply]
      congr 1
      · simp only [RCLike.inner_apply, conj_trivial, coordY_apply, coordXi_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      · congr 2; ring
    rw [hrew_fn]
    have hs1 : DifferentiableAt ℝ (fun u : PhaseSpace (Fin 4) ↦
        ∑ μ, ∑ ν, euclidRot01 μ ν * coordY ν u * coordXi μ u) (wE0E1.1, xiTilde) :=
      DifferentiableAt.fun_sum fun μ _ ↦ DifferentiableAt.fun_sum fun ν _ ↦
        ((differentiableAt_coordY ν _).const_mul _).fun_mul (differentiableAt_coordXi μ _)
    have hnorm_diff : DifferentiableAt ℝ (fun u : PhaseSpace (Fin 4) ↦
        1 - (1 / 2 : ℝ) ^ 2 * (2 * invV minkowskiMetric4 u)) (wE0E1.1, xiTilde) :=
      (differentiableAt_const _).sub
        (((differentiableAt_invV minkowskiMetric4 _).const_mul 2).const_mul _)
    have hne : 1 - (1 / 2 : ℝ) ^ 2 * (2 * invV minkowskiMetric4 (wE0E1.1, xiTilde)) ≠ 0 := by
      rw [invV_eq_minkowskiNormSq]; linarith
    have hsqrt_ne : Real.sqrt
        (1 - (1 / 2 : ℝ) ^ 2 * (2 * invV minkowskiMetric4 (wE0E1.1, xiTilde))) ≠ 0 := by
      rw [invV_eq_minkowskiNormSq]; exact (Real.sqrt_pos.mpr (by linarith)).ne'
    simp_rw [div_eq_mul_inv]
    exact hs1.fun_mul ((hnorm_diff.sqrt hne).fun_inv hsqrt_ne)
  have hval_l : fderiv ℝ (genFuncF2Dual minkowskiMetric4 (1 / 2) euclidRot01)
      (wE0E1.1, eDual xiTilde) (ptE1, 0) =
      partialY 1 (fun w : PhaseSpace (Fin 4) ↦
        genFuncF2 minkowskiMetric4 (1 / 2) euclidRot01 w.1 w.2) (wE0E1.1, xiTilde) := by
    rw [hcomp, fderiv_comp _ (hun ▸ hF_diff) unDual.differentiableAt,
      ContinuousLinearMap.comp_apply, unDual.fderiv, hun,
      show unDual (ptE1, (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)))) = dirY 1 from
        Prod.ext (by simp [unDual, dirY_fst, ptE1])
          (by simp [unDual, dirY_snd, eDual.symm.map_zero]),
      ← partialY_def]
  have hval_r : eDual wE0E1.2 ptE1 = 1 := by
    dsimp only [eDual]
    rw [InnerProductSpace.toDual_apply_apply]
    simp [wE0E1, ptE1]
  rw [hval_l, hval_r, hpY] at hfderiv
  have hnum : (∑ μ, euclidRot01.transpose 1 μ * xiTilde μ) = 1 / S := by
    simp [Fin.sum_univ_four, Matrix.transpose_apply, euclidRot01_apply, hxi_vals.1,
      hxi_vals.2.1]
    ring
  have hden : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4 xiTilde) =
      Real.sqrt (132 / 125) := by
    rw [hnorm_xi, hS_sq]; norm_num
  rw [hnum, hden] at hfderiv
  have hsqrt_eq : Real.sqrt (132 / 125) = S⁻¹ := by
    have h1 : (1 / S) / Real.sqrt (132 / 125) = 1 := hfderiv
    have hs_pos : 0 < Real.sqrt (132 / 125) := Real.sqrt_pos.mpr (by norm_num)
    rw [div_eq_one_iff_eq hs_pos.ne', one_div] at h1
    exact h1.symm
  have hsq_eq : (132 / 125 : ℝ) = 4 / 5 := by
    have h := congr_arg (fun t : ℝ ↦ t ^ 2) hsqrt_eq
    rw [Real.sq_sqrt (by norm_num), inv_pow, hS_sq] at h
    linarith
  norm_num at hsq_eq

/-- Erratum 4c (Section 2.4, lines 867–881): the Lorentz boost `lorentzBoost01` satisfies
`\Lambda^T \eta \Lambda = \eta`, yet violates Euclidean orthogonality `\Lambda^T \Lambda = 1`. -/
theorem erratum_sec2_genFuncF2_lorentz_boost :
    lorentzBoost01.transpose * minkowskiMetric4 * lorentzBoost01 = minkowskiMetric4 ∧
      lorentzBoost01.transpose * lorentzBoost01 ≠ 1 := by
  have heta : lorentzBoost01.transpose * minkowskiMetric4 * lorentzBoost01 = minkowskiMetric4 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lorentzBoost01_apply, minkowskiMetric4_apply, Matrix.mul_apply, Fin.sum_univ_four] <;>
      norm_num
  have horth : lorentzBoost01.transpose * lorentzBoost01 ≠ 1 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [lorentzBoost01_apply, Matrix.mul_apply, Fin.sum_univ_four] at h00
    norm_num at h00
  exact ⟨heta, horth⟩

/-- Erratum 5 (Section 2.5, line 904): at `\alpha = \beta = 1`, `u = 0`, `v = 1`,
`k_1(0, z) = 3`, `k_2(1, z) = 1`, and `k_2(0, z) = 0`, the true relation `a d = 1` holds while the
printed `\label{M7}` equation using `k_2(u, z)` fails (`3 \ne 1`). -/
theorem erratum_sec2_yang_M7_printed :
    let k₁ := fun (u _ : ℝ) ↦ if u = 0 then (3 : ℝ) else 1
    let k₂ := fun (s _ : ℝ) ↦ if s = 1 then (1 : ℝ) else 0
    (k₁ 0 0 - 2 * 1 ^ 2 * 1) * (k₂ 1 0 - 2 * 1 ^ 2 * 0) = 1 ∧
      k₁ 0 0 * k₂ 1 0 - 2 * 1 ^ 2 * 0 * k₁ 0 0 - 2 * 1 ^ 2 * 1 * k₂ 0 0 +
        4 * 1 ^ 2 * 1 ^ 2 * 0 * 1 ≠ 1 := by
  norm_num

/-- Erratum 6 (Section 3, line 975): for `x(t) = e_1`, `p(t) = (t + 1) e_1`, and
`\beta = 2` at `\tau = 0`, the true kinetic term `\sum_\mu \bar\xi_\mu \dot{\bar y}^\mu = 4/5`
disagrees with the printed expression omitting `\beta^2` (`1/5`). -/
theorem erratum_sec3_snyderReduced_omitted_beta_sq :
    let xCon : ℝ → EuclideanSpace ℝ (Fin 4) := fun _ ↦ ptE1
    let pCov : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ (t + 1) • ptE1
    let printed := ⟪pCov 0, deriv xCon 0⟫_ℝ +
      ⟪pCov 0, xCon 0⟫_ℝ * minkowskiInner minkowskiMetric4 (pCov 0) (deriv pCov 0) /
        (1 + (2 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4 (pCov 0))
    (∑ μ : Fin 4, snyderBeltramiInvXi minkowskiMetric4 2 (pCov 0) μ *
        deriv (fun t ↦ snyderBeltramiInvYCon minkowskiMetric4 2 (xCon t) (pCov t) μ) 0) ≠
      printed := by
  intro xCon pCov printed
  have hx_d : DifferentiableAt ℝ xCon 0 := differentiableAt_const ptE1
  have h1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 0 := (hasDerivAt_id 0).add_const (1 : ℝ)
  have hp_deriv : HasDerivAt pCov ptE1 0 := by
    simpa [pCov] using h1.smul_const ptE1
  have hp_d : DifferentiableAt ℝ pCov 0 := hp_deriv.differentiableAt
  have hp_der : deriv pCov 0 = ptE1 := hp_deriv.deriv
  have hnorm : minkowskiNormSq minkowskiMetric4 (pCov 0) = 1 := by
    simp [pCov, ptE1, minkowskiNormSq_def, minkowskiInner_def,
      minkowskiMetric4_apply, PiLp.single_apply]
  have hdom : 0 < 1 + (2 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4 (pCov 0) := by
    rw [hnorm]; norm_num
  have htrue := snyder_kinetic_change_of_variables isMinkowskiMetric_minkowskiMetric4 2
    hx_d hp_d hdom
  rw [htrue]
  dsimp only [printed]
  have hderivx : deriv xCon 0 = 0 := deriv_const 0 ptE1
  have hinner_px : ⟪pCov 0, xCon 0⟫_ℝ = 1 := by
    simp [pCov, xCon, ptE1]
  have hmink_pp : minkowskiInner minkowskiMetric4 (pCov 0) (deriv pCov 0) = 1 := by
    rw [hp_der]
    simp [pCov, ptE1, minkowskiInner_def, minkowskiMetric4_apply, PiLp.single_apply]
  rw [hderivx, hinner_px, hmink_pp, hnorm, inner_zero_right]
  norm_num

end ErrataSec1To3

section ErrataSec4To5

/-- Erratum 7a (Section 4, lines 1041–1053): at `X = ((1/2) e_0, 0)` and
`\alpha = \beta = 1`, the printed matrix `vDepGammaPrinted` with covariant `(\alpha x_\nu +
\beta p_\nu)` in the right column violates `\Gamma \Theta_0 \Gamma^T = \Theta_{SdS}` at entry
`(inl 0, inr 0)`. -/
theorem erratum_sec4_vDepGammaPrinted_factorization :
    ((vDepGammaPrinted minkowskiMetric4 1 1 wHalfE0Zero * darbouxTheta0 *
        (vDepGammaPrinted minkowskiMetric4 1 1 wHalfE0Zero).transpose :
        Matrix (Sum (Fin 4) (Fin 4)) (Sum (Fin 4) (Fin 4)) ℝ)
        (Sum.inl 0) (Sum.inr 0)) ≠
      sdsTheta minkowskiMetric4 1 1 wHalfE0Zero.1 wHalfE0Zero.2 (Sum.inl 0) (Sum.inr 0) := by
  have hnorm : minkowskiNormSq minkowskiMetric4
      ((1 : ℝ) • wHalfE0Zero.1 + (1 : ℝ) • wHalfE0Zero.2) = -(1 / 4 : ℝ) := by
    simp [wHalfE0Zero, ptE0, minkowskiNormSq_def, minkowskiInner_def, minkowskiMetric4_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    norm_num
  have hdom : (0 : ℝ) < 1 + minkowskiNormSq minkowskiMetric4
      ((1 : ℝ) • wHalfE0Zero.1 + (1 : ℝ) • wHalfE0Zero.2) := by
    rw [hnorm]; norm_num
  set R := Real.sqrt (1 + minkowskiNormSq minkowskiMetric4
    ((1 : ℝ) • wHalfE0Zero.1 + (1 : ℝ) • wHalfE0Zero.2))
  have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  have hlhs : ((vDepGammaPrinted minkowskiMetric4 1 1 wHalfE0Zero * darbouxTheta0 *
        (vDepGammaPrinted minkowskiMetric4 1 1 wHalfE0Zero).transpose :
        Matrix (Sum (Fin 4) (Fin 4)) (Sum (Fin 4) (Fin 4)) ℝ)
      (Sum.inl 0) (Sum.inr 0)) = -(5 / 4 : ℝ) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hm1 : ∀ ρ : Fin 4, ((vDepGammaPrinted minkowskiMetric4 1 1 wHalfE0Zero * darbouxTheta0 :
        Matrix (Sum (Fin 4) (Fin 4)) (Sum (Fin 4) (Fin 4)) ℝ) (Sum.inl 0) (Sum.inl ρ)) =
        -vDepGammaPrinted minkowskiMetric4 1 1 wHalfE0Zero (Sum.inl 0) (Sum.inr ρ) := fun ρ ↦ by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [darbouxTheta0_inl_inl, darbouxTheta0_inr_inl]
    have hm2 : ∀ ρ : Fin 4, ((vDepGammaPrinted minkowskiMetric4 1 1 wHalfE0Zero * darbouxTheta0 :
        Matrix (Sum (Fin 4) (Fin 4)) (Sum (Fin 4) (Fin 4)) ℝ) (Sum.inl 0) (Sum.inr ρ)) =
        vDepGammaPrinted minkowskiMetric4 1 1 wHalfE0Zero (Sum.inl 0) (Sum.inl ρ) := fun ρ ↦ by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [darbouxTheta0_inl_inr, darbouxTheta0_inr_inr]
    have hR_eq : Real.sqrt (1 + minkowskiNormSq minkowskiMetric4
        ((1 : ℝ) • wHalfE0Zero.1 + (1 : ℝ) • wHalfE0Zero.2)) = R := rfl
    simp_rw [hm1, hm2, Matrix.transpose_apply, Fin.sum_univ_four]
    simp only [vDepGammaPrinted_inl_inl, vDepGammaPrinted_inl_inr, vDepGammaPrinted_inr_inl,
      vDepGammaPrinted_inr_inr, hR_eq]
    simp only [wHalfE0Zero, ptE0, minkowskiMetric4_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, PiLp.single_apply, PiLp.zero_apply]
    norm_num
    field_simp
    ring
  have hrhs : sdsTheta minkowskiMetric4 1 1 wHalfE0Zero.1 wHalfE0Zero.2 (Sum.inl 0) (Sum.inr 0) =
      -(3 / 4 : ℝ) := by
    simp [sdsTheta_inl_inr, wHalfE0Zero, ptE0, minkowskiMetric4_apply, PiLp.smul_apply,
      smul_eq_mul]
    norm_num
  rw [hlhs, hrhs]; norm_num

/-- Erratum 7b (Section 4, lines 1041–1053): at the extended Darboux lift of
`X = ((1/2) e_0, 0)` with `\alpha = \beta = 1`, the true extended bracket
`{X_{inl 0}, \xi_{inr 0}}_{ext}` disagrees with `vDepGammaPrinted`. -/
theorem erratum_sec4_vDepGammaPrinted_extBracket :
    let Y₀ : EuclideanSpace ℝ (Fin 4 ⊕ Fin 4) :=
      WithLp.toLp 2 (Sum.elim (vDepInvMap minkowskiMetric4 1 1 wHalfE0Zero).1
        (vDepInvMap minkowskiMetric4 1 1 wHalfE0Zero).2)
    let z₀ : ExtPhaseSpace (Fin 4) := (Y₀, 0)
    extBracket (extVDepCoord minkowskiMetric4 1 1 (Sum.inl 0)) (extCoordXiAll (Sum.inr 0)) z₀ ≠
      vDepGammaPrinted minkowskiMetric4 1 1 wHalfE0Zero (Sum.inl 0) (Sum.inr 0) := by
  intro Y₀ z₀
  have hnorm : minkowskiNormSq minkowskiMetric4
      ((1 : ℝ) • wHalfE0Zero.2 + (1 : ℝ) • wHalfE0Zero.1) = -(1 / 4 : ℝ) := by
    simp [wHalfE0Zero, ptE0, minkowskiNormSq_def, minkowskiInner_def, minkowskiMetric4_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    norm_num
  have hdomX : (0 : ℝ) < 1 + minkowskiNormSq minkowskiMetric4
      ((1 : ℝ) • wHalfE0Zero.2 + (1 : ℝ) • wHalfE0Zero.1) := by
    rw [hnorm]; norm_num
  have hr := vDep_rightInv isMinkowskiMetric_minkowskiMetric4 (α := 1) (β := 1) one_ne_zero
    wHalfE0Zero.1 wHalfE0Zero.2 hdomX
  have hdc : dc2nProj z₀ = vDepInvMap minkowskiMetric4 1 1 wHalfE0Zero := by
    ext μ <;> simp [z₀, Y₀, dc2nProj_fst, dc2nProj_snd]
  have hext : extVDepMap minkowskiMetric4 1 1 z₀ = wHalfE0Zero := by
    rw [extVDepMap_apply, hdc, vDepInvMap_def]
    ext μ
    · rw [vDepMap_fst_apply, ← vDepXVec_apply, hr.2.1]
    · rw [vDepMap_snd_apply, ← vDepPVec_apply, hr.2.2]
  have hdom_z : 0 < 1 - (1 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4 (dc2nProj z₀).2 := by
    rw [hdc, vDepInvMap_snd]; exact hr.1
  rw [extBracket_extVDepCoord_extCoordXiAll isMinkowskiMetric_minkowskiMetric4 one_ne_zero
    (Sum.inl 0) (Sum.inr 0) z₀ hdom_z, hext]
  have hnorm' : minkowskiNormSq minkowskiMetric4
      ((1 : ℝ) • wHalfE0Zero.1 + (1 : ℝ) • wHalfE0Zero.2) = -(1 / 4 : ℝ) := by
    rw [add_comm] at hnorm; exact hnorm
  set R := Real.sqrt (1 + minkowskiNormSq minkowskiMetric4
    ((1 : ℝ) • wHalfE0Zero.1 + (1 : ℝ) • wHalfE0Zero.2))
  have hR_pos : 0 < R := by
    dsimp only [R]; rw [hnorm']; exact Real.sqrt_pos.mpr (by norm_num)
  have hR_eq : Real.sqrt (1 + minkowskiNormSq minkowskiMetric4
      ((1 : ℝ) • wHalfE0Zero.1 + (1 : ℝ) • wHalfE0Zero.2)) = R := rfl
  have hval_true : vDepGamma minkowskiMetric4 1 1 wHalfE0Zero (Sum.inl 0) (Sum.inr 0) =
      (1 / 4 : ℝ) * R := by
    rw [vDepGamma_inl_inr, hR_eq]
    simp only [raiseVec_apply, wHalfE0Zero, ptE0, Fin.sum_univ_four, minkowskiMetric4_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, PiLp.zero_apply,
      Fin.isValue]
    norm_num
  have hval_printed : vDepGammaPrinted minkowskiMetric4 1 1 wHalfE0Zero (Sum.inl 0) (Sum.inr 0) =
      -(1 / 4 : ℝ) * R := by
    rw [vDepGammaPrinted_inl_inr, hR_eq]
    simp only [wHalfE0Zero, ptE0, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, PiLp.zero_apply, Fin.isValue]
    norm_num
  rw [hval_true, hval_printed]
  intro heq
  linarith

/-- Erratum 7c (Section 4, line 1067): along the diagonal ray `\alpha = \beta \to 0`
(`\beta \ne 0`), `vDepGamma minkowskiMetric4 \beta \beta 0 (inr 0) (inl 0)` converges to
`-\eta_{00} = 1 \ne 0`, so `\Gamma \to \delta` fails as a joint limit in `(\alpha, \beta)`. -/
theorem erratum_sec4_vDepGamma_diag_limit :
    ¬ Filter.Tendsto (fun β : ℝ ↦ vDepGamma minkowskiMetric4 β β 0 (Sum.inr 0) (Sum.inl 0))
        (𝓝[≠] 0) (𝓝 0) := by
  intro ht
  have h1 := tendsto_vDepGamma_diag_inr_inl minkowskiMetric4 (0 : PhaseSpace (Fin 4)) 0 0
  have huniq := tendsto_nhds_unique ht h1
  simp [minkowskiMetric4_apply] at huniq

/-- Concrete gauge field `A_{\mathcal{M}}(Y) = (1/2) (Y.1 0)^2 \delta_{\mathcal{M},
\mathrm{inr}\,0}` used to witness Section 5 gauge covariance sign and nontrivial Poisson gauge
theory. -/
noncomputable def testGaugeA (M : Sum (Fin 4) (Fin 4)) (Y : PhaseSpace (Fin 4)) : ℝ :=
  if M = Sum.inr 0 then (1 / 2 : ℝ) * (Y.1 0) ^ 2 else 0

private lemma contDiff_testGaugeA (M : Sum (Fin 4) (Fin 4)) : ContDiff ℝ ⊤ (testGaugeA M) := by
  by_cases hM : M = Sum.inr 0
  · subst hM
    rw [show testGaugeA (Sum.inr 0) = fun Y : PhaseSpace (Fin 4) ↦ (1 / 2 : ℝ) * (coordY 0 Y) ^ 2
      from (funext fun Y ↦ by simp [testGaugeA, coordY_apply])]
    exact contDiff_const.mul ((contDiff_coordY 0).pow 2)
  · rw [show testGaugeA M = fun _ : PhaseSpace (Fin 4) ↦ (0 : ℝ) from
      (funext fun Y ↦ by simp [testGaugeA, hM])]
    exact contDiff_const

private lemma testGaugeA_fieldStrength_grad_at_zero (α β : ℝ) :
    phaseGrad (Sum.inl 0) (sdsFieldStrength minkowskiMetric4 α β testGaugeA (Sum.inl 0) (Sum.inr 0))
      0 = -1 := by
  have hA_inl : testGaugeA (Sum.inl 0) = fun _ ↦ (0 : ℝ) :=
    funext fun Y ↦ by simp [testGaugeA]
  have hA_inr : testGaugeA (Sum.inr 0) = fun Y ↦ (1 / 2 : ℝ) * (coordY 0 Y) ^ 2 :=
    funext fun Y ↦ by simp [testGaugeA, coordY_apply]
  have hg_inr : ∀ K : Sum (Fin 4) (Fin 4), ∀ Y : PhaseSpace (Fin 4),
      phaseGrad K (testGaugeA (Sum.inr 0)) Y = if K = Sum.inl 0 then Y.1 0 else 0 := by
    intro K Y
    have hgrad : phaseGrad K (fun Z : PhaseSpace (Fin 4) ↦ (1 / 2 : ℝ) * (coordY 0 Z) ^ 2) Y =
        Y.1 0 * phaseGrad K (coordY 0) Y := by
      have hsq : (fun Z : PhaseSpace (Fin 4) ↦ (1 / 2 : ℝ) * (coordY 0 Z) ^ 2) =
          fun Z ↦ (1 / 2 : ℝ) * (coordY 0 Z * coordY 0 Z) :=
        funext fun Z ↦ by ring
      rw [hsq, phaseGrad_const_mul K (1 / 2) ((differentiableAt_coordY 0 Y).fun_mul
          (differentiableAt_coordY 0 Y)),
        phaseGrad_mul K (differentiableAt_coordY 0 Y) (differentiableAt_coordY 0 Y), coordY_apply]
      ring
    rw [hA_inr, hgrad, ← phaseCoord_eq_coordY_inl 0, phaseGrad_phaseCoord]
    cases K with
    | inl μ =>
      by_cases hμ : μ = 0
      · subst hμ; simp
      · have h0 : (0 : Fin 4) ≠ μ := Ne.symm hμ; simp [h0, hμ]
    | inr μ => simp
  have hF_eq : sdsFieldStrength minkowskiMetric4 α β testGaugeA (Sum.inl 0) (Sum.inr 0) =
      fun Y : PhaseSpace (Fin 4) ↦
        vDepGamma minkowskiMetric4 α β Y (Sum.inl 0) (Sum.inl 0) * Y.1 0 := by
    funext Y
    rw [sdsFieldStrength_apply, deformedPartial_def, deformedPartial_def, Fintype.sum_sum_type]
    have hsds_zero : sdsPhaseBracket minkowskiMetric4 α β (testGaugeA (Sum.inl 0))
        (testGaugeA (Sum.inr 0)) Y = 0 := by
      rw [hA_inl]
      exact sdsPhaseBracket_const_left minkowskiMetric4 α β 0 (testGaugeA (Sum.inr 0)) Y
    have hd_zero : (∑ M : Sum (Fin 4) (Fin 4),
        vDepGamma minkowskiMetric4 α β Y M (Sum.inr 0) *
          phaseGrad M (testGaugeA (Sum.inl 0)) Y) = 0 := by
      rw [hA_inl]
      refine Finset.sum_eq_zero fun M _ ↦ by simp [phaseGrad_def]
    simp_rw [hd_zero, hsds_zero, sub_zero, add_zero, hg_inr]
    have h1 : (∑ x : Fin 4, vDepGamma minkowskiMetric4 α β Y (Sum.inl x) (Sum.inl 0) *
          if (Sum.inl x : Sum (Fin 4) (Fin 4)) = Sum.inl 0 then Y.1 0 else 0) =
        vDepGamma minkowskiMetric4 α β Y (Sum.inl 0) (Sum.inl 0) * Y.1 0 := by
      have hrewrite : ∀ x : Fin 4, (vDepGamma minkowskiMetric4 α β Y (Sum.inl x) (Sum.inl 0) *
            if (Sum.inl x : Sum (Fin 4) (Fin 4)) = Sum.inl 0 then Y.1 0 else 0) =
          if x = 0 then vDepGamma minkowskiMetric4 α β Y (Sum.inl 0) (Sum.inl 0) * Y.1 0
          else 0 := fun x ↦ by
        by_cases hx : x = 0
        · subst hx; simp
        · simp [hx]
      simp only [hrewrite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : (∑ x : Fin 4, vDepGamma minkowskiMetric4 α β Y (Sum.inr x) (Sum.inl 0) *
          if (Sum.inr x : Sum (Fin 4) (Fin 4)) = Sum.inl 0 then Y.1 0 else 0) = 0 := by
      simp
    rw [h1, h2, add_zero]
  rw [hF_eq]
  have hnorm0 : (0 : ℝ) < 1 + minkowskiNormSq minkowskiMetric4
      (β • (0 : PhaseSpace (Fin 4)).2 + α • (0 : PhaseSpace (Fin 4)).1) := by
    simp [minkowskiNormSq_def, minkowskiInner_def]
  have hG_diff : DifferentiableAt ℝ
      (fun Y : PhaseSpace (Fin 4) ↦ vDepGamma minkowskiMetric4 α β Y (Sum.inl 0) (Sum.inl 0))
      0 :=
    ((contDiffAt_vDepGamma minkowskiMetric4 α β (Sum.inl 0) (Sum.inl 0) 0 hnorm0).differentiableAt
      (by simp))
  have hY_eq : (fun Y : PhaseSpace (Fin 4) ↦ Y.1 0) = coordY 0 :=
    funext fun Y ↦ (coordY_apply 0 Y).symm
  rw [show (fun Y : PhaseSpace (Fin 4) ↦
      vDepGamma minkowskiMetric4 α β Y (Sum.inl 0) (Sum.inl 0) * Y.1 0) =
      fun Y ↦ vDepGamma minkowskiMetric4 α β Y (Sum.inl 0) (Sum.inl 0) * coordY 0 Y from
      congrArg (fun f (Y : PhaseSpace (Fin 4)) ↦
        vDepGamma minkowskiMetric4 α β Y (Sum.inl 0) (Sum.inl 0) * f Y) hY_eq,
    phaseGrad_mul (Sum.inl 0) hG_diff (differentiableAt_coordY 0 0)]
  have hg0 : vDepGamma minkowskiMetric4 α β 0 (Sum.inl 0) (Sum.inl 0) = -1 := by
    simp [vDepGamma_inl_inl, minkowskiNormSq_def, minkowskiInner_def, minkowskiMetric4_apply]
  have hc0 : coordY 0 (0 : PhaseSpace (Fin 4)) = 0 := coordY_apply 0 0
  rw [hc0, zero_mul, add_zero, hg0, ← phaseCoord_eq_coordY_inl 0, phaseGrad_phaseCoord]
  simp

private lemma testGaugeA_fieldStrength_bracket_at_zero (α β : ℝ) :
    sdsPhaseBracket minkowskiMetric4 α β
      (sdsFieldStrength minkowskiMetric4 α β testGaugeA (Sum.inl 0) (Sum.inr 0))
      (phaseCoord (Sum.inr 0)) 0 = 1 := by
  have hF_diff : DifferentiableAt ℝ
      (sdsFieldStrength minkowskiMetric4 α β testGaugeA (Sum.inl 0) (Sum.inr 0)) 0 := by
    have hnorm0 : (0 : ℝ) < 1 + minkowskiNormSq minkowskiMetric4
        (β • (0 : PhaseSpace (Fin 4)).2 + α • (0 : PhaseSpace (Fin 4)).1) := by
      simp [minkowskiNormSq_def, minkowskiInner_def]
    rw [show sdsFieldStrength minkowskiMetric4 α β testGaugeA (Sum.inl 0) (Sum.inr 0) =
        fun Y ↦ deformedPartial (vDepGamma minkowskiMetric4 α β) (Sum.inl 0)
            (testGaugeA (Sum.inr 0)) Y -
          deformedPartial (vDepGamma minkowskiMetric4 α β) (Sum.inr 0)
            (testGaugeA (Sum.inl 0)) Y +
          sdsPhaseBracket minkowskiMetric4 α β (testGaugeA (Sum.inl 0))
            (testGaugeA (Sum.inr 0)) Y from
        funext (sdsFieldStrength_apply minkowskiMetric4 α β testGaugeA (Sum.inl 0) (Sum.inr 0))]
    have hd1 := differentiableAt_deformedPartial_vDepGamma minkowskiMetric4 α β (Sum.inl 0) hnorm0
      ((contDiff_testGaugeA (Sum.inr 0)).contDiffAt.of_le le_top)
    have hd2 := differentiableAt_deformedPartial_vDepGamma minkowskiMetric4 α β (Sum.inr 0) hnorm0
      ((contDiff_testGaugeA (Sum.inl 0)).contDiffAt.of_le le_top)
    have hbr := differentiableAt_sdsPhaseBracket minkowskiMetric4 α β
      ((contDiff_testGaugeA (Sum.inl 0)).contDiffAt (x := 0) |>.of_le le_top)
      ((contDiff_testGaugeA (Sum.inr 0)).contDiffAt (x := 0) |>.of_le le_top)
    exact (hd1.sub hd2).add hbr
  have hf_grad : ∀ N : Sum (Fin 4) (Fin 4),
      phaseGrad N (phaseCoord (Sum.inr (0 : Fin 4))) (0 : PhaseSpace (Fin 4)) =
        if Sum.inr 0 = N then 1 else 0 := fun N ↦ phaseGrad_phaseCoord N (Sum.inr 0) 0
  rw [sdsPhaseBracket_def]
  simp only [Prod.fst_zero, Prod.snd_zero]
  have hterm : ∀ M N : Sum (Fin 4) (Fin 4),
      sdsTheta minkowskiMetric4 α β 0 0 M N *
          phaseGrad M (sdsFieldStrength minkowskiMetric4 α β testGaugeA (Sum.inl 0) (Sum.inr 0)) 0 *
          phaseGrad N (phaseCoord (Sum.inr 0)) 0 =
        if N = Sum.inr 0 then
          sdsTheta minkowskiMetric4 α β 0 0 M (Sum.inr 0) *
            phaseGrad M (sdsFieldStrength minkowskiMetric4 α β testGaugeA (Sum.inl 0) (Sum.inr 0)) 0
        else 0 := fun M N ↦ by
    rw [hf_grad N]
    by_cases hN : N = Sum.inr 0
    · subst hN; simp
    · have hN' : (Sum.inr (0 : Fin 4) : Sum (Fin 4) (Fin 4)) ≠ N := Ne.symm hN
      simp [hN, hN']
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Fintype.sum_sum_type]
  have hsds_inl : ∀ μ : Fin 4, sdsTheta minkowskiMetric4 α β 0 0 (Sum.inl μ) (Sum.inr 0) =
      if μ = 0 then -1 else 0 := fun μ ↦ by
    by_cases hμ : μ = 0 <;> simp [sdsTheta_inl_inr, minkowskiMetric4_apply, hμ]
  have hsds_inr : ∀ μ : Fin 4, sdsTheta minkowskiMetric4 α β 0 0 (Sum.inr μ) (Sum.inr 0) = 0 :=
    fun μ ↦ by simp [sdsTheta_inr_inr]
  simp_rw [hsds_inl, hsds_inr, zero_mul, Finset.sum_const_zero, add_zero]
  have hite : ∀ μ : Fin 4, (if μ = 0 then (-1 : ℝ) else 0) *
      phaseGrad (Sum.inl μ)
        (sdsFieldStrength minkowskiMetric4 α β testGaugeA (Sum.inl 0) (Sum.inr 0)) 0 =
      if μ = 0 then -phaseGrad (Sum.inl 0)
        (sdsFieldStrength minkowskiMetric4 α β testGaugeA (Sum.inl 0) (Sum.inr 0)) 0 else 0 :=
    fun μ ↦ by by_cases hμ : μ = 0 <;> simp [hμ]
  simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    testGaugeA_fieldStrength_grad_at_zero]
  norm_num

/-- Erratum 8 (Section 5, line 1087): under `\delta_f A_{\mathcal{K}} = \bar\partial_{\mathcal{K}}
f + \{A_{\mathcal{K}}, f\}`, the gauge variation `\delta_f \mathcal{F}_{\mathcal{M}\mathcal{N}}`
equals `\{\mathcal{F}_{\mathcal{M}\mathcal{N}}, f\} = 1`, refuting the printed bracket
`\{f, \mathcal{F}_{\mathcal{M}\mathcal{N}}\} = -1`. -/
theorem erratum_sec5_fieldStrength_covariant_sign :
    let f : PhaseSpace (Fin 4) → ℝ := phaseCoord (Sum.inr 0)
    let M : Sum (Fin 4) (Fin 4) := Sum.inl 0
    let N : Sum (Fin 4) (Fin 4) := Sum.inr 0
    let δF :=
      deformedPartial (vDepGamma minkowskiMetric4 (1 / 2) (1 / 3)) M
          (sdsGaugeTransform minkowskiMetric4 (1 / 2) (1 / 3) f testGaugeA N) 0 -
        deformedPartial (vDepGamma minkowskiMetric4 (1 / 2) (1 / 3)) N
          (sdsGaugeTransform minkowskiMetric4 (1 / 2) (1 / 3) f testGaugeA M) 0 +
        sdsPhaseBracket minkowskiMetric4 (1 / 2) (1 / 3)
          (sdsGaugeTransform minkowskiMetric4 (1 / 2) (1 / 3) f testGaugeA M) (testGaugeA N) 0 +
        sdsPhaseBracket minkowskiMetric4 (1 / 2) (1 / 3) (testGaugeA M)
          (sdsGaugeTransform minkowskiMetric4 (1 / 2) (1 / 3) f testGaugeA N) 0
    δF = sdsPhaseBracket minkowskiMetric4 (1 / 2) (1 / 3)
        (sdsFieldStrength minkowskiMetric4 (1 / 2) (1 / 3) testGaugeA M N) f 0 ∧
      δF ≠ sdsPhaseBracket minkowskiMetric4 (1 / 2) (1 / 3) f
        (sdsFieldStrength minkowskiMetric4 (1 / 2) (1 / 3) testGaugeA M N) 0 := by
  intro f M N δF
  have hdom0 : (0 : ℝ) < 1 + minkowskiNormSq minkowskiMetric4
      ((1 / 3 : ℝ) • (0 : PhaseSpace (Fin 4)).2 + (1 / 2 : ℝ) • (0 : PhaseSpace (Fin 4)).1) := by
    simp [minkowskiNormSq_def, minkowskiInner_def]
  have hcov := sdsFieldStrength_covariant isMinkowskiMetric_minkowskiMetric4
    (α := 1 / 2) (β := 1 / 3) (by norm_num) f testGaugeA M N hdom0
    ((contDiff_phaseCoord N).of_le le_top).contDiffAt
    ((contDiff_testGaugeA M).contDiffAt.of_le le_top)
    ((contDiff_testGaugeA N).contDiffAt.of_le le_top)
  have hval : sdsPhaseBracket minkowskiMetric4 (1 / 2) (1 / 3)
      (sdsFieldStrength minkowskiMetric4 (1 / 2) (1 / 3) testGaugeA M N) f 0 = 1 :=
    testGaugeA_fieldStrength_bracket_at_zero (1 / 2) (1 / 3)
  have hsym := sdsPhaseBracket_symm isMinkowskiMetric_minkowskiMetric4 (1 / 2) (1 / 3) f
    (sdsFieldStrength minkowskiMetric4 (1 / 2) (1 / 3) testGaugeA M N) 0
  refine ⟨hcov, ?_⟩
  dsimp only [δF]
  rw [hcov, hsym, hval]
  norm_num

end ErrataSec4To5

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses (`Fin 4`, `minkowskiMetric4`) -/

section JointNonVacuity

/-- Joint non-vacuity witness across all four elementary Snyder-de Sitter realizations (`zLin1`,
`zLin2`, `vDep`, `uDep`) and their canonical transformation correspondences on `Fin 4` with
`minkowskiMetric4`, `\alpha = 1/2`, `\beta = 1/3`, at `w = (e_0, e_1)`. -/
theorem nonvacuous_four_sds_realizations :
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 3
    let w : PhaseSpace (Fin 4) := wE0E1
    IsSnyderDeSitterBrackets minkowskiMetric4 α β (zLin1X minkowskiMetric4 β)
        (zLin1P minkowskiMetric4 α β) w ∧
      IsSnyderDeSitterBrackets minkowskiMetric4 α β (zLin2X minkowskiMetric4 α β)
        (zLin2P minkowskiMetric4 α) (canTrans1 minkowskiMetric4 α β w) ∧
      IsSnyderDeSitterBrackets minkowskiMetric4 α β (vDepX minkowskiMetric4 β)
        (vDepP minkowskiMetric4 α β) (canTrans2 minkowskiMetric4 β w) ∧
      IsSnyderDeSitterBrackets minkowskiMetric4 α β (uDepX minkowskiMetric4 α β)
        (uDepP minkowskiMetric4 α)
        (canTrans3 minkowskiMetric4 α β (canTrans2 minkowskiMetric4 β w)) ∧
      (∀ μ : Fin 4, uDepX minkowskiMetric4 α β μ
          (canTrans3 minkowskiMetric4 α β (canTrans2 minkowskiMetric4 β w)) =
        zLin1X minkowskiMetric4 β μ w) ∧
      (∀ μ : Fin 4, uDepP minkowskiMetric4 α μ
          (canTrans3 minkowskiMetric4 α β (canTrans2 minkowskiMetric4 β w)) =
        zLin1P minkowskiMetric4 α β μ w) := by
  intro α β w
  have hn1 : minkowskiNormSq minkowskiMetric4 w.1 = -1 := by
    simp [w, wE0E1, ptE0, minkowskiNormSq_def, minkowskiInner_def, minkowskiMetric4_apply,
      PiLp.single_apply]
  have hn2 : minkowskiNormSq minkowskiMetric4 w.2 = 1 := by
    simp [w, wE0E1, ptE1, minkowskiNormSq_def, minkowskiInner_def, minkowskiMetric4_apply,
      PiLp.single_apply]
  have hpos_z1 : 0 < 1 + β ^ 2 * minkowskiNormSq minkowskiMetric4 w.2 := by
    rw [hn2]; norm_num [β]
  have hpos_v : 0 < 1 - β ^ 2 * minkowskiNormSq minkowskiMetric4
      (canTrans2 minkowskiMetric4 β w).2 := by
    rw [one_sub_beta_sq_norm_canTrans2 minkowskiMetric4 β hpos_z1]; positivity
  have hpos_u : 0 < 1 - α ^ 2 * minkowskiNormSq minkowskiMetric4
      (canTrans3 minkowskiMetric4 α β (canTrans2 minkowskiMetric4 β w)).1 := by
    rw [one_sub_alpha_sq_norm_canTrans3 isMinkowskiMetric_minkowskiMetric4 (by norm_num [α]) β]
    exact hpos_v
  exact ⟨isSnyderDeSitterBrackets_zLin1 isMinkowskiMetric_minkowskiMetric4 (by norm_num [β]) w,
    isSnyderDeSitterBrackets_zLin2 isMinkowskiMetric_minkowskiMetric4 (by norm_num [α])
      (canTrans1 minkowskiMetric4 α β w),
    isSnyderDeSitterBrackets_vDep isMinkowskiMetric_minkowskiMetric4 (by norm_num [β]) _ hpos_v,
    isSnyderDeSitterBrackets_uDep isMinkowskiMetric_minkowskiMetric4 (by norm_num [α]) _ hpos_u,
    uDepX_canTrans3_canTrans2 isMinkowskiMetric_minkowskiMetric4 (by norm_num [α]) (by norm_num [β])
      hpos_z1,
    uDepP_canTrans3_canTrans2 isMinkowskiMetric_minkowskiMetric4 (by norm_num [α]) (by norm_num [β])
      hpos_z1⟩

/-- Joint 4D non-vacuity witness for flat Snyder Beltrami coordinates and straight-line free fall,
together with commutative de Sitter Beltrami coordinates and radial de Sitter Beltrami geodesics on
the 5D ambient hyperboloid `deSitterHyperboloid5 2`. -/
theorem nonvacuous_snyder_and_desitter_dynamics :
    IsSnyderBrackets minkowskiMetric4 (1 / 2) (snyderBeltramiX minkowskiMetric4 (1 / 2))
        (snyderBeltramiP minkowskiMetric4 (1 / 2)) wE0E1 ∧
      (0 < 1 + (1 / 2 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4 ptE1 ∧
        TauCeti.IsActionStationary ∞
          (fun _ ↦ snyderReducedLagrangian minkowskiMetric4 (1 / 2)
            (freeParticleHam minkowskiMetric4))
          (snyderStraightLine minkowskiMetric4 (1 / 2) ptE0 ptE1) 0 1) ∧
      IsDeSitterBrackets minkowskiMetric4 (1 / 2) (deSitterBeltramiX minkowskiMetric4 (1 / 2))
        (deSitterBeltramiP minkowskiMetric4 (1 / 2)) wE0E1 ∧
      ((∀ t ∈ Set.uIcc (0 : ℝ) 1,
          0 < 1 + (1 / 2 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4
            (deSitterRadialGeodesic (1 / 2) 1 t).1) ∧
        TauCeti.IsActionStationary ∞
          (fun _ ↦ deSitterReducedLagrangian minkowskiMetric4 (1 / 2)
            (deSitterFreeHam minkowskiMetric4 (1 / 2)))
          (deSitterRadialGeodesic (1 / 2) 1) 0 1 ∧
        (∀ τ ∈ Set.uIcc (0 : ℝ) 1,
          deSitterReconstructAmbientY (1 / 2) (deSitterRadialGeodesic (1 / 2) 1 τ).1 ∈
            deSitterHyperboloid5 (1 / (1 / 2)))) := by
  have hn0 : minkowskiNormSq minkowskiMetric4 ptE0 = -1 := by
    simp [ptE0, minkowskiNormSq_def, minkowskiInner_def, minkowskiMetric4_apply, PiLp.single_apply]
  have hn1 : minkowskiNormSq minkowskiMetric4 ptE1 = 1 := by
    simp [ptE1, minkowskiNormSq_def, minkowskiInner_def, minkowskiMetric4_apply, PiLp.single_apply]
  have hsn_dom : 0 < 1 - (1 / 2 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4 wE0E1.2 := by
    change 0 < 1 - (1 / 2 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4 ptE1
    rw [hn1]; norm_num
  have hds_dom : 0 < 1 - (1 / 2 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4 wE0E1.1 := by
    change 0 < 1 - (1 / 2 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4 ptE0
    rw [hn0]; norm_num
  have hp1 : 0 < 1 + (1 / 2 : ℝ) ^ 2 * minkowskiNormSq minkowskiMetric4 ptE1 := by
    rw [hn1]; norm_num
  have hcos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, Real.cos ((1 : ℝ) * (1 / 2 : ℝ) * t) ≠ 0 := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hlt1 : (0 : ℝ) ≤ 1 * (1 / 2 : ℝ) * t := by nlinarith [ht.1]
    have hlt2 : 1 * (1 / 2 : ℝ) * t < Real.pi / 2 := by nlinarith [ht.2, Real.two_le_pi]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt2⟩).ne'
  have hrd := isActionStationary_deSitterRadialGeodesic (α := 1 / 2) (c := 1) (a := 0) (b := 1)
    (by norm_num) hcos
  have hamb := deSitter_freeFall_ambient_geodesic (α := 1 / 2) (by norm_num)
    (by norm_num : (2 : WithTop ℕ∞) ≤ ∞) le_rfl hrd.1 hrd.2
  exact ⟨isSnyderBrackets_snyderBeltrami isMinkowskiMetric_minkowskiMetric4 (1 / 2) hsn_dom,
    ⟨hp1, isActionStationary_snyderStraightLine isMinkowskiMetric_minkowskiMetric4 (1 / 2)
      ptE0 ptE1 hp1 0 1⟩,
    isDeSitterBrackets_deSitterBeltrami isMinkowskiMetric_minkowskiMetric4 (1 / 2) hds_dom,
    hrd.1, hrd.2, hamb.1⟩

/-- Joint 4D non-vacuity witness for Section 4–5 Poisson gauge theory on `minkowskiMetric4`
(`\alpha = 1/2`, `\beta = 1/3`): nontrivial deformed Leibniz rule, nontrivial gauge transformation
algebra closure, nonzero field strength `\mathcal{F}_{M N} \ne 0`, and nontrivial covariant gauge
variation. -/
theorem nonvacuous_poisson_gauge_theory :
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 3
    let f : PhaseSpace (Fin 4) → ℝ := phaseCoord (Sum.inr 0)
    let g : PhaseSpace (Fin 4) → ℝ := phaseCoord (Sum.inl 0)
    let M : Sum (Fin 4) (Fin 4) := Sum.inl 0
    let N : Sum (Fin 4) (Fin 4) := Sum.inr 0
    let A := testGaugeA
    sdsFieldStrength minkowskiMetric4 α β A M N wE0E1 ≠ 0 ∧
      sdsGaugeTransform minkowskiMetric4 α β f A M 0 ≠ 0 ∧
      (sdsPhaseBracket minkowskiMetric4 α β (sdsGaugeTransform minkowskiMetric4 α β f A M) g 0 -
          sdsPhaseBracket minkowskiMetric4 α β (sdsGaugeTransform minkowskiMetric4 α β g A M) f 0 =
        sdsGaugeTransform minkowskiMetric4 α β
          (sdsPhaseBracket minkowskiMetric4 α β f g) A M 0) := by
  intro α β f g M N A
  have hdom0 : 0 < 1 + minkowskiNormSq minkowskiMetric4
      (β • (0 : PhaseSpace (Fin 4)).2 + α • (0 : PhaseSpace (Fin 4)).1) := by
    simp [minkowskiNormSq_def, minkowskiInner_def]
  have hcomm := sdsGaugeTransform_comm isMinkowskiMetric_minkowskiMetric4
    (α := α) (β := β) (by norm_num [β]) A M hdom0
    ((contDiff_phaseCoord (Sum.inr 0)).of_le le_top).contDiffAt
    ((contDiff_phaseCoord (Sum.inl 0)).of_le le_top).contDiffAt
    ((contDiff_testGaugeA M).contDiffAt.of_le le_top)
  have hA_inl : A M = fun _ ↦ (0 : ℝ) := funext fun Y ↦ by simp [A, M, testGaugeA]
  have hA_inr : A N = fun Y ↦ (1 / 2 : ℝ) * (coordY 0 Y) ^ 2 :=
    funext fun Y ↦ by simp [A, N, testGaugeA, coordY_apply]
  have hG_ne : sdsGaugeTransform minkowskiMetric4 α β f A M 0 ≠ 0 := by
    rw [sdsGaugeTransform_apply, deformedPartial_def, hA_inl,
      sdsPhaseBracket_const_left minkowskiMetric4 α β 0 f 0, add_zero]
    have hgrad_f : ∀ K : Sum (Fin 4) (Fin 4), phaseGrad K f (0 : PhaseSpace (Fin 4)) =
        if Sum.inr 0 = K then 1 else 0 := fun K ↦ phaseGrad_phaseCoord K (Sum.inr 0) 0
    have hsum : (∑ K : Sum (Fin 4) (Fin 4),
        vDepGamma minkowskiMetric4 α β 0 K M * phaseGrad K f 0) =
        vDepGamma minkowskiMetric4 α β 0 N M := by
      have ht : ∀ K : Sum (Fin 4) (Fin 4),
          vDepGamma minkowskiMetric4 α β 0 K M * phaseGrad K f 0 =
            if K = Sum.inr 0 then vDepGamma minkowskiMetric4 α β 0 N M else 0 := fun K ↦ by
        rw [hgrad_f K]
        by_cases hK : K = Sum.inr 0
        · subst hK; simp [N]
        · have hK' : (Sum.inr (0 : Fin 4) : Sum (Fin 4) (Fin 4)) ≠ K := Ne.symm hK
          simp [hK, hK']
      simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    simp only [M, N, vDepGamma_inr_inl, minkowskiNormSq_def, minkowskiInner_def,
      minkowskiMetric4_apply]
    norm_num [α, β]
  have hF_ne : sdsFieldStrength minkowskiMetric4 α β A M N wE0E1 ≠ 0 := by
    rw [sdsFieldStrength_apply, hA_inl, sdsPhaseBracket_const_left minkowskiMetric4 α β 0 (A N),
      add_zero]
    have hd_zero : deformedPartial (vDepGamma minkowskiMetric4 α β) N (fun _ ↦ (0 : ℝ)) wE0E1 = 0 :=
      deformedPartial_const _ N 0 wE0E1
    rw [hd_zero, sub_zero, deformedPartial_def, Fintype.sum_sum_type]
    have hgrad_inr : ∀ K : Sum (Fin 4) (Fin 4),
        phaseGrad K (A N) wE0E1 = if K = M then 1 else 0 := fun K ↦ by
      have hsq : A N = fun Z ↦ (1 / 2 : ℝ) * (coordY 0 Z * coordY 0 Z) := by
        funext Z; rw [hA_inr]; ring
      rw [hsq, phaseGrad_const_mul K (1 / 2) ((differentiableAt_coordY 0 wE0E1).fun_mul
          (differentiableAt_coordY 0 wE0E1)),
        phaseGrad_mul K (differentiableAt_coordY 0 wE0E1) (differentiableAt_coordY 0 wE0E1)]
      have hc1 : coordY 0 wE0E1 = 1 := by simp [wE0E1, ptE0, coordY_apply]
      rw [hc1, ← phaseCoord_eq_coordY_inl 0, phaseGrad_phaseCoord]
      cases K with
      | inl μ =>
        by_cases hμ : μ = 0
        · subst hμ; simp [M]; norm_num
        · have h0 : (0 : Fin 4) ≠ μ := Ne.symm hμ; simp [M, h0, hμ]
      | inr μ => simp [M]
    simp_rw [hgrad_inr]
    have h1 : (∑ x : Fin 4, vDepGamma minkowskiMetric4 α β wE0E1 (Sum.inl x) M *
          if (Sum.inl x : Sum (Fin 4) (Fin 4)) = M then 1 else 0) =
        vDepGamma minkowskiMetric4 α β wE0E1 M M := by
      have ht : ∀ x : Fin 4, (vDepGamma minkowskiMetric4 α β wE0E1 (Sum.inl x) M *
            if (Sum.inl x : Sum (Fin 4) (Fin 4)) = M then 1 else 0) =
          if x = 0 then vDepGamma minkowskiMetric4 α β wE0E1 M M else 0 := fun x ↦ by
        by_cases hx : x = 0
        · subst hx; simp [M]
        · simp [M, hx]
      simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : (∑ x : Fin 4, vDepGamma minkowskiMetric4 α β wE0E1 (Sum.inr x) M *
          if (Sum.inr x : Sum (Fin 4) (Fin 4)) = M then 1 else 0) = 0 := by
      simp [M]
    rw [h1, h2, add_zero]
    have hnorm : minkowskiNormSq minkowskiMetric4
        (α • wE0E1.1 + β • wE0E1.2) = -(5 / 36 : ℝ) := by
      simp [wE0E1, ptE0, ptE1, minkowskiNormSq_def, minkowskiInner_def, Fin.sum_univ_four,
        minkowskiMetric4_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      norm_num [α, β]
    have hR_pos : 0 < Real.sqrt (1 + minkowskiNormSq minkowskiMetric4
        (α • wE0E1.1 + β • wE0E1.2)) := by
      rw [hnorm]; exact Real.sqrt_pos.mpr (by norm_num)
    simp only [M, vDepGamma_inl_inl, minkowskiMetric4_apply]
    intro hdiv0
    rcases div_eq_zero_iff.mp hdiv0 with h0 | hR0
    · norm_num at h0
    · exact hR_pos.ne' hR0
  exact ⟨hF_ne, hG_ne, hcomm⟩

end JointNonVacuity

end Papers.arxiv_2509_09568
end
