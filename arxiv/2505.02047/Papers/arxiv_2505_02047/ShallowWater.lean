module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irene Gómez-Bueno, Manuel Jesús Castro
   Díaz, Carlos Parés, "High-order well-balanced methods for systems of balance laws: a
   control-based approach", arXiv:2505.02047, https://arxiv.org/abs/2505.02047, DOI:
   https://doi.org/10.1016/j.amc.2020.125820. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2505_02047.BalanceLaw
public import Papers.arxiv_2505_02047.ControlAdjoint
public import Papers.arxiv_2505_02047.LocalControl

import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Shallow Water Balance Law, Adjoint Newton Reduction, and Numerical Witnesses

Formalization of Section 5.4 (`lines 2074–2356` and `2601–2611` strictly before `\end{document}`
of `2019_wbcontrol.tex`) of I. Gómez-Bueno, M. J. Castro Díaz,
and C. Parés, *High-order well-balanced methods for systems of balance laws: a control-based
approach* (`arXiv:2505.02047`):

1. **Shallow water model, flow regimes, and non-resonant hyperbolicity** (`lines 2075–2102`):
   `swVelocity`, `swSoundSpeed`, `swFroude`, `swFlux`, `swSource`, flow-regime domains
   `swPosDomain`, `swOpenDomain`, `swSubcriticalDomain`, `swSupercriticalDomain`, openness
   `isOpen_swOpenDomain`, the exact Froude non-resonance equivalence `swFroude_ne_one_iff` (and
   `swFroude_ne_one_iff_cubic`), explicit flux Jacobian `swFluxJacobian` (`hasFDerivAt_swFlux`,
   `fderiv_swFlux`), exact eigenpairs `u ± c` with eigenvectors `(1, u ± c)`
   (`hasEigenvalue_fderiv_swFlux_iff`), and `swFlux_isNonResonantHyperbolicOn`.
2. **Stationary ODE field, Jacobian, and Bernoulli invariant** (`lines 2103–2150`):
   `swODEField` (`\eqref{Gsw}`), equivalence `swBalanceODEField_eq` with `balanceODEField`
   (`\eqref{u'=Gsw}`), $C^1$ regularity `contDiffOn_swODEField`, explicit ODE Jacobian
   `swODEFieldJacobian` (`\eqref{nablaGsw}`, `hasFDerivAt_swODEField`), and constancy of discharge
   `q` and Bernoulli head `swBernoulli` (`\eqref{incondimpl}`) along differentiable stationary
   solutions in `swPosDomain`.
3. **Adjoint reduction and `1 × 1` scalar Newton update** (`lines 2162–2266`, `\eqref{NewtonSW}`):
   for any $C^1$ globally Lipschitz field `G` (including smooth open-domain bump localizations
   of `swODEField` via `LocalControl.lean`) satisfying `G τ U 1 = 0`, exact conservation
   `controlFlow_sw_q` and `controlFunctional_sw_q`, explicit second adjoint variable
   `adjointVar_sw_one` (`(0, Δx - x)`), triangular structure `adjointMatrix_transpose_sw_row_one`
   and `adjointMatrix_sw_det`, decoupled scalar ODE `hasDerivAt_adjointVar_sw_zero_coord`,
   discharge invariance `newtonControlIterate_sw_invariant_q`, and the scalar Newton update
   `newtonControlStep_sw_zero` / `newtonControlIterate_sw_succ_zero`.
4. **Non-vacuous Test 4.1, Test 4.2, and localized shallow-water Newton witness**
   (`lines 2314–2330`, `2603–2607`):
   `test41Bed` with global continuity `continuous_test41Bed`, subcritical Test 4.1 initial datum
   `test41Init ∈ swSubcriticalDomain 9.81`, supercritical state `WithLp.toLp 2 ![1, 5]` in
   `swSupercriticalDomain 1`, smooth Test 4.2 bed `test42Bed` with stationary lake-at-rest
   solution `test42Init`, and `sw_test41_controlNewton_witness` instantiating all `1 × 1` adjoint
   and Newton reduction theorems on a smooth open-domain localization of `swODEField 9.81` around
   `test41Init`.

## Main declarations

- `Papers.arxiv_2505_02047.swVelocity`, `Papers.arxiv_2505_02047.swSoundSpeed`,
  `Papers.arxiv_2505_02047.swFroude`, `Papers.arxiv_2505_02047.swFlux`,
  `Papers.arxiv_2505_02047.swSource`, `Papers.arxiv_2505_02047.swPosDomain`,
  `Papers.arxiv_2505_02047.swOpenDomain`,
  `Papers.arxiv_2505_02047.swSubcriticalDomain`,
  `Papers.arxiv_2505_02047.swSupercriticalDomain`,
  `Papers.arxiv_2505_02047.isOpen_swOpenDomain`,
  `Papers.arxiv_2505_02047.swFroude_ne_one_iff`,
  `Papers.arxiv_2505_02047.swFroude_ne_one_iff_cubic`,
  `Papers.arxiv_2505_02047.swFluxJacobian`,
  `Papers.arxiv_2505_02047.hasFDerivAt_swFlux`,
  `Papers.arxiv_2505_02047.fderiv_swFlux`,
  `Papers.arxiv_2505_02047.hasEigenvector_fderiv_swFlux_sub`,
  `Papers.arxiv_2505_02047.hasEigenvector_fderiv_swFlux_add`,
  `Papers.arxiv_2505_02047.hasEigenvalue_fderiv_swFlux_iff`,
  `Papers.arxiv_2505_02047.swFlux_isNonResonantHyperbolicOn`.
- `Papers.arxiv_2505_02047.swODEField`,
  `Papers.arxiv_2505_02047.contDiffOn_swODEField`,
  `Papers.arxiv_2505_02047.swBalanceODEField_eq`,
  `Papers.arxiv_2505_02047.isBalanceStationaryOn_sw_iff_ode`,
  `Papers.arxiv_2505_02047.swODEFieldJacobian`,
  `Papers.arxiv_2505_02047.hasFDerivAt_swODEField`,
  `Papers.arxiv_2505_02047.fderiv_swODEField`,
  `Papers.arxiv_2505_02047.swBernoulli`,
  `Papers.arxiv_2505_02047.hasDerivWithinAt_sw_discharge_of_isBalanceStationaryOn`,
  `Papers.arxiv_2505_02047.hasDerivWithinAt_swBernoulli_of_isBalanceStationaryOn`.
- `Papers.arxiv_2505_02047.controlFlow_sw_q`,
  `Papers.arxiv_2505_02047.controlFunctional_sw_q`,
  `Papers.arxiv_2505_02047.adjointVar_sw_one`,
  `Papers.arxiv_2505_02047.hasDerivAt_adjointVar_sw_zero_coord`,
  `Papers.arxiv_2505_02047.adjointMatrix_transpose_sw_row_one`,
  `Papers.arxiv_2505_02047.adjointMatrix_sw_det`,
  `Papers.arxiv_2505_02047.newtonControlStep_sw_one`,
  `Papers.arxiv_2505_02047.newtonControlStep_sw_zero`,
  `Papers.arxiv_2505_02047.newtonControlIterate_sw_invariant_q`,
  `Papers.arxiv_2505_02047.newtonControlIterate_sw_succ_zero`.
- `Papers.arxiv_2505_02047.test41Bed`,
  `Papers.arxiv_2505_02047.continuous_test41Bed`,
  `Papers.arxiv_2505_02047.test41Init`,
  `Papers.arxiv_2505_02047.test41Init_mem_swSubcriticalDomain`,
  `Papers.arxiv_2505_02047.swSupercriticalWitness_mem`,
  `Papers.arxiv_2505_02047.test42Bed`,
  `Papers.arxiv_2505_02047.test42Init`,
  `Papers.arxiv_2505_02047.test42Init_mem_swSubcriticalDomain`,
  `Papers.arxiv_2505_02047.test42Init_isBalanceStationary`,
  `Papers.arxiv_2505_02047.sw_test41_controlNewton_witness`.

## Source correspondence

- `2019_wbcontrol.tex`, Section 5.4 (`lines 2074–2356`,
  `2601–2611`):
  - Shallow water system, velocity, sound speed, Froude number, and hyperbolicity
    (`lines 2075–2102`): `swVelocity`, `swSoundSpeed`, `swFroude`, `swFlux`, `swSource`,
    `swPosDomain`, `swOpenDomain`, `isOpen_swOpenDomain`, `swSubcriticalDomain`,
    `swSupercriticalDomain`, `swFluxJacobian`, `hasEigenvalue_fderiv_swFlux_iff`,
    `swFlux_isNonResonantHyperbolicOn`.
  - `\label{u'=Gsw}`, `\label{Gsw}`, `\label{nablaGsw}`, `\label{incondimpl}`
    (`lines 2103–2150`): `swODEField`, `contDiffOn_swODEField`, `swBalanceODEField_eq`,
    `swODEFieldJacobian`, `hasFDerivAt_swODEField`, `swBernoulli`,
    `hasDerivWithinAt_sw_discharge_of_isBalanceStationaryOn`,
    `hasDerivWithinAt_swBernoulli_of_isBalanceStationaryOn`.
  - Adjoint reduction and scalar Newton algorithm `\label{NewtonSW}` (`lines 2162–2266`):
    `controlFlow_sw_q`, `controlFunctional_sw_q`, `adjointVar_sw_one`,
    `hasDerivAt_adjointVar_sw_zero_coord`, `adjointMatrix_transpose_sw_row_one`,
    `adjointMatrix_sw_det`, `newtonControlStep_sw_zero`, `newtonControlIterate_sw_invariant_q`,
    `newtonControlIterate_sw_succ_zero`, `sw_test41_controlNewton_witness`.
  - Test 4.1 (`lines 2314–2330`) and Test 4.2 (`lines 2603–2607`):
    `test41Bed`, `continuous_test41Bed`, `test41Init`, `test41Init_mem_swSubcriticalDomain`,
    `test42Bed`, `test42Init`, `test42Init_mem_swSubcriticalDomain`,
    `test42Init_isBalanceStationary`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff Matrix InnerProductSpace

namespace Papers.arxiv_2505_02047

/-! ### 1. Shallow Water Model, Domains, and Non-Resonant Hyperbolicity -/

section ShallowWaterModel

/-- Depth-averaged velocity $u = q / h$ for a shallow water state `U = (h, q)`. -/
noncomputable def swVelocity (U : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  U 1 / U 0

theorem swVelocity_def (U : EuclideanSpace ℝ (Fin 2)) :
    swVelocity U = U 1 / U 0 := rfl

@[simp, grind =]
theorem swVelocity_apply (U : EuclideanSpace ℝ (Fin 2)) :
    swVelocity U = U 1 / U 0 := rfl

/-- Shallow water wave celerity (sound speed) $c = \sqrt{g h}$. -/
noncomputable def swSoundSpeed (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (g * U 0)

theorem swSoundSpeed_def (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swSoundSpeed g U = Real.sqrt (g * U 0) := rfl

@[simp, grind =]
theorem swSoundSpeed_apply (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swSoundSpeed g U = Real.sqrt (g * U 0) := rfl

/-- Positivity of the wave celerity `swSoundSpeed g U` when `0 < g` and `0 < U 0`. -/
theorem swSoundSpeed_pos {g : ℝ} (hg : 0 < g) {U : EuclideanSpace ℝ (Fin 2)} (hU : 0 < U 0) :
    0 < swSoundSpeed g U :=
  Real.sqrt_pos.mpr (mul_pos hg hU)

/-- Squared wave celerity identity `(swSoundSpeed g U) ^ 2 = g * U 0` for `0 ≤ g * U 0`. -/
theorem swSoundSpeed_sq {g : ℝ} {U : EuclideanSpace ℝ (Fin 2)} (hgh : 0 ≤ g * U 0) :
    (swSoundSpeed g U) ^ 2 = g * U 0 :=
  Real.sq_sqrt hgh

/-- Froude number $Fr(U) = |u| / c$ of a shallow water state `U = (h, q)`. -/
noncomputable def swFroude (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |swVelocity U| / swSoundSpeed g U

theorem swFroude_def (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swFroude g U = |swVelocity U| / swSoundSpeed g U := rfl

@[simp, grind =]
theorem swFroude_apply (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swFroude g U = |swVelocity U| / swSoundSpeed g U := rfl

/-- Shallow water physical flux $f(h, q) = (q,\, q^2 / h + \frac{g}{2} h^2)^T$. -/
noncomputable def swFlux (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![U 1, (U 1) ^ 2 / U 0 + (g / 2) * (U 0) ^ 2]

theorem swFlux_def (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swFlux g U = WithLp.toLp 2 ![U 1, (U 1) ^ 2 / U 0 + (g / 2) * (U 0) ^ 2] := rfl

@[simp, grind =]
theorem swFlux_apply_zero (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swFlux g U 0 = U 1 := rfl

@[simp, grind =]
theorem swFlux_apply_one (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swFlux g U 1 = (U 1) ^ 2 / U 0 + (g / 2) * (U 0) ^ 2 := rfl

/-- Shallow water geometric source $S(h, q) = (0, g h)^T$. -/
noncomputable def swSource (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, g * U 0]

theorem swSource_def (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swSource g U = WithLp.toLp 2 ![0, g * U 0] := rfl

@[simp, grind =]
theorem swSource_apply_zero (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swSource g U 0 = 0 := rfl

@[simp, grind =]
theorem swSource_apply_one (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swSource g U 1 = g * U 0 := rfl

/-- Physical shallow water state domain `{U | 0 < U 0}` of positive water thickness. -/
def swPosDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {U | 0 < U 0}

theorem swPosDomain_def :
    swPosDomain = {U : EuclideanSpace ℝ (Fin 2) | 0 < U 0} := rfl

@[simp, grind =]
theorem mem_swPosDomain_iff (U : EuclideanSpace ℝ (Fin 2)) :
    U ∈ swPosDomain ↔ 0 < U 0 := Iff.rfl

/-- Non-resonant shallow water domain `{U | 0 < U 0 ∧ swFroude g U ≠ 1}`. -/
def swOpenDomain (g : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {U | 0 < U 0 ∧ swFroude g U ≠ 1}

theorem swOpenDomain_def (g : ℝ) :
    swOpenDomain g = {U : EuclideanSpace ℝ (Fin 2) | 0 < U 0 ∧ swFroude g U ≠ 1} := rfl

@[simp, grind =]
theorem mem_swOpenDomain_iff (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    U ∈ swOpenDomain g ↔ 0 < U 0 ∧ swFroude g U ≠ 1 := Iff.rfl

/-- Subcritical shallow water regime `{U | 0 < U 0 ∧ swFroude g U < 1}`. -/
def swSubcriticalDomain (g : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {U | 0 < U 0 ∧ swFroude g U < 1}

theorem swSubcriticalDomain_def (g : ℝ) :
    swSubcriticalDomain g = {U : EuclideanSpace ℝ (Fin 2) | 0 < U 0 ∧ swFroude g U < 1} := rfl

@[simp, grind =]
theorem mem_swSubcriticalDomain_iff (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    U ∈ swSubcriticalDomain g ↔ 0 < U 0 ∧ swFroude g U < 1 := Iff.rfl

/-- Supercritical shallow water regime `{U | 0 < U 0 ∧ 1 < swFroude g U}`. -/
def swSupercriticalDomain (g : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {U | 0 < U 0 ∧ 1 < swFroude g U}

theorem swSupercriticalDomain_def (g : ℝ) :
    swSupercriticalDomain g = {U : EuclideanSpace ℝ (Fin 2) | 0 < U 0 ∧ 1 < swFroude g U} := rfl

@[simp, grind =]
theorem mem_swSupercriticalDomain_iff (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    U ∈ swSupercriticalDomain g ↔ 0 < U 0 ∧ 1 < swFroude g U := Iff.rfl

/-- `swOpenDomain g` is contained in `swPosDomain`. -/
theorem swOpenDomain_subset_swPosDomain (g : ℝ) : swOpenDomain g ⊆ swPosDomain :=
  fun _ hU ↦ hU.1

/-- Every subcritical state lies in `swOpenDomain g`. -/
theorem swSubcriticalDomain_subset_swOpenDomain (g : ℝ) :
    swSubcriticalDomain g ⊆ swOpenDomain g :=
  fun _ hU ↦ ⟨hU.1, ne_of_lt hU.2⟩

/-- Every supercritical state lies in `swOpenDomain g`. -/
theorem swSupercriticalDomain_subset_swOpenDomain (g : ℝ) :
    swSupercriticalDomain g ⊆ swOpenDomain g :=
  fun _ hU ↦ ⟨hU.1, ne_of_gt hU.2⟩

/-- Subcritical Froude condition `swFroude g U < 1` is equivalent to `(swVelocity U) ^ 2 < g * U 0`
when `0 < g` and `0 < U 0`. -/
theorem swFroude_lt_one_iff {g : ℝ} (hg : 0 < g) {U : EuclideanSpace ℝ (Fin 2)} (hU : 0 < U 0) :
    swFroude g U < 1 ↔ (swVelocity U) ^ 2 < g * U 0 := by
  have hc : 0 < swSoundSpeed g U := swSoundSpeed_pos hg hU
  have hsq : (swSoundSpeed g U) ^ 2 = g * U 0 := swSoundSpeed_sq (mul_pos hg hU).le
  rw [swFroude_apply, div_lt_one hc]
  constructor
  · intro hlt
    have hsq_lt : |swVelocity U| ^ 2 < (swSoundSpeed g U) ^ 2 :=
      pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
    simpa only [sq_abs, hsq] using hsq_lt
  · intro hlt
    rw [← hsq, ← sq_abs (swVelocity U)] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 hc.le hlt

/-- Supercritical Froude condition `1 < swFroude g U` is equivalent to
`g * U 0 < (swVelocity U) ^ 2` when `0 < g` and `0 < U 0`. -/
theorem one_lt_swFroude_iff {g : ℝ} (hg : 0 < g) {U : EuclideanSpace ℝ (Fin 2)} (hU : 0 < U 0) :
    1 < swFroude g U ↔ g * U 0 < (swVelocity U) ^ 2 := by
  have hc : 0 < swSoundSpeed g U := swSoundSpeed_pos hg hU
  have hsq : (swSoundSpeed g U) ^ 2 = g * U 0 := swSoundSpeed_sq (mul_pos hg hU).le
  rw [swFroude_apply, one_lt_div hc]
  constructor
  · intro hlt
    have hsq_lt : (swSoundSpeed g U) ^ 2 < |swVelocity U| ^ 2 :=
      pow_lt_pow_left₀ hlt hc.le two_ne_zero
    simpa only [sq_abs, hsq] using hsq_lt
  · intro hlt
    rw [← hsq, ← sq_abs (swVelocity U)] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) hlt

/-- Algebraic relation between `-(swVelocity U) ^ 2 + g * U 0` and `-(U 1) ^ 2 + g * (U 0) ^ 3`. -/
theorem neg_sq_swVelocity_add_eq (g : ℝ) {U : EuclideanSpace ℝ (Fin 2)} (hU : U 0 ≠ 0) :
    -(swVelocity U) ^ 2 + g * U 0 = (-(U 1) ^ 2 + g * (U 0) ^ 3) / (U 0) ^ 2 := by
  rw [swVelocity_apply]
  field_simp [hU]

/-- Non-critical Froude equivalence: when `0 < g` and `0 < U 0`, `swFroude g U ≠ 1` holds iff
`-(swVelocity U) ^ 2 + g * U 0 ≠ 0`. -/
theorem swFroude_ne_one_iff {g : ℝ} (hg : 0 < g) {U : EuclideanSpace ℝ (Fin 2)} (hU : 0 < U 0) :
    swFroude g U ≠ 1 ↔ -(swVelocity U) ^ 2 + g * U 0 ≠ 0 := by
  have hlt := swFroude_lt_one_iff hg hU
  have hgt := one_lt_swFroude_iff hg hU
  constructor
  · intro hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hsq := hlt.mp h
      linarith
    · have hsq := hgt.mp h
      linarith
  · intro hne heq
    have hle1 : swFroude g U ≤ 1 := heq.le
    have hge1 : 1 ≤ swFroude g U := heq.ge
    have h1 : ¬ (swVelocity U) ^ 2 < g * U 0 := mt hlt.mpr (not_lt.mpr hge1)
    have h2 : ¬ g * U 0 < (swVelocity U) ^ 2 := mt hgt.mpr (not_lt.mpr hle1)
    have h3 : (swVelocity U) ^ 2 = g * U 0 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    apply hne
    linarith

/-- Polynomial form of `swFroude_ne_one_iff`: when `0 < g` and `0 < U 0`, `swFroude g U ≠ 1`
holds iff `-(U 1) ^ 2 + g * (U 0) ^ 3 ≠ 0`. -/
theorem swFroude_ne_one_iff_cubic {g : ℝ} (hg : 0 < g) {U : EuclideanSpace ℝ (Fin 2)}
    (hU : 0 < U 0) :
    swFroude g U ≠ 1 ↔ -(U 1) ^ 2 + g * (U 0) ^ 3 ≠ 0 := by
  rw [swFroude_ne_one_iff hg hU, neg_sq_swVelocity_add_eq g hU.ne']
  have hpow : (U 0) ^ 2 ≠ 0 := pow_ne_zero 2 hU.ne'
  simp [div_eq_zero_iff, hpow]

/-- Exact non-resonant shallow water domain `swOpenDomain g` is open in `ℝ²` whenever `0 < g`. -/
theorem isOpen_swOpenDomain {g : ℝ} (hg : 0 < g) : IsOpen (swOpenDomain g) := by
  have heq : swOpenDomain g =
      swPosDomain ∩
        ((fun U : EuclideanSpace ℝ (Fin 2) ↦ -(U 1 / U 0) ^ 2 + g * U 0) ⁻¹' {(0 : ℝ)}ᶜ) := by
    ext U
    simp only [mem_swOpenDomain_iff, mem_inter_iff, mem_swPosDomain_iff, mem_preimage,
      mem_compl_iff, mem_singleton_iff]
    exact and_congr_right fun hpos ↦ swFroude_ne_one_iff hg hpos
  rw [heq]
  have hpos_open : IsOpen swPosDomain :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.isOpen_preimage _ isOpen_Ioi
  have hcont : ContinuousOn
      (fun U : EuclideanSpace ℝ (Fin 2) ↦ -(U 1 / U 0) ^ 2 + g * U 0) swPosDomain :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousOn.div
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn
      fun U hU ↦ ((mem_swPosDomain_iff U).mp hU).ne').pow 2).neg).add
      (continuousOn_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn)
  exact hcont.isOpen_inter_preimage hpos_open isClosed_singleton.isOpen_compl

/-- Exact Jacobian matrix $D_f(U)$ of the shallow water flux `swFlux g` at `U = (h, q)`:
first row `(0, 1)`, second row `(-(u^2) + g * h, 2 * u)` where `u = swVelocity U`. -/
noncomputable def swFluxJacobian (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -(swVelocity U) ^ 2 + g * U 0
    | 1, 1 => 2 * swVelocity U

theorem swFluxJacobian_def (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swFluxJacobian g U = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => -(swVelocity U) ^ 2 + g * U 0
      | 1, 1 => 2 * swVelocity U := rfl

@[simp, grind =]
theorem swFluxJacobian_zero_zero (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swFluxJacobian g U 0 0 = 0 := rfl

@[simp, grind =]
theorem swFluxJacobian_zero_one (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swFluxJacobian g U 0 1 = 1 := rfl

@[simp, grind =]
theorem swFluxJacobian_one_zero (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swFluxJacobian g U 1 0 = -(swVelocity U) ^ 2 + g * U 0 := rfl

@[simp, grind =]
theorem swFluxJacobian_one_one (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swFluxJacobian g U 1 1 = 2 * swVelocity U := rfl

private lemma hasFDerivAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {a' b' : E →L[ℝ] ℝ} {U : E}
    (ha : HasFDerivAt a a' U) (hb : HasFDerivAt b b' U) (hb0 : b U ≠ 0) :
    HasFDerivAt (fun V ↦ a V / b V)
      ((b U ^ 2)⁻¹ • (b U • a' - a U • b')) U := by
  have hinv : HasFDerivAt (fun V ↦ (b V)⁻¹)
      ((-(b U ^ 2)⁻¹) • b') U := by
    have hc := (hasFDerivAt_inv hb0).comp U hb
    refine hc.congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  have hmul := ha.fun_mul hinv
  have hfun : (fun V ↦ a V / b V) = fun V ↦ a V * (b V)⁻¹ := funext fun V ↦ div_eq_mul_inv _ _
  rw [hfun]
  refine hmul.congr_fderiv ?_
  ext v
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply,
    smul_eq_mul]
  field_simp [hb0]
  ring

/-- Fréchet derivative of `swFlux g` at any state `U` with `U 0 ≠ 0`. -/
theorem hasFDerivAt_swFlux {g : ℝ} {U : EuclideanSpace ℝ (Fin 2)} (hU : U 0 ≠ 0) :
    HasFDerivAt (swFlux g)
      (Matrix.toEuclideanLin (swFluxJacobian g U)).toContinuousLinearMap U := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  rw [Fin.forall_fin_two]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 0) p0 U :=
    PiLp.hasFDerivAt_apply 2 U 0
  have hp1 : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 1) p1 U :=
    PiLp.hasFDerivAt_apply 2 U 1
  constructor
  · rw [hasFDerivWithinAt_univ]
    have hcomp0 : (fun V : EuclideanSpace ℝ (Fin 2) ↦ swFlux g V 0) = fun V ↦ V 1 := rfl
    rw [hcomp0]
    refine hp1.congr_fderiv ?_
    ext v
    change p1 v = (swFluxJacobian g U *ᵥ v.ofLp) 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p1]
  · rw [hasFDerivWithinAt_univ]
    have hq2 : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 2) ↦ (V 1) ^ 2) ((2 * U 1) • p1) U := by
      simpa [sq, two_mul, add_smul] using hp1.fun_mul hp1
    have hdiv := hasFDerivAt_fun_div hq2 hp0 hU
    have hh2 : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 2) ↦ (g / 2) * (V 0) ^ 2)
        ((g / 2) • ((2 * U 0) • p0)) U := by
      simpa [sq, two_mul, add_smul] using (hp0.fun_mul hp0).const_mul (g / 2)
    have hcomp1 : (fun V : EuclideanSpace ℝ (Fin 2) ↦ swFlux g V 1) =
        fun V ↦ (V 1) ^ 2 / V 0 + (g / 2) * (V 0) ^ 2 := rfl
    rw [hcomp1]
    refine (hdiv.fun_add hh2).congr_fderiv ?_
    ext v
    change ((U 0 ^ 2)⁻¹ * (U 0 * (2 * U 1 * v 1) - (U 1) ^ 2 * v 0) +
        (g / 2) * (2 * U 0 * v 0)) = (swFluxJacobian g U *ᵥ v.ofLp) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, swFluxJacobian_one_zero,
      swFluxJacobian_one_one, swVelocity_apply]
    field_simp [hU]
    ring

/-- Explicit formula for `fderiv ℝ (swFlux g) U` when `U 0 ≠ 0`. -/
theorem fderiv_swFlux {g : ℝ} {U : EuclideanSpace ℝ (Fin 2)} (hU : U 0 ≠ 0) :
    fderiv ℝ (swFlux g) U = (Matrix.toEuclideanLin (swFluxJacobian g U)).toContinuousLinearMap :=
  (hasFDerivAt_swFlux hU).fderiv

private lemma swFluxJacobian_eigenvec_eq {g : ℝ} {U : EuclideanSpace ℝ (Fin 2)}
    (s : ℝ) (hs : s ^ 2 = g * U 0) :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, swVelocity U + s]
    v ≠ 0 ∧
      (Matrix.toEuclideanLin (swFluxJacobian g U)).toContinuousLinearMap v =
        (swVelocity U + s) • v := by
  intro v
  refine ⟨?_, ?_⟩
  · intro hv
    have h0 : v 0 = 0 := by simp [hv]
    simp [v] at h0
  · refine PiLp.ext fun i ↦ ?_
    revert i
    rw [Fin.forall_fin_two]
    constructor
    · change (swFluxJacobian g U *ᵥ v.ofLp) 0 = (swVelocity U + s) * v 0
      simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · change (swFluxJacobian g U *ᵥ v.ofLp) 1 = (swVelocity U + s) * v 1
      simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, swFluxJacobian_one_zero,
        swFluxJacobian_one_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -hs

/-- Explicit left-characteristic eigenvector `(1, u - c)` with eigenvalue `u - c` for
`fderiv ℝ (swFlux g) U` (`lines 2088–2089`, corrected from `u - √c` to `u - c`). -/
theorem hasEigenvector_fderiv_swFlux_sub {g : ℝ} (hg : 0 < g) {U : EuclideanSpace ℝ (Fin 2)}
    (hU : U ∈ swPosDomain) :
    Module.End.HasEigenvector (fderiv ℝ (swFlux g) U).toLinearMap
      (swVelocity U - swSoundSpeed g U)
      (WithLp.toLp 2 ![1, swVelocity U - swSoundSpeed g U]) := by
  have hgh : 0 ≤ g * U 0 := (mul_pos hg hU).le
  have hsq : (-swSoundSpeed g U) ^ 2 = g * U 0 := by
    rw [neg_sq]
    exact swSoundSpeed_sq hgh
  have heig := swFluxJacobian_eigenvec_eq (-swSoundSpeed g U) hsq
  rw [← sub_eq_add_neg] at heig
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, heig.1⟩
  change (fderiv ℝ (swFlux g) U) _ = _
  rw [fderiv_swFlux hU.ne']
  exact heig.2

/-- Explicit right-characteristic eigenvector `(1, u + c)` with eigenvalue `u + c` for
`fderiv ℝ (swFlux g) U` (`lines 2088–2089`, corrected from `u + √c` to `u + c`). -/
theorem hasEigenvector_fderiv_swFlux_add {g : ℝ} (hg : 0 < g) {U : EuclideanSpace ℝ (Fin 2)}
    (hU : U ∈ swPosDomain) :
    Module.End.HasEigenvector (fderiv ℝ (swFlux g) U).toLinearMap
      (swVelocity U + swSoundSpeed g U)
      (WithLp.toLp 2 ![1, swVelocity U + swSoundSpeed g U]) := by
  have hgh : 0 ≤ g * U 0 := (mul_pos hg hU).le
  have hsq : (swSoundSpeed g U) ^ 2 = g * U 0 := swSoundSpeed_sq hgh
  have heig := swFluxJacobian_eigenvec_eq (swSoundSpeed g U) hsq
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, heig.1⟩
  change (fderiv ℝ (swFlux g) U) _ = _
  rw [fderiv_swFlux hU.ne']
  exact heig.2

/-- Exact eigenvalue characterization of `fderiv ℝ (swFlux g) U`: for `0 < g` and `U ∈ swPosDomain`,
the eigenvalues are precisely `swVelocity U - swSoundSpeed g U` and
`swVelocity U + swSoundSpeed g U`. -/
theorem hasEigenvalue_fderiv_swFlux_iff {g : ℝ} (hg : 0 < g) {U : EuclideanSpace ℝ (Fin 2)}
    (hU : U ∈ swPosDomain) (μ : ℝ) :
    Module.End.HasEigenvalue (fderiv ℝ (swFlux g) U).toLinearMap μ ↔
      μ = swVelocity U - swSoundSpeed g U ∨ μ = swVelocity U + swSoundSpeed g U := by
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv_eq : (fderiv ℝ (swFlux g) U) v = μ • v := hv.apply_eq_smul
    rw [fderiv_swFlux hU.ne'] at hv_eq
    have hv0_eq : v 1 = μ * v 0 := by
      have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hv_eq
      change (swFluxJacobian g U *ᵥ v.ofLp) 0 = μ * v 0 at hcoord
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hcoord
    have hv1_eq : (-(swVelocity U) ^ 2 + g * U 0) * v 0 + 2 * swVelocity U * v 1 = μ * v 1 := by
      have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hv_eq
      change (swFluxJacobian g U *ᵥ v.ofLp) 1 = μ * v 1 at hcoord
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hcoord
    have hv0_ne : v 0 ≠ 0 := by
      intro hz
      apply hv.2
      refine PiLp.ext fun k ↦ ?_
      revert k
      rw [Fin.forall_fin_two]
      exact ⟨hz, by simp [hv0_eq, hz]⟩
    have hpoly : ((μ - swVelocity U) ^ 2 - (swSoundSpeed g U) ^ 2) * v 0 = 0 := by
      rw [swSoundSpeed_sq (mul_pos hg hU).le]
      rw [hv0_eq] at hv1_eq
      linear_combination -hv1_eq
    have hsq_eq : (μ - swVelocity U) ^ 2 = (swSoundSpeed g U) ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_right hv0_ne)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · right; linarith
    · left; linarith
  · rintro (rfl | rfl)
    · exact Module.End.hasEigenvalue_of_hasEigenvector (hasEigenvector_fderiv_swFlux_sub hg hU)
    · exact Module.End.hasEigenvalue_of_hasEigenvector (hasEigenvector_fderiv_swFlux_add hg hU)

/-- Non-resonant strict hyperbolicity of `swFlux g` on `swOpenDomain g` whenever `0 < g`. -/
theorem swFlux_isNonResonantHyperbolicOn {g : ℝ} (hg : 0 < g) :
    IsNonResonantHyperbolicOn (swFlux g) (swOpenDomain g) := by
  rw [isNonResonantHyperbolicOn_iff]
  intro U hU
  have hpos : U ∈ swPosDomain := swOpenDomain_subset_swPosDomain g hU
  have hc : 0 < swSoundSpeed g U := swSoundSpeed_pos hg hpos
  have hsq : (swSoundSpeed g U) ^ 2 = g * U 0 := swSoundSpeed_sq (mul_pos hg hpos).le
  have hden : -(swVelocity U) ^ 2 + g * U 0 ≠ 0 := (swFroude_ne_one_iff hg hpos).mp hU.2
  let μ : Fin 2 → ℝ := fun i ↦
    if i = 0 then swVelocity U - swSoundSpeed g U else swVelocity U + swSoundSpeed g U
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ WithLp.toLp 2 ![1, μ i]
  refine ⟨μ, v, ?_, ?_, ?_⟩
  · intro i j hij
    revert i j hij
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
    · exact ⟨fun _ ↦ rfl, fun h ↦ by simp only [μ, ↓reduceIte, one_ne_zero] at h; linarith⟩
    · exact ⟨fun h ↦ by simp only [μ, one_ne_zero, ↓reduceIte] at h; linarith, fun _ ↦ rfl⟩
  · intro i
    have hprod : (swVelocity U - swSoundSpeed g U) * (swVelocity U + swSoundSpeed g U) ≠ 0 := by
      have hid : (swVelocity U - swSoundSpeed g U) * (swVelocity U + swSoundSpeed g U) =
          -(-(swVelocity U) ^ 2 + g * U 0) := by
        rw [← hsq]
        ring
      rw [hid]
      exact neg_ne_zero.mpr hden
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨(mul_ne_zero_iff.mp hprod).1, (mul_ne_zero_iff.mp hprod).2⟩
  · intro i
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨⟨(hasEigenvector_fderiv_swFlux_sub hg hpos).2,
        (hasEigenvector_fderiv_swFlux_sub hg hpos).apply_eq_smul⟩,
      ⟨(hasEigenvector_fderiv_swFlux_add hg hpos).2,
        (hasEigenvector_fderiv_swFlux_add hg hpos).apply_eq_smul⟩⟩

/-- Strict hyperbolicity of `swFlux g` on `swOpenDomain g` whenever `0 < g`. -/
theorem swFlux_isStrictlyHyperbolicOn {g : ℝ} (hg : 0 < g) :
    IsStrictlyHyperbolicOn (swFlux g) (swOpenDomain g) :=
  (swFlux_isNonResonantHyperbolicOn hg).isStrictlyHyperbolicOn

end ShallowWaterModel

/-! ### 2. Stationary Shallow Water ODE Field, Jacobian, and Bernoulli Invariant -/

section StationaryAndBernoulli

/-- Explicit stationary shallow water ODE field
$G(U, x) = (g h H'(x) / (-u^2 + g h),\, 0)^T$. -/
noncomputable def swODEField (g : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (U : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![g * U 0 * H' x / (-(swVelocity U) ^ 2 + g * U 0), 0]

theorem swODEField_def (g : ℝ) (H' : ℝ → ℝ) (x : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swODEField g H' x U =
      WithLp.toLp 2 ![g * U 0 * H' x / (-(swVelocity U) ^ 2 + g * U 0), 0] := rfl

@[simp, grind =]
theorem swODEField_apply_zero (g : ℝ) (H' : ℝ → ℝ) (x : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swODEField g H' x U 0 = g * U 0 * H' x / (-(swVelocity U) ^ 2 + g * U 0) := rfl

@[simp, grind =]
theorem swODEField_apply_one (g : ℝ) (H' : ℝ → ℝ) (x : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swODEField g H' x U 1 = 0 := rfl

/-- Equivalent polynomial form of the first component of `swODEField` when `U 0 ≠ 0`. -/
theorem swODEField_zero_eq_cubic (g : ℝ) (H' : ℝ → ℝ) (x : ℝ) {U : EuclideanSpace ℝ (Fin 2)}
    (hU : U 0 ≠ 0) :
    swODEField g H' x U 0 = g * (U 0) ^ 3 * H' x / (-(U 1) ^ 2 + g * (U 0) ^ 3) := by
  rw [swODEField_apply_zero, neg_sq_swVelocity_add_eq g hU]
  field_simp [hU]

/-- Smooth (`C¹`) spatial regularity of `swODEField g H' x` on `swOpenDomain g` when `0 < g`. -/
theorem contDiffOn_swODEField {g : ℝ} (hg : 0 < g) (H' : ℝ → ℝ) (x : ℝ) :
    ContDiffOn ℝ 1 (swODEField g H' x) (swOpenDomain g) := by
  have h0 : ContDiffOn ℝ 1 (fun U : EuclideanSpace ℝ (Fin 2) ↦ U 0) (swOpenDomain g) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have h1 : ContDiffOn ℝ 1 (fun U : EuclideanSpace ℝ (Fin 2) ↦ U 1) (swOpenDomain g) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hnum : ContDiffOn ℝ 1 (fun U : EuclideanSpace ℝ (Fin 2) ↦ g * U 0 * H' x)
      (swOpenDomain g) :=
    (contDiffOn_const.mul h0).mul contDiffOn_const
  have hden : ContDiffOn ℝ 1
      (fun U : EuclideanSpace ℝ (Fin 2) ↦ -(U 1 / U 0) ^ 2 + g * U 0) (swOpenDomain g) :=
    (((h1.fun_div h0 fun _ hU ↦ hU.1.ne').pow 2).neg).add (contDiffOn_const.mul h0)
  have hden_ne : ∀ U ∈ swOpenDomain g, -(U 1 / U 0) ^ 2 + g * U 0 ≠ 0 := fun _ hU ↦
    (swFroude_ne_one_iff hg hU.1).mp hU.2
  have hfun : swODEField g H' x = fun U ↦
      (g * U 0 * H' x / (-(U 1 / U 0) ^ 2 + g * U 0)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext U i; fin_cases i <;> simp [swODEField, swVelocity_apply]
  rw [hfun]
  exact (hnum.fun_div hden hden_ne).smul contDiffOn_const

/-- Equivalence between the abstract `balanceODEField` and `swODEField` on `swOpenDomain g`
when `0 < g`. -/
theorem swBalanceODEField_eq {g : ℝ} (hg : 0 < g) (H' : ℝ → ℝ) (x : ℝ)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ∈ swOpenDomain g) :
    balanceODEField (swFlux g) (swSource g) H' x U = swODEField g H' x U := by
  have hf_hyp := swFlux_isNonResonantHyperbolicOn hg
  have hinv : (fderiv ℝ (swFlux g) U).IsInvertible :=
    isInvertible_fderiv_of_nonResonant hf_hyp hU
  have hbij : Function.Bijective (fderiv ℝ (swFlux g) U) :=
    bijective_fderiv_of_nonResonant hf_hyp hU
  have hden : -(swVelocity U) ^ 2 + g * U 0 ≠ 0 := (swFroude_ne_one_iff hg hU.1).mp hU.2
  apply hbij.1
  rw [balanceODEField_apply, hinv.self_apply_inverse, fderiv_swFlux hU.1.ne']
  refine PiLp.ext fun i ↦ ?_
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · change H' x * swSource g U 0 = (swFluxJacobian g U *ᵥ (swODEField g H' x U).ofLp) 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change H' x * swSource g U 1 = (swFluxJacobian g U *ᵥ (swODEField g H' x U).ofLp) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, swFluxJacobian_one_zero,
      swFluxJacobian_one_one, swODEField_apply_zero, swODEField_apply_one, swSource_apply_one]
    field_simp [hden]
    ring

/-- Explicit stationary ODE characterization on `swOpenDomain g` for `0 < g`. -/
theorem isBalanceStationaryOn_sw_iff_ode {g : ℝ} (hg : 0 < g) (H' : ℝ → ℝ) (s : Set ℝ)
    {U : ℝ → EuclideanSpace ℝ (Fin 2)} (hU : DifferentiableOn ℝ U s) :
    IsBalanceStationaryOn (swFlux g) (swSource g) H' (swOpenDomain g) s U ↔
      (∀ x ∈ s, U x ∈ swOpenDomain g) ∧
        ∀ x ∈ s, HasDerivWithinAt U (swODEField g H' x (U x)) s x := by
  rw [isBalanceStationaryOn_iff_forall_ode_of_nonResonant
    (swFlux_isNonResonantHyperbolicOn hg) hU]
  refine and_congr_right fun hΩ ↦ forall₂_congr fun x hx ↦ ?_
  rw [← balanceODEField_apply, swBalanceODEField_eq hg H' x (hΩ x hx)]

/-- Jacobian matrix of `swODEField g H' x` at state `U`:
first row `(-3 g u^2 H'(x) / (-u^2 + gh)^2, 2 g u H'(x) / (-u^2 + gh)^2)`, second row `(0, 0)`. -/
noncomputable def swODEFieldJacobian (g : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (U : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -(3 * g * (swVelocity U) ^ 2 * H' x) / (-(swVelocity U) ^ 2 + g * U 0) ^ 2
    | 0, 1 => 2 * g * swVelocity U * H' x / (-(swVelocity U) ^ 2 + g * U 0) ^ 2
    | 1, 0 => 0
    | 1, 1 => 0

theorem swODEFieldJacobian_def (g : ℝ) (H' : ℝ → ℝ) (x : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swODEFieldJacobian g H' x U = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => -(3 * g * (swVelocity U) ^ 2 * H' x) / (-(swVelocity U) ^ 2 + g * U 0) ^ 2
      | 0, 1 => 2 * g * swVelocity U * H' x / (-(swVelocity U) ^ 2 + g * U 0) ^ 2
      | 1, 0 => 0
      | 1, 1 => 0 := rfl

@[simp, grind =]
theorem swODEFieldJacobian_zero_zero (g : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (U : EuclideanSpace ℝ (Fin 2)) :
    swODEFieldJacobian g H' x U 0 0 =
      -(3 * g * (swVelocity U) ^ 2 * H' x) / (-(swVelocity U) ^ 2 + g * U 0) ^ 2 := rfl

@[simp, grind =]
theorem swODEFieldJacobian_zero_one (g : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (U : EuclideanSpace ℝ (Fin 2)) :
    swODEFieldJacobian g H' x U 0 1 =
      2 * g * swVelocity U * H' x / (-(swVelocity U) ^ 2 + g * U 0) ^ 2 := rfl

@[simp, grind =]
theorem swODEFieldJacobian_one_zero (g : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (U : EuclideanSpace ℝ (Fin 2)) :
    swODEFieldJacobian g H' x U 1 0 = 0 := rfl

@[simp, grind =]
theorem swODEFieldJacobian_one_one (g : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (U : EuclideanSpace ℝ (Fin 2)) :
    swODEFieldJacobian g H' x U 1 1 = 0 := rfl

/-- Fréchet derivative of `swODEField g H' x` at any state `U ∈ swOpenDomain g` when `0 < g`. -/
theorem hasFDerivAt_swODEField {g : ℝ} (hg : 0 < g) (H' : ℝ → ℝ) (x : ℝ)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ∈ swOpenDomain g) :
    HasFDerivAt (swODEField g H' x)
      (Matrix.toEuclideanLin (swODEFieldJacobian g H' x U)).toContinuousLinearMap U := by
  have hU0 : U 0 ≠ 0 := hU.1.ne'
  have hden : -(swVelocity U) ^ 2 + g * U 0 ≠ 0 := (swFroude_ne_one_iff hg hU.1).mp hU.2
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  rw [Fin.forall_fin_two]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 0) p0 U :=
    PiLp.hasFDerivAt_apply 2 U 0
  have hp1 : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 1) p1 U :=
    PiLp.hasFDerivAt_apply 2 U 1
  constructor
  · rw [hasFDerivWithinAt_univ]
    let u' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (U 0 ^ 2)⁻¹ • (U 0 • p1 - U 1 • p0)
    have hu : HasFDerivAt swVelocity u' U := hasFDerivAt_fun_div hp1 hp0 hU0
    let den' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := -((2 * swVelocity U) • u') + g • p0
    have hden_fd : HasFDerivAt (fun V ↦ -(swVelocity V) ^ 2 + g * V 0) den' U := by
      have hu2 : HasFDerivAt (fun V ↦ (swVelocity V) ^ 2) ((2 * swVelocity U) • u') U := by
        simpa [sq, two_mul, add_smul] using hu.fun_mul hu
      exact (hu2.fun_neg).fun_add (hp0.const_mul g)
    have hnum_fd : HasFDerivAt (fun V ↦ g * V 0 * H' x) ((g * H' x) • p0) U := by
      simpa [mul_comm, mul_assoc, mul_left_comm, smul_smul] using
        (hp0.const_mul g).mul_const (H' x)
    have hquot := hasFDerivAt_fun_div hnum_fd hden_fd hden
    have hcomp0 : (fun V : EuclideanSpace ℝ (Fin 2) ↦ swODEField g H' x V 0) =
        fun V ↦ g * V 0 * H' x / (-(swVelocity V) ^ 2 + g * V 0) := rfl
    rw [hcomp0]
    refine hquot.congr_fderiv ?_
    ext v
    change ((-(swVelocity U) ^ 2 + g * U 0) ^ 2)⁻¹ *
        ((-(swVelocity U) ^ 2 + g * U 0) * (g * H' x * v 0) -
          (g * U 0 * H' x) *
            (-(2 * swVelocity U * ((U 0 ^ 2)⁻¹ * (U 0 * v 1 - U 1 * v 0))) + g * v 0)) =
      (swODEFieldJacobian g H' x U *ᵥ v.ofLp) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, swODEFieldJacobian_zero_zero,
      swODEFieldJacobian_zero_one, swVelocity_apply]
    field_simp [hU0, hden]
    ring
  · rw [hasFDerivWithinAt_univ]
    have hcomp1 : (fun V : EuclideanSpace ℝ (Fin 2) ↦ swODEField g H' x V 1) = fun _ ↦ 0 := rfl
    rw [hcomp1]
    refine (hasFDerivAt_const (0 : ℝ) U).congr_fderiv ?_
    ext v
    change 0 = (swODEFieldJacobian g H' x U *ᵥ v.ofLp) 1
    simp [Matrix.mulVec, dotProduct]

/-- Explicit formula for `fderiv ℝ (swODEField g H' x) U` on `swOpenDomain g` when `0 < g`. -/
theorem fderiv_swODEField {g : ℝ} (hg : 0 < g) (H' : ℝ → ℝ) (x : ℝ)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ∈ swOpenDomain g) :
    fderiv ℝ (swODEField g H' x) U =
      (Matrix.toEuclideanLin (swODEFieldJacobian g H' x U)).toContinuousLinearMap :=
  (hasFDerivAt_swODEField hg H' x hU).fderiv

/-- Shallow water Bernoulli head invariant:
$\mathcal{B}(x, U) = \frac{q^2}{2 h^2} + g h - g H(x)$. -/
noncomputable def swBernoulli (g : ℝ) (H : ℝ → ℝ) (x : ℝ)
    (U : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (U 1) ^ 2 / (2 * (U 0) ^ 2) + g * U 0 - g * H x

theorem swBernoulli_def (g : ℝ) (H : ℝ → ℝ) (x : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swBernoulli g H x U = (U 1) ^ 2 / (2 * (U 0) ^ 2) + g * U 0 - g * H x := rfl

@[simp, grind =]
theorem swBernoulli_apply (g : ℝ) (H : ℝ → ℝ) (x : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swBernoulli g H x U = (U 1) ^ 2 / (2 * (U 0) ^ 2) + g * U 0 - g * H x := rfl

/-- Along any stationary solution of the shallow water balance law on `s`, the discharge `q = U · 1`
has zero within-set derivative at every `x ∈ s`. -/
theorem hasDerivWithinAt_sw_discharge_of_isBalanceStationaryOn {g : ℝ} {H' : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {s : Set ℝ} {U : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hU_stat : IsBalanceStationaryOn (swFlux g) (swSource g) H' Ω s U)
    {x : ℝ} (hx : x ∈ s) :
    HasDerivWithinAt (fun y ↦ U y 1) 0 s x := by
  have hcomp := (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt x
    (hU_stat.2 x hx)
  simpa only [Function.comp_def, PiLp.proj_apply, swFlux_apply_zero, PiLp.smul_apply,
    swSource_apply_zero, smul_eq_mul, mul_zero] using hcomp

/-- Along any differentiable stationary shallow water solution remaining in `swPosDomain`, the
Bernoulli head `x ↦ swBernoulli g H x (U x)` has zero within-set derivative. -/
theorem hasDerivWithinAt_swBernoulli_of_isBalanceStationaryOn {g : ℝ} {H H' : ℝ → ℝ}
    {s : Set ℝ} {U : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hU_stat : IsBalanceStationaryOn (swFlux g) (swSource g) H' swPosDomain s U)
    (hU_diff : DifferentiableOn ℝ U s)
    (hH : ∀ y ∈ s, HasDerivWithinAt H (H' y) s y)
    {x : ℝ} (hx : x ∈ s) :
    HasDerivWithinAt (fun y ↦ swBernoulli g H y (U y)) 0 s x := by
  by_cases hsx : UniqueDiffWithinAt ℝ s x
  · have hh_pos : 0 < U x 0 := hU_stat.1 x hx
    have hh_ne : U x 0 ≠ 0 := hh_pos.ne'
    have hq_deriv : HasDerivWithinAt (fun y ↦ U y 1) 0 s x :=
      hasDerivWithinAt_sw_discharge_of_isBalanceStationaryOn hU_stat hx
    have hh_diff : DifferentiableWithinAt ℝ (fun y ↦ U y 0) s x :=
      (differentiableWithinAt_piLp (p := 2) (f := U)).mp (hU_diff x hx) 0
    let h' : ℝ := derivWithin (fun y ↦ U y 0) s x
    have hh_deriv : HasDerivWithinAt (fun y ↦ U y 0) h' s x := hh_diff.hasDerivWithinAt
    have hflux1_lhs : HasDerivWithinAt (fun y ↦ swFlux g (U y) 1)
        (g * H' x * U x 0) s x := by
      have hcomp := (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivWithinAt x
        (hU_stat.2 x hx)
      simpa only [Function.comp_def, PiLp.proj_apply, PiLp.smul_apply, swSource_apply_one,
        smul_eq_mul, mul_comm, mul_assoc, mul_left_comm] using hcomp
    have hflux1_rhs : HasDerivWithinAt (fun y ↦ swFlux g (U y) 1)
        ((-(U x 1) ^ 2 / (U x 0) ^ 2 + g * U x 0) * h') s x := by
      have hq2 : HasDerivWithinAt (fun y ↦ (U y 1) ^ 2) (2 * U x 1 * 0) s x := by
        simpa [two_mul] using hq_deriv.fun_pow 2
      have hq2_div : HasDerivWithinAt (fun y ↦ (U y 1) ^ 2 / U y 0)
          ((2 * U x 1 * 0 * U x 0 - (U x 1) ^ 2 * h') / (U x 0) ^ 2) s x :=
        hq2.fun_div hh_deriv hh_ne
      have hh2 : HasDerivWithinAt (fun y ↦ (g / 2) * (U y 0) ^ 2)
          ((g / 2) * (2 * U x 0 * h')) s x := by
        simpa [two_mul] using (hh_deriv.fun_pow 2).const_mul (g / 2)
      refine (hq2_div.fun_add hh2).congr_deriv ?_
      field_simp [hh_ne]
      ring
    have heq_flux : (-(U x 1) ^ 2 / (U x 0) ^ 2 + g * U x 0) * h' = g * H' x * U x 0 :=
      hsx.eq_deriv s hflux1_rhs hflux1_lhs
    have hber_deriv : HasDerivWithinAt (fun y ↦ swBernoulli g H y (U y))
        ((-(U x 1) ^ 2 / (U x 0) ^ 3 + g) * h' - g * H' x) s x := by
      have hq2 : HasDerivWithinAt (fun y ↦ (U y 1) ^ 2) (2 * U x 1 * 0) s x := by
        simpa [two_mul] using hq_deriv.fun_pow 2
      have h2h2 : HasDerivWithinAt (fun y ↦ 2 * (U y 0) ^ 2)
          (2 * (2 * U x 0 * h')) s x := by
        simpa [two_mul] using (hh_deriv.fun_pow 2).const_mul 2
      have h2h2_ne : 2 * (U x 0) ^ 2 ≠ 0 := by positivity
      have hterm1 : HasDerivWithinAt (fun y ↦ (U y 1) ^ 2 / (2 * (U y 0) ^ 2))
          ((2 * U x 1 * 0 * (2 * (U x 0) ^ 2) - (U x 1) ^ 2 * (2 * (2 * U x 0 * h'))) /
            (2 * (U x 0) ^ 2) ^ 2) s x :=
        hq2.fun_div h2h2 h2h2_ne
      have hterm2 : HasDerivWithinAt (fun y ↦ g * U y 0) (g * h') s x :=
        hh_deriv.const_mul g
      have hterm3 : HasDerivWithinAt (fun y ↦ g * H y) (g * H' x) s x :=
        (hH x hx).const_mul g
      refine ((hterm1.fun_add hterm2).fun_sub hterm3).congr_deriv ?_
      field_simp [hh_ne]
      ring
    refine hber_deriv.congr_deriv ?_
    have hmul : U x 0 * (((-(U x 1) ^ 2 / (U x 0) ^ 3 + g) * h' - g * H' x)) = 0 := by
      have hid : U x 0 * (((-(U x 1) ^ 2 / (U x 0) ^ 3 + g) * h' - g * H' x)) =
          (-(U x 1) ^ 2 / (U x 0) ^ 2 + g * U x 0) * h' - g * H' x * U x 0 := by
        field_simp [hh_ne]
      rw [hid, heq_flux, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hh_ne
  · have hnotacc : ¬ AccPt x (Filter.principal s) := mt AccPt.uniqueDiffWithinAt hsx
    have hbot : nhdsWithin x (s \ {x}) = ⊥ := by
      rw [accPt_principal_iff_nhdsWithin, Filter.neBot_iff, not_not] at hnotacc
      exact hnotacc
    rw [← hasDerivWithinAt_sdiff_singleton, hasDerivWithinAt_iff_isLittleO, hbot]
    apply Asymptotics.isLittleO_bot

/-- Discharge `q` is constant on any convex domain `s` along a stationary shallow water solution.
-/
theorem sw_discharge_const_of_isBalanceStationaryOn {g : ℝ} {H' : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {s : Set ℝ} (hs : Convex ℝ s)
    {U : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hU_stat : IsBalanceStationaryOn (swFlux g) (swSource g) H' Ω s U) :
    ∀ x ∈ s, ∀ y ∈ s, U x 1 = U y 1 := fun x hx y hy ↦ by
  have hle := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z ↦ U z 1) (f' := fun _ ↦ 0)
    (C := 0) (fun z hz ↦ hasDerivWithinAt_sw_discharge_of_isBalanceStationaryOn hU_stat hz)
    (fun _ _ ↦ by norm_num) hy hx
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Bernoulli head `swBernoulli g H x (U x)` is constant on any convex domain `s` along a
differentiable stationary shallow water solution in `swPosDomain`. -/
theorem swBernoulli_const_of_isBalanceStationaryOn {g : ℝ} {H H' : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) {U : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hU_stat : IsBalanceStationaryOn (swFlux g) (swSource g) H' swPosDomain s U)
    (hU_diff : DifferentiableOn ℝ U s)
    (hH : ∀ z ∈ s, HasDerivWithinAt H (H' z) s z) :
    ∀ x ∈ s, ∀ y ∈ s, swBernoulli g H x (U x) = swBernoulli g H y (U y) := fun x hx y hy ↦ by
  have hle := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z ↦ swBernoulli g H z (U z)) (f' := fun _ ↦ 0) (C := 0)
    (fun z hz ↦ hasDerivWithinAt_swBernoulli_of_isBalanceStationaryOn hU_stat hU_diff hH hz)
    (fun _ _ ↦ by norm_num) hy hx
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end StationaryAndBernoulli

/-! ### 3. Adjoint Reduction and `1 × 1` Scalar Newton Update (`\eqref{NewtonSW}`) -/

section AdjointNewtonReduction

/-- For any continuous, globally Lipschitz field `G` satisfying `G τ U 1 = 0`, the second
component `q` is preserved identically along `controlFlow G dx U₀` on `[0, dx]` (`line 2192`). -/
theorem controlFlow_sw_q {G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {dx K : ℝ} (hdx : 0 ≤ dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (hG_q : ∀ τ U, G τ U 1 = 0)
    (U₀ : EuclideanSpace ℝ (Fin 2)) {x : ℝ} (hx : x ∈ Icc 0 dx) :
    controlFlow G dx U₀ x 1 = U₀ 1 := by
  have hint_eq := controlFlow_eq_integral hdx hG_cont hG_lip U₀ hx
  have hflow_cont : ContinuousOn (controlFlow G dx U₀) (Icc 0 dx) :=
    continuousOn_controlFlow hdx hG_cont hG_lip U₀
  have hG_comp_cont : ContinuousOn (fun s ↦ G s (controlFlow G dx U₀ s)) (Icc 0 dx) :=
    hG_cont.comp (continuousOn_id.prodMk hflow_cont) fun _ hs ↦ ⟨hs, mem_univ _⟩
  have hG_int : IntervalIntegrable (fun s ↦ G s (controlFlow G dx U₀ s)) volume 0 x :=
    (hG_comp_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).intervalIntegral_comp_comm hG_int
  have hcoord := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 1) hint_eq
  rw [PiLp.add_apply] at hcoord
  have h0 : (∫ s in (0 : ℝ)..x, G s (controlFlow G dx U₀ s)) 1 = 0 := by
    change (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (∫ s in (0 : ℝ)..x, G s (controlFlow G dx U₀ s)) = 0
    rw [← hproj]
    simp [hG_q]
  rw [hcoord, h0, add_zero]

/-- For `0 < dx` and any continuous, globally Lipschitz field `G` satisfying `G τ U 1 = 0`, the
second component of `controlFunctional G dx U₀` equals `U₀ 1` (`line 2196`). -/
theorem controlFunctional_sw_q {G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {dx K : ℝ} (hdx : 0 < dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (hG_q : ∀ τ U, G τ U 1 = 0)
    (U₀ : EuclideanSpace ℝ (Fin 2)) :
    controlFunctional G dx U₀ 1 = U₀ 1 := by
  rw [controlFunctional_apply, PiLp.smul_apply, smul_eq_mul]
  have hflow_cont : ContinuousOn (controlFlow G dx U₀) (Icc 0 dx) :=
    continuousOn_controlFlow hdx.le hG_cont hG_lip U₀
  have hflow_int : IntervalIntegrable (controlFlow G dx U₀) volume 0 dx :=
    hflow_cont.intervalIntegrable_of_Icc hdx.le
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).intervalIntegral_comp_comm hflow_int
  have hcongr : ∫ x in (0 : ℝ)..dx, controlFlow G dx U₀ x 1 = ∫ _ in (0 : ℝ)..dx, U₀ 1 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hdx.le] at hx
      exact controlFlow_sw_q hdx.le hG_cont hG_lip hG_q U₀ hx
  change dx⁻¹ * (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    (∫ x in (0 : ℝ)..dx, controlFlow G dx U₀ x) = U₀ 1
  rw [← hproj]
  dsimp only [EuclideanSpace.coe_proj]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc,
    inv_mul_cancel₀ hdx.ne', one_mul]

/-- Explicit closed form of the second adjoint variable (`line 2175`):
for any $C^1$ globally Lipschitz `G` with `G τ U 1 = 0`,
`adjointVar G dx U₀ hdx 1 x = WithLp.toLp 2 ![0, dx - x]` for all `x : ℝ`. -/
theorem adjointVar_sw_one {G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {dx K : ℝ} (hdx : 0 ≤ dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (hG_q : ∀ τ U, G τ U 1 = 0)
    (U₀ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    adjointVar G dx U₀ hdx 1 x = WithLp.toLp 2 ![0, dx - x] := by
  have hflow_cont : ContinuousOn (controlFlow G dx U₀) (Icc 0 dx) :=
    continuousOn_controlFlow hdx hG_cont hG_lip U₀
  have hM : Continuous (adjointLinearOp G dx U₀ hdx) :=
    continuous_adjointLinearOp hdx hG_fderiv hflow_cont
  let lam : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ WithLp.toLp 2 ![0, dx - τ]
  have hlam_end : lam dx = 0 := by
    refine PiLp.ext fun i ↦ ?_
    revert i
    rw [Fin.forall_fin_two]
    simp [lam]
  have hlam_eq_smul : ∀ τ : ℝ, lam τ = (dx - τ) • EuclideanSpace.single 1 (1 : ℝ) := fun τ ↦ by
    refine PiLp.ext fun i ↦ ?_
    revert i
    rw [Fin.forall_fin_two]
    simp [lam]
  have hadj_vanish : ∀ τ : ℝ, adjointLinearOp G dx U₀ hdx τ (lam τ) = 0 := by
    intro τ
    rw [adjointLinearOp_apply, TauCeti.extendIcc_apply]
    set s := projIcc 0 dx hdx τ
    have hs : (s : ℝ) ∈ Icc 0 dx := s.2
    have hG_diff : DifferentiableAt ℝ (G s) (controlFlow G dx U₀ s) :=
      (hG_smooth s hs).differentiable (by simp) _
    let pr1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
    have hcomp_deriv :
        HasFDerivAt (fun V ↦ G s V 1)
          (pr1.comp (fderiv ℝ (G s) (controlFlow G dx U₀ s)))
          (controlFlow G dx U₀ s) :=
      pr1.hasFDerivAt.comp (controlFlow G dx U₀ s) hG_diff.hasFDerivAt
    have hcomp_zero : (fun V ↦ G s V 1) = fun _ ↦ (0 : ℝ) := funext (hG_q s)
    rw [hcomp_zero] at hcomp_deriv
    have hproj_eq_zero :
        pr1.comp (fderiv ℝ (G s) (controlFlow G dx U₀ s)) = 0 :=
      hcomp_deriv.unique (hasFDerivAt_const (0 : ℝ) _)
    have hadj_zero :
        (fderiv ℝ (G s) (controlFlow G dx U₀ s)).adjoint (lam τ) = 0 := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      have hLw1 : (fderiv ℝ (G s) (controlFlow G dx U₀ s) w) 1 = 0 :=
        DFunLike.congr_fun hproj_eq_zero w
      simp [PiLp.inner_apply, lam, hLw1]
    simp [hadj_zero]
  have hlam_deriv : ∀ τ : ℝ, HasDerivAt lam
      (adjointLinearOp G dx U₀ hdx τ (lam τ) - EuclideanSpace.single 1 (1 : ℝ)) τ := by
    intro τ
    have hlin : HasDerivAt (fun r : ℝ ↦ dx - r) (-1) τ := by
      simpa only [zero_sub] using (hasDerivAt_const τ dx).fun_sub (hasDerivAt_id' τ)
    have hsm := hlin.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hfun : (fun r : ℝ ↦ (dx - r) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = lam :=
      funext fun r ↦ (hlam_eq_smul r).symm
    rw [hfun] at hsm
    refine hsm.congr_deriv ?_
    rw [hadj_vanish τ, zero_sub, neg_smul, one_smul]
  exact (eq_adjointVar_of_hasDerivAt hdx hM 1 hlam_end hlam_deriv x).symm

/-- Decoupled scalar backward ODE satisfied by the first component of `adjointVar G dx U₀ hdx 0`
on `[0, dx]` (`lines 2246–2255`). -/
theorem hasDerivAt_adjointVar_sw_zero_coord
    {G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {dx K : ℝ} (hdx : 0 ≤ dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (hG_q : ∀ τ U, G τ U 1 = 0)
    (U₀ : EuclideanSpace ℝ (Fin 2)) {x : ℝ} (hx : x ∈ Icc 0 dx) :
    HasDerivAt (fun τ ↦ adjointVar G dx U₀ hdx 0 τ 0)
      (-1 - fderiv ℝ (G x) (controlFlow G dx U₀ x) (EuclideanSpace.single 0 1) 0 *
        adjointVar G dx U₀ hdx 0 x 0) x := by
  have hflow_cont : ContinuousOn (controlFlow G dx U₀) (Icc 0 dx) :=
    continuousOn_controlFlow hdx hG_cont hG_lip U₀
  have hM : Continuous (adjointLinearOp G dx U₀ hdx) :=
    continuous_adjointLinearOp hdx hG_fderiv hflow_cont
  have hd := (PiLp.hasFDerivAt_apply 2 (adjointVar G dx U₀ hdx 0 x) 0).comp_hasDerivAt x
    (hasDerivAt_adjointVar hdx hM 0 hx)
  refine hd.congr_deriv ?_
  have hG_diff : DifferentiableAt ℝ (G x) (controlFlow G dx U₀ x) :=
    (hG_smooth x hx).differentiable (by simp) _
  let pr1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hcomp_deriv :
      HasFDerivAt (fun V ↦ G x V 1)
        (pr1.comp (fderiv ℝ (G x) (controlFlow G dx U₀ x)))
        (controlFlow G dx U₀ x) :=
    pr1.hasFDerivAt.comp (controlFlow G dx U₀ x) hG_diff.hasFDerivAt
  have hcomp_zero : (fun V ↦ G x V 1) = fun _ ↦ (0 : ℝ) := funext (hG_q x)
  rw [hcomp_zero] at hcomp_deriv
  have hproj_eq_zero :
      pr1.comp (fderiv ℝ (G x) (controlFlow G dx U₀ x)) = 0 :=
    hcomp_deriv.unique (hasFDerivAt_const (0 : ℝ) _)
  have hGe0_1 : (fderiv ℝ (G x) (controlFlow G dx U₀ x) (EuclideanSpace.single 0 1)) 1 = 0 :=
    DFunLike.congr_fun hproj_eq_zero _
  have hadj0 :
      ((fderiv ℝ (G x) (controlFlow G dx U₀ x)).adjoint (adjointVar G dx U₀ hdx 0 x)) 0 =
        fderiv ℝ (G x) (controlFlow G dx U₀ x) (EuclideanSpace.single 0 1) 0 *
          adjointVar G dx U₀ hdx 0 x 0 := by
    have h1 : ((fderiv ℝ (G x) (controlFlow G dx U₀ x)).adjoint (adjointVar G dx U₀ hdx 0 x)) 0 =
        ⟪EuclideanSpace.single 0 (1 : ℝ),
          (fderiv ℝ (G x) (controlFlow G dx U₀ x)).adjoint (adjointVar G dx U₀ hdx 0 x)⟫_ℝ := by
      simp [EuclideanSpace.inner_single_left]
    rw [h1, real_inner_comm, ContinuousLinearMap.adjoint_inner_left]
    simp [PiLp.inner_apply, Fin.sum_univ_two, hGe0_1, mul_comm]
  change (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      (fderiv ℝ (G x) (controlFlow G dx U₀ x)).adjoint (adjointVar G dx U₀ hdx 0 x)) 0 = _
  rw [PiLp.sub_apply, PiLp.neg_apply, PiLp.single_apply]
  simp only [↓reduceIte, hadj0]

/-- Second row of `(adjointMatrix G dx U₀ hdx 0)ᵀ` equals `![0, dx]` (`line 2182`). -/
theorem adjointMatrix_transpose_sw_row_one
    {G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {dx K : ℝ} (hdx : 0 ≤ dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (hG_q : ∀ τ U, G τ U 1 = 0)
    (U₀ : EuclideanSpace ℝ (Fin 2)) :
    (adjointMatrix G dx U₀ hdx 0)ᵀ 1 = ![0, dx] := by
  have h1 := adjointVar_sw_one hdx hG_cont hG_smooth hG_fderiv hG_lip hG_q U₀ 0
  ext j
  revert j
  rw [Fin.forall_fin_two]
  simp [adjointMatrix_apply, h1]

/-- Determinant of `adjointMatrix G dx U₀ hdx 0` reduces to `dx * adjointVar G dx U₀ hdx 0 0 0`
when `G τ U 1 = 0`. -/
theorem adjointMatrix_sw_det
    {G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {dx K : ℝ} (hdx : 0 ≤ dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (hG_q : ∀ τ U, G τ U 1 = 0)
    (U₀ : EuclideanSpace ℝ (Fin 2)) :
    (adjointMatrix G dx U₀ hdx 0).det = dx * adjointVar G dx U₀ hdx 0 0 0 := by
  have h1 := adjointVar_sw_one hdx hG_cont hG_smooth hG_fderiv hG_lip hG_q U₀ 0
  rw [Matrix.det_fin_two]
  simp only [adjointMatrix_apply, h1, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero, zero_mul]
  ring

/-- One Newton step preserves the discharge component `W 1` when `U₀ 1 = W 1`, `0 < dx`, and
`adjointVar G dx U₀ hdx.le 0 0 0 ≠ 0`. -/
theorem newtonControlStep_sw_one
    {G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {dx K : ℝ} (hdx : 0 < dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (hG_q : ∀ τ U, G τ U 1 = 0)
    (W U₀ : EuclideanSpace ℝ (Fin 2)) (hU₀_q : U₀ 1 = W 1)
    (hlam : adjointVar G dx U₀ hdx.le 0 0 0 ≠ 0) :
    newtonControlStep G dx hdx.le W U₀ 1 = W 1 := by
  have hdet : (adjointMatrix G dx U₀ hdx.le 0).det ≠ 0 := by
    rw [adjointMatrix_sw_det hdx.le hG_cont hG_smooth hG_fderiv hG_lip hG_q U₀]
    exact mul_ne_zero hdx.ne' hlam
  have hsys := newtonControlStep_linearSystem G dx hdx.le W U₀ hdet
  have hrow := adjointMatrix_transpose_sw_row_one hdx.le hG_cont hG_smooth hG_fderiv hG_lip hG_q U₀
  have hF1 : controlFunctional G dx U₀ 1 = W 1 := by
    rw [controlFunctional_sw_q hdx hG_cont hG_lip hG_q U₀, hU₀_q]
  have hcoord := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 1) hsys
  change ((adjointMatrix G dx U₀ hdx.le 0)ᵀ *ᵥ
      (U₀ - newtonControlStep G dx hdx.le W U₀).ofLp) 1 =
      dx * (controlFunctional G dx U₀ 1 - W 1) at hcoord
  have hmulvec : ((adjointMatrix G dx U₀ hdx.le 0)ᵀ *ᵥ
      (U₀ - newtonControlStep G dx hdx.le W U₀).ofLp) 1 =
      dx * (U₀ 1 - newtonControlStep G dx hdx.le W U₀ 1) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h0 : (adjointMatrix G dx U₀ hdx.le 0)ᵀ 1 0 = 0 := congrFun hrow 0
    have h1 : (adjointMatrix G dx U₀ hdx.le 0)ᵀ 1 1 = dx := congrFun hrow 1
    rw [h0, h1]
    simp
  rw [hmulvec, hF1, sub_self, mul_zero] at hcoord
  have hdiff : U₀ 1 - newtonControlStep G dx hdx.le W U₀ 1 = 0 :=
    (mul_eq_zero.mp hcoord).resolve_left hdx.ne'
  linarith

/-- Exact `1 × 1` scalar reduction for the first coordinate of `newtonControlStep`:
`newtonControlStep G dx hdx.le W U₀ 0 = U₀ 0 - (dx / λ_{1,1}(0)) * (ℱ(U₀) 0 - W 0)`. -/
theorem newtonControlStep_sw_zero
    {G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {dx K : ℝ} (hdx : 0 < dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (hG_q : ∀ τ U, G τ U 1 = 0)
    (W U₀ : EuclideanSpace ℝ (Fin 2)) (hU₀_q : U₀ 1 = W 1)
    (hlam : adjointVar G dx U₀ hdx.le 0 0 0 ≠ 0) :
    newtonControlStep G dx hdx.le W U₀ 0 =
      U₀ 0 - (dx / adjointVar G dx U₀ hdx.le 0 0 0) * (controlFunctional G dx U₀ 0 - W 0) := by
  have hdet : (adjointMatrix G dx U₀ hdx.le 0).det ≠ 0 := by
    rw [adjointMatrix_sw_det hdx.le hG_cont hG_smooth hG_fderiv hG_lip hG_q U₀]
    exact mul_ne_zero hdx.ne' hlam
  have hsys := newtonControlStep_linearSystem G dx hdx.le W U₀ hdet
  have hstep1 : newtonControlStep G dx hdx.le W U₀ 1 = W 1 :=
    newtonControlStep_sw_one hdx hG_cont hG_smooth hG_fderiv hG_lip hG_q W U₀ hU₀_q hlam
  have hcoord := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 0) hsys
  change ((adjointMatrix G dx U₀ hdx.le 0)ᵀ *ᵥ
      (U₀ - newtonControlStep G dx hdx.le W U₀).ofLp) 0 =
      dx * (controlFunctional G dx U₀ 0 - W 0) at hcoord
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hcoord
  simp only [Matrix.transpose_apply, adjointMatrix_apply, PiLp.sub_apply, hU₀_q, hstep1,
    sub_self, mul_zero, add_zero] at hcoord
  have hv0 : U₀ 0 - newtonControlStep G dx hdx.le W U₀ 0 =
      (dx / adjointVar G dx U₀ hdx.le 0 0 0) * (controlFunctional G dx U₀ 0 - W 0) := by
    apply mul_left_cancel₀ hlam
    rw [hcoord]
    field_simp [hlam]
  linarith

/-- Invariance of the discharge component `W 1` across all iterates of `newtonControlIterate`
whenever `0 < dx` and `λ_{1,1}(0) ≠ 0` holds at every prior step. -/
theorem newtonControlIterate_sw_invariant_q
    {G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {dx K : ℝ} (hdx : 0 < dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (hG_q : ∀ τ U, G τ U 1 = 0)
    (W : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (hlam : ∀ m < k, adjointVar G dx (newtonControlIterate G dx hdx.le W m) hdx.le 0 0 0 ≠ 0) :
    newtonControlIterate G dx hdx.le W k 1 = W 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [newtonControlIterate_succ]
    exact newtonControlStep_sw_one hdx hG_cont hG_smooth hG_fderiv hG_lip hG_q W _
      (ih fun m hm ↦ hlam m (Nat.lt_succ_of_lt hm)) (hlam k (Nat.lt_succ_self k))

/-- Scalar Newton update for `newtonControlIterate` at step `k + 1`. -/
theorem newtonControlIterate_sw_succ_zero
    {G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {dx K : ℝ} (hdx : 0 < dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (hG_q : ∀ τ U, G τ U 1 = 0)
    (W : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (hlam : ∀ m ≤ k, adjointVar G dx (newtonControlIterate G dx hdx.le W m) hdx.le 0 0 0 ≠ 0) :
    newtonControlIterate G dx hdx.le W (k + 1) 0 =
      newtonControlIterate G dx hdx.le W k 0 -
        (dx / adjointVar G dx (newtonControlIterate G dx hdx.le W k) hdx.le 0 0 0) *
          (controlFunctional G dx (newtonControlIterate G dx hdx.le W k) 0 - W 0) := by
  rw [newtonControlIterate_succ]
  have hq : newtonControlIterate G dx hdx.le W k 1 = W 1 :=
    newtonControlIterate_sw_invariant_q hdx hG_cont hG_smooth hG_fderiv hG_lip hG_q W k
      fun m hm ↦ hlam m hm.le
  exact newtonControlStep_sw_zero hdx hG_cont hG_smooth hG_fderiv hG_lip hG_q W _ hq
    (hlam k le_rfl)

end AdjointNewtonReduction

/-! ### 4. Non-Vacuous Test 4.1, Test 4.2, and Control-Newton Witnesses -/

section NumericalWitnesses

/-- Bathymetry depth profile $H(x)$ for Test 4.1 (`lines 2315–2322`). -/
noncomputable def test41Bed (x : ℝ) : ℝ :=
  if 1.3 ≤ x ∧ x ≤ 1.7 then -0.25 * (1 + Real.cos (5 * Real.pi * (x + 0.5))) else 0

theorem test41Bed_def (x : ℝ) :
    test41Bed x =
      if 1.3 ≤ x ∧ x ≤ 1.7 then -0.25 * (1 + Real.cos (5 * Real.pi * (x + 0.5))) else 0 := rfl

@[simp]
theorem test41Bed_of_mem {x : ℝ} (hx : 1.3 ≤ x ∧ x ≤ 1.7) :
    test41Bed x = -0.25 * (1 + Real.cos (5 * Real.pi * (x + 0.5))) := by
  simp [test41Bed_def, hx]

@[simp]
theorem test41Bed_of_notMem {x : ℝ} (hx : ¬ (1.3 ≤ x ∧ x ≤ 1.7)) :
    test41Bed x = 0 := by
  simp [test41Bed_def, hx]

/-- Global continuity of the Test 4.1 bathymetry profile `test41Bed` on `ℝ`. -/
theorem continuous_test41Bed : Continuous test41Bed := by
  refine Continuous.if ?_ (by fun_prop) continuous_const
  intro x hx
  have hset : {y : ℝ | (1.3 : ℝ) ≤ y ∧ y ≤ 1.7} = Set.Icc (1.3 : ℝ) 1.7 := rfl
  rw [hset, frontier_Icc (by norm_num : (1.3 : ℝ) ≤ 1.7)] at hx
  rcases hx with rfl | rfl
  · have harg : 5 * Real.pi * ((1.3 : ℝ) + 0.5) = (9 : ℕ) * Real.pi := by norm_num; ring
    rw [harg, Real.cos_nat_mul_pi]
    norm_num
  · have harg : 5 * Real.pi * ((1.7 : ℝ) + 0.5) = (11 : ℕ) * Real.pi := by norm_num; ring
    rw [harg, Real.cos_nat_mul_pi]
    norm_num

/-- Test 4.1 initial condition `(h(0), q(0)) = (2, 3.5)` (`line 2328`). -/
noncomputable def test41Init : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, 3.5]

theorem test41Init_def : test41Init = WithLp.toLp 2 ![2, 3.5] := rfl

@[simp]
theorem test41Init_apply_zero : test41Init 0 = 2 := rfl

@[simp]
theorem test41Init_apply_one : test41Init 1 = 3.5 := rfl

/-- The Test 4.1 initial condition `test41Init` lies in the subcritical domain
`swSubcriticalDomain 9.81` (`lines 2323–2330`). -/
theorem test41Init_mem_swSubcriticalDomain : test41Init ∈ swSubcriticalDomain 9.81 := by
  refine ⟨by norm_num, ?_⟩
  rw [swFroude_lt_one_iff (by norm_num) (by norm_num)]
  simp [swVelocity]
  norm_num

/-- Non-vacuous supercritical state `(h, q) = (1, 5)` in `swSupercriticalDomain 1`. -/
theorem swSupercriticalWitness_mem : WithLp.toLp 2 ![1, 5] ∈ swSupercriticalDomain 1 := by
  refine ⟨by norm_num, ?_⟩
  rw [one_lt_swFroude_iff (by norm_num) (by norm_num)]
  simp [swVelocity]

/-- Smooth bathymetry depth profile $H(x) = 1 - e^{-x^2}/2$ for Test 4.2 (`line 2605`). -/
noncomputable def test42Bed (x : ℝ) : ℝ :=
  1 - Real.exp (-(x ^ 2)) / 2

theorem test42Bed_def (x : ℝ) :
    test42Bed x = 1 - Real.exp (-(x ^ 2)) / 2 := rfl

@[simp, grind =]
theorem test42Bed_apply (x : ℝ) :
    test42Bed x = 1 - Real.exp (-(x ^ 2)) / 2 := rfl

/-- Derivative $H'(x) = x e^{-x^2}$ of the Test 4.2 bathymetry profile `test42Bed`. -/
noncomputable def test42BedDeriv (x : ℝ) : ℝ :=
  x * Real.exp (-(x ^ 2))

theorem test42BedDeriv_def (x : ℝ) :
    test42BedDeriv x = x * Real.exp (-(x ^ 2)) := rfl

@[simp, grind =]
theorem test42BedDeriv_apply (x : ℝ) :
    test42BedDeriv x = x * Real.exp (-(x ^ 2)) := rfl

/-- Pointwise derivative `HasDerivAt test42Bed (test42BedDeriv x) x`. -/
theorem hasDerivAt_test42Bed (x : ℝ) : HasDerivAt test42Bed (test42BedDeriv x) x := by
  have hneg : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-(2 * x)) x := by
    simpa [two_mul] using ((hasDerivAt_id x).fun_pow 2).fun_neg
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2)))
      (Real.exp (-(x ^ 2)) * (-(2 * x))) x := hneg.exp
  have hsub := (hasDerivAt_const x (1 : ℝ)).fun_sub (hexp.div_const 2)
  refine hsub.congr_deriv ?_
  rw [test42BedDeriv_apply]
  ring

/-- Uniform positive lower bound `1 / 2 ≤ test42Bed x` on `ℝ`. -/
theorem half_le_test42Bed (x : ℝ) : 1 / 2 ≤ test42Bed x := by
  have hle : Real.exp (-(x ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [test42Bed_apply]
  linarith

/-- Initial condition `(h(x, 0), q(x, 0)) = (test42Bed x, 0)` for Test 4.2 (`line 2607`). -/
noncomputable def test42Init (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![test42Bed x, 0]

theorem test42Init_def (x : ℝ) :
    test42Init x = WithLp.toLp 2 ![test42Bed x, 0] := rfl

@[simp]
theorem test42Init_apply_zero (x : ℝ) : test42Init x 0 = test42Bed x := rfl

@[simp]
theorem test42Init_apply_one (x : ℝ) : test42Init x 1 = 0 := rfl

/-- Every point on the Test 4.2 initial profile lies in `swSubcriticalDomain g` for `0 < g`. -/
theorem test42Init_mem_swSubcriticalDomain {g : ℝ} (hg : 0 < g) (x : ℝ) :
    test42Init x ∈ swSubcriticalDomain g := by
  have hh : 0 < test42Bed x := lt_of_lt_of_le (by norm_num) (half_le_test42Bed x)
  refine ⟨hh, ?_⟩
  rw [swFroude_lt_one_iff hg hh]
  simpa [swVelocity] using mul_pos hg hh

private lemma hasDerivAt_euclidean_iff_coord {N : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin N)}
    {g' : EuclideanSpace ℝ (Fin N)} {x : ℝ} :
    HasDerivAt g g' x ↔ ∀ k : Fin N, HasDerivAt (fun y ↦ g y k) (g' k) x := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  refine forall_congr' fun k ↦ ?_
  have hlin :
      PiLp.proj 2 (fun _ : Fin N ↦ ℝ) k ∘L ContinuousLinearMap.toSpanSingleton ℝ g' =
        ContinuousLinearMap.toSpanSingleton ℝ (g' k) := by
    ext; simp
  rw [hasFDerivWithinAt_univ]
  change HasFDerivAt (fun x ↦ g x k)
    (PiLp.proj 2 (fun _ : Fin N ↦ ℝ) k ∘L ContinuousLinearMap.toSpanSingleton ℝ g') x ↔ _
  rw [hlin, ← hasDerivAt_iff_hasFDerivAt]

/-- The Test 4.2 initial profile `test42Init` is a global stationary balance-law solution in
`swSubcriticalDomain g` with zero Bernoulli head (`lines 2605–2607`). -/
theorem test42Init_isBalanceStationary {g : ℝ} (hg : 0 < g) :
    IsBalanceStationary (swFlux g) (swSource g) test42BedDeriv
      (swSubcriticalDomain g) test42Init := by
  rw [isBalanceStationary_iff]
  refine ⟨fun x ↦ test42Init_mem_swSubcriticalDomain hg x, fun x ↦ ?_⟩
  rw [hasDerivAt_euclidean_iff_coord, Fin.forall_fin_two]
  constructor
  · simpa using hasDerivAt_const x (0 : ℝ)
  · have hcomp : (fun y ↦ swFlux g (test42Init y) 1) = fun y ↦ (g / 2) * (test42Bed y) ^ 2 := by
      ext y; simp [swFlux_apply_one]
    rw [hcomp]
    have hd := ((hasDerivAt_test42Bed x).fun_pow 2).const_mul (g / 2)
    refine hd.congr_deriv ?_
    simp only [PiLp.smul_apply, swSource_apply_one, test42Init_apply_zero, smul_eq_mul]
    ring

/-- Non-vacuous open-domain control-Newton witness for the actual shallow water vector field
`swODEField 9.81 (fun _ ↦ 1)` around Test 4.1 datum `test41Init ∈ swOpenDomain 9.81`: produces a
smooth bump `b` inside `swOpenDomain 9.81` and cell width `dx > 0` such that on the localized field
`G_loc = smoothCutoffField b (swODEField 9.81 (fun _ ↦ 1))`, every state
`W ∈ closedBall test41Init (b.rIn / 2)` (including `test41Init` itself) stays inside
`swOpenDomain 9.81`, satisfies the exact shallow water ODE `controlFlow_sw_q`, solves the
decoupled adjoint equations `adjointVar_sw_one` and `hasDerivAt_adjointVar_sw_zero_coord` with true
`fderiv ℝ (swODEField ...)`, has invertible adjoint matrix `adjointMatrix_sw_det`, and executes
the reduced `1 × 1` scalar Newton step `newtonControlStep_sw_zero` and
`newtonControlIterate_sw_succ_zero`. -/
theorem sw_test41_controlNewton_witness :
    ∃ (b : ContDiffBump test41Init) (dx : ℝ) (hdx : 0 < dx),
      ball test41Init b.rIn ⊆ swOpenDomain 9.81 ∧
      test41Init ∈ closedBall test41Init (b.rIn / 2) ∧
      let G_loc := smoothCutoffField b (swODEField 9.81 (fun _ ↦ 1))
      ∀ W ∈ closedBall test41Init (b.rIn / 2),
        (∀ x ∈ Icc 0 dx,
          controlFlow G_loc dx W x ∈ swOpenDomain 9.81 ∧
          HasDerivWithinAt (controlFlow G_loc dx W)
            (swODEField 9.81 (fun _ ↦ 1) x (controlFlow G_loc dx W x)) (Icc 0 dx) x ∧
          controlFlow G_loc dx W x 1 = W 1) ∧
        (∀ x : ℝ, adjointVar G_loc dx W hdx.le 1 x = WithLp.toLp 2 ![0, dx - x]) ∧
        (∀ x ∈ Icc 0 dx, HasDerivAt (fun τ ↦ adjointVar G_loc dx W hdx.le 0 τ 0)
          (-1 - fderiv ℝ (swODEField 9.81 (fun _ ↦ 1) x)
            (controlFlow G_loc dx W x) (EuclideanSpace.single 0 1) 0 *
              adjointVar G_loc dx W hdx.le 0 x 0) x) ∧
        (adjointMatrix G_loc dx W hdx.le 0).det = dx * adjointVar G_loc dx W hdx.le 0 0 0 ∧
        (adjointMatrix G_loc dx W hdx.le 0).det ≠ 0 ∧
        newtonControlStep G_loc dx hdx.le W W 0 =
          W 0 - (dx / adjointVar G_loc dx W hdx.le 0 0 0) *
            (controlFunctional G_loc dx W 0 - W 0) ∧
        newtonControlIterate G_loc dx hdx.le W 1 0 =
          newtonControlIterate G_loc dx hdx.le W 0 0 -
            (dx / adjointVar G_loc dx W hdx.le 0 0 0) *
              (controlFunctional G_loc dx W 0 - W 0) ∧
        newtonControlIterate G_loc dx hdx.le W 1 1 = W 1 := by
  have hg : (0 : ℝ) < 9.81 := by norm_num
  have hΩ : IsOpen (swOpenDomain 9.81) := isOpen_swOpenDomain hg
  have hU_ref : test41Init ∈ swOpenDomain 9.81 :=
    swSubcriticalDomain_subset_swOpenDomain 9.81 test41Init_mem_swSubcriticalDomain
  have hCD : ContDiffOn ℝ 1 (swODEField 9.81 (fun _ ↦ 1) 0) (swOpenDomain 9.81) :=
    contDiffOn_swODEField hg (fun _ ↦ 1) 0
  have hG_cont : ContinuousOn (uncurry (swODEField 9.81 (fun _ ↦ 1)))
      (Icc 0 1 ×ˢ swOpenDomain 9.81) :=
    hCD.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
  have hG_smooth : ∀ τ ∈ Icc (0 : ℝ) 1,
      ContDiffOn ℝ 1 (swODEField 9.81 (fun _ ↦ 1) τ) (swOpenDomain 9.81) := fun _ _ ↦ hCD
  have hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (swODEField 9.81 (fun _ ↦ 1) p.1) p.2) (Icc 0 1 ×ˢ swOpenDomain 9.81) :=
    (hCD.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp continuousOn_snd fun _ hp ↦ hp.2
  obtain ⟨b, dx, K, _, _, hdx, _, _, _, hball_sub, hcont, hcd, hfd, hlip, hflow, _, hgrad⟩ :=
    exists_localControlModel_of_open hΩ hU_ref zero_lt_one hG_cont hG_smooth hG_fderiv
  refine ⟨b, dx, hdx, hball_sub, mem_closedBall_self (half_pos b.rIn_pos).le, ?_⟩
  intro G_loc W hW
  have hG_q : ∀ τ U, G_loc τ U 1 = 0 := smoothCutoffField_coord_eq_zero b fun _ _ ↦ rfl
  have hlam_norm := (hgrad W hW hdx.le).2.2 0
  have hlam0_ne : adjointVar G_loc dx W hdx.le 0 0 0 ≠ 0 := by
    have hcoord : |adjointVar G_loc dx W hdx.le 0 0 0 - dx| ≤ dx / 2 := by
      have h0 := PiLp.norm_apply_le (adjointVar G_loc dx W hdx.le 0 0 -
        dx • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
      simpa only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_one, Real.norm_eq_abs] using h0.trans hlam_norm
    linarith [abs_le.mp hcoord]
  refine ⟨fun x hx ↦ ⟨hball_sub (hflow W hW x hx).1, (hflow W hW x hx).2,
      controlFlow_sw_q hdx.le hcont hlip hG_q W hx⟩,
    adjointVar_sw_one hdx.le hcont hcd hfd hlip hG_q W, fun x hx ↦ ?_,
    adjointMatrix_sw_det hdx.le hcont hcd hfd hlip hG_q W, (hgrad W hW hdx.le).2.1,
    newtonControlStep_sw_zero hdx hcont hcd hfd hlip hG_q W W rfl hlam0_ne, ?_, ?_⟩
  · have hd := hasDerivAt_adjointVar_sw_zero_coord hdx.le hcont hcd hfd hlip hG_q W hx
    rwa [fderiv_smoothCutoffField_eq_of_mem_ball b _ x (hflow W hW x hx).1] at hd
  · refine newtonControlIterate_sw_succ_zero hdx hcont hcd hfd hlip hG_q W 0 fun m hm ↦ ?_
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    simpa [newtonControlIterate_zero] using hlam0_ne
  · refine newtonControlIterate_sw_invariant_q hdx hcont hcd hfd hlip hG_q W 1 fun m hm ↦ ?_
    obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
    simpa [newtonControlIterate_zero] using hlam0_ne

end NumericalWitnesses

end Papers.arxiv_2505_02047
