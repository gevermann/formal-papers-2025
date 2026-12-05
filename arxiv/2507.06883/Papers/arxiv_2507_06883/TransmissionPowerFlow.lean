module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lucca Rodrigues Pinto, Wilson de Souza Junior, Jaime Laelson Jacob, Luis Alfonso Gallego Pareja,
and Taufik Abrão, "Manifolds in Power Systems Optimization", arXiv:2507.06883 (v1),
https://arxiv.org/abs/2507.06883. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2507_06883.PenaltyMethod

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# AC Power Flow in Electric Power Transmission Systems and Euclidean Manifold Formulation

This module formalizes nodal AC power balance, the $\pi$-model transmission network admittance
matrix, the polar Newton–Raphson Jacobian subblocks, the $2n$-dimensional Euclidean power-flow
formulation, and the 3-bus transmission benchmarks from Section III (Step 1) and Section V-B
("Power Flow in Electric Power Transmission Systems") of Lucca Rodrigues Pinto, Wilson de Souza
Junior, Jaime Laelson Jacob, Luis Alfonso Gallego Pareja, and Taufik Abrão, *Manifolds in Power
Systems Optimization* (`arXiv:2507.06883v1`), under standard Lean axioms.

## Main declarations

- `PowerFlow.PiTransmissionNetwork`, `PowerFlow.piSeriesAdmittance`,
  `PowerFlow.piNodalAdmittance`, `PowerFlow.isSymm_piNodalAdmittance`,
  `PowerFlow.piNodalAdmittance_diag`, `PowerFlow.piNodalAdmittance_offDiag`.
- `PowerFlow.polarPhasor`, `PowerFlow.calcActivePower`, `PowerFlow.calcReactivePower`,
  `PowerFlow.nodalComplexPower`, `PowerFlow.nodalComplexPower_polarPhasor_eq`,
  `PowerFlow.sum_calcActivePower_piNodalAdmittance`,
  `PowerFlow.sum_calcActivePower_piNodalAdmittance_nonneg`,
  `PowerFlow.sum_calcActivePower_piNodalAdmittance_eq_zero_of_lossless`,
  `PowerFlow.unconjugatedComplexPower`, `PowerFlow.unconjugatedComplexPower_polarPhasor_eq`.
- `PowerFlow.nrBlockH`, `PowerFlow.nrBlockN`, `PowerFlow.nrBlockM`, `PowerFlow.nrBlockL`,
  `PowerFlow.hasFDerivAt_calcActivePower`, `PowerFlow.hasFDerivAt_calcReactivePower`,
  `PowerFlow.hasDerivAt_calcActivePower_angle`, `PowerFlow.hasDerivAt_calcActivePower_voltage`,
  `PowerFlow.hasDerivAt_calcReactivePower_angle`, `PowerFlow.hasDerivAt_calcReactivePower_voltage`.
- `PowerFlow.BusType`, `PowerFlow.EPTSProblem`, `PowerFlow.EPTSState`,
  `PowerFlow.finrank_eptsState`, `PowerFlow.eptsVoltage`, `PowerFlow.eptsAngle`,
  `PowerFlow.eptsResidual`, `PowerFlow.eptsManifold`, `PowerFlow.eptsResidualCost`,
  `PowerFlow.instIsExteriorPenaltyEPTS`, `PowerFlow.mem_eptsManifold_iff_subsystem_split`,
  `PowerFlow.eptsResidualFDeriv`, `PowerFlow.hasFDerivAt_eptsResidual`,
  `PowerFlow.gradient_eptsResidualCost_ofLp`,
  `PowerFlow.gradient_eptsResidualCost_eq_zero_iff_mem_eptsManifold`.
- `PowerFlow.threeBusPiNet1`, `PowerFlow.threeBusEPTS1`,
  `PowerFlow.piNodalAdmittance_threeBusPiNet1_entries`,
  `PowerFlow.threeBusEPTS1_subsystem1_mismatches`, `PowerFlow.threeBusEPTS1StateEquiv`,
  `PowerFlow.det_residualJacobian_threeBus_eq_neg_det_nr`,
  `PowerFlow.unconjugatedComplexPower_im_ne_calcReactivePower_threeBusEPTS1`,
  `PowerFlow.threeBusExactPiNet`, `PowerFlow.threeBusExactEPTS`, `PowerFlow.threeBusExactSol`,
  `PowerFlow.threeBusExactEPTS_regular_exactness_witness`.

## Source correspondence

- `arXiv:2507.06883v1`, Section III, Step 1 (lines 548–559): `PowerFlow.polarPhasor`,
  `PowerFlow.nodalComplexPower`, `PowerFlow.nodalComplexPower_eq_diagonal_mul_conj_mulVec`,
  `PowerFlow.unconjugatedComplexPower`,
  `PowerFlow.unconjugatedComplexPower_im_ne_calcReactivePower_threeBusEPTS1`.
- `arXiv:2507.06883v1`, Section V-B (`\label{pimodel}`, `\label{Pk}`–`\label{Qk}`,
  `\label{FP:31bus}`–`\label{FP:31line}`, `\label{dP2}`–`\label{dQ3}`, `\label{manifold3}`,
  `\label{FP:grad}`, lines 1288–1498): `PowerFlow.PiTransmissionNetwork`,
  `PowerFlow.piNodalAdmittance`, `PowerFlow.calcActivePower`, `PowerFlow.calcReactivePower`,
  `PowerFlow.nrBlockH`, `PowerFlow.nrBlockN`, `PowerFlow.nrBlockM`, `PowerFlow.nrBlockL`,
  `PowerFlow.EPTSProblem`, `PowerFlow.eptsManifold`, `PowerFlow.eptsResidualCost`,
  `PowerFlow.gradient_eptsResidualCost_ofLp`, `PowerFlow.threeBusEPTS1`.

-/

@[expose] public section

open scoped Matrix

namespace Papers.«arxiv_2507_06883».PowerFlow

/-! ### Section V-B: Transmission Line $\pi$-Network and Nodal Admittance Matrix -/

section PiNetwork

/-- Single-phase per-unit equivalent AC electric power transmission network modeled by $\pi$-section
transmission lines over bus index type `B` and branch index type `L`. -/
@[ext]
structure PiTransmissionNetwork (B L : Type*) where
  /-- First endpoint bus of each transmission line `e : L`. -/
  bus1 : L → B
  /-- Second endpoint bus of each transmission line `e : L`. -/
  bus2 : L → B
  /-- Per-unit series resistance $R_e$ of each transmission line `e : L`. -/
  lineR : L → ℝ
  /-- Per-unit series inductive reactance $X_e$ of each transmission line `e : L`. -/
  lineX : L → ℝ
  /-- Total per-unit shunt charging susceptance $b_{\mathrm{shunt}, e}$ of line `e : L`, split into
  $b_{\mathrm{shunt}, e} / 2$ at `bus1 e` and `bus2 e`. -/
  lineShuntB : L → ℝ
  /-- Per-unit fixed shunt susceptance $b_k$ connected directly at bus `k : B`. -/
  busShuntB : B → ℝ

/-- Complex series admittance $y = (r + \mathrm{i} x)^{-1}$ of a transmission line with series
resistance `r : ℝ` and series reactance `x : ℝ`. -/
noncomputable def piSeriesAdmittance (r x : ℝ) : ℂ := ((r : ℂ) + (x : ℂ) * Complex.I)⁻¹

lemma piSeriesAdmittance_def :
    piSeriesAdmittance = fun r x : ℝ ↦ ((r : ℂ) + (x : ℂ) * Complex.I)⁻¹ := rfl

@[simp, grind =]
lemma piSeriesAdmittance_apply (r x : ℝ) :
    piSeriesAdmittance r x = ((r : ℂ) + (x : ℂ) * Complex.I)⁻¹ := rfl

/-- When `r ^ 2 + x ^ 2 ≠ 0`, the complex series impedance `r + x * Complex.I` is nonzero. -/
theorem piSeriesImpedance_ne_zero {r x : ℝ} (hrx : r ^ 2 + x ^ 2 ≠ 0) :
    (r : ℂ) + (x : ℂ) * Complex.I ≠ 0 := by
  intro hz
  have hre : r = 0 := by simpa using congr_arg Complex.re hz
  have him : x = 0 := by simpa using congr_arg Complex.im hz
  exact hrx (by simp [hre, him])

/-- When `r ^ 2 + x ^ 2 ≠ 0`, multiplying the series impedance `r + x * Complex.I` by
`piSeriesAdmittance r x` yields `1`. -/
theorem mul_piSeriesAdmittance {r x : ℝ} (hrx : r ^ 2 + x ^ 2 ≠ 0) :
    ((r : ℂ) + (x : ℂ) * Complex.I) * piSeriesAdmittance r x = 1 :=
  mul_inv_cancel₀ (piSeriesImpedance_ne_zero hrx)

private lemma piSeriesAdmittance_eq_div {r x : ℝ} (hrx : r ^ 2 + x ^ 2 ≠ 0) :
    piSeriesAdmittance r x =
      ((r / (r ^ 2 + x ^ 2) : ℝ) : ℂ) + ((-x / (r ^ 2 + x ^ 2) : ℝ) : ℂ) * Complex.I := by
  refine inv_eq_of_mul_eq_one_right (Complex.ext ?_ ?_)
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add, Complex.one_re]
    have hnum : r * (r / (r ^ 2 + x ^ 2)) - x * (-x / (r ^ 2 + x ^ 2)) =
        (r ^ 2 + x ^ 2) / (r ^ 2 + x ^ 2) := by ring
    rw [hnum, div_self hrx]
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      Complex.add_im, zero_add, Complex.one_im]
    ring

/-- Guarded real-part (series conductance) formula
$\mathrm{Re}((r + \mathrm{i} x)^{-1}) = r / (r^2 + x^2)$ when `r ^ 2 + x ^ 2 ≠ 0`. -/
theorem piSeriesAdmittance_re {r x : ℝ} (hrx : r ^ 2 + x ^ 2 ≠ 0) :
    (piSeriesAdmittance r x).re = r / (r ^ 2 + x ^ 2) := by
  rw [piSeriesAdmittance_eq_div hrx]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]

/-- Guarded imaginary-part (series susceptance) formula
$\mathrm{Im}((r + \mathrm{i} x)^{-1}) = -x / (r^2 + x^2)$ when `r ^ 2 + x ^ 2 ≠ 0`. -/
theorem piSeriesAdmittance_im {r x : ℝ} (hrx : r ^ 2 + x ^ 2 ≠ 0) :
    (piSeriesAdmittance r x).im = -x / (r ^ 2 + x ^ 2) := by
  rw [piSeriesAdmittance_eq_div hrx]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add]

/-- For nonnegative series resistance `0 ≤ r` and positive inductive reactance `0 < x`, the series
conductance is nonnegative and the series susceptance is strictly negative. -/
theorem piSeriesAdmittance_re_nonneg_and_im_neg {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    0 ≤ (piSeriesAdmittance r x).re ∧ (piSeriesAdmittance r x).im < 0 := by
  have hpos : 0 < r ^ 2 + x ^ 2 := by positivity
  rw [piSeriesAdmittance_re hpos.ne', piSeriesAdmittance_im hpos.ne']
  exact ⟨div_nonneg hr hpos.le, div_neg_of_neg_of_pos (neg_neg_of_pos hx) hpos⟩

lemma piSeriesAdmittance_re_nonneg {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    0 ≤ (piSeriesAdmittance r x).re := by
  by_cases hrx : r ^ 2 + x ^ 2 = 0
  · have hr0 : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg x]
    subst hr0; simp [piSeriesAdmittance_apply, Complex.inv_re]
  · have hpos : 0 < r ^ 2 + x ^ 2 := (add_nonneg (sq_nonneg r) (sq_nonneg x)).lt_of_ne' hrx
    rw [piSeriesAdmittance_re hrx]; exact div_nonneg hr hpos.le

lemma piSeriesAdmittance_zero_left_re (x : ℝ) : (piSeriesAdmittance 0 x).re = 0 := by
  simp [piSeriesAdmittance_apply, Complex.inv_re]

/-- Nodal bus admittance matrix $Y = G + \mathrm{i} B$ assembled from a $\pi$-model transmission
network `net : PiTransmissionNetwork B L`. -/
noncomputable def piNodalAdmittance {B L : Type*} [Fintype L]
    (net : PiTransmissionNetwork B L) : Matrix B B ℂ := fun k m ↦ by
  classical exact (if k = m then (net.busShuntB k : ℂ) * Complex.I else 0) + ∑ e : L,
      ((((if k = net.bus1 e then (1 : ℂ) else 0) - (if k = net.bus2 e then (1 : ℂ) else 0)) *
        ((if m = net.bus1 e then (1 : ℂ) else 0) - (if m = net.bus2 e then (1 : ℂ) else 0))) *
          piSeriesAdmittance (net.lineR e) (net.lineX e) + if k = m then
          ((if k = net.bus1 e then (1 : ℂ) else 0) + (if k = net.bus2 e then (1 : ℂ) else 0)) *
            ((net.lineShuntB e : ℂ) / 2) * Complex.I else 0)

lemma piNodalAdmittance_def {B L : Type*} [Fintype L] (net : PiTransmissionNetwork B L) :
    piNodalAdmittance net = fun k m ↦ by
      classical exact (if k = m then (net.busShuntB k : ℂ) * Complex.I else 0) + ∑ e : L,
        ((((if k = net.bus1 e then (1 : ℂ) else 0) - (if k = net.bus2 e then (1 : ℂ) else 0)) *
          ((if m = net.bus1 e then (1 : ℂ) else 0) - (if m = net.bus2 e then (1 : ℂ) else 0))) *
            piSeriesAdmittance (net.lineR e) (net.lineX e) + if k = m then
            ((if k = net.bus1 e then (1 : ℂ) else 0) + (if k = net.bus2 e then (1 : ℂ) else 0)) *
              ((net.lineShuntB e : ℂ) / 2) * Complex.I else 0) := rfl

@[simp, grind =]
lemma piNodalAdmittance_apply {B L : Type*} [Fintype L] [DecidableEq B]
    (net : PiTransmissionNetwork B L) (k m : B) :
    piNodalAdmittance net k m = (if k = m then (net.busShuntB k : ℂ) * Complex.I else 0) + ∑ e : L,
        ((((if k = net.bus1 e then (1 : ℂ) else 0) - (if k = net.bus2 e then (1 : ℂ) else 0)) *
          ((if m = net.bus1 e then (1 : ℂ) else 0) - (if m = net.bus2 e then (1 : ℂ) else 0))) *
            piSeriesAdmittance (net.lineR e) (net.lineX e) + if k = m then
            ((if k = net.bus1 e then (1 : ℂ) else 0) + (if k = net.bus2 e then (1 : ℂ) else 0)) *
              ((net.lineShuntB e : ℂ) / 2) * Complex.I else 0) := by
  simp only [piNodalAdmittance]; congr 1
  · split_ifs <;> rfl
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1; (· congr 1; congr 1 <;> (split_ifs <;> rfl)); split_ifs <;> simp_all

/-- The nodal bus admittance matrix of any $\pi$-transmission network is complex-symmetric
($Y^T = Y$, i.e., $Y_{mk} = Y_{km}$ for all buses `k, m`). -/
theorem isSymm_piNodalAdmittance {B L : Type*} [Fintype L]
    (net : PiTransmissionNetwork B L) : (piNodalAdmittance net).IsSymm := by
  classical
  ext k m; simp only [Matrix.transpose_apply, piNodalAdmittance_apply]; congr 1
  · by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm, Ne.symm hkm]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hkm : k = m
    · subst hkm; ring
    · simp only [hkm, Ne.symm hkm, ↓reduceIte, add_zero]; ring

/-- Explicit self-admittance (diagonal) formula for `piNodalAdmittance` when no branch is a
self-loop (`∀ e, net.bus1 e ≠ net.bus2 e`). -/
theorem piNodalAdmittance_diag {B L : Type*} [Fintype L] [DecidableEq B]
    {net : PiTransmissionNetwork B L} (hloop : ∀ e, net.bus1 e ≠ net.bus2 e) (k : B) :
    piNodalAdmittance net k k =
      (net.busShuntB k : ℂ) * Complex.I +
        ∑ e : L,
          if k = net.bus1 e ∨ k = net.bus2 e then
            piSeriesAdmittance (net.lineR e) (net.lineX e) +
              ((net.lineShuntB e : ℂ) / 2) * Complex.I
          else 0 := by
  rw [piNodalAdmittance_apply]; simp only [↓reduceIte]; congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hne := hloop e
  by_cases h1 : k = net.bus1 e <;> by_cases h2 : k = net.bus2 e
  · exact False.elim (hne (h1.symm.trans h2))
  · simp only [h1, hne, ↓reduceIte, true_or]; ring
  · simp only [h2, Ne.symm hne, ↓reduceIte, or_true]; ring
  · simp [h1, h2]

/-- Explicit mutual-admittance (off-diagonal) formula for `piNodalAdmittance`: for distinct buses
`k ≠ m`, $Y_{km}$ is the negated sum of series admittances over all lines connecting `k` and `m`. -/
theorem piNodalAdmittance_offDiag {B L : Type*} [Fintype L] [DecidableEq B]
    (net : PiTransmissionNetwork B L) {k m : B} (hkm : k ≠ m) :
    piNodalAdmittance net k m =
      -∑ e : L,
        if (k = net.bus1 e ∧ m = net.bus2 e) ∨ (k = net.bus2 e ∧ m = net.bus1 e) then
          piSeriesAdmittance (net.lineR e) (net.lineX e)
        else 0 := by
  simp only [piNodalAdmittance_apply, hkm, ↓reduceIte, zero_add, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hku : k = net.bus1 e
  · subst hku
    have hmu : m ≠ net.bus1 e := hkm.symm
    by_cases hmv : m = net.bus2 e
    · subst hmv; simp only [hkm, hkm.symm, ↓reduceIte, and_self, true_or]; ring
    · by_cases hkv : net.bus1 e = net.bus2 e <;> simp [hkv, hmu, hmv]
  · by_cases hkv : k = net.bus2 e
    · subst hkv
      have hmv : m ≠ net.bus2 e := hkm.symm
      by_cases hmu : m = net.bus1 e
      · subst hmu; simp only [hku, Ne.symm hku, ↓reduceIte, and_self, or_true]; ring
      · simp [hku, hmu, hmv]
    · simp [hku, hkv]

end PiNetwork

/-! ### Section III Step 1 & Section V-B: Polar AC Power Balance and Complex Phasor Identities -/

section PolarPower

variable {B : Type*}

/-- Complex bus voltage phasor $V_k e^{\mathrm{i} \theta_k}$ associated with voltage magnitudes
`v : B → ℝ` and phase angles `θ : B → ℝ` at bus `k : B`. -/
noncomputable def polarPhasor (v θ : B → ℝ) (k : B) : ℂ :=
  (v k : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I)

lemma polarPhasor_def (v θ : B → ℝ) :
    polarPhasor v θ = fun k ↦ (v k : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I) := rfl

@[simp, grind =] lemma polarPhasor_apply (v θ : B → ℝ) (k : B) :
    polarPhasor v θ k = (v k : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I) := rfl

lemma norm_polarPhasor (v θ : B → ℝ) (k : B) : ‖polarPhasor v θ k‖ = |v k| := by
  simp [polarPhasor_apply, Complex.norm_exp_ofReal_mul_I]

lemma polarPhasor_mul_star (v θ : B → ℝ) (k m : B) :
    polarPhasor v θ k * star (polarPhasor v θ m) = (v k : ℂ) * (v m : ℂ) *
      ((Real.cos (θ k - θ m) : ℂ) + (Real.sin (θ k - θ m) : ℂ) * Complex.I) := by
  simp only [polarPhasor_apply, RCLike.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, mul_neg]
  calc (v k : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I) *
        ((v m : ℂ) * Complex.exp (-((θ m : ℂ) * Complex.I)))
      = (v k : ℂ) * (v m : ℂ) *
          (Complex.exp ((θ k : ℂ) * Complex.I) * Complex.exp (-((θ m : ℂ) * Complex.I))) := by ring
    _ = (v k : ℂ) * (v m : ℂ) * Complex.exp (((θ k - θ m : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
    _ = (v k : ℂ) * (v m : ℂ) *
          ((Real.cos (θ k - θ m) : ℂ) + (Real.sin (θ k - θ m) : ℂ) * Complex.I) := by
          rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

section FintypeBus
variable [Fintype B]

/-- Calculated net active power injection $P_k(V, \theta) = V_k \sum_m V_m (G_{km} \cos \theta_{km}
+ B_{km} \sin \theta_{km})$ at bus `k : B` for nodal admittance matrix `Y = G + i B`. -/
noncomputable def calcActivePower (Y : Matrix B B ℂ) (v θ : B → ℝ) (k : B) : ℝ :=
  v k * ∑ m : B, v m * ((Y k m).re * Real.cos (θ k - θ m) + (Y k m).im * Real.sin (θ k - θ m))

lemma calcActivePower_def (Y : Matrix B B ℂ) (v θ : B → ℝ) : calcActivePower Y v θ = fun k ↦
    v k * ∑ m : B, v m * ((Y k m).re * Real.cos (θ k - θ m) + (Y k m).im * Real.sin (θ k - θ m)) :=
  rfl

@[simp, grind =] lemma calcActivePower_apply (Y : Matrix B B ℂ) (v θ : B → ℝ) (k : B) :
    calcActivePower Y v θ k =
      v k * ∑ m : B, v m *
        ((Y k m).re * Real.cos (θ k - θ m) + (Y k m).im * Real.sin (θ k - θ m)) := rfl

/-- Calculated net reactive power injection
$Q_k(V, \theta) = V_k \sum_m V_m (G_{km} \sin \theta_{km} - B_{km} \cos \theta_{km})$ at bus
`k : B` for nodal admittance matrix `Y = G + i B`. -/
noncomputable def calcReactivePower (Y : Matrix B B ℂ) (v θ : B → ℝ) (k : B) : ℝ :=
  v k * ∑ m : B, v m * ((Y k m).re * Real.sin (θ k - θ m) - (Y k m).im * Real.cos (θ k - θ m))

lemma calcReactivePower_def (Y : Matrix B B ℂ) (v θ : B → ℝ) : calcReactivePower Y v θ = fun k ↦
    v k * ∑ m : B, v m * ((Y k m).re * Real.sin (θ k - θ m) - (Y k m).im * Real.cos (θ k - θ m)) :=
  rfl

@[simp, grind =] lemma calcReactivePower_apply (Y : Matrix B B ℂ) (v θ : B → ℝ) (k : B) :
    calcReactivePower Y v θ k =
      v k * ∑ m : B, v m *
        ((Y k m).re * Real.sin (θ k - θ m) - (Y k m).im * Real.cos (θ k - θ m)) := rfl

/-- Physically exact nodal complex power injection vector $S_k = V_k \overline{(Y V)_k}$. -/
noncomputable def nodalComplexPower (Y : Matrix B B ℂ) (V : B → ℂ) (k : B) : ℂ :=
  V k * star ((Y *ᵥ V) k)

lemma nodalComplexPower_def (Y : Matrix B B ℂ) (V : B → ℂ) :
    nodalComplexPower Y V = fun k ↦ V k * star ((Y *ᵥ V) k) := rfl

@[simp, grind =] lemma nodalComplexPower_apply (Y : Matrix B B ℂ) (V : B → ℂ) (k : B) :
    nodalComplexPower Y V k = V k * star ((Y *ᵥ V) k) := rfl

/-- Matrix-vector form of `nodalComplexPower`:
$\mathbf{S} = \mathrm{diag}(\mathbf{V}) \mathbf{Y}^* \mathbf{V}^*$. -/
theorem nodalComplexPower_eq_diagonal_mul_conj_mulVec [DecidableEq B]
    (Y : Matrix B B ℂ) (V : B → ℂ) :
    nodalComplexPower Y V = (Matrix.diagonal V * Y.map star) *ᵥ star V := by
  ext k; rw [nodalComplexPower_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  simp [Matrix.mulVec, dotProduct]

/-- **Phasor-to-polar nodal power identity**: evaluating `nodalComplexPower Y` on polar voltage
phasors `polarPhasor v θ` recovers `calcActivePower Y v θ k + calcReactivePower Y v θ k * I`. -/
theorem nodalComplexPower_polarPhasor_eq (Y : Matrix B B ℂ) (v θ : B → ℝ) (k : B) :
    nodalComplexPower Y (polarPhasor v θ) k =
      (calcActivePower Y v θ k : ℂ) + (calcReactivePower Y v θ k : ℂ) * Complex.I := by
  rw [nodalComplexPower_apply, calcActivePower_apply, calcReactivePower_apply]
  have hmulVec : (Y *ᵥ polarPhasor v θ) k = ∑ m : B, Y k m * polarPhasor v θ m := rfl
  rw [hmulVec, star_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsplit : polarPhasor v θ k * star (Y k m * polarPhasor v θ m) =
      (polarPhasor v θ k * star (polarPhasor v θ m)) * star (Y k m) := by rw [star_mul']; ring
  rw [hsplit, polarPhasor_mul_star]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      RCLike.star_def, Complex.conj_re, Complex.conj_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add]; ring
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      RCLike.star_def, Complex.conj_re, Complex.conj_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add]; ring

/-- Real-part corollary:
`(nodalComplexPower Y (polarPhasor v θ) k).re = calcActivePower Y v θ k`. -/
theorem nodalComplexPower_polarPhasor_re (Y : Matrix B B ℂ) (v θ : B → ℝ) (k : B) :
    (nodalComplexPower Y (polarPhasor v θ) k).re = calcActivePower Y v θ k := by
  rw [nodalComplexPower_polarPhasor_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]

/-- Imaginary-part corollary:
`(nodalComplexPower Y (polarPhasor v θ) k).im = calcReactivePower Y v θ k`. -/
theorem nodalComplexPower_polarPhasor_im (Y : Matrix B B ℂ) (v θ : B → ℝ) (k : B) :
    (nodalComplexPower Y (polarPhasor v θ) k).im = calcReactivePower Y v θ k := by
  rw [nodalComplexPower_polarPhasor_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add]

private lemma shunt_quad_re (c : ℝ) (z : ℂ) :
    (z * star ((c : ℂ) * Complex.I) * star z).re = 0 := by
  simp only [RCLike.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring

private noncomputable def branchAdmittanceTerm [DecidableEq B] (u v : B) (y : ℂ) (bsh : ℝ)
    (k m : B) : ℂ :=
  (((if k = u then (1 : ℂ) else 0) - (if k = v then (1 : ℂ) else 0)) *
    ((if m = u then (1 : ℂ) else 0) - (if m = v then (1 : ℂ) else 0))) * y +
    if k = m then
      ((if k = u then (1 : ℂ) else 0) + (if k = v then (1 : ℂ) else 0)) *
        ((bsh : ℂ) / 2) * Complex.I else 0

private lemma branchQuadForm_re [DecidableEq B] (W : B → ℂ) (u v : B) (y : ℂ) (bsh : ℝ) :
    (∑ k : B, ∑ m : B,
      (W k * star (branchAdmittanceTerm u v y bsh k m) * star (W m)).re) =
      y.re * ‖W u - W v‖ ^ 2 := by
  have hterm : ∀ k m : B,
      (W k * star (branchAdmittanceTerm u v y bsh k m) * star (W m)).re =
      (star y * ((((if k = u then (1 : ℂ) else 0) - (if k = v then (1 : ℂ) else 0)) * W k) *
        (((if m = u then (1 : ℂ) else 0) - (if m = v then (1 : ℂ) else 0)) *
          star (W m)))).re := by
    intro k m; dsimp only [branchAdmittanceTerm]
    rw [star_add, mul_add, add_mul, Complex.add_re]
    have hsh : (W k * star (if k = m then
          ((if k = u then (1 : ℂ) else 0) + (if k = v then (1 : ℂ) else 0)) *
            ((bsh : ℂ) / 2) * Complex.I else 0) * star (W m)).re = 0 := by
      by_cases hkm : k = m
      · subst hkm; simp only [↓reduceIte]
        have hc : ((if k = u then (1 : ℂ) else 0) + (if k = v then (1 : ℂ) else 0)) *
            ((bsh : ℂ) / 2) = ((((if k = u then (1 : ℝ) else 0) + (if k = v then (1 : ℝ) else 0)) *
              (bsh / 2) : ℝ) : ℂ) := by push_cast; split_ifs <;> simp
        rw [hc]; exact shunt_quad_re _ (W k)
      · simp [hkm]
    rw [hsh, add_zero]; congr 1; rw [star_mul', star_mul']
    have hu1 : star ((if k = u then (1 : ℂ) else 0) - (if k = v then (1 : ℂ) else 0)) =
        (if k = u then (1 : ℂ) else 0) - (if k = v then (1 : ℂ) else 0) := by split_ifs <;> simp
    have hu2 : star ((if m = u then (1 : ℂ) else 0) - (if m = v then (1 : ℂ) else 0)) =
        (if m = u then (1 : ℂ) else 0) - (if m = v then (1 : ℂ) else 0) := by split_ifs <;> simp
    rw [hu1, hu2]; ring
  simp_rw [hterm, ← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  have hd1 : (∑ k : B, ((if k = u then (1 : ℂ) else 0) - (if k = v then (1 : ℂ) else 0)) * W k) =
      W u - W v := by simp [sub_mul, Finset.sum_sub_distrib]
  have hd2 : (∑ m : B,
      ((if m = u then (1 : ℂ) else 0) - (if m = v then (1 : ℂ) else 0)) * star (W m)) =
      star (W u - W v) := by simp [sub_mul, Finset.sum_sub_distrib]
  rw [hd1, hd2]
  let z : ℂ := W u - W v
  change (star y * (z * star z)).re = y.re * ‖z‖ ^ 2
  rw [sq, Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
  simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Network-wide active power loss identity** for a $\pi$-model transmission network: the sum of
net injected active powers across all buses equals the sum of series ohmic losses
$\mathrm{Re}(y_e) \|V_{u_e} - V_{v_e}\|^2$ across all transmission lines `e : L`. -/
theorem sum_calcActivePower_piNodalAdmittance {L : Type*} [Fintype L]
    (net : PiTransmissionNetwork B L) (v θ : B → ℝ) :
    ∑ k : B, calcActivePower (piNodalAdmittance net) v θ k =
      ∑ e : L, (piSeriesAdmittance (net.lineR e) (net.lineX e)).re *
        ‖polarPhasor v θ (net.bus1 e) - polarPhasor v θ (net.bus2 e)‖ ^ 2 := by
  classical
  let W : B → ℂ := polarPhasor v θ
  have hk : ∀ k : B, calcActivePower (piNodalAdmittance net) v θ k =
      ∑ m : B, (W k * star (piNodalAdmittance net k m) * star (W m)).re := by
    intro k
    rw [← nodalComplexPower_polarPhasor_re (piNodalAdmittance net) v θ k, nodalComplexPower_apply]
    have hmv : (piNodalAdmittance net *ᵥ W) k = ∑ m : B, piNodalAdmittance net k m * W m := rfl
    rw [hmv, star_sum, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [star_mul', mul_assoc]
  have hrow : ∀ k m : B,
      (W k * star (piNodalAdmittance net k m) * star (W m)).re =
        ∑ e : L,
          (W k * star (branchAdmittanceTerm (net.bus1 e) (net.bus2 e)
            (piSeriesAdmittance (net.lineR e) (net.lineX e)) (net.lineShuntB e) k m) *
            star (W m)).re := by
    intro k m
    rw [piNodalAdmittance_apply]
    change (W k * star ((if k = m then (net.busShuntB k : ℂ) * Complex.I else 0) +
      ∑ e : L, branchAdmittanceTerm (net.bus1 e) (net.bus2 e)
        (piSeriesAdmittance (net.lineR e) (net.lineX e)) (net.lineShuntB e) k m) *
      star (W m)).re = _
    rw [star_add, star_sum, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Complex.add_re,
      Complex.re_sum]
    have hbus : (W k * star (if k = m then (net.busShuntB k : ℂ) * Complex.I else 0) *
        star (W m)).re = 0 := by
      by_cases hkm : k = m
      · subst hkm; simp only [↓reduceIte]; exact shunt_quad_re _ (W k)
      · simp [hkm]
    rw [hbus, zero_add]
  simp_rw [hk, hrow]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  exact branchQuadForm_re W (net.bus1 e) (net.bus2 e)
    (piSeriesAdmittance (net.lineR e) (net.lineX e)) (net.lineShuntB e)

/-- When all transmission line resistances are nonnegative (`∀ e, 0 ≤ net.lineR e`), total net
active power injected across the transmission network is nonnegative. -/
theorem sum_calcActivePower_piNodalAdmittance_nonneg {L : Type*} [Fintype L]
    {net : PiTransmissionNetwork B L} (hR : ∀ e, 0 ≤ net.lineR e) (v θ : B → ℝ) :
    0 ≤ ∑ k : B, calcActivePower (piNodalAdmittance net) v θ k := by
  rw [sum_calcActivePower_piNodalAdmittance]
  exact Finset.sum_nonneg fun e _ ↦
    mul_nonneg (piSeriesAdmittance_re_nonneg (hR e) (net.lineX e)) (sq_nonneg _)

/-- **Exact lossless active power conservation**: on a lossless transmission network
(`∀ e, net.lineR e = 0`), the net active power injections across all buses sum to zero. -/
theorem sum_calcActivePower_piNodalAdmittance_eq_zero_of_lossless {L : Type*} [Fintype L]
    {net : PiTransmissionNetwork B L} (hR : ∀ e, net.lineR e = 0) (v θ : B → ℝ) :
    ∑ k : B, calcActivePower (piNodalAdmittance net) v θ k = 0 := by
  rw [sum_calcActivePower_piNodalAdmittance]
  exact Finset.sum_eq_zero fun e _ ↦ by rw [hR e, piSeriesAdmittance_zero_left_re, zero_mul]

/-- Unconjugated matrix expression $\mathrm{diag}(\mathbf{V}) \mathbf{Y} \mathbf{V}^*$ written in
Section III, Step 1 of `arXiv:2507.06883v1` (omitting conjugation on the admittance matrix `Y`). -/
noncomputable def unconjugatedComplexPower (Y : Matrix B B ℂ) (V : B → ℂ) : B → ℂ :=
  by classical exact (Matrix.diagonal V * Y) *ᵥ star V

lemma unconjugatedComplexPower_def (Y : Matrix B B ℂ) (V : B → ℂ) :
    unconjugatedComplexPower Y V = by classical exact (Matrix.diagonal V * Y) *ᵥ star V := rfl

lemma unconjugatedComplexPower_eq_diagonal_mul_mulVec [DecidableEq B]
    (Y : Matrix B B ℂ) (V : B → ℂ) :
    unconjugatedComplexPower Y V = (Matrix.diagonal V * Y) *ᵥ star V := by
  ext k; simp only [unconjugatedComplexPower, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

@[simp, grind =]
lemma unconjugatedComplexPower_apply (Y : Matrix B B ℂ) (V : B → ℂ) (k : B) :
    unconjugatedComplexPower Y V k = V k * (Y *ᵥ star V) k := by
  classical rw [unconjugatedComplexPower_eq_diagonal_mul_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal]

/-- Polar expansion of `unconjugatedComplexPower`: omitting conjugation on `Y` negates every
susceptance term `(Y k m).im` relative to `calcActivePower` and `calcReactivePower`. -/
theorem unconjugatedComplexPower_polarPhasor_eq (Y : Matrix B B ℂ) (v θ : B → ℝ) (k : B) :
    unconjugatedComplexPower Y (polarPhasor v θ) k =
      ((v k * ∑ m : B, v m * ((Y k m).re * Real.cos (θ k - θ m) -
          (Y k m).im * Real.sin (θ k - θ m)) : ℝ) : ℂ) +
        ((v k * ∑ m : B, v m * ((Y k m).re * Real.sin (θ k - θ m) +
          (Y k m).im * Real.cos (θ k - θ m)) : ℝ) : ℂ) * Complex.I := by
  have hrel : unconjugatedComplexPower Y (polarPhasor v θ) k =
      nodalComplexPower (Y.map star) (polarPhasor v θ) k := by
    simp [nodalComplexPower_apply, unconjugatedComplexPower_apply, Matrix.mulVec, dotProduct]
  rw [hrel, nodalComplexPower_polarPhasor_eq]
  apply Complex.ext
  · simp only [calcActivePower_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Matrix.map_apply, RCLike.star_def, Complex.conj_re, Complex.conj_im]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
  · simp only [calcReactivePower_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
      Matrix.map_apply, RCLike.star_def, Complex.conj_re, Complex.conj_im]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring

end FintypeBus
end PolarPower

/-! ### Section V-B: Analytic Partial Derivatives and Newton–Raphson Jacobian Subblocks -/

section NRJacobian

private lemma hasFDerivAt_function_update_eval {B : Type*} [DecidableEq B]
    (f : B → ℝ) (m j : B) :
    HasFDerivAt (fun t : ℝ ↦ Function.update f m t j)
      (if j = m then ContinuousLinearMap.id ℝ ℝ else 0) (f m) := by
  by_cases hjm : j = m
  · subst hjm; simp only [Function.update_self, ↓reduceIte]; exact hasFDerivAt_id (f j)
  · simp only [Function.update_of_ne hjm, hjm, ↓reduceIte]; exact hasFDerivAt_const (f j) (f m)

variable {B : Type*} [Fintype B]

/-- Newton–Raphson active-power / angle Jacobian block $H_{km} = \frac{\partial P_k}{\partial
\theta_m}$. -/
noncomputable def nrBlockH (Y : Matrix B B ℂ) (v θ : B → ℝ) : Matrix B B ℝ :=
  fun k m ↦ by
    classical
    exact if k = m then -calcReactivePower Y v θ k - v k ^ 2 * (Y k k).im
    else v k * v m * ((Y k m).re * Real.sin (θ k - θ m) - (Y k m).im * Real.cos (θ k - θ m))

lemma nrBlockH_def (Y : Matrix B B ℂ) (v θ : B → ℝ) : nrBlockH Y v θ =
    fun k m ↦ by
      classical
      exact if k = m then -calcReactivePower Y v θ k - v k ^ 2 * (Y k k).im
      else v k * v m * ((Y k m).re * Real.sin (θ k - θ m) - (Y k m).im * Real.cos (θ k - θ m)) :=
  rfl

@[simp, grind =]
lemma nrBlockH_apply [DecidableEq B] (Y : Matrix B B ℂ) (v θ : B → ℝ) (k m : B) :
    nrBlockH Y v θ k m = if k = m then -calcReactivePower Y v θ k - v k ^ 2 * (Y k k).im
      else v k * v m * ((Y k m).re * Real.sin (θ k - θ m) - (Y k m).im * Real.cos (θ k - θ m)) := by
  simp only [nrBlockH]; split_ifs <;> rfl

/-- Newton–Raphson active-power / voltage-magnitude Jacobian block
$N_{km} = \frac{\partial P_k}{\partial V_m}$ (valid at all $V_k \in \mathbb{R}$, including $0$). -/
noncomputable def nrBlockN (Y : Matrix B B ℂ) (v θ : B → ℝ) : Matrix B B ℝ :=
  fun k m ↦ by
    classical
    exact if k = m then v k * (Y k k).re +
      ∑ j : B, v j * ((Y k j).re * Real.cos (θ k - θ j) + (Y k j).im * Real.sin (θ k - θ j))
    else v k * ((Y k m).re * Real.cos (θ k - θ m) + (Y k m).im * Real.sin (θ k - θ m))

lemma nrBlockN_def (Y : Matrix B B ℂ) (v θ : B → ℝ) : nrBlockN Y v θ =
    fun k m ↦ by
      classical
      exact if k = m then v k * (Y k k).re +
        ∑ j : B, v j * ((Y k j).re * Real.cos (θ k - θ j) + (Y k j).im * Real.sin (θ k - θ j))
      else v k * ((Y k m).re * Real.cos (θ k - θ m) + (Y k m).im * Real.sin (θ k - θ m)) := rfl

@[simp, grind =]
lemma nrBlockN_apply [DecidableEq B] (Y : Matrix B B ℂ) (v θ : B → ℝ) (k m : B) :
    nrBlockN Y v θ k m = if k = m then v k * (Y k k).re +
        ∑ j : B, v j * ((Y k j).re * Real.cos (θ k - θ j) + (Y k j).im * Real.sin (θ k - θ j))
      else v k * ((Y k m).re * Real.cos (θ k - θ m) + (Y k m).im * Real.sin (θ k - θ m)) := by
  simp only [nrBlockN]; split_ifs <;> rfl

/-- Newton–Raphson reactive-power / angle Jacobian block $M_{km} = \frac{\partial Q_k}{\partial
\theta_m}$. -/
noncomputable def nrBlockM (Y : Matrix B B ℂ) (v θ : B → ℝ) : Matrix B B ℝ :=
  fun k m ↦ by
    classical
    exact if k = m then calcActivePower Y v θ k - v k ^ 2 * (Y k k).re
    else -(v k * v m * ((Y k m).re * Real.cos (θ k - θ m) + (Y k m).im * Real.sin (θ k - θ m)))

lemma nrBlockM_def (Y : Matrix B B ℂ) (v θ : B → ℝ) : nrBlockM Y v θ =
    fun k m ↦ by
      classical
      exact if k = m then calcActivePower Y v θ k - v k ^ 2 * (Y k k).re
      else -(v k * v m *
        ((Y k m).re * Real.cos (θ k - θ m) + (Y k m).im * Real.sin (θ k - θ m))) := rfl

@[simp, grind =]
lemma nrBlockM_apply [DecidableEq B] (Y : Matrix B B ℂ) (v θ : B → ℝ) (k m : B) :
    nrBlockM Y v θ k m = if k = m then calcActivePower Y v θ k - v k ^ 2 * (Y k k).re
      else -(v k * v m *
        ((Y k m).re * Real.cos (θ k - θ m) + (Y k m).im * Real.sin (θ k - θ m))) := by
  simp only [nrBlockM]; split_ifs <;> rfl

/-- Newton–Raphson reactive-power / voltage-magnitude Jacobian block
$L_{km} = \frac{\partial Q_k}{\partial V_m}$ (valid at all $V_k \in \mathbb{R}$, including $0$). -/
noncomputable def nrBlockL (Y : Matrix B B ℂ) (v θ : B → ℝ) : Matrix B B ℝ :=
  fun k m ↦ by
    classical
    exact if k = m then -v k * (Y k k).im +
      ∑ j : B, v j * ((Y k j).re * Real.sin (θ k - θ j) - (Y k j).im * Real.cos (θ k - θ j))
    else v k * ((Y k m).re * Real.sin (θ k - θ m) - (Y k m).im * Real.cos (θ k - θ m))

lemma nrBlockL_def (Y : Matrix B B ℂ) (v θ : B → ℝ) : nrBlockL Y v θ =
    fun k m ↦ by
      classical
      exact if k = m then -v k * (Y k k).im +
        ∑ j : B, v j * ((Y k j).re * Real.sin (θ k - θ j) - (Y k j).im * Real.cos (θ k - θ j))
      else v k * ((Y k m).re * Real.sin (θ k - θ m) - (Y k m).im * Real.cos (θ k - θ m)) := rfl

@[simp, grind =]
lemma nrBlockL_apply [DecidableEq B] (Y : Matrix B B ℂ) (v θ : B → ℝ) (k m : B) :
    nrBlockL Y v θ k m = if k = m then -v k * (Y k k).im +
        ∑ j : B, v j * ((Y k j).re * Real.sin (θ k - θ j) - (Y k j).im * Real.cos (θ k - θ j))
      else v k * ((Y k m).re * Real.sin (θ k - θ m) - (Y k m).im * Real.cos (θ k - θ m)) := by
  simp only [nrBlockL]; split_ifs <;> rfl

/-- Fréchet chain rule for `calcActivePower Y`: if `vMap, θMap : E → B → ℝ` have componentwise
Fréchet derivatives `dv, dθ : B → E →L[ℝ] ℝ` at `x : E`, then `y ↦ calcActivePower Y (vMap y)
(θMap y) k` has Fréchet derivative $\sum_m (H_{km} \, d\theta_m + N_{km} \, dV_m)$ at `x`. -/
theorem hasFDerivAt_calcActivePower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Matrix B B ℂ) {vMap θMap : E → B → ℝ} {dv dθ : B → E →L[ℝ] ℝ} {x : E}
    (hdv : ∀ m, HasFDerivAt (fun y ↦ vMap y m) (dv m) x)
    (hdθ : ∀ m, HasFDerivAt (fun y ↦ θMap y m) (dθ m) x) (k : B) :
    HasFDerivAt (fun y ↦ calcActivePower Y (vMap y) (θMap y) k)
      (∑ m : B, (nrBlockH Y (vMap x) (θMap x) k m • dθ m +
        nrBlockN Y (vMap x) (θMap x) k m • dv m)) x := by
  classical
  have hterm : ∀ j : B,
      HasFDerivAt
        (fun y ↦ vMap y j * ((Y k j).re * Real.cos (θMap y k - θMap y j) +
          (Y k j).im * Real.sin (θMap y k - θMap y j)))
        (((Y k j).re * Real.cos (θMap x k - θMap x j) +
            (Y k j).im * Real.sin (θMap x k - θMap x j)) • dv j +
          vMap x j • (((Y k j).re * (-Real.sin (θMap x k - θMap x j))) • (dθ k - dθ j) +
            ((Y k j).im * Real.cos (θMap x k - θMap x j)) • (dθ k - dθ j))) x := by
    intro j
    have hdiff := (hdθ k).fun_sub (hdθ j)
    have hcos := ((Real.hasDerivAt_cos (θMap x k - θMap x j)).comp_hasFDerivAt x hdiff).const_mul
      (Y k j).re
    have hsin := ((Real.hasDerivAt_sin (θMap x k - θMap x j)).comp_hasFDerivAt x hdiff).const_mul
      (Y k j).im
    refine ((hdv j).fun_mul (hcos.fun_add hsin)).congr_fderiv ?_
    ext w
    simp only [Function.comp_apply, add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  refine ((hdv k).fun_mul (HasFDerivAt.fun_sum fun j _ ↦ hterm j)).congr_fderiv ?_
  ext w
  simp only [sum_apply, add_apply, sub_apply, smul_apply, smul_eq_mul, nrBlockH_apply,
    nrBlockN_apply, calcReactivePower_apply]
  have hdvk :
      (∑ j : B, vMap x j * ((Y k j).re * Real.cos (θMap x k - θMap x j) +
          (Y k j).im * Real.sin (θMap x k - θMap x j))) * (dv k) w =
        ∑ m : B, (if k = m then (∑ i : B, vMap x i * ((Y k i).re * Real.cos (θMap x k - θMap x i) +
            (Y k i).im * Real.sin (θMap x k - θMap x i))) * (dv m) w else 0) := by
    simp [Finset.sum_ite_eq]
  have hdθk :
      ∀ j : B, vMap x k * (vMap x j *
          (((Y k j).re * -Real.sin (θMap x k - θMap x j)) * ((dθ k) w - (dθ j) w) +
            ((Y k j).im * Real.cos (θMap x k - θMap x j)) * ((dθ k) w - (dθ j) w))) =
        (-vMap x k * (vMap x j * ((Y k j).re * Real.sin (θMap x k - θMap x j) -
            (Y k j).im * Real.cos (θMap x k - θMap x j)))) * (dθ k) w +
        (vMap x k * vMap x j * ((Y k j).re * Real.sin (θMap x k - θMap x j) -
            (Y k j).im * Real.cos (θMap x k - θMap x j))) * (dθ j) w := fun _ ↦ by ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _, Finset.sum_add_distrib]
  simp_rw [hdθk, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hdθk_ite :
      (∑ j : B, -vMap x k * (vMap x j * ((Y k j).re * Real.sin (θMap x k - θMap x j) -
            (Y k j).im * Real.cos (θMap x k - θMap x j)))) * (dθ k) w =
        ∑ m : B, (if k = m then -(vMap x k * ∑ i : B, vMap x i *
            ((Y k i).re * Real.sin (θMap x k - θMap x i) -
              (Y k i).im * Real.cos (θMap x k - θMap x i))) * (dθ m) w else 0) := by
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    congr 1; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdvk, hdθk_ite]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hkm : k = m
  · subst hkm; simp only [↓reduceIte, sub_self, Real.cos_zero, Real.sin_zero]; ring
  · simp only [hkm, ↓reduceIte]; ring

/-- Fréchet chain rule for `calcReactivePower Y`, deduced from `hasFDerivAt_calcActivePower` via
the admittance phase rotation $Q_k(Y) = P_k(\mathrm{i} Y)$. -/
theorem hasFDerivAt_calcReactivePower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Matrix B B ℂ) {vMap θMap : E → B → ℝ} {dv dθ : B → E →L[ℝ] ℝ} {x : E}
    (hdv : ∀ m, HasFDerivAt (fun y ↦ vMap y m) (dv m) x)
    (hdθ : ∀ m, HasFDerivAt (fun y ↦ θMap y m) (dθ m) x) (k : B) :
    HasFDerivAt (fun y ↦ calcReactivePower Y (vMap y) (θMap y) k)
      (∑ m : B, (nrBlockM Y (vMap x) (θMap x) k m • dθ m +
        nrBlockL Y (vMap x) (θMap x) k m • dv m)) x := by
  classical
  let Y' : Matrix B B ℂ := Complex.I • Y
  have hQP : ∀ v θ : B → ℝ, calcReactivePower Y v θ k = calcActivePower Y' v θ k := by
    intro v θ; simp only [calcReactivePower_apply, calcActivePower_apply, Y', Matrix.smul_apply,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, zero_add]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hHM : ∀ m : B, nrBlockM Y (vMap x) (θMap x) k m = nrBlockH Y' (vMap x) (θMap x) k m := by
    intro m; simp only [nrBlockM_apply, nrBlockH_apply, calcActivePower_apply,
      calcReactivePower_apply, Y', Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
    by_cases hkm : k = m
    · subst hkm; simp only [↓reduceIte, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [hkm, ↓reduceIte]; ring
  have hNL : ∀ m : B, nrBlockL Y (vMap x) (θMap x) k m = nrBlockN Y' (vMap x) (θMap x) k m := by
    intro m; simp only [nrBlockL_apply, nrBlockN_apply, Y', Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      zero_add]
    by_cases hkm : k = m
    · subst hkm; simp only [↓reduceIte]; congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [hkm, ↓reduceIte]; ring
  simp_rw [hQP, hHM, hNL]; exact hasFDerivAt_calcActivePower Y' hdv hdθ k

/-- Exact partial derivative of `calcActivePower Y` with respect to phase angle $\theta_m$. -/
theorem hasDerivAt_calcActivePower_angle [DecidableEq B] (Y : Matrix B B ℂ) (v θ : B → ℝ)
    (k m : B) : HasDerivAt (fun t ↦ calcActivePower Y v (Function.update θ m t) k)
      (nrBlockH Y v θ k m) (θ m) := by
  have hf := hasFDerivAt_calcActivePower Y (vMap := fun _ ↦ v)
    (θMap := fun t ↦ Function.update θ m t) (dv := fun _ ↦ 0)
    (dθ := fun j ↦ if j = m then ContinuousLinearMap.id ℝ ℝ else 0) (x := θ m)
    (fun j ↦ hasFDerivAt_const (v j) (θ m)) (fun j ↦ hasFDerivAt_function_update_eval θ m j) k
  convert hf.hasDerivAt using 1
  simp only [Function.update_eq_self, smul_zero, add_zero, smul_ite, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]

/-- Exact partial derivative of `calcActivePower Y` with respect to voltage magnitude $V_m$. -/
theorem hasDerivAt_calcActivePower_voltage [DecidableEq B] (Y : Matrix B B ℂ) (v θ : B → ℝ)
    (k m : B) : HasDerivAt (fun t ↦ calcActivePower Y (Function.update v m t) θ k)
      (nrBlockN Y v θ k m) (v m) := by
  have hf := hasFDerivAt_calcActivePower Y (vMap := fun t ↦ Function.update v m t)
    (θMap := fun _ ↦ θ) (dv := fun j ↦ if j = m then ContinuousLinearMap.id ℝ ℝ else 0)
    (dθ := fun _ ↦ 0) (x := v m)
    (fun j ↦ hasFDerivAt_function_update_eval v m j) (fun j ↦ hasFDerivAt_const (θ j) (v m)) k
  convert hf.hasDerivAt using 1
  simp only [Function.update_eq_self, smul_zero, zero_add, smul_ite, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]

/-- Exact partial derivative of `calcReactivePower Y` with respect to phase angle $\theta_m$. -/
theorem hasDerivAt_calcReactivePower_angle [DecidableEq B] (Y : Matrix B B ℂ) (v θ : B → ℝ)
    (k m : B) : HasDerivAt (fun t ↦ calcReactivePower Y v (Function.update θ m t) k)
      (nrBlockM Y v θ k m) (θ m) := by
  have hf := hasFDerivAt_calcReactivePower Y (vMap := fun _ ↦ v)
    (θMap := fun t ↦ Function.update θ m t) (dv := fun _ ↦ 0)
    (dθ := fun j ↦ if j = m then ContinuousLinearMap.id ℝ ℝ else 0) (x := θ m)
    (fun j ↦ hasFDerivAt_const (v j) (θ m)) (fun j ↦ hasFDerivAt_function_update_eval θ m j) k
  convert hf.hasDerivAt using 1
  simp only [Function.update_eq_self, smul_zero, add_zero, smul_ite, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]

/-- Exact partial derivative of `calcReactivePower Y` with respect to voltage magnitude $V_m$. -/
theorem hasDerivAt_calcReactivePower_voltage [DecidableEq B] (Y : Matrix B B ℂ) (v θ : B → ℝ)
    (k m : B) : HasDerivAt (fun t ↦ calcReactivePower Y (Function.update v m t) θ k)
      (nrBlockL Y v θ k m) (v m) := by
  have hf := hasFDerivAt_calcReactivePower Y (vMap := fun t ↦ Function.update v m t)
    (θMap := fun _ ↦ θ) (dv := fun j ↦ if j = m then ContinuousLinearMap.id ℝ ℝ else 0)
    (dθ := fun _ ↦ 0) (x := v m)
    (fun j ↦ hasFDerivAt_function_update_eval v m j) (fun j ↦ hasFDerivAt_const (θ j) (v m)) k
  convert hf.hasDerivAt using 1
  simp only [Function.update_eq_self, smul_zero, zero_add, smul_ite, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]

end NRJacobian

/-! ### Section V-B-1: $2n$-Variable Euclidean EPTS Formulation and Gradient Calculus -/

section EPTSFormulation

/-- Operational AC power-flow bus classification: Slack ($V\theta$ reference), PV
(voltage-controlled generator), or PQ (constant-power load/injection). -/
inductive BusType where
  /-- Reference ($V\theta$) slack bus with specified voltage magnitude and phase angle. -/
  | slack
  /-- Voltage-controlled generator (PV) bus with specified active power and voltage magnitude. -/
  | pv
  /-- Load (PQ) bus with specified active and reactive power injections. -/
  | pq
  deriving DecidableEq, Repr

/-- Finite enumeration of the three operational bus types `{.slack, .pv, .pq}`. -/
instance instFintypeBusType : Fintype BusType where
  elems := {.slack, .pv, .pq}
  complete := by rintro (_ | _ | _) <;> simp

/-- An electric power transmission system (EPTS) AC power-flow problem over bus index type `B`,
specifying each bus classification, the nodal admittance matrix, and the scheduled boundary values
$V^{\mathrm{spec}}$, $\theta^{\mathrm{spec}}$, $P^{\mathrm{spec}}$, and $Q^{\mathrm{spec}}$. -/
@[ext]
structure EPTSProblem (B : Type*) where
  /-- Operational classification (Slack, PV, or PQ) of each bus `b : B`. -/
  busType : B → BusType
  /-- Nodal bus admittance matrix $Y = G + \mathrm{i} B$. -/
  admittance : Matrix B B ℂ
  /-- Specified voltage magnitude $V_b^{\mathrm{spec}}$ at Slack and PV buses. -/
  vSpec : B → ℝ
  /-- Specified voltage phase angle $\theta_b^{\mathrm{spec}}$ at Slack buses. -/
  θSpec : B → ℝ
  /-- Expected net active power injection $P_b^{\mathrm{exp}}$ at PV and PQ buses. -/
  pSpec : B → ℝ
  /-- Expected net reactive power injection $Q_b^{\mathrm{exp}}$ at PQ buses. -/
  qSpec : B → ℝ

/-- The $2n$-dimensional Euclidean state space $\mathbb{R}^{B \times \mathrm{Fin}\, 2}$ carrying
two real decision coordinates `(b, 0)` and `(b, 1)` per bus `b : B`. -/
abbrev EPTSState (B : Type*) : Type _ := EuclideanSpace ℝ (B × Fin 2)

/-- The real vector-space dimension of `EPTSState B` equals `2 * Fintype.card B`. -/
theorem finrank_eptsState {B : Type*} [Fintype B] :
    Module.finrank ℝ (EPTSState B) = 2 * Fintype.card B := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, mul_comm]

section StateMaps

variable {B : Type*}

/-- Bus voltage magnitude profile $V(x) : B \to \mathbb{R}$ induced by `x : EPTSState B`. -/
def eptsVoltage (prob : EPTSProblem B) (x : EPTSState B) (b : B) : ℝ :=
  match prob.busType b with | .slack | .pv => prob.vSpec b | .pq => x (b, 1)

lemma eptsVoltage_def (prob : EPTSProblem B) (x : EPTSState B) : eptsVoltage prob x = fun b ↦
    match prob.busType b with | .slack | .pv => prob.vSpec b | .pq => x (b, 1) := rfl

@[simp, grind =]
lemma eptsVoltage_apply (prob : EPTSProblem B) (x : EPTSState B) (b : B) :
    eptsVoltage prob x b =
      match prob.busType b with | .slack | .pv => prob.vSpec b | .pq => x (b, 1) := rfl

/-- Bus voltage phase-angle profile $\theta(x) : B \to \mathbb{R}$ induced by `x : EPTSState B`. -/
def eptsAngle (prob : EPTSProblem B) (x : EPTSState B) (b : B) : ℝ :=
  match prob.busType b with | .slack => prob.θSpec b | .pv | .pq => x (b, 0)

lemma eptsAngle_def (prob : EPTSProblem B) (x : EPTSState B) : eptsAngle prob x = fun b ↦
    match prob.busType b with | .slack => prob.θSpec b | .pv | .pq => x (b, 0) := rfl

@[simp, grind =]
lemma eptsAngle_apply (prob : EPTSProblem B) (x : EPTSState B) (b : B) :
    eptsAngle prob x b =
      match prob.busType b with | .slack => prob.θSpec b | .pv | .pq => x (b, 0) := rfl

/-- Componentwise Fréchet derivative of `x ↦ eptsVoltage prob x m` on `EPTSState B`. -/
noncomputable def eptsVoltageFDeriv (prob : EPTSProblem B) (m : B) : EPTSState B →L[ℝ] ℝ :=
  match prob.busType m with | .slack | .pv => 0 | .pq => EuclideanSpace.proj (𝕜 := ℝ) (m, 1)

/-- Componentwise Fréchet derivative of `x ↦ eptsAngle prob x m` on `EPTSState B`. -/
noncomputable def eptsAngleFDeriv (prob : EPTSProblem B) (m : B) : EPTSState B →L[ℝ] ℝ :=
  match prob.busType m with | .slack => 0 | .pv | .pq => EuclideanSpace.proj (𝕜 := ℝ) (m, 0)

lemma hasFDerivAt_eptsVoltage (prob : EPTSProblem B) (x : EPTSState B) (m : B) :
    HasFDerivAt (fun y ↦ eptsVoltage prob y m) (eptsVoltageFDeriv prob m) x := by
  simp only [eptsVoltage_apply, eptsVoltageFDeriv]
  cases prob.busType m <;>
    first | exact hasFDerivAt_const _ x | exact (EuclideanSpace.proj (𝕜 := ℝ) _).hasFDerivAt

lemma hasFDerivAt_eptsAngle (prob : EPTSProblem B) (x : EPTSState B) (m : B) :
    HasFDerivAt (fun y ↦ eptsAngle prob y m) (eptsAngleFDeriv prob m) x := by
  simp only [eptsAngle_apply, eptsAngleFDeriv]
  cases prob.busType m <;>
    first | exact hasFDerivAt_const _ x | exact (EuclideanSpace.proj (𝕜 := ℝ) _).hasFDerivAt

variable [Fintype B]

/-- The $2n$-component real equality-constraint residual map
`eptsResidual prob : (B × Fin 2) → EPTSState B → ℝ`. -/
noncomputable def eptsResidual (prob : EPTSProblem B) (idx : B × Fin 2) (x : EPTSState B) : ℝ :=
  let v := eptsVoltage prob x; let θ := eptsAngle prob x; let b := idx.1
  if idx.2 = 0 then match prob.busType b with
    | .slack => x (b, 0) - calcActivePower prob.admittance v θ b
    | .pv | .pq => prob.pSpec b - calcActivePower prob.admittance v θ b
  else match prob.busType b with
    | .slack | .pv => x (b, 1) - calcReactivePower prob.admittance v θ b
    | .pq => prob.qSpec b - calcReactivePower prob.admittance v θ b

lemma eptsResidual_def (prob : EPTSProblem B) : eptsResidual prob = fun idx x ↦
    let v := eptsVoltage prob x; let θ := eptsAngle prob x; let b := idx.1
    if idx.2 = 0 then match prob.busType b with
      | .slack => x (b, 0) - calcActivePower prob.admittance v θ b
      | .pv | .pq => prob.pSpec b - calcActivePower prob.admittance v θ b
    else match prob.busType b with
      | .slack | .pv => x (b, 1) - calcReactivePower prob.admittance v θ b
      | .pq => prob.qSpec b - calcReactivePower prob.admittance v θ b := rfl

@[simp, grind =]
lemma eptsResidual_zero (prob : EPTSProblem B) (b : B) (x : EPTSState B) :
    eptsResidual prob (b, 0) x = match prob.busType b with
      | .slack =>
        x (b, 0) - calcActivePower prob.admittance (eptsVoltage prob x) (eptsAngle prob x) b
      | .pv | .pq =>
        prob.pSpec b - calcActivePower prob.admittance (eptsVoltage prob x) (eptsAngle prob x) b :=
  rfl

@[simp, grind =]
lemma eptsResidual_one (prob : EPTSProblem B) (b : B) (x : EPTSState B) :
    eptsResidual prob (b, 1) x = match prob.busType b with
      | .slack | .pv =>
        x (b, 1) - calcReactivePower prob.admittance (eptsVoltage prob x) (eptsAngle prob x) b
      | .pq =>
        prob.qSpec b -
          calcReactivePower prob.admittance (eptsVoltage prob x) (eptsAngle prob x) b := by
  simp [eptsResidual]

/-- Zero-residual feasible locus $\mathcal{M} = \{x \in \mathbb{R}^{2n} \mid h(x) = 0\}$ of an
EPTS AC power-flow problem. -/
def eptsManifold (prob : EPTSProblem B) : Set (EPTSState B) :=
  {x | ∀ idx, eptsResidual prob idx x = 0}

lemma eptsManifold_def (prob : EPTSProblem B) :
    eptsManifold prob = {x | ∀ idx, eptsResidual prob idx x = 0} := rfl

@[simp, grind =] lemma mem_eptsManifold_iff (prob : EPTSProblem B) (x : EPTSState B) :
    x ∈ eptsManifold prob ↔ ∀ idx, eptsResidual prob idx x = 0 := Iff.rfl

/-- Sum-of-squared-residuals cost $\mathrm{cost}(x) = \sum_{i} h_i(x)^2$ on `EPTSState B`. -/
noncomputable def eptsResidualCost (prob : EPTSProblem B) : EPTSState B → ℝ :=
  realResidualCost (eptsResidual prob)

lemma eptsResidualCost_def (prob : EPTSProblem B) :
    eptsResidualCost prob = realResidualCost (eptsResidual prob) := rfl

@[simp, grind =] lemma eptsResidualCost_apply (prob : EPTSProblem B) (x : EPTSState B) :
    eptsResidualCost prob x = ∑ idx : B × Fin 2, (eptsResidual prob idx x) ^ 2 :=
  realResidualCost_apply (eptsResidual prob) x

/-- **Subsystem 1 / Subsystem 2 decoupling theorem**: `x ∈ eptsManifold prob` iff Subsystem 1
power mismatches vanish at all PV and PQ buses and Subsystem 2 coordinates equal the exact powers
computed from `eptsVoltage prob x` and `eptsAngle prob x`. -/
theorem mem_eptsManifold_iff_subsystem_split (prob : EPTSProblem B) (x : EPTSState B) :
    x ∈ eptsManifold prob ↔
      ((∀ b, prob.busType b = .pv →
          calcActivePower prob.admittance (eptsVoltage prob x) (eptsAngle prob x) b =
            prob.pSpec b) ∧
        (∀ b, prob.busType b = .pq →
          calcActivePower prob.admittance (eptsVoltage prob x) (eptsAngle prob x) b =
            prob.pSpec b ∧
          calcReactivePower prob.admittance (eptsVoltage prob x) (eptsAngle prob x) b =
            prob.qSpec b)) ∧
      ((∀ b, prob.busType b = .slack →
          x (b, 0) =
            calcActivePower prob.admittance (eptsVoltage prob x) (eptsAngle prob x) b ∧
          x (b, 1) =
            calcReactivePower prob.admittance (eptsVoltage prob x) (eptsAngle prob x) b) ∧
        (∀ b, prob.busType b = .pv →
          x (b, 1) =
            calcReactivePower prob.admittance (eptsVoltage prob x) (eptsAngle prob x) b)) := by
  constructor
  · intro hx; refine ⟨⟨fun b hb ↦ ?_, fun b hb ↦ ⟨?_, ?_⟩⟩, ⟨fun b hb ↦ ⟨?_, ?_⟩, fun b hb ↦ ?_⟩⟩
    · have h := hx (b, 0); rw [eptsResidual_zero, hb, sub_eq_zero] at h; exact h.symm
    · have h := hx (b, 0); rw [eptsResidual_zero, hb, sub_eq_zero] at h; exact h.symm
    · have h := hx (b, 1); rw [eptsResidual_one, hb, sub_eq_zero] at h; exact h.symm
    · have h := hx (b, 0); rw [eptsResidual_zero, hb, sub_eq_zero] at h; exact h
    · have h := hx (b, 1); rw [eptsResidual_one, hb, sub_eq_zero] at h; exact h
    · have h := hx (b, 1); rw [eptsResidual_one, hb, sub_eq_zero] at h; exact h
  · rintro ⟨⟨hpvP, hpqPQ⟩, ⟨hslPQ, hpvQ⟩⟩ ⟨b, i⟩
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> cases hb : prob.busType b
    · rw [eptsResidual_zero, hb, (hslPQ b hb).1, sub_self]
    · rw [eptsResidual_zero, hb, hpvP b hb, sub_self]
    · rw [eptsResidual_zero, hb, (hpqPQ b hb).1, sub_self]
    · rw [eptsResidual_one, hb, (hslPQ b hb).2, sub_self]
    · rw [eptsResidual_one, hb, hpvQ b hb, sub_self]
    · rw [eptsResidual_one, hb, (hpqPQ b hb).2, sub_self]

/-- Explicit Fréchet derivative family `eptsResidualFDeriv prob x : (B × Fin 2) → EPTSState B
→L[ℝ] ℝ` of `eptsResidual prob` at `x : EPTSState B`, assembled from `nrBlockH/N/M/L`. -/
noncomputable def eptsResidualFDeriv (prob : EPTSProblem B) (x : EPTSState B)
    (idx : B × Fin 2) : EPTSState B →L[ℝ] ℝ :=
  let v := eptsVoltage prob x; let θ := eptsAngle prob x; let b := idx.1
  let dP : EPTSState B →L[ℝ] ℝ := ∑ m : B,
    (nrBlockH prob.admittance v θ b m • eptsAngleFDeriv prob m +
      nrBlockN prob.admittance v θ b m • eptsVoltageFDeriv prob m)
  let dQ : EPTSState B →L[ℝ] ℝ := ∑ m : B,
    (nrBlockM prob.admittance v θ b m • eptsAngleFDeriv prob m +
      nrBlockL prob.admittance v θ b m • eptsVoltageFDeriv prob m)
  if idx.2 = 0 then match prob.busType b with
    | .slack => EuclideanSpace.proj (𝕜 := ℝ) (b, 0) - dP | .pv | .pq => -dP
  else match prob.busType b with
    | .slack | .pv => EuclideanSpace.proj (𝕜 := ℝ) (b, 1) - dQ | .pq => -dQ

lemma eptsResidualFDeriv_def (prob : EPTSProblem B) (x : EPTSState B) (idx : B × Fin 2) :
    eptsResidualFDeriv prob x idx =
      let v := eptsVoltage prob x; let θ := eptsAngle prob x; let b := idx.1
      let dP : EPTSState B →L[ℝ] ℝ := ∑ m : B,
        (nrBlockH prob.admittance v θ b m • eptsAngleFDeriv prob m +
          nrBlockN prob.admittance v θ b m • eptsVoltageFDeriv prob m)
      let dQ : EPTSState B →L[ℝ] ℝ := ∑ m : B,
        (nrBlockM prob.admittance v θ b m • eptsAngleFDeriv prob m +
          nrBlockL prob.admittance v θ b m • eptsVoltageFDeriv prob m)
      if idx.2 = 0 then match prob.busType b with
        | .slack => EuclideanSpace.proj (𝕜 := ℝ) (b, 0) - dP | .pv | .pq => -dP
      else match prob.busType b with
        | .slack | .pv => EuclideanSpace.proj (𝕜 := ℝ) (b, 1) - dQ | .pq => -dQ := rfl

/-- Exact Fréchet differentiability of every EPTS residual component: `eptsResidual prob idx` has
Fréchet derivative `eptsResidualFDeriv prob x idx` at every state `x : EPTSState B`. -/
theorem hasFDerivAt_eptsResidual (prob : EPTSProblem B) (x : EPTSState B) (idx : B × Fin 2) :
    HasFDerivAt (eptsResidual prob idx) (eptsResidualFDeriv prob x idx) x := by
  rcases idx with ⟨b, i⟩
  have hdP := hasFDerivAt_calcActivePower prob.admittance (hasFDerivAt_eptsVoltage prob x)
    (hasFDerivAt_eptsAngle prob x) b
  have hdQ := hasFDerivAt_calcReactivePower prob.admittance (hasFDerivAt_eptsVoltage prob x)
    (hasFDerivAt_eptsAngle prob x) b
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · have hlead : HasFDerivAt
        (fun y : EPTSState B ↦ match prob.busType b with
          | .slack => y (b, 0) | .pv | .pq => prob.pSpec b)
        (match prob.busType b with
          | .slack => EuclideanSpace.proj (𝕜 := ℝ) (b, 0) | .pv | .pq => 0) x := by
      cases prob.busType b <;>
        first | exact (EuclideanSpace.proj (𝕜 := ℝ) _).hasFDerivAt | exact hasFDerivAt_const _ x
    convert hlead.fun_sub hdP using 1
    · ext y; rw [eptsResidual_zero]; cases prob.busType b <;> rfl
    · simp only [eptsResidualFDeriv_def, ↓reduceIte]; cases prob.busType b <;> simp
  · have hlead : HasFDerivAt
        (fun y : EPTSState B ↦ match prob.busType b with
          | .slack | .pv => y (b, 1) | .pq => prob.qSpec b)
        (match prob.busType b with
          | .slack | .pv => EuclideanSpace.proj (𝕜 := ℝ) (b, 1) | .pq => 0) x := by
      cases prob.busType b <;>
        first | exact (EuclideanSpace.proj (𝕜 := ℝ) _).hasFDerivAt | exact hasFDerivAt_const _ x
    convert hlead.fun_sub hdQ using 1
    · ext y; rw [eptsResidual_one]; cases prob.busType b <;> rfl
    · have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [eptsResidualFDeriv_def, h10, ↓reduceIte]; cases prob.busType b <;> simp

/-- Continuity of every EPTS residual component `eptsResidual prob idx` on `EPTSState B`. -/
theorem continuous_eptsResidual (prob : EPTSProblem B) (idx : B × Fin 2) :
    Continuous (eptsResidual prob idx) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasFDerivAt_eptsResidual prob x idx).continuousAt

/-- `eptsResidualCost prob` is a genuine exterior penalty function for `eptsManifold prob`. -/
instance instIsExteriorPenaltyEPTS (prob : EPTSProblem B) :
    IsExteriorPenalty (eptsManifold prob) (eptsResidualCost prob) :=
  isExteriorPenalty_realResidualCost (continuous_eptsResidual prob)

/-- Zero-cost characterization: `eptsResidualCost prob x = 0` iff `x ∈ eptsManifold prob`. -/
@[grind =]
theorem eptsResidualCost_eq_zero_iff {prob : EPTSProblem B} {x : EPTSState B} :
    eptsResidualCost prob x = 0 ↔ x ∈ eptsManifold prob :=
  realResidualCost_eq_zero_iff

/-- **Jacobian-transpose Euclidean gradient formula** for EPTS AC power flow: at any state
`x : EPTSState B`, `(gradient (eptsResidualCost prob) x).ofLp` equals $2 J_h(x)^T h(x)$. -/
theorem gradient_eptsResidualCost_ofLp (prob : EPTSProblem B) (x : EPTSState B) :
    (gradient (eptsResidualCost prob) x).ofLp =
      2 • ((residualJacobian (eptsResidualFDeriv prob x)).transpose *ᵥ
        fun idx ↦ eptsResidual prob idx x) :=
  gradient_realResidualCost_ofLp (hasFDerivAt_eptsResidual prob x)

/-- Coordinate evaluation of `gradient (eptsResidualCost prob) x` at index `idx : B × Fin 2`. -/
theorem gradient_eptsResidualCost_apply (prob : EPTSProblem B) (x : EPTSState B)
    (idx : B × Fin 2) :
    gradient (eptsResidualCost prob) x idx =
      2 * ((residualJacobian (eptsResidualFDeriv prob x)).transpose *ᵥ
        fun j ↦ eptsResidual prob j x) idx :=
  gradient_realResidualCost_apply (hasFDerivAt_eptsResidual prob x) idx

/-- Every feasible power-flow solution `x ∈ eptsManifold prob` has zero gradient. -/
theorem gradient_eptsResidualCost_eq_zero_of_mem_eptsManifold {prob : EPTSProblem B}
    {x : EPTSState B} (hx : x ∈ eptsManifold prob) :
    gradient (eptsResidualCost prob) x = 0 := by
  ext idx; rw [gradient_eptsResidualCost_apply]
  have hr : (fun j ↦ eptsResidual prob j x) = 0 := funext fun j ↦ hx j
  simp [hr]

/-- **Regular stationary-point exactness theorem**: whenever the $2n \times 2n$ residual Jacobian
`residualJacobian (eptsResidualFDeriv prob x)` has invertible determinant, `gradient
(eptsResidualCost prob) x = 0` holds if and only if `x ∈ eptsManifold prob`. -/
theorem gradient_eptsResidualCost_eq_zero_iff_mem_eptsManifold [DecidableEq B]
    {prob : EPTSProblem B} {x : EPTSState B}
    (hreg : IsUnit (residualJacobian (eptsResidualFDeriv prob x)).det) :
    gradient (eptsResidualCost prob) x = 0 ↔ x ∈ eptsManifold prob := by
  refine ⟨fun hgrad ↦ ?_, gradient_eptsResidualCost_eq_zero_of_mem_eptsManifold⟩
  have hmul : (residualJacobian (eptsResidualFDeriv prob x)).transpose *ᵥ
      (fun idx ↦ eptsResidual prob idx x) = 0 := by
    ext idx
    have hidx := gradient_eptsResidualCost_apply prob x idx
    rw [hgrad, PiLp.zero_apply] at hidx; simp only [Pi.zero_apply]; linarith
  have hdetT : (residualJacobian (eptsResidualFDeriv prob x)).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact hreg.ne_zero
  have hr0 := Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul
  exact fun idx ↦ congr_fun hr0 idx

end StateMaps

end EPTSFormulation

/-! ### Section V-B: 1st 3-Bus EPTS Benchmark and Regular Stationary-Point Non-Vacuity Witness -/

section Benchmarks

/-- Line parameters of the 1st 3-bus EPTS benchmark ($S_{\mathrm{base}} = 100$ MW). -/
noncomputable def threeBusPiNet1 : PiTransmissionNetwork (Fin 3) (Fin 3) where
  bus1 := ![0, 0, 1]; bus2 := ![1, 2, 2]
  lineR := ![1 / 100, 2 / 100, 125 / 10000]; lineX := ![3 / 100, 4 / 100, 25 / 1000]
  lineShuntB := 0; busShuntB := 0

/-- Exact complex entries of `piNodalAdmittance threeBusPiNet1` for the 1st 3-bus EPTS benchmark. -/
theorem piNodalAdmittance_threeBusPiNet1_entries :
    let Y := piNodalAdmittance threeBusPiNet1
    Y 0 0 = 20 - 50 * Complex.I ∧ Y 0 1 = -10 + 30 * Complex.I ∧
      Y 1 0 = -10 + 30 * Complex.I ∧ Y 0 2 = -10 + 20 * Complex.I ∧
      Y 2 0 = -10 + 20 * Complex.I ∧ Y 1 1 = 26 - 62 * Complex.I ∧
      Y 1 2 = -16 + 32 * Complex.I ∧ Y 2 1 = -16 + 32 * Complex.I ∧
      Y 2 2 = 26 - 52 * Complex.I := by
  have hy0 : piSeriesAdmittance (1 / 100) (3 / 100) = 10 - 30 * Complex.I := by
    rw [piSeriesAdmittance_eq_div (by norm_num)]; norm_num; ring
  have hy1 : piSeriesAdmittance (2 / 100) (4 / 100) = 10 - 20 * Complex.I := by
    rw [piSeriesAdmittance_eq_div (by norm_num)]; norm_num; ring
  have hy2 : piSeriesAdmittance (125 / 10000) (25 / 1000) = 16 - 32 * Complex.I := by
    rw [piSeriesAdmittance_eq_div (by norm_num)]; norm_num; ring
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [piNodalAdmittance_apply, Fin.sum_univ_three];
     simp only [threeBusPiNet1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
       Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply];
     rw [hy0, hy1, hy2]; norm_num; ring)

/-- The 1st 3-bus EPTS AC power-flow problem ($S_{\mathrm{base}} = 100$ MW): Bus 0 is Slack
($V_1 = 1.05$, $\theta_1 = 0$), Bus 1 is PV ($P_2 = 2.0$, $V_2 = 1.04$), and Bus 2 is PQ
($P_3 = -4.0$, $Q_3 = -2.5$). -/
noncomputable def threeBusEPTS1 : EPTSProblem (Fin 3) where
  busType := ![.slack, .pv, .pq]; admittance := piNodalAdmittance threeBusPiNet1
  vSpec := ![21 / 20, 26 / 25, 1]; θSpec := 0; pSpec := ![0, 2, -4]; qSpec := ![0, 0, -5 / 2]

/-- Verification of the Subsystem 1 power-mismatch formulas $\Delta P_2 = 2 - P_2^{\mathrm{calc}}$,
$\Delta P_3 = -4 - P_3^{\mathrm{calc}}$, and $\Delta Q_3 = -5/2 - Q_3^{\mathrm{calc}}$ on
`threeBusEPTS1`. -/
theorem threeBusEPTS1_subsystem1_mismatches (x : EPTSState (Fin 3)) :
    eptsResidual threeBusEPTS1 (1, 0) x =
      2 - calcActivePower threeBusEPTS1.admittance
        (eptsVoltage threeBusEPTS1 x) (eptsAngle threeBusEPTS1 x) 1 ∧
    eptsResidual threeBusEPTS1 (2, 0) x =
      -4 - calcActivePower threeBusEPTS1.admittance
        (eptsVoltage threeBusEPTS1 x) (eptsAngle threeBusEPTS1 x) 2 ∧
    eptsResidual threeBusEPTS1 (2, 1) x =
      -5 / 2 - calcReactivePower threeBusEPTS1.admittance
        (eptsVoltage threeBusEPTS1 x) (eptsAngle threeBusEPTS1 x) 2 :=
  ⟨by rw [eptsResidual_zero]; rfl, by rw [eptsResidual_zero]; rfl, by rw [eptsResidual_one]; rfl⟩

/-- **Section III Step 1 conjugation counterexample on `threeBusEPTS1`**: at `v = ![21/20, 26/25,
1]` and flat angles `θ = 0`, `(nodalComplexPower ... 0).im = calcReactivePower ... 0 = 273 / 200`,
whereas `(unconjugatedComplexPower ... 0).im = -273 / 200 ≠ calcReactivePower ... 0`. -/
theorem unconjugatedComplexPower_im_ne_calcReactivePower_threeBusEPTS1 :
    (nodalComplexPower threeBusEPTS1.admittance (polarPhasor threeBusEPTS1.vSpec 0) 0).im =
        calcReactivePower threeBusEPTS1.admittance threeBusEPTS1.vSpec 0 0 ∧
      calcReactivePower threeBusEPTS1.admittance threeBusEPTS1.vSpec 0 0 = 273 / 200 ∧
      (unconjugatedComplexPower threeBusEPTS1.admittance
          (polarPhasor threeBusEPTS1.vSpec 0) 0).im = -273 / 200 ∧
      (unconjugatedComplexPower threeBusEPTS1.admittance
          (polarPhasor threeBusEPTS1.vSpec 0) 0).im ≠
        calcReactivePower threeBusEPTS1.admittance threeBusEPTS1.vSpec 0 0 := by
  obtain ⟨h00, h01, _, h02, _⟩ := piNodalAdmittance_threeBusPiNet1_entries
  have hQ : calcReactivePower threeBusEPTS1.admittance threeBusEPTS1.vSpec 0 0 = 273 / 200 := by
    rw [calcReactivePower_apply, Fin.sum_univ_three]
    dsimp [threeBusEPTS1]; rw [h00, h01, h02]; norm_num
  have hunconj :
      (unconjugatedComplexPower threeBusEPTS1.admittance
        (polarPhasor threeBusEPTS1.vSpec 0) 0).im = -273 / 200 := by
    rw [unconjugatedComplexPower_polarPhasor_eq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Fin.sum_univ_three]
    dsimp [threeBusEPTS1]; rw [h00, h01, h02]; norm_num
  exact ⟨nodalComplexPower_polarPhasor_im _ _ _ 0, hQ, hunconj, by rw [hQ, hunconj]; norm_num⟩

/-- Coordinate bijection `Fin 6 ≃ Fin 3 × Fin 2` ordering the 6 state variables of a 3-bus
`[.slack, .pv, .pq]` EPTS problem as $[\theta_2, \theta_3, V_3, P_1^{\mathrm{calc}},
Q_1^{\mathrm{calc}}, Q_2^{\mathrm{calc}}]$. -/
def threeBusEPTS1CoordEquiv : Fin 6 ≃ Fin 3 × Fin 2 where
  toFun := ![(1, 0), (2, 0), (2, 1), (0, 0), (0, 1), (1, 1)]
  invFun p := match p with
    | (0, 0) => 3 | (0, 1) => 4 | (1, 0) => 0 | (1, 1) => 5 | (2, 0) => 1 | (2, 1) => 2
  left_inv := by decide
  right_inv := by decide

/-- Linear isometry equivalence `EPTSState (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6)` reindexing
`EPTSState (Fin 3)` into $[\theta_2, \theta_3, V_3, P_1^{\mathrm{calc}}, Q_1^{\mathrm{calc}},
Q_2^{\mathrm{calc}}] \in \mathbb{R}^6$. -/
noncomputable def threeBusEPTS1StateEquiv :
    EPTSState (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ threeBusEPTS1CoordEquiv.symm

/-- Explicit coordinate verification of `threeBusEPTS1StateEquiv`. -/
theorem threeBusEPTS1StateEquiv_coords (x : EPTSState (Fin 3)) :
    threeBusEPTS1StateEquiv x 0 = x (1, 0) ∧ threeBusEPTS1StateEquiv x 1 = x (2, 0) ∧
      threeBusEPTS1StateEquiv x 2 = x (2, 1) ∧ threeBusEPTS1StateEquiv x 3 = x (0, 0) ∧
      threeBusEPTS1StateEquiv x 4 = x (0, 1) ∧ threeBusEPTS1StateEquiv x 5 = x (1, 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The $3 \times 3$ Newton–Raphson Subsystem 1 Jacobian matrix for a 3-bus `[.slack, .pv, .pq]`
EPTS problem. -/
noncomputable def threeBusNRJacobian (prob : EPTSProblem (Fin 3)) (x : EPTSState (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let Y := prob.admittance; let v := eptsVoltage prob x; let θ := eptsAngle prob x
  Matrix.of
    ![![nrBlockH Y v θ 1 1, nrBlockH Y v θ 1 2, nrBlockN Y v θ 1 2],
      ![nrBlockH Y v θ 2 1, nrBlockH Y v θ 2 2, nrBlockN Y v θ 2 2],
      ![nrBlockM Y v θ 2 1, nrBlockM Y v θ 2 2, nrBlockL Y v θ 2 2]]

private def threeBusSubsystemEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 3 × Fin 2 where
  toFun s := match s with
    | .inl 0 => (1, 0) | .inl 1 => (2, 0) | .inl 2 => (2, 1)
    | .inr 0 => (0, 0) | .inr 1 => (0, 1) | .inr _ => (1, 1)
  invFun p := match p with
    | (1, 0) => .inl 0 | (2, 0) => .inl 1 | (2, 1) => .inl 2
    | (0, 0) => .inr 0 | (0, 1) => .inr 1 | _ => .inr 2
  left_inv := by decide
  right_inv := by decide

private lemma eptsAngleFDeriv_single {B : Type*} [DecidableEq B] (prob : EPTSProblem B) (m c : B)
    (j : Fin 2) :
    eptsAngleFDeriv prob m (EuclideanSpace.single (c, j) 1) =
      if m = c then if j = 0 then match prob.busType c with | .slack => 0 | .pv | .pq => 1 else 0
      else 0 := by
  by_cases hmc : m = c
  · subst hmc; have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl <;> cases hb : prob.busType m <;>
      simp [eptsAngleFDeriv, hb, EuclideanSpace.single]
  · cases hb : prob.busType m <;> simp [eptsAngleFDeriv, hb, hmc, EuclideanSpace.single]

private lemma eptsVoltageFDeriv_single {B : Type*} [DecidableEq B] (prob : EPTSProblem B) (m c : B)
    (j : Fin 2) :
    eptsVoltageFDeriv prob m (EuclideanSpace.single (c, j) 1) =
      if m = c then if j = 0 then 0 else match prob.busType c with | .slack | .pv => 0 | .pq => 1
      else 0 := by
  by_cases hmc : m = c
  · subst hmc; have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl <;> cases hb : prob.busType m <;>
      simp [eptsVoltageFDeriv, hb, EuclideanSpace.single]
  · cases hb : prob.busType m <;> simp [eptsVoltageFDeriv, hb, hmc, EuclideanSpace.single]

private lemma blockSum_single_eval {B : Type*} [Fintype B] [DecidableEq B] (prob : EPTSProblem B)
    (A K : B → ℝ) (c : B) (j : Fin 2) :
    (∑ m : B, (A m • eptsAngleFDeriv prob m + K m • eptsVoltageFDeriv prob m))
        (EuclideanSpace.single (c, j) 1) =
      if j = 0 then match prob.busType c with | .slack => 0 | .pv | .pq => A c
      else match prob.busType c with | .slack | .pv => 0 | .pq => K c := by
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, eptsAngleFDeriv_single,
    eptsVoltageFDeriv_single]
  rcases hj with rfl | rfl
  · simp only [↓reduceIte]
    cases hc : prob.busType c <;> simp
  · simp only [h10, ↓reduceIte]
    cases hc : prob.busType c <;> simp

private lemma eptsResidualFDeriv_single {B : Type*} [Fintype B] [DecidableEq B]
    (prob : EPTSProblem B) (x : EPTSState B) (b c : B) (i j : Fin 2) :
    eptsResidualFDeriv prob x (b, i) (EuclideanSpace.single (c, j) 1) =
      let Y := prob.admittance; let v := eptsVoltage prob x; let θ := eptsAngle prob x
      let dPc : ℝ := if j = 0 then
          match prob.busType c with | .slack => 0 | .pv | .pq => nrBlockH Y v θ b c
        else match prob.busType c with | .slack | .pv => 0 | .pq => nrBlockN Y v θ b c
      let dQc : ℝ := if j = 0 then
          match prob.busType c with | .slack => 0 | .pv | .pq => nrBlockM Y v θ b c
        else match prob.busType c with | .slack | .pv => 0 | .pq => nrBlockL Y v θ b c
      if i = 0 then match prob.busType b with
        | .slack => (if b = c ∧ j = 0 then 1 else 0) - dPc | .pv | .pq => -dPc
      else match prob.busType b with
        | .slack | .pv => (if b = c ∧ j = 1 then 1 else 0) - dQc | .pq => -dQc := by
  rw [eptsResidualFDeriv_def]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h00 : (EuclideanSpace.proj (𝕜 := ℝ) (b, (0 : Fin 2))) (EuclideanSpace.single (c, j) 1) =
      if b = c ∧ j = 0 then 1 else 0 := by
    simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]
  have h01 : (EuclideanSpace.proj (𝕜 := ℝ) (b, (1 : Fin 2))) (EuclideanSpace.single (c, j) 1) =
      if b = c ∧ j = 1 then 1 else 0 := by
    simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]
  rcases hi with rfl | rfl
  · simp only [↓reduceIte]
    cases hb : prob.busType b
    · dsimp only; rw [sub_apply, h00, blockSum_single_eval]
    · dsimp only; rw [neg_apply, blockSum_single_eval]
    · dsimp only; rw [neg_apply, blockSum_single_eval]
  · simp only [h10, ↓reduceIte]
    cases hb : prob.busType b
    · dsimp only; rw [sub_apply, h01, blockSum_single_eval]
    · dsimp only; rw [sub_apply, h01, blockSum_single_eval]
    · dsimp only; rw [neg_apply, blockSum_single_eval]

/-- **Exact determinant link between the $6 \times 6$ Manopt residual Jacobian and the $3 \times 3$
Newton–Raphson Jacobian**: for any 3-bus problem `prob` with `prob.busType = ![.slack, .pv, .pq]`,
`(residualJacobian (eptsResidualFDeriv prob x)).det = -(threeBusNRJacobian prob x).det`. -/
theorem det_residualJacobian_threeBus_eq_neg_det_nr {prob : EPTSProblem (Fin 3)}
    (hbus : prob.busType = ![.slack, .pv, .pq]) (x : EPTSState (Fin 3)) :
    (residualJacobian (eptsResidualFDeriv prob x)).det =
      -(threeBusNRJacobian prob x).det := by
  let C : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦
    residualJacobian (eptsResidualFDeriv prob x)
      (threeBusSubsystemEquiv (Sum.inr i)) (threeBusSubsystemEquiv (Sum.inl j))
  have hre := (Matrix.det_reindex_self threeBusSubsystemEquiv.symm
    (residualJacobian (eptsResidualFDeriv prob x))).symm
  have hblocks :
      Matrix.reindex threeBusSubsystemEquiv.symm threeBusSubsystemEquiv.symm
          (residualJacobian (eptsResidualFDeriv prob x)) =
        Matrix.fromBlocks (-threeBusNRJacobian prob x) 0 C 1 := by
    ext (i | i) (j | j)
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₁,
        Matrix.neg_apply, residualJacobian_apply]
      fin_cases i <;> fin_cases j <;>
        · dsimp only [threeBusSubsystemEquiv, threeBusNRJacobian, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
          rw [eptsResidualFDeriv_single, hbus]
          dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons]
          norm_num
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, residualJacobian_apply]
      fin_cases i <;> fin_cases j <;>
        · dsimp only [threeBusSubsystemEquiv]
          rw [eptsResidualFDeriv_single, hbus]
          dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons]
          norm_num
    · rfl
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₂,
        residualJacobian_apply]
      fin_cases i <;> fin_cases j <;>
        · dsimp only [threeBusSubsystemEquiv]
          rw [eptsResidualFDeriv_single, hbus, Matrix.one_apply]
          dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons]
          norm_num
  rw [hre, hblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_neg,
    Fintype.card_fin]; ring

/-- Meshed 3-bus resistive-inductive $\pi$-transmission network ($R_e = 1/10$, $X_e = 3/10$). -/
noncomputable def threeBusExactPiNet : PiTransmissionNetwork (Fin 3) (Fin 3) where
  bus1 := ![0, 0, 1]; bus2 := ![1, 2, 2]
  lineR := ![1 / 10, 1 / 10, 1 / 10]; lineX := ![3 / 10, 3 / 10, 3 / 10]
  lineShuntB := 0; busShuntB := 0

/-- 3-bus Slack + PV + PQ EPTS problem on `threeBusExactPiNet` with Slack voltage $11/10$, PV
generator bus ($V_2 = 21/20$, $P_2 = 21/400$), and PQ load bus ($P_3 = -19/80$, $Q_3 = -57/80$). -/
noncomputable def threeBusExactEPTS : EPTSProblem (Fin 3) where
  busType := ![.slack, .pv, .pq]; admittance := piNodalAdmittance threeBusExactPiNet
  vSpec := ![11 / 10, 21 / 20, 1]; θSpec := 0
  pSpec := ![0, 21 / 400, -19 / 80]; qSpec := ![0, 0, -57 / 80]

/-- Exact AC power-flow solution $x^* \in \mathrm{EPTSState}(\mathrm{Fin}\, 3)$ for
`threeBusExactEPTS`, with $V^* = (11/10, 21/20, 19/20)$ and $\theta^* = (0, 0, 0)$. -/
noncomputable def threeBusExactSol : EPTSState (Fin 3) :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | (0, 0) => 11 / 50 | (0, 1) => 33 / 50 | (1, 0) => 0
    | (1, 1) => 63 / 400 | (2, 0) => 0 | (2, 1) => 19 / 20

private lemma piNodalAdmittance_threeBusExactPiNet_entries :
    let Y := piNodalAdmittance threeBusExactPiNet
    Y 0 0 = 2 - 6 * Complex.I ∧ Y 0 1 = -1 + 3 * Complex.I ∧
      Y 1 0 = -1 + 3 * Complex.I ∧ Y 0 2 = -1 + 3 * Complex.I ∧
      Y 2 0 = -1 + 3 * Complex.I ∧ Y 1 1 = 2 - 6 * Complex.I ∧
      Y 1 2 = -1 + 3 * Complex.I ∧ Y 2 1 = -1 + 3 * Complex.I ∧
      Y 2 2 = 2 - 6 * Complex.I := by
  have hy : piSeriesAdmittance (1 / 10) (3 / 10) = 1 - 3 * Complex.I := by
    rw [piSeriesAdmittance_eq_div (by norm_num)]; norm_num; ring
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [piNodalAdmittance_apply, Fin.sum_univ_three];
     simp only [threeBusExactPiNet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
       Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply];
     rw [hy]; norm_num; ring)

/-- **Joint intended-domain non-vacuity witness for regular stationary-point exactness**: on the
meshed 3-bus Slack + PV + PQ transmission problem `threeBusExactEPTS`, `threeBusExactSol` lies in
`eptsManifold threeBusExactEPTS`, has nonsingular $6 \times 6$ residual Jacobian (`IsUnit ...det`),
achieves zero cost and zero Euclidean gradient, and satisfies `gradient = 0 ↔ x ∈ eptsManifold`. -/
theorem threeBusExactEPTS_regular_exactness_witness :
    threeBusExactSol ∈ eptsManifold threeBusExactEPTS ∧
      IsUnit (residualJacobian (eptsResidualFDeriv threeBusExactEPTS threeBusExactSol)).det ∧
      eptsResidualCost threeBusExactEPTS threeBusExactSol = 0 ∧
      gradient (eptsResidualCost threeBusExactEPTS) threeBusExactSol = 0 ∧
      (gradient (eptsResidualCost threeBusExactEPTS) threeBusExactSol = 0 ↔
        threeBusExactSol ∈ eptsManifold threeBusExactEPTS) := by
  obtain ⟨h00, h01, h10, h02, h20, h11, h12, h21, h22⟩ :=
    piNodalAdmittance_threeBusExactPiNet_entries
  have hv0 : eptsVoltage threeBusExactEPTS threeBusExactSol 0 = 11 / 10 := rfl
  have hv1 : eptsVoltage threeBusExactEPTS threeBusExactSol 1 = 21 / 20 := rfl
  have hv2 : eptsVoltage threeBusExactEPTS threeBusExactSol 2 = 19 / 20 := rfl
  have hθ0 : eptsAngle threeBusExactEPTS threeBusExactSol 0 = 0 := rfl
  have hθ1 : eptsAngle threeBusExactEPTS threeBusExactSol 1 = 0 := rfl
  have hθ2 : eptsAngle threeBusExactEPTS threeBusExactSol 2 = 0 := rfl
  have hb0 : threeBusExactEPTS.busType 0 = .slack := rfl
  have hb1 : threeBusExactEPTS.busType 1 = .pv := rfl
  have hb2 : threeBusExactEPTS.busType 2 = .pq := rfl
  have hmem : threeBusExactSol ∈ eptsManifold threeBusExactEPTS := by
    rintro ⟨b, i⟩
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hb with rfl | rfl | rfl <;> rcases hi with rfl | rfl
    · rw [eptsResidual_zero, hb0, calcActivePower_apply, Fin.sum_univ_three, hv0, hv1, hv2, hθ0,
        hθ1, hθ2]
      dsimp [threeBusExactEPTS, threeBusExactSol]; rw [h00, h01, h02]; norm_num
    · rw [eptsResidual_one, hb0, calcReactivePower_apply, Fin.sum_univ_three, hv0, hv1, hv2, hθ0,
        hθ1, hθ2]
      dsimp [threeBusExactEPTS, threeBusExactSol]; rw [h00, h01, h02]; norm_num
    · rw [eptsResidual_zero, hb1, calcActivePower_apply, Fin.sum_univ_three, hv0, hv1, hv2, hθ0,
        hθ1, hθ2]
      dsimp [threeBusExactEPTS]; rw [h10, h11, h12]; norm_num
    · rw [eptsResidual_one, hb1, calcReactivePower_apply, Fin.sum_univ_three, hv0, hv1, hv2, hθ0,
        hθ1, hθ2]
      dsimp [threeBusExactEPTS, threeBusExactSol]; rw [h10, h11, h12]; norm_num
    · rw [eptsResidual_zero, hb2, calcActivePower_apply, Fin.sum_univ_three, hv0, hv1, hv2, hθ0,
        hθ1, hθ2]
      dsimp [threeBusExactEPTS]; rw [h20, h21, h22]; norm_num
    · rw [eptsResidual_one, hb2, calcReactivePower_apply, Fin.sum_univ_three, hv0, hv1, hv2, hθ0,
        hθ1, hθ2]
      dsimp [threeBusExactEPTS]; rw [h20, h21, h22]; norm_num
  have hdet_ne :
      (residualJacobian (eptsResidualFDeriv threeBusExactEPTS threeBusExactSol)).det ≠ 0 := by
    rw [det_residualJacobian_threeBus_eq_neg_det_nr rfl, Matrix.det_fin_three]
    dsimp only [threeBusNRJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons]
    simp only [nrBlockH_apply, nrBlockN_apply, nrBlockM_apply, nrBlockL_apply,
      calcActivePower_apply, calcReactivePower_apply, Fin.sum_univ_three, hv0, hv1, hv2, hθ0, hθ1,
      hθ2, sub_self, Real.cos_zero, Real.sin_zero]
    dsimp only [threeBusExactEPTS]; rw [h10, h11, h12, h20, h21, h22]; norm_num
  have hunit := isUnit_iff_ne_zero.mpr hdet_ne
  exact ⟨hmem, hunit, eptsResidualCost_eq_zero_iff.mpr hmem,
    gradient_eptsResidualCost_eq_zero_of_mem_eptsManifold hmem,
    gradient_eptsResidualCost_eq_zero_iff_mem_eptsManifold hunit⟩

end Benchmarks

end Papers.«arxiv_2507_06883».PowerFlow
