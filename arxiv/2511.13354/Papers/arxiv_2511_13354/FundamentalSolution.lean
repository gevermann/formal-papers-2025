module

public import PaperLib.Analysis.PlanarElasticScattering.KupradzeTensor
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.KelvinBridge
public import Papers.arxiv_2511_13354.SpectralDecoupling

/-!
# Anti-Plane 1D Hexagonal Quasicrystal Elastodynamic Fundamental Solution

Formalization of Section 3.1 (`\label{sec3-1}`, `\eqref{eq4}`–`\eqref{eq5}`, `\eqref{eq10}`,
`\eqref{eq12}`–`\eqref{eq13-2}`) of Tsviatko V. Rangelov, George D. Manolis, and Petia S.
Dineva, *"Half-plane Green\`s function for anti-plane elastic 1D hexagonal QCs"*
(`arXiv:2511.13354`, CC0 1.0):

1. **Scalar Helmholtz fundamental solution (`\eqref{eq10}`)**:
`Papers.arxiv_2511_13354.qcScalarFundSol`
   solving `[a Δ + ρ ω²] p = -δ(x - ξ) q` in both `H_0^{(1)}` and `K_0^{slit}` forms, exchange
   symmetry, radial invariance, off-diagonal `C^∞` smoothness, off-diagonal Helmholtz PDE, and the
   full distributional fundamental solution pairing identity;
2. **Decoupled and coupled `2 × 2` fundamental matrices (`\eqref{eq12-1}`, `\eqref{eq12}`)**:
   `Papers.arxiv_2511_13354.qcDecoupledFundMat` (`h`) and `Papers.arxiv_2511_13354.qcFundSol`
   (`v* = Q h`), exact
   entrywise Hankel and slit-plane Kelvin formulas, matrix symmetry (`v*ᵀ = v*`), exchange symmetry
   (`v*(x, ξ) = v*(ξ, x)`), radial invariance, off-diagonal `C^∞` smoothness, classical off-diagonal
   quasicrystal Helmholtz PDEs (`\eqref{eq4}`, `\eqref{eq7}`), and the full distributional matrix
   fundamental solution identity `[C Δ + Γ] v* = -δ(x - ξ) I₂`;
3. **First partial derivatives, strains, stresses, and tractions (`\eqref{eq5}`, `\eqref{eq13}`,
   `\eqref{eq13-1}`, `\eqref{eq13-2}`)**: radial chain-rule derivatives of the scaled 2D Helmholtz
   fundamental solution (`Papers.arxiv_2511_13354.planarPartial_helmholtzFundSol2DScaled`), exact
   repaired
   entrywise derivatives of `h` (`Papers.arxiv_2511_13354.planarPartial_qcDecoupledFundMat`) and
   `v*`
   (`Papers.arxiv_2511_13354.planarPartial_qcFundSol`), fundamental strains
   (`Papers.arxiv_2511_13354.qcFundStrainPhonon`,
   `Papers.arxiv_2511_13354.qcFundStrainPhason`), stresses
   (`Papers.arxiv_2511_13354.qcFundStressPhonon`,
   `Papers.arxiv_2511_13354.qcFundStressPhason`), and boundary tractions
   (`Papers.arxiv_2511_13354.qcFundTractionPhonon`,
   `Papers.arxiv_2511_13354.qcFundTractionPhason`), together with concrete `(4, 1, 3)` non-vacuity
   witnesses.

## Main declarations

- `Papers.arxiv_2511_13354.qcScalarFundSol`, `Papers.arxiv_2511_13354.qcScalarFundSol_symm`,
  `Papers.arxiv_2511_13354.qcScalarFundSol_eq_helmholtzFundSol`,
  `Papers.arxiv_2511_13354.qcScalarFundSol_eq_hankelH1Int`,
  `Papers.arxiv_2511_13354.qcScalarFundSol_eq_besselKSlit`,
  `Papers.arxiv_2511_13354.contDiffAt_qcScalarFundSol_left`,
  `Papers.arxiv_2511_13354.helmholtz_qcScalarFundSol_eq_zero`,
  `Papers.arxiv_2511_13354.integral_helmholtz_op_mul_qcScalarFundSol`: scalar Helmholtz
  fundamental solution,
  Kelvin/Hankel bridges, smoothness, and classical/distributional PDEs.
- `Papers.arxiv_2511_13354.qcDecoupledFundMat`,
  `Papers.arxiv_2511_13354.qcDecoupledFundMat_eq_hankelH1Int`,
  `Papers.arxiv_2511_13354.qcDecoupledFundMat_eq_besselKSlit`,
  `Papers.arxiv_2511_13354.qcFundSol`,
  `Papers.arxiv_2511_13354.qcFundSol_eq_hankelH1Int`,
  `Papers.arxiv_2511_13354.qcFundSol_eq_besselKSlit`,
  `Papers.arxiv_2511_13354.qcFundSol_isSymm`, `Papers.arxiv_2511_13354.qcFundSol_symm`,
  `Papers.arxiv_2511_13354.qcFundSol_eq_of_norm_eq`: decoupled and coupled `2 × 2` fundamental
  solution
  matrices, closed forms, and symmetries.
- `Papers.arxiv_2511_13354.contDiffAt_qcFundSol_left`,
  `Papers.arxiv_2511_13354.contDiffAt_qcFundSol_right`,
  `Papers.arxiv_2511_13354.qcDecoupledHelmholtzOp_qcDecoupledFundMat_eq_zero`,
  `Papers.arxiv_2511_13354.qcMatrixHelmholtzOp_qcFundSol_eq_zero`,
  `Papers.arxiv_2511_13354.qcHelmholtzOp_qcFundSol_col_eq_zero`,
  `Papers.arxiv_2511_13354.laplacian_eq_planarScalarLaplacian`,
  `Papers.arxiv_2511_13354.integral_qcMatrixHelmholtzOp_mul_qcFundSol`: off-diagonal smoothness,
  classical
  PDEs, and full distributional matrix fundamental solution identity.
- `Papers.arxiv_2511_13354.planarPartial_helmholtzFundSol2DScaled`,
  `Papers.arxiv_2511_13354.planarPartial_helmholtzFundSol2DScaled_eq_besselKSlit`,
  `Papers.arxiv_2511_13354.planarPartial_qcDecoupledFundMat`,
  `Papers.arxiv_2511_13354.planarPartial_qcDecoupledFundMat_eq_hankelH1Int`,
  `Papers.arxiv_2511_13354.planarPartial_qcFundSol`: first partial derivatives of the scalar,
  decoupled, and
  coupled fundamental solutions.
- `Papers.arxiv_2511_13354.qcFundStrainPhonon`, `Papers.arxiv_2511_13354.qcFundStrainPhason`,
  `Papers.arxiv_2511_13354.qcFundStressPhonon`, `Papers.arxiv_2511_13354.qcFundStressPhason`,
  `Papers.arxiv_2511_13354.qcFundTractionPhonon`,
  `Papers.arxiv_2511_13354.qcFundTractionPhason`,
  `Papers.arxiv_2511_13354.qcFundTractionPhonon_eq_sum_stress`,
  `Papers.arxiv_2511_13354.qcFundTractionPhason_eq_sum_stress`,
  `Papers.arxiv_2511_13354.qcFundStress_eq_constitutive`,
  `Papers.arxiv_2511_13354.qcFundSol_witness_ne_zero`: fundamental strains, stresses, tractions,
  and concrete
  `(4, 1, 3)` non-vacuity witnesses.

## Source correspondence

Corresponds to `RMD_QCs.tex` (Section 3.1,
lines 102–245):
- `\label{eq10}` (scalar Helmholtz solution, lines 180–188):
  `Papers.arxiv_2511_13354.qcScalarFundSol`,
  `Papers.arxiv_2511_13354.qcScalarFundSol_eq_hankelH1Int`,
  `Papers.arxiv_2511_13354.qcScalarFundSol_eq_besselKSlit`,
  `Papers.arxiv_2511_13354.helmholtz_qcScalarFundSol_eq_zero`,
  `Papers.arxiv_2511_13354.integral_helmholtz_op_mul_qcScalarFundSol`
- `\label{eq12-1}` (decoupled matrix `h`, lines 205–212):
  `Papers.arxiv_2511_13354.qcDecoupledFundMat`,
  `Papers.arxiv_2511_13354.qcDecoupledFundMat_eq_hankelH1Int`,
  `Papers.arxiv_2511_13354.qcDecoupledFundMat_eq_besselKSlit`
- `\label{eq12}` (QC fundamental matrix `v* = Q h`, lines 191–202):
  `Papers.arxiv_2511_13354.qcFundSol`,
  `Papers.arxiv_2511_13354.qcFundSol_eq_hankelH1Int`,
  `Papers.arxiv_2511_13354.qcFundSol_eq_besselKSlit`,
  `Papers.arxiv_2511_13354.qcFundSol_isSymm`, `Papers.arxiv_2511_13354.qcFundSol_symm`,
  `Papers.arxiv_2511_13354.qcFundSol_eq_of_norm_eq`
- `\label{eq4}`, `\label{eq7}` (fundamental matrix PDE, lines 106–130):
  `Papers.arxiv_2511_13354.qcDecoupledHelmholtzOp_qcDecoupledFundMat_eq_zero`,
  `Papers.arxiv_2511_13354.qcMatrixHelmholtzOp_qcFundSol_eq_zero`,
  `Papers.arxiv_2511_13354.qcHelmholtzOp_qcFundSol_col_eq_zero`,
  `Papers.arxiv_2511_13354.integral_qcMatrixHelmholtzOp_mul_qcFundSol`
- `\label{eq13-1}`, `\label{eq13-2}` (first partial derivatives, lines 223–243):
  `Papers.arxiv_2511_13354.planarPartial_helmholtzFundSol2DScaled`,
  `Papers.arxiv_2511_13354.planarPartial_qcDecoupledFundMat`,
  `Papers.arxiv_2511_13354.planarPartial_qcFundSol`
- `\label{eq5}`, `\label{eq13}` (strains, stresses, tractions, lines 117–121, 215–221):
  `Papers.arxiv_2511_13354.qcFundStrainPhonon`, `Papers.arxiv_2511_13354.qcFundStrainPhason`,
  `Papers.arxiv_2511_13354.qcFundStressPhonon`, `Papers.arxiv_2511_13354.qcFundStressPhason`,
  `Papers.arxiv_2511_13354.qcFundTractionPhonon`,
  `Papers.arxiv_2511_13354.qcFundTractionPhason`,
  `Papers.arxiv_2511_13354.qcFundTractionPhonon_eq_sum_stress`,
  `Papers.arxiv_2511_13354.qcFundTractionPhason_eq_sum_stress`,
  `Papers.arxiv_2511_13354.qcFundStress_eq_constitutive`

## Formalization Notes

- Lines 236–243: the printed first partial derivatives of `h` carry the
  opposite signs on all four entries (`-i k_1 ...`, `-i k_1 ...`, `+i k_2 ...`, `-i k_2 ...`)
  compared with differentiating `\eqref{eq12-1}` via `K_0'(z) = -K_1(z)` and the radial chain rule
  `∂_j(-i k r) = -i k r_j / r`, whose two minus signs cancel to `+i k r_j / r * K_1(-i k r)`,
  giving `+i k_1 (cos ψ / (2 π a_1)) (r_j / r) K_1(-i k_1 r)` for `h^u_{31,j}`,
  `+i k_1 (sin ψ / (2 π a_1)) (r_j / r) K_1(-i k_1 r)` for `h^u_{32,j}`,
  `-i k_2 (sin ψ / (2 π a_2)) (r_j / r) K_1(-i k_2 r)` for `h^w_{31,j}`, and
  `+i k_2 (cos ψ / (2 π a_2)) (r_j / r) K_1(-i k_2 r)` for `h^w_{32,j}`
  (`Papers.arxiv_2511_13354.planarPartial_qcDecoupledFundMat`).
- Line 119: prints `\varepsilon_{3i,j}` and `w_{3i,j}` where line 121 and
  `\eqref{eq13}` (lines 217–219) use the strains `\varepsilon_{3ij} = \frac{1}{2} u^\ast_{3i,j}`
  and `\omega_{3ij} = w^\ast_{3i,j}`.
- Line 219: writes `G_{3i} = H_{3ij} n_j(x)` whereas line 217 writes
  `t_{3i} = \sigma_{3ij} n_j`.
- Line 104: refers to `Eqs. \eqref{eq5}` where the homogeneous system `\eqref{eq3}` (whose
  fundamental solution is defined by `\eqref{eq4}`) is meant.
-/

public section

namespace Papers.arxiv_2511_13354

open Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology

/-! ### Scalar Helmholtz Fundamental Solution (`\eqref{eq10}`) -/

section ScalarFundSol

/-- Scaled 2D outgoing Helmholtz fundamental solution
`p(x, ξ) = (q / a) Φ_{k, ξ}(x) = (i q / (4 a)) H_0^{(1)}(k ‖x - ξ‖)` solving
`[a Δ + ρ ω²] p = -δ(x - ξ) q` for `k = √(ρ / a) ω`. -/
noncomputable def qcScalarFundSol (a rho omega : ℝ) (q : ℂ)
    (x xi : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (q / (a : ℂ)) * TemperedDistribution.helmholtzFundSol2DScaled (qcWaveNumber a rho omega) xi x

/-- Definitional unfolding of `qcScalarFundSol`. -/
lemma qcScalarFundSol_def (a rho omega : ℝ) (q : ℂ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcScalarFundSol a rho omega q x xi =
      (q / (a : ℂ)) *
        TemperedDistribution.helmholtzFundSol2DScaled (qcWaveNumber a rho omega) xi x := by rfl

/-- Zero source charge gives zero scalar fundamental solution. -/
@[simp, grind =] lemma qcScalarFundSol_zero_charge (a rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcScalarFundSol a rho omega 0 x xi = 0 := by
  simp [qcScalarFundSol_def]

/-- Negation of the source charge negates `qcScalarFundSol`. -/
@[simp] lemma qcScalarFundSol_neg_charge (a rho omega : ℝ) (q : ℂ)
    (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcScalarFundSol a rho omega (-q) x xi = -qcScalarFundSol a rho omega q x xi := by
  simp [qcScalarFundSol_def, neg_div]

/-- Constant scaling of the source charge pulls out of `qcScalarFundSol`. -/
@[simp] lemma qcScalarFundSol_const_mul_charge (a rho omega : ℝ) (c q : ℂ)
    (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcScalarFundSol a rho omega (c * q) x xi = c * qcScalarFundSol a rho omega q x xi := by
  simp [qcScalarFundSol_def]; ring

/-- Additivity of `qcScalarFundSol` in the source charge `q`. -/
lemma qcScalarFundSol_add_charge (a rho omega : ℝ) (q1 q2 : ℂ)
    (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcScalarFundSol a rho omega (q1 + q2) x xi =
      qcScalarFundSol a rho omega q1 x xi + qcScalarFundSol a rho omega q2 x xi := by
  simp [qcScalarFundSol_def, add_div, add_mul]

/-- Exchange symmetry `qcScalarFundSol a rho omega q x xi = qcScalarFundSol a rho omega q xi x`. -/
theorem qcScalarFundSol_symm (a rho omega : ℝ) (q : ℂ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcScalarFundSol a rho omega q x xi = qcScalarFundSol a rho omega q xi x := by
  rw [qcScalarFundSol_def, qcScalarFundSol_def,
    TemperedDistribution.helmholtzFundSol2DScaled_symm]

/-- Translation invariance `qcScalarFundSol a rho omega q x xi = qcScalarFundSol a rho omega q
(x - xi) 0`. -/
lemma qcScalarFundSol_eq_origin (a rho omega : ℝ) (q : ℂ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcScalarFundSol a rho omega q x xi = qcScalarFundSol a rho omega q (x - xi) 0 := by
  simp [qcScalarFundSol_def, TemperedDistribution.helmholtzFundSol2DScaled_def]

/-- Radial invariance: `qcScalarFundSol a rho omega q x xi` depends on `(x, xi)` only through
`‖x - xi‖`. -/
theorem qcScalarFundSol_eq_of_norm_eq (a rho omega : ℝ) (q : ℂ)
    {x xi x' xi' : EuclideanSpace ℝ (Fin 2)} (h : ‖x - xi‖ = ‖x' - xi'‖) :
    qcScalarFundSol a rho omega q x xi = qcScalarFundSol a rho omega q x' xi' := by
  simp [qcScalarFundSol_def, TemperedDistribution.helmholtzFundSol2DScaled_def, h]

/-- Bridge expressing `qcScalarFundSol` via `Elasticity.helmholtzFundSol`. -/
theorem qcScalarFundSol_eq_helmholtzFundSol (a rho omega : ℝ) (q : ℂ)
    (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcScalarFundSol a rho omega q x xi =
      (q / (a : ℂ)) * Elasticity.helmholtzFundSol (qcWaveNumber a rho omega) x xi := by
  rw [qcScalarFundSol_def, TemperedDistribution.helmholtzFundSol2DScaled_def,
    Elasticity.helmholtzFundSol_def]

/-- First-kind Hankel representation `qcScalarFundSol = (i q / (4 a)) H_0^{(1)}(k ‖x - ξ‖)`. -/
theorem qcScalarFundSol_eq_hankelH1Int (a rho omega : ℝ) (q : ℂ)
    (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcScalarFundSol a rho omega q x xi =
      (Complex.I * q / (4 * (a : ℂ))) *
        Complex.hankelH1Int 0 (qcWaveNumber a rho omega * ‖x - xi‖) := by
  rw [qcScalarFundSol_def, TemperedDistribution.helmholtzFundSol2DScaled_def]
  ring

/-- Slit-plane Macdonald representation
`qcScalarFundSol = (q / (2 π a)) K_0^{slit}(-i k ‖x - ξ‖)` for `0 < a`, `0 < rho`, `0 < omega`,
and `x ≠ xi`. -/
theorem qcScalarFundSol_eq_besselKSlit {a rho omega : ℝ} (ha : 0 < a) (hrho : 0 < rho)
    (homega : 0 < omega) (q : ℂ) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    qcScalarFundSol a rho omega q x xi =
      (q / (2 * Real.pi * a : ℂ)) *
        Complex.besselKSlit 0 (-Complex.I * (qcWaveNumber a rho omega : ℂ) * (‖x - xi‖ : ℂ)) := by
  have hk : 0 < qcWaveNumber a rho omega := qcWaveNumber_pos ha hrho homega
  rw [qcScalarFundSol_def, TemperedDistribution.helmholtzFundSol2DScaled_eq_besselKSlit hk hx]
  ring

/-- Strict nonvanishing of `qcScalarFundSol a rho omega q x xi` for `0 < a`, `0 < rho`, `0 < omega`,
`q ≠ 0`, and `x ≠ xi`. -/
theorem qcScalarFundSol_ne_zero {a rho omega : ℝ} (ha : 0 < a) (hrho : 0 < rho)
    (homega : 0 < omega) {q : ℂ} (hq : q ≠ 0) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    qcScalarFundSol a rho omega q x xi ≠ 0 := by
  rw [qcScalarFundSol_def]
  exact mul_ne_zero (div_ne_zero hq (Complex.ofReal_ne_zero.mpr ha.ne'))
    (TemperedDistribution.helmholtzFundSol2DScaled_ne_zero (qcWaveNumber_pos ha hrho homega) hx)

/-- Off-diagonal `C^∞` smoothness of `z ↦ qcScalarFundSol a rho omega q z xi` at `x ≠ xi`. -/
theorem contDiffAt_qcScalarFundSol_left {a rho omega : ℝ} (ha : 0 < a) (hrho : 0 < rho)
    (homega : 0 < omega) (q : ℂ) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    ContDiffAt ℝ ∞ (fun z ↦ qcScalarFundSol a rho omega q z xi) x := by
  rw [show (fun z ↦ qcScalarFundSol a rho omega q z xi) =
      fun z ↦ (q / (a : ℂ)) * Elasticity.helmholtzFundSol (qcWaveNumber a rho omega) z xi from
    funext fun z ↦ qcScalarFundSol_eq_helmholtzFundSol a rho omega q z xi]
  exact contDiffAt_const.mul
    (Elasticity.contDiffAt_helmholtzFundSol_left (qcWaveNumber_pos ha hrho homega) hx)

/-- Off-diagonal `C^∞` smoothness of `z ↦ qcScalarFundSol a rho omega q x z` at `x ≠ xi`. -/
theorem contDiffAt_qcScalarFundSol_right {a rho omega : ℝ} (ha : 0 < a) (hrho : 0 < rho)
    (homega : 0 < omega) (q : ℂ) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    ContDiffAt ℝ ∞ (fun z ↦ qcScalarFundSol a rho omega q x z) xi := by
  rw [show (fun z ↦ qcScalarFundSol a rho omega q x z) =
      fun z ↦ qcScalarFundSol a rho omega q z x from
    funext fun z ↦ qcScalarFundSol_symm a rho omega q x z]
  exact contDiffAt_qcScalarFundSol_left ha hrho homega q hx.symm

private lemma planarScalarLaplacian_const_mul (c : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (fun z ↦ c * f z) x =
      c * Elasticity.planarScalarLaplacian f x := by
  have hp0 : Elasticity.planarPartial 0 (fun z ↦ c * f z) =
      fun z ↦ c * Elasticity.planarPartial 0 f z :=
    funext fun z ↦ Elasticity.planarPartial_const_mul 0 c f z
  have hp1 : Elasticity.planarPartial 1 (fun z ↦ c * f z) =
      fun z ↦ c * Elasticity.planarPartial 1 f z :=
    funext fun z ↦ Elasticity.planarPartial_const_mul 1 c f z
  rw [Elasticity.planarScalarLaplacian_def, hp0, hp1, Elasticity.planarPartial_const_mul,
    Elasticity.planarPartial_const_mul, Elasticity.planarScalarLaplacian_def]
  ring

/-- Off-diagonal classical Helmholtz PDE for `qcScalarFundSol`:
`a Δ_x p(x, ξ) + ρ ω² p(x, ξ) = 0` for `0 < a`, `0 < rho`, `0 < omega`, and `x ≠ xi`. -/
theorem helmholtz_qcScalarFundSol_eq_zero {a rho omega : ℝ} (ha : 0 < a) (hrho : 0 < rho)
    (homega : 0 < omega) (q : ℂ) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    (a : ℂ) * Elasticity.planarScalarLaplacian (fun z ↦ qcScalarFundSol a rho omega q z xi) x +
        ((rho * omega ^ 2 : ℝ) : ℂ) * qcScalarFundSol a rho omega q x xi = 0 := by
  have hfun : (fun z ↦ qcScalarFundSol a rho omega q z xi) =
      fun z ↦ (q / (a : ℂ)) * Elasticity.helmholtzFundSol (qcWaveNumber a rho omega) z xi :=
    funext fun z ↦ qcScalarFundSol_eq_helmholtzFundSol a rho omega q z xi
  have hpde := Elasticity.planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero
    (qcWaveNumber_pos ha hrho homega) hx
  have hdisp : (a : ℂ) * (qcWaveNumber a rho omega : ℂ) ^ 2 = ((rho * omega ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast mul_qcWaveNumber_sq ha hrho.le omega
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [hfun, planarScalarLaplacian_const_mul, ← hdisp]
  calc (a : ℂ) * ((q / (a : ℂ)) * Elasticity.planarScalarLaplacian
          (fun z ↦ Elasticity.helmholtzFundSol (qcWaveNumber a rho omega) z xi) x) +
        (a : ℂ) * (qcWaveNumber a rho omega : ℂ) ^ 2 *
          ((q / (a : ℂ)) * Elasticity.helmholtzFundSol (qcWaveNumber a rho omega) x xi)
      = q * (Elasticity.planarScalarLaplacian
          (fun z ↦ Elasticity.helmholtzFundSol (qcWaveNumber a rho omega) z xi) x +
          (qcWaveNumber a rho omega : ℂ) ^ 2 *
            Elasticity.helmholtzFundSol (qcWaveNumber a rho omega) x xi) := by
          field_simp [haC]
    _ = 0 := by rw [hpde, mul_zero]

/-- Integrability of `x ↦ φ x * qcScalarFundSol a rho omega q x xi` for every `0 < a`, `0 < rho`,
`0 < omega`, source charge `q : ℂ`, center `xi`, and 2D Schwartz function `φ`. -/
theorem integrable_schwartz_mul_qcScalarFundSol {a rho omega : ℝ} (ha : 0 < a) (hrho : 0 < rho)
    (homega : 0 < omega) (q : ℂ) (xi : EuclideanSpace ℝ (Fin 2))
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ x * qcScalarFundSol a rho omega q x xi) := by
  have hk : 0 < qcWaveNumber a rho omega := qcWaveNumber_pos ha hrho homega
  have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ x * qcScalarFundSol a rho omega q x xi) =
      fun x ↦ (q / (a : ℂ)) * (φ x *
        TemperedDistribution.helmholtzFundSol2DScaled (qcWaveNumber a rho omega) xi x) := by
    ext x
    rw [qcScalarFundSol_def]
    ring
  rw [hcongr]
  exact (TemperedDistribution.integrable_schwartz_mul_helmholtzFundSol2DScaled hk xi φ).const_mul _

/-- Full distributional Helmholtz PDE for `qcScalarFundSol` when `0 < a`, `0 < rho`, `0 < omega`:
`∫ x, (a Δφ(x) + ρ ω² φ(x)) qcScalarFundSol a rho omega q x xi = -q φ(ξ)`. -/
theorem integral_helmholtz_op_mul_qcScalarFundSol {a rho omega : ℝ} (ha : 0 < a) (hrho : 0 < rho)
    (homega : 0 < omega) (q : ℂ) (xi : EuclideanSpace ℝ (Fin 2))
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      ((a : ℂ) * Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + ((rho * omega ^ 2 : ℝ) : ℂ) * φ x) *
        qcScalarFundSol a rho omega q x xi = -q * φ xi := by
  simp_rw [qcScalarFundSol_def]
  exact TemperedDistribution.integral_helmholtz_op_mul_fundSol2DScaled ha hrho homega
    (qcWaveNumber_def a rho omega) q xi φ

end ScalarFundSol

/-! ### Decoupled Matrix `h` (`\eqref{eq12-1}`) and Matrix `v*` (`\eqref{eq12}`) -/

section FundamentalMatrices

/-- Decoupled `2 × 2` fundamental solution matrix `h = [[h^u_{31}, h^u_{32}], [h^w_{31}, h^w_{32}]]`
solving `[A Δ + Γ] h = -Qᵀ δ(x - ξ)`. -/
noncomputable def qcDecoupledFundMat (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  let a1 := qcEigenvaluePos c44 R3 K2
  let a2 := qcEigenvalueNeg c44 R3 K2
  let psi := qcAngle c44 R3 K2
  Matrix.of fun i j ↦
    qcScalarFundSol (if i = 0 then a1 else a2) rho omega
      (if i = 0 then (if j = 0 then (Real.cos psi : ℂ) else (Real.sin psi : ℂ))
      else (if j = 0 then (-Real.sin psi : ℂ) else (Real.cos psi : ℂ))) x xi

/-- Definitional unfolding of `qcDecoupledFundMat`. -/
lemma qcDecoupledFundMat_def (c44 R3 K2 rho omega : ℝ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcDecoupledFundMat c44 R3 K2 rho omega x xi =
      Matrix.of fun i j ↦
        qcScalarFundSol
          (if i = 0 then qcEigenvaluePos c44 R3 K2 else qcEigenvalueNeg c44 R3 K2) rho omega
          (if i = 0 then
            (if j = 0 then (Real.cos (qcAngle c44 R3 K2) : ℂ)
            else (Real.sin (qcAngle c44 R3 K2) : ℂ))
          else
            (if j = 0 then (-Real.sin (qcAngle c44 R3 K2) : ℂ)
            else (Real.cos (qcAngle c44 R3 K2) : ℂ))) x xi := by rfl

/-- Entrywise evaluation of `qcDecoupledFundMat`. -/
@[simp, grind =] lemma qcDecoupledFundMat_apply (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    qcDecoupledFundMat c44 R3 K2 rho omega x xi i j =
      qcScalarFundSol
        (if i = 0 then qcEigenvaluePos c44 R3 K2 else qcEigenvalueNeg c44 R3 K2) rho omega
        (if i = 0 then
          (if j = 0 then (Real.cos (qcAngle c44 R3 K2) : ℂ)
          else (Real.sin (qcAngle c44 R3 K2) : ℂ))
        else
          (if j = 0 then (-Real.sin (qcAngle c44 R3 K2) : ℂ)
          else (Real.cos (qcAngle c44 R3 K2) : ℂ))) x xi := by rfl

/-- Expressing the source charge in `qcDecoupledFundMat` via `(Q_ℂ(ψ)ᵀ) i j`. -/
lemma qcDecoupledFundMat_apply_eq_transpose_qcRotationMatrixC (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    qcDecoupledFundMat c44 R3 K2 rho omega x xi i j =
      qcScalarFundSol
        (if i = 0 then qcEigenvaluePos c44 R3 K2 else qcEigenvalueNeg c44 R3 K2) rho omega
        ((qcRotationMatrixC (qcAngle c44 R3 K2))ᵀ i j) x xi := by
  fin_cases i <;> fin_cases j <;> simp

/-- Exchange symmetry `h(x, ξ) = h(ξ, x)` of `qcDecoupledFundMat`. -/
theorem qcDecoupledFundMat_symm (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcDecoupledFundMat c44 R3 K2 rho omega x xi = qcDecoupledFundMat c44 R3 K2 rho omega xi x := by
  ext i j
  rw [qcDecoupledFundMat_apply, qcDecoupledFundMat_apply, qcScalarFundSol_symm]

/-- Radial invariance of `qcDecoupledFundMat`. -/
theorem qcDecoupledFundMat_eq_of_norm_eq (c44 R3 K2 rho omega : ℝ)
    {x xi x' xi' : EuclideanSpace ℝ (Fin 2)} (h : ‖x - xi‖ = ‖x' - xi'‖) :
    qcDecoupledFundMat c44 R3 K2 rho omega x xi =
      qcDecoupledFundMat c44 R3 K2 rho omega x' xi' := by
  ext i j
  exact qcScalarFundSol_eq_of_norm_eq _ rho omega _ h

/-- First-kind Hankel closed form for `qcDecoupledFundMat`. -/
theorem qcDecoupledFundMat_eq_hankelH1Int (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcDecoupledFundMat c44 R3 K2 rho omega x xi =
      (let a1 := qcEigenvaluePos c44 R3 K2
      let a2 := qcEigenvalueNeg c44 R3 K2
      let k1 := qcWaveNumber a1 rho omega
      let k2 := qcWaveNumber a2 rho omega
      let psi := qcAngle c44 R3 K2
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then
            (Complex.I * (Real.cos psi : ℂ) / (4 * (a1 : ℂ))) *
              Complex.hankelH1Int 0 (k1 * ‖x - xi‖)
          else
            (Complex.I * (Real.sin psi : ℂ) / (4 * (a1 : ℂ))) *
              Complex.hankelH1Int 0 (k1 * ‖x - xi‖)
        else
          if j = 0 then
            -(Complex.I * (Real.sin psi : ℂ) / (4 * (a2 : ℂ))) *
              Complex.hankelH1Int 0 (k2 * ‖x - xi‖)
          else
            (Complex.I * (Real.cos psi : ℂ) / (4 * (a2 : ℂ))) *
              Complex.hankelH1Int 0 (k2 * ‖x - xi‖)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qcDecoupledFundMat_apply, qcScalarFundSol_eq_hankelH1Int, neg_div]

/-- Slit-plane Macdonald closed form for `qcDecoupledFundMat` under `IsPosDefQC c44 R3 K2`,
`0 < rho`, `0 < omega`, and `x ≠ xi`. -/
theorem qcDecoupledFundMat_eq_besselKSlit {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    qcDecoupledFundMat c44 R3 K2 rho omega x xi =
      (let a1 := qcEigenvaluePos c44 R3 K2
      let a2 := qcEigenvalueNeg c44 R3 K2
      let k1 := qcWaveNumber a1 rho omega
      let k2 := qcWaveNumber a2 rho omega
      let psi := qcAngle c44 R3 K2
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then
            ((Real.cos psi : ℂ) / (2 * Real.pi * a1 : ℂ)) *
              Complex.besselKSlit 0 (-Complex.I * (k1 : ℂ) * (‖x - xi‖ : ℂ))
          else
            ((Real.sin psi : ℂ) / (2 * Real.pi * a1 : ℂ)) *
              Complex.besselKSlit 0 (-Complex.I * (k1 : ℂ) * (‖x - xi‖ : ℂ))
        else
          if j = 0 then
            (-(Real.sin psi : ℂ) / (2 * Real.pi * a2 : ℂ)) *
              Complex.besselKSlit 0 (-Complex.I * (k2 : ℂ) * (‖x - xi‖ : ℂ))
          else
            ((Real.cos psi : ℂ) / (2 * Real.pi * a2 : ℂ)) *
              Complex.besselKSlit 0 (-Complex.I * (k2 : ℂ) * (‖x - xi‖ : ℂ))) := by
  have ha1 : 0 < qcEigenvaluePos c44 R3 K2 := qcEigenvaluePos_pos hpos
  have ha2 : 0 < qcEigenvalueNeg c44 R3 K2 := qcEigenvalueNeg_pos hpos
  ext i j
  fin_cases i <;> fin_cases j
  · simp [qcDecoupledFundMat_apply, qcScalarFundSol_eq_besselKSlit ha1 hrho homega _ hx]
  · simp [qcDecoupledFundMat_apply, qcScalarFundSol_eq_besselKSlit ha1 hrho homega _ hx]
  · simp [qcDecoupledFundMat_apply, qcScalarFundSol_eq_besselKSlit ha2 hrho homega _ hx]
  · simp [qcDecoupledFundMat_apply, qcScalarFundSol_eq_besselKSlit ha2 hrho homega _ hx]

/-- `2 × 2` fundamental solution matrix `v*(x, ξ) = Q_ℂ(ψ) h(x, ξ)` for the time-harmonic
anti-plane 1D hexagonal quasicrystal. -/
noncomputable def qcFundSol (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  qcRotationMatrixC (qcAngle c44 R3 K2) * qcDecoupledFundMat c44 R3 K2 rho omega x xi

/-- Definitional unfolding of `qcFundSol`. -/
lemma qcFundSol_def (c44 R3 K2 rho omega : ℝ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcFundSol c44 R3 K2 rho omega x xi =
      qcRotationMatrixC (qcAngle c44 R3 K2) * qcDecoupledFundMat c44 R3 K2 rho omega x xi := by rfl

/-- Entrywise expansion of `qcFundSol = Q_ℂ(ψ) h`. -/
theorem qcFundSol_apply (c44 R3 K2 rho omega : ℝ) (x xi : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 2) :
    qcFundSol c44 R3 K2 rho omega x xi i j =
      if i = 0 then
        (Real.cos (qcAngle c44 R3 K2) : ℂ) * qcDecoupledFundMat c44 R3 K2 rho omega x xi 0 j -
          (Real.sin (qcAngle c44 R3 K2) : ℂ) * qcDecoupledFundMat c44 R3 K2 rho omega x xi 1 j
      else
        (Real.sin (qcAngle c44 R3 K2) : ℂ) * qcDecoupledFundMat c44 R3 K2 rho omega x xi 0 j +
          (Real.cos (qcAngle c44 R3 K2) : ℂ) * qcDecoupledFundMat c44 R3 K2 rho omega x xi 1 j := by
  rw [qcFundSol_def, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [sub_eq_add_neg]

/-- First-kind Hankel closed form for `qcFundSol`. -/
theorem qcFundSol_eq_hankelH1Int (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcFundSol c44 R3 K2 rho omega x xi =
      (let a1 := qcEigenvaluePos c44 R3 K2
      let a2 := qcEigenvalueNeg c44 R3 K2
      let k1 := qcWaveNumber a1 rho omega
      let k2 := qcWaveNumber a2 rho omega
      let psi := qcAngle c44 R3 K2
      let p1 := (Complex.I / (4 * (a1 : ℂ))) * Complex.hankelH1Int 0 (k1 * ‖x - xi‖)
      let p2 := (Complex.I / (4 * (a2 : ℂ))) * Complex.hankelH1Int 0 (k2 * ‖x - xi‖)
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then
            (Real.cos psi : ℂ) ^ 2 * p1 + (Real.sin psi : ℂ) ^ 2 * p2
          else
            (Real.cos psi : ℂ) * (Real.sin psi : ℂ) * (p1 - p2)
        else
          if j = 0 then
            (Real.cos psi : ℂ) * (Real.sin psi : ℂ) * (p1 - p2)
          else
            (Real.sin psi : ℂ) ^ 2 * p1 + (Real.cos psi : ℂ) ^ 2 * p2) := by
  ext i j
  rw [qcFundSol_apply, qcDecoupledFundMat_eq_hankelH1Int]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Slit-plane Macdonald closed form for `qcFundSol` under `IsPosDefQC c44 R3 K2`, `0 < rho`,
`0 < omega`, and `x ≠ xi`. -/
theorem qcFundSol_eq_besselKSlit {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    qcFundSol c44 R3 K2 rho omega x xi =
      (let a1 := qcEigenvaluePos c44 R3 K2
      let a2 := qcEigenvalueNeg c44 R3 K2
      let k1 := qcWaveNumber a1 rho omega
      let k2 := qcWaveNumber a2 rho omega
      let psi := qcAngle c44 R3 K2
      let p1 := (1 / (2 * Real.pi * a1 : ℂ)) *
        Complex.besselKSlit 0 (-Complex.I * (k1 : ℂ) * (‖x - xi‖ : ℂ))
      let p2 := (1 / (2 * Real.pi * a2 : ℂ)) *
        Complex.besselKSlit 0 (-Complex.I * (k2 : ℂ) * (‖x - xi‖ : ℂ))
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then
            (Real.cos psi : ℂ) ^ 2 * p1 + (Real.sin psi : ℂ) ^ 2 * p2
          else
            (Real.cos psi : ℂ) * (Real.sin psi : ℂ) * (p1 - p2)
        else
          if j = 0 then
            (Real.cos psi : ℂ) * (Real.sin psi : ℂ) * (p1 - p2)
          else
            (Real.sin psi : ℂ) ^ 2 * p1 + (Real.cos psi : ℂ) ^ 2 * p2) := by
  ext i j
  rw [qcFundSol_apply, qcDecoupledFundMat_eq_besselKSlit hpos hrho homega hx]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Matrix symmetry `(qcFundSol c44 R3 K2 rho omega x xi).IsSymm` (i.e. `v*(x, ξ)ᵀ = v*(x, ξ)`). -/
@[simp] theorem qcFundSol_isSymm (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) :
    (qcFundSol c44 R3 K2 rho omega x xi).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, qcFundSol_apply, qcFundSol_apply, qcDecoupledFundMat_apply,
    qcDecoupledFundMat_apply, qcDecoupledFundMat_apply, qcDecoupledFundMat_apply]
  fin_cases i <;> fin_cases j <;> simp [qcScalarFundSol_def] <;> ring

/-- Exchange symmetry `qcFundSol c44 R3 K2 rho omega x xi = qcFundSol c44 R3 K2 rho omega xi x`. -/
theorem qcFundSol_symm (c44 R3 K2 rho omega : ℝ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcFundSol c44 R3 K2 rho omega x xi = qcFundSol c44 R3 K2 rho omega xi x := by
  rw [qcFundSol_def, qcFundSol_def, qcDecoupledFundMat_symm]

/-- Radial invariance: `qcFundSol c44 R3 K2 rho omega x xi` depends only on `‖x - xi‖`. -/
theorem qcFundSol_eq_of_norm_eq (c44 R3 K2 rho omega : ℝ)
    {x xi x' xi' : EuclideanSpace ℝ (Fin 2)} (h : ‖x - xi‖ = ‖x' - xi'‖) :
    qcFundSol c44 R3 K2 rho omega x xi = qcFundSol c44 R3 K2 rho omega x' xi' := by
  rw [qcFundSol_def, qcFundSol_def,
    qcDecoupledFundMat_eq_of_norm_eq c44 R3 K2 rho omega h]

end FundamentalMatrices

/-! ### Off-Diagonal Smoothness, Classical PDEs, and Distributional Matrix PDE -/

section SmoothnessAndPDE

/-- Entrywise off-diagonal `C^∞` smoothness of `z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z xi`
at `x ≠ xi`. -/
theorem contDiffAt_qcDecoupledFundMat_left {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z xi i j) x := by
  have ha1 : 0 < qcEigenvaluePos c44 R3 K2 := qcEigenvaluePos_pos hpos
  have ha2 : 0 < qcEigenvalueNeg c44 R3 K2 := qcEigenvalueNeg_pos hpos
  simp only [qcDecoupledFundMat_apply]
  fin_cases i
  · exact contDiffAt_qcScalarFundSol_left ha1 hrho homega _ hx
  · exact contDiffAt_qcScalarFundSol_left ha2 hrho homega _ hx

/-- Entrywise off-diagonal `C^∞` smoothness of `z ↦ qcDecoupledFundMat c44 R3 K2 rho omega x z`
at `x ≠ xi`. -/
theorem contDiffAt_qcDecoupledFundMat_right {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega x z i j) xi := by
  rw [show (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega x z i j) =
      fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z x i j from
    funext fun z ↦ by rw [qcDecoupledFundMat_symm]]
  exact contDiffAt_qcDecoupledFundMat_left hpos hrho homega hx.symm i j

/-- Entrywise off-diagonal `C^∞` smoothness of `z ↦ qcFundSol c44 R3 K2 rho omega z xi`
at `x ≠ xi`. -/
theorem contDiffAt_qcFundSol_left {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi i j) x := by
  have h0 := contDiffAt_qcDecoupledFundMat_left hpos hrho homega hx 0 j
  have h1 := contDiffAt_qcDecoupledFundMat_left hpos hrho homega hx 1 j
  have hfun : (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi i j) =
      if i = 0 then
        fun z ↦ (Real.cos (qcAngle c44 R3 K2) : ℂ) *
            qcDecoupledFundMat c44 R3 K2 rho omega z xi 0 j -
          (Real.sin (qcAngle c44 R3 K2) : ℂ) *
            qcDecoupledFundMat c44 R3 K2 rho omega z xi 1 j
      else
        fun z ↦ (Real.sin (qcAngle c44 R3 K2) : ℂ) *
            qcDecoupledFundMat c44 R3 K2 rho omega z xi 0 j +
          (Real.cos (qcAngle c44 R3 K2) : ℂ) *
            qcDecoupledFundMat c44 R3 K2 rho omega z xi 1 j := by
    ext z
    fin_cases i <;> simp [qcFundSol_apply]
  rw [hfun]
  fin_cases i
  · exact (contDiffAt_const.mul h0).sub (contDiffAt_const.mul h1)
  · exact (contDiffAt_const.mul h0).add (contDiffAt_const.mul h1)

/-- Entrywise off-diagonal `C^∞` smoothness of `z ↦ qcFundSol c44 R3 K2 rho omega x z`
at `x ≠ xi`. -/
theorem contDiffAt_qcFundSol_right {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z ↦ qcFundSol c44 R3 K2 rho omega x z i j) xi := by
  rw [show (fun z ↦ qcFundSol c44 R3 K2 rho omega x z i j) =
      fun z ↦ qcFundSol c44 R3 K2 rho omega z x i j from
    funext fun z ↦ by rw [qcFundSol_symm]]
  exact contDiffAt_qcFundSol_left hpos hrho homega hx.symm i j

/-- Off-diagonal decoupled matrix Helmholtz PDE `[A Δ + Γ] h(·, ξ) = 0` at `x ≠ xi`. -/
theorem qcDecoupledHelmholtzOp_qcDecoupledFundMat_eq_zero {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    qcDecoupledHelmholtzOp (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2) rho omega
      (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z xi) x = 0 := by
  have ha1 : 0 < qcEigenvaluePos c44 R3 K2 := qcEigenvaluePos_pos hpos
  have ha2 : 0 < qcEigenvalueNeg c44 R3 K2 := qcEigenvalueNeg_pos hpos
  rw [qcDecoupledHelmholtzOp_eq_zero_iff]
  intro i j
  fin_cases i
  · simpa [qcDecoupledFundMat_apply] using helmholtz_qcScalarFundSol_eq_zero ha1 hrho homega _ hx
  · simpa [qcDecoupledFundMat_apply] using helmholtz_qcScalarFundSol_eq_zero ha2 hrho homega _ hx

/-- Off-diagonal coupled quasicrystal matrix Helmholtz PDE `[C Δ + Γ] v*(·, ξ) = 0` at `x ≠ xi`
under `IsWellPosedQC c44 R3 K2`, `0 < rho`, and `0 < omega`. -/
theorem qcMatrixHelmholtzOp_qcFundSol_eq_zero {c44 R3 K2 rho omega : ℝ}
    (hwell : IsWellPosedQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega
      (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi) x = 0 := by
  have hH : ∀ i j : Fin 2,
      ContDiffAt ℝ 2 (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z xi i j) x :=
    fun i j ↦ (contDiffAt_qcDecoupledFundMat_left hwell.isPosDefQC hrho homega hx i j).of_le
      (by simp)
  have hfun : (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi) =
      fun z ↦ qcRotationMatrixC (qcAngle c44 R3 K2) *
        qcDecoupledFundMat c44 R3 K2 rho omega z xi := by
    ext z i j
    rw [qcFundSol_def]
  rw [hfun, hwell.qcMatrixHelmholtzOp_mul_qcRotationMatrixC_eq_zero_iff rho omega hH]
  exact qcDecoupledHelmholtzOp_qcDecoupledFundMat_eq_zero hwell.isPosDefQC hrho homega hx

/-- Column-wise homogeneous quasicrystal Helmholtz PDE for `v*(·, ξ)` at `x ≠ xi` under
`IsWellPosedQC c44 R3 K2`, `0 < rho`, and `0 < omega`. -/
theorem qcHelmholtzOp_qcFundSol_col_eq_zero {c44 R3 K2 rho omega : ℝ}
    (hwell : IsWellPosedQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (j : Fin 2) :
    qcHelmholtzOp c44 R3 K2 rho omega
      (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 0 j)
      (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 1 j) x = 0 := by
  rw [← qcMatrixHelmholtzOp_col_eq_qcHelmholtzOp,
    qcMatrixHelmholtzOp_qcFundSol_eq_zero hwell hrho homega hx]
  rfl

/-- Bridge identifying `Laplacian.laplacian f x` with `Elasticity.planarScalarLaplacian f x` at
any `C^2` point `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem laplacian_eq_planarScalarLaplacian {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = Elasticity.planarScalarLaplacian f x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have heval (v : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v = (fderiv ℝ (fderiv ℝ f) x v) v := by
    rw [fderiv_clm_apply hdf (differentiableAt_const v)]
    simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin 2) ℝ),
    Elasticity.planarScalarLaplacian_def]
  simp only [Elasticity.planarPartial_def, Elasticity.planarBasis_def, Fin.sum_univ_two,
    iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpart (j : Fin 2) :
      (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) = Elasticity.planarPartial j f :=
    funext fun y ↦ by rw [Elasticity.planarPartial_def, Elasticity.planarBasis_def]
  rw [← heval, ← heval, hpart 0, hpart 1]

/-- Full distributional decoupled matrix fundamental solution identity under `IsPosDefQC c44 R3 K2`,
`0 < rho`, and `0 < omega`: for every `2 × 2` entry `(i, j)`, pairing `(aᵢ Δφ + ρ ω² φ)` with
`h(x, ξ)_{ij}` yields `-(Qᵀ)_{ij} φ(ξ)`. -/
theorem integral_qcDecoupledHelmholtzOp_mul_qcDecoupledFundMat {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    (xi : EuclideanSpace ℝ (Fin 2)) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (i j : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      ((if i = 0 then (qcEigenvaluePos c44 R3 K2 : ℂ) else (qcEigenvalueNeg c44 R3 K2 : ℂ)) *
          Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + ((rho * omega ^ 2 : ℝ) : ℂ) * φ x) *
        qcDecoupledFundMat c44 R3 K2 rho omega x xi i j =
      -((qcRotationMatrixC (qcAngle c44 R3 K2))ᵀ i j) * φ xi := by
  have ha1 : 0 < qcEigenvaluePos c44 R3 K2 := qcEigenvaluePos_pos hpos
  have ha2 : 0 < qcEigenvalueNeg c44 R3 K2 := qcEigenvalueNeg_pos hpos
  simp_rw [qcDecoupledFundMat_apply_eq_transpose_qcRotationMatrixC]
  fin_cases i
  · exact integral_helmholtz_op_mul_qcScalarFundSol ha1 hrho homega _ xi φ
  · exact integral_helmholtz_op_mul_qcScalarFundSol ha2 hrho homega _ xi φ

/-- Full distributional matrix fundamental solution PDE: under `IsWellPosedQC c44 R3 K2`,
`0 < rho`, and `0 < omega`, pairing `[C Δ + Γ] φ` with `v*(·, ξ)` produces `-δ(x - ξ) I₂`
entrywise. -/
theorem integral_qcMatrixHelmholtzOp_mul_qcFundSol {c44 R3 K2 rho omega : ℝ}
    (hwell : IsWellPosedQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    (xi : EuclideanSpace ℝ (Fin 2)) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (i j : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      ∑ m : Fin 2,
        (qcConstitutiveMatrixC c44 R3 K2 i m * Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x +
          qcFrequencyMatrixC rho omega i m * φ x) *
        qcFundSol c44 R3 K2 rho omega x xi m j =
      -(if i = j then 1 else 0) * φ xi := by
  have ha1 : 0 < qcEigenvaluePos c44 R3 K2 := qcEigenvaluePos_pos hwell.isPosDefQC
  have ha2 : 0 < qcEigenvalueNeg c44 R3 K2 := qcEigenvalueNeg_pos hwell.isPosDefQC
  let Q := qcRotationMatrixC (qcAngle c44 R3 K2)
  let C := qcConstitutiveMatrixC c44 R3 K2
  let G := qcFrequencyMatrixC rho omega
  let A := qcDiagMatrixC (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2)
  have hCQ : C * Q = Q * A := by
    have hdiag := qcRotationMatrixC_transpose_mul_qcConstitutiveMatrixC_mul hwell
    calc C * Q = 1 * (C * Q) := by rw [Matrix.one_mul]
      _ = (Q * Qᵀ) * (C * Q) := by rw [qcRotationMatrixC_mul_transpose]
      _ = Q * (Qᵀ * C * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * A := by rw [hdiag]
  have hGQ : G * Q = Q * G := by
    dsimp only [G]
    rw [qcFrequencyMatrixC_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hint (k : Fin 2) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Q i k * (((if k = 0 then (qcEigenvaluePos c44 R3 K2 : ℂ)
            else (qcEigenvalueNeg c44 R3 K2 : ℂ)) *
          Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + ((rho * omega ^ 2 : ℝ) : ℂ) * φ x) *
          qcDecoupledFundMat c44 R3 K2 rho omega x xi k j)) := by
    have hL : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (Δ φ) x * qcDecoupledFundMat c44 R3 K2 rho omega x xi k j) := by
      simp_rw [qcDecoupledFundMat_apply_eq_transpose_qcRotationMatrixC]
      fin_cases k
      · exact integrable_schwartz_mul_qcScalarFundSol ha1 hrho homega _ xi (Δ φ)
      · exact integrable_schwartz_mul_qcScalarFundSol ha2 hrho homega _ xi (Δ φ)
    have hR : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        φ x * qcDecoupledFundMat c44 R3 K2 rho omega x xi k j) := by
      simp_rw [qcDecoupledFundMat_apply_eq_transpose_qcRotationMatrixC]
      fin_cases k
      · exact integrable_schwartz_mul_qcScalarFundSol ha1 hrho homega _ xi φ
      · exact integrable_schwartz_mul_qcScalarFundSol ha2 hrho homega _ xi φ
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Q i k * (((if k = 0 then (qcEigenvaluePos c44 R3 K2 : ℂ)
            else (qcEigenvalueNeg c44 R3 K2 : ℂ)) *
          Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + ((rho * omega ^ 2 : ℝ) : ℂ) * φ x) *
          qcDecoupledFundMat c44 R3 K2 rho omega x xi k j)) =
        fun x ↦ Q i k * ((if k = 0 then (qcEigenvaluePos c44 R3 K2 : ℂ)
            else (qcEigenvalueNeg c44 R3 K2 : ℂ)) *
          ((Δ φ) x * qcDecoupledFundMat c44 R3 K2 rho omega x xi k j) +
          ((rho * omega ^ 2 : ℝ) : ℂ) *
            (φ x * qcDecoupledFundMat c44 R3 K2 rho omega x xi k j)) := by
      ext x
      rw [SchwartzMap.laplacian_apply]
      ring
    rw [heq]
    exact ((hL.const_mul _).add (hR.const_mul _)).const_mul _
  have hre : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∑ m : Fin 2,
        (C i m * Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + G i m * φ x) *
        qcFundSol c44 R3 K2 rho omega x xi m j) =
      fun x ↦ ∑ k : Fin 2,
        Q i k * (((if k = 0 then (qcEigenvaluePos c44 R3 K2 : ℂ)
            else (qcEigenvalueNeg c44 R3 K2 : ℂ)) *
          Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + ((rho * omega ^ 2 : ℝ) : ℂ) * φ x) *
          qcDecoupledFundMat c44 R3 K2 rho omega x xi k j) := by
    ext x
    have hCQ_ik : ∀ k : Fin 2,
        C i 0 * Q 0 k + C i 1 * Q 1 k = (Q * A) i k := fun k ↦ by
      rw [← hCQ, Matrix.mul_apply, Fin.sum_univ_two]
    have hGQ_ik : ∀ k : Fin 2,
        G i 0 * Q 0 k + G i 1 * Q 1 k = (Q * G) i k := fun k ↦ by
      rw [← hGQ, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [qcFundSol_def, Matrix.mul_apply, Fin.sum_univ_two]
    have hQA0 : (Q * A) i 0 = Q i 0 * (qcEigenvaluePos c44 R3 K2 : ℂ) := by
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    have hQA1 : (Q * A) i 1 = Q i 1 * (qcEigenvalueNeg c44 R3 K2 : ℂ) := by
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    have hQG0 : (Q * G) i 0 = Q i 0 * ((rho * omega ^ 2 : ℝ) : ℂ) := by
      simp [G, Matrix.mul_apply]
    have hQG1 : (Q * G) i 1 = Q i 1 * ((rho * omega ^ 2 : ℝ) : ℂ) := by
      simp [G, Matrix.mul_apply]
    calc (C i 0 * Δ (φ : _ → ℂ) x + G i 0 * φ x) *
            (Q 0 0 * qcDecoupledFundMat c44 R3 K2 rho omega x xi 0 j +
              Q 0 1 * qcDecoupledFundMat c44 R3 K2 rho omega x xi 1 j) +
          (C i 1 * Δ (φ : _ → ℂ) x + G i 1 * φ x) *
            (Q 1 0 * qcDecoupledFundMat c44 R3 K2 rho omega x xi 0 j +
              Q 1 1 * qcDecoupledFundMat c44 R3 K2 rho omega x xi 1 j)
        = ((C i 0 * Q 0 0 + C i 1 * Q 1 0) * Δ (φ : _ → ℂ) x +
            (G i 0 * Q 0 0 + G i 1 * Q 1 0) * φ x) *
            qcDecoupledFundMat c44 R3 K2 rho omega x xi 0 j +
          ((C i 0 * Q 0 1 + C i 1 * Q 1 1) * Δ (φ : _ → ℂ) x +
            (G i 0 * Q 0 1 + G i 1 * Q 1 1) * φ x) *
            qcDecoupledFundMat c44 R3 K2 rho omega x xi 1 j := by ring
      _ = ((Q * A) i 0 * Δ (φ : _ → ℂ) x + (Q * G) i 0 * φ x) *
            qcDecoupledFundMat c44 R3 K2 rho omega x xi 0 j +
          ((Q * A) i 1 * Δ (φ : _ → ℂ) x + (Q * G) i 1 * φ x) *
            qcDecoupledFundMat c44 R3 K2 rho omega x xi 1 j := by
          rw [hCQ_ik 0, hCQ_ik 1, hGQ_ik 0, hGQ_ik 1]
      _ = Q i 0 * (((qcEigenvaluePos c44 R3 K2 : ℂ) * Δ (φ : _ → ℂ) x +
              ((rho * omega ^ 2 : ℝ) : ℂ) * φ x) *
            qcDecoupledFundMat c44 R3 K2 rho omega x xi 0 j) +
          Q i 1 * (((qcEigenvalueNeg c44 R3 K2 : ℂ) * Δ (φ : _ → ℂ) x +
              ((rho * omega ^ 2 : ℝ) : ℂ) * φ x) *
            qcDecoupledFundMat c44 R3 K2 rho omega x xi 1 j) := by
          rw [hQA0, hQA1, hQG0, hQG1]; ring
      _ = _ := by simp
  change ∫ x : EuclideanSpace ℝ (Fin 2),
      ∑ m : Fin 2, (C i m * Δ (φ : _ → ℂ) x + G i m * φ x) *
        qcFundSol c44 R3 K2 rho omega x xi m j = _
  have hsum : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ k : Fin 2,
      Q i k * (((if k = 0 then (qcEigenvaluePos c44 R3 K2 : ℂ)
          else (qcEigenvalueNeg c44 R3 K2 : ℂ)) *
        Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + ((rho * omega ^ 2 : ℝ) : ℂ) * φ x) *
        qcDecoupledFundMat c44 R3 K2 rho omega x xi k j)) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        Q i 0 * (((if (0 : Fin 2) = 0 then (qcEigenvaluePos c44 R3 K2 : ℂ)
            else (qcEigenvalueNeg c44 R3 K2 : ℂ)) *
          Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + ((rho * omega ^ 2 : ℝ) : ℂ) * φ x) *
          qcDecoupledFundMat c44 R3 K2 rho omega x xi 0 j) +
        Q i 1 * (((if (1 : Fin 2) = 0 then (qcEigenvaluePos c44 R3 K2 : ℂ)
            else (qcEigenvalueNeg c44 R3 K2 : ℂ)) *
          Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + ((rho * omega ^ 2 : ℝ) : ℂ) * φ x) *
          qcDecoupledFundMat c44 R3 K2 rho omega x xi 1 j) :=
    funext fun x ↦ Fin.sum_univ_two _
  rw [hre, hsum, integral_add (hint 0) (hint 1), integral_const_mul, integral_const_mul,
    integral_qcDecoupledHelmholtzOp_mul_qcDecoupledFundMat hwell.isPosDefQC hrho homega xi φ 0 j,
    integral_qcDecoupledHelmholtzOp_mul_qcDecoupledFundMat hwell.isPosDefQC hrho homega xi φ 1 j]
  have hQQt : Q i 0 * Qᵀ 0 j + Q i 1 * Qᵀ 1 j = if i = j then 1 else 0 := by
    have h1 := congr_fun
      (congr_fun (qcRotationMatrixC_mul_transpose (qcAngle c44 R3 K2)) i) j
    simpa [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using h1
  linear_combination -(φ xi) * hQQt

end SmoothnessAndPDE

/-! ### First Partial Derivatives, Strains, Stresses, and Tractions -/

section DerivativesStrainsStressesTractions

private lemma hasFDerivAt_norm_euclidean {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) ((‖u‖)⁻¹ • innerSL ℝ u) u := by
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hd := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt u
    (hasStrictFDerivAt_norm_sq u).hasFDerivAt
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, Real.sqrt_sq hpos.le, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

private lemma hasFDerivAt_norm_euclidean_sub {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - xi‖)
      ((‖x - xi‖)⁻¹ • innerSL ℝ (x - xi)) x := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - xi)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
    simpa using (hasFDerivAt_id x).sub_const xi
  exact ((hasFDerivAt_norm_euclidean (sub_ne_zero.mpr hx)).comp x hsub).congr_fderiv (by
    ext v; simp)

private lemma inner_sub_planarBasis (x xi : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    inner ℝ (x - xi) (Elasticity.planarBasis j) = x j - xi j := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases j <;> simp

/-- First partial derivative of the scaled 2D outgoing Helmholtz fundamental solution in
`H_1^{(1)}` form (`0 < k`, `x ≠ xi`). -/
theorem planarPartial_helmholtzFundSol2DScaled {k : ℝ} (hk : 0 < k)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (j : Fin 2) :
    Elasticity.planarPartial j
        (fun z ↦ TemperedDistribution.helmholtzFundSol2DScaled k xi z) x =
      -(Complex.I * (k : ℂ) / 4) * (((x j - xi j) / ‖x - xi‖ : ℝ) : ℂ) *
        Complex.hankelH1Int 1 (k * ‖x - xi‖) := by
  have hnorm_pos : 0 < ‖x - xi‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hkr : 0 < k * ‖x - xi‖ := mul_pos hk hnorm_pos
  have hH : HasDerivAt (fun y : ℝ ↦ (Complex.I / 4) * Complex.hankelH1Int 0 y)
      ((Complex.I / 4) * (-Complex.hankelH1Int 1 (k * ‖x - xi‖))) (k * ‖x - xi‖) := by
    have h0 := Complex.hasDerivAt_hankelH1Int 0 hkr
    simpa using h0.const_mul (Complex.I / 4)
  have hrad : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ k * ‖z - xi‖)
      ((k * ‖x - xi‖⁻¹) • innerSL ℝ (x - xi)) x := by
    simpa [smul_smul] using (hasFDerivAt_norm_euclidean_sub hx).const_mul k
  have hf : HasFDerivAt
      (fun z ↦ TemperedDistribution.helmholtzFundSol2DScaled k xi z)
      (((Complex.I / 4) * (-Complex.hankelH1Int 1 (k * ‖x - xi‖))) •
        (Complex.ofRealCLM.comp ((k * ‖x - xi‖⁻¹) • innerSL ℝ (x - xi)))) x := by
    have hcomp := hH.hasFDerivAt.comp x hrad
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · simp [TemperedDistribution.helmholtzFundSol2DScaled_def]
    · ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, Complex.real_smul,
        ContinuousLinearMap.toSpanSingleton_apply]
      push_cast
      ring
  rw [hf.planarPartial j]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_planarBasis]
  push_cast
  ring

/-- First partial derivative of the scaled 2D outgoing Helmholtz fundamental solution in slit-plane
Macdonald `K_1^{slit}` form (`0 < k`, `x ≠ xi`). -/
theorem planarPartial_helmholtzFundSol2DScaled_eq_besselKSlit {k : ℝ} (hk : 0 < k)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (j : Fin 2) :
    Elasticity.planarPartial j
        (fun z ↦ TemperedDistribution.helmholtzFundSol2DScaled k xi z) x =
      (Complex.I * (k : ℂ) / (2 * Real.pi : ℂ)) * (((x j - xi j) / ‖x - xi‖ : ℝ) : ℂ) *
        Complex.besselKSlit 1 (-Complex.I * (k : ℂ) * (‖x - xi‖ : ℂ)) := by
  have hkr : 0 < k * ‖x - xi‖ := mul_pos hk (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hK := Complex.besselKSlit_one_neg_I_mul hkr
  rw [show (-Complex.I * ((k * ‖x - xi‖ : ℝ) : ℂ)) =
      -Complex.I * (k : ℂ) * (‖x - xi‖ : ℂ) by push_cast; ring] at hK
  rw [planarPartial_helmholtzFundSol2DScaled hk hx j, hK]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- First partial derivative of `qcScalarFundSol` in `H_1^{(1)}` form (`0 < a`, `0 < rho`,
`0 < omega`, `x ≠ xi`). -/
theorem planarPartial_qcScalarFundSol_eq_hankelH1Int {a rho omega : ℝ} (ha : 0 < a)
    (hrho : 0 < rho) (homega : 0 < omega) (q : ℂ) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi)
    (j : Fin 2) :
    Elasticity.planarPartial j (fun z ↦ qcScalarFundSol a rho omega q z xi) x =
      -(Complex.I * (qcWaveNumber a rho omega : ℂ) * q / (4 * (a : ℂ))) *
        (((x j - xi j) / ‖x - xi‖ : ℝ) : ℂ) *
        Complex.hankelH1Int 1 (qcWaveNumber a rho omega * ‖x - xi‖) := by
  have hk : 0 < qcWaveNumber a rho omega := qcWaveNumber_pos ha hrho homega
  have hfun : (fun z ↦ qcScalarFundSol a rho omega q z xi) =
      fun z ↦ (q / (a : ℂ)) *
        TemperedDistribution.helmholtzFundSol2DScaled (qcWaveNumber a rho omega) xi z :=
    funext fun z ↦ qcScalarFundSol_def a rho omega q z xi
  rw [hfun, Elasticity.planarPartial_const_mul,
    planarPartial_helmholtzFundSol2DScaled hk hx j]
  ring

/-- First partial derivative of `qcScalarFundSol` in `K_1^{slit}` form (`0 < a`, `0 < rho`,
`0 < omega`, `x ≠ xi`). -/
theorem planarPartial_qcScalarFundSol_eq_besselKSlit {a rho omega : ℝ} (ha : 0 < a)
    (hrho : 0 < rho) (homega : 0 < omega) (q : ℂ) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi)
    (j : Fin 2) :
    Elasticity.planarPartial j (fun z ↦ qcScalarFundSol a rho omega q z xi) x =
      (Complex.I * (qcWaveNumber a rho omega : ℂ) * q / (2 * Real.pi * a : ℂ)) *
        (((x j - xi j) / ‖x - xi‖ : ℝ) : ℂ) *
        Complex.besselKSlit 1 (-Complex.I * (qcWaveNumber a rho omega : ℂ) * (‖x - xi‖ : ℂ)) := by
  have hk : 0 < qcWaveNumber a rho omega := qcWaveNumber_pos ha hrho homega
  have hfun : (fun z ↦ qcScalarFundSol a rho omega q z xi) =
      fun z ↦ (q / (a : ℂ)) *
        TemperedDistribution.helmholtzFundSol2DScaled (qcWaveNumber a rho omega) xi z :=
    funext fun z ↦ qcScalarFundSol_def a rho omega q z xi
  rw [hfun, Elasticity.planarPartial_const_mul,
    planarPartial_helmholtzFundSol2DScaled_eq_besselKSlit hk hx j]
  ring

/-- First partial derivatives of `qcDecoupledFundMat` in slit-plane Macdonald `K_1^{slit}` form
for `IsPosDefQC c44 R3 K2`, `0 < rho`, `0 < omega`, and `x ≠ xi`. -/
theorem planarPartial_qcDecoupledFundMat {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (j : Fin 2) :
    Matrix.of (fun i m ↦ Elasticity.planarPartial j
        (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z xi i m) x) =
      (let a1 := qcEigenvaluePos c44 R3 K2
      let a2 := qcEigenvalueNeg c44 R3 K2
      let k1 := qcWaveNumber a1 rho omega
      let k2 := qcWaveNumber a2 rho omega
      let psi := qcAngle c44 R3 K2
      let dir := (((x j - xi j) / ‖x - xi‖ : ℝ) : ℂ)
      Matrix.of fun i m ↦
        if i = 0 then
          if m = 0 then
            (Complex.I * (k1 : ℂ) * (Real.cos psi : ℂ) / (2 * Real.pi * a1 : ℂ)) * dir *
              Complex.besselKSlit 1 (-Complex.I * (k1 : ℂ) * (‖x - xi‖ : ℂ))
          else
            (Complex.I * (k1 : ℂ) * (Real.sin psi : ℂ) / (2 * Real.pi * a1 : ℂ)) * dir *
              Complex.besselKSlit 1 (-Complex.I * (k1 : ℂ) * (‖x - xi‖ : ℂ))
        else
          if m = 0 then
            -(Complex.I * (k2 : ℂ) * (Real.sin psi : ℂ) / (2 * Real.pi * a2 : ℂ)) * dir *
              Complex.besselKSlit 1 (-Complex.I * (k2 : ℂ) * (‖x - xi‖ : ℂ))
          else
            (Complex.I * (k2 : ℂ) * (Real.cos psi : ℂ) / (2 * Real.pi * a2 : ℂ)) * dir *
              Complex.besselKSlit 1 (-Complex.I * (k2 : ℂ) * (‖x - xi‖ : ℂ))) := by
  have ha1 : 0 < qcEigenvaluePos c44 R3 K2 := qcEigenvaluePos_pos hpos
  have ha2 : 0 < qcEigenvalueNeg c44 R3 K2 := qcEigenvalueNeg_pos hpos
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
  · simp only [Matrix.of_apply, qcDecoupledFundMat_apply, eq_self, ite_true]
    exact planarPartial_qcScalarFundSol_eq_besselKSlit ha1 hrho homega _ hx j
  · simp only [Matrix.of_apply, qcDecoupledFundMat_apply, eq_self, ite_true, one_ne_zero, ite_false]
    exact planarPartial_qcScalarFundSol_eq_besselKSlit ha1 hrho homega _ hx j
  · simp only [Matrix.of_apply, qcDecoupledFundMat_apply, one_ne_zero, ite_false, eq_self, ite_true]
    rw [planarPartial_qcScalarFundSol_eq_besselKSlit ha2 hrho homega _ hx j]
    push_cast
    ring
  · simp only [Matrix.of_apply, qcDecoupledFundMat_apply, one_ne_zero, ite_false]
    exact planarPartial_qcScalarFundSol_eq_besselKSlit ha2 hrho homega _ hx j

/-- First partial derivatives of `qcDecoupledFundMat` in `H_1^{(1)}` form for
`IsPosDefQC c44 R3 K2`, `0 < rho`, `0 < omega`, and `x ≠ xi`. -/
theorem planarPartial_qcDecoupledFundMat_eq_hankelH1Int {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (j : Fin 2) :
    Matrix.of (fun i m ↦ Elasticity.planarPartial j
        (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z xi i m) x) =
      (let a1 := qcEigenvaluePos c44 R3 K2
      let a2 := qcEigenvalueNeg c44 R3 K2
      let k1 := qcWaveNumber a1 rho omega
      let k2 := qcWaveNumber a2 rho omega
      let psi := qcAngle c44 R3 K2
      let dir := (((x j - xi j) / ‖x - xi‖ : ℝ) : ℂ)
      Matrix.of fun i m ↦
        if i = 0 then
          if m = 0 then
            -(Complex.I * (k1 : ℂ) * (Real.cos psi : ℂ) / (4 * (a1 : ℂ))) * dir *
              Complex.hankelH1Int 1 (k1 * ‖x - xi‖)
          else
            -(Complex.I * (k1 : ℂ) * (Real.sin psi : ℂ) / (4 * (a1 : ℂ))) * dir *
              Complex.hankelH1Int 1 (k1 * ‖x - xi‖)
        else
          if m = 0 then
            (Complex.I * (k2 : ℂ) * (Real.sin psi : ℂ) / (4 * (a2 : ℂ))) * dir *
              Complex.hankelH1Int 1 (k2 * ‖x - xi‖)
          else
            -(Complex.I * (k2 : ℂ) * (Real.cos psi : ℂ) / (4 * (a2 : ℂ))) * dir *
              Complex.hankelH1Int 1 (k2 * ‖x - xi‖)) := by
  have ha1 : 0 < qcEigenvaluePos c44 R3 K2 := qcEigenvaluePos_pos hpos
  have ha2 : 0 < qcEigenvalueNeg c44 R3 K2 := qcEigenvalueNeg_pos hpos
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
  · simp only [Matrix.of_apply, qcDecoupledFundMat_apply, eq_self, ite_true]
    exact planarPartial_qcScalarFundSol_eq_hankelH1Int ha1 hrho homega _ hx j
  · simp only [Matrix.of_apply, qcDecoupledFundMat_apply, eq_self, ite_true, one_ne_zero, ite_false]
    exact planarPartial_qcScalarFundSol_eq_hankelH1Int ha1 hrho homega _ hx j
  · simp only [Matrix.of_apply, qcDecoupledFundMat_apply, one_ne_zero, ite_false, eq_self, ite_true]
    rw [planarPartial_qcScalarFundSol_eq_hankelH1Int ha2 hrho homega _ hx j]
    push_cast
    ring
  · simp only [Matrix.of_apply, qcDecoupledFundMat_apply, one_ne_zero, ite_false]
    exact planarPartial_qcScalarFundSol_eq_hankelH1Int ha2 hrho homega _ hx j

/-- First partial derivative matrix identity `∂_j v* = Q_ℂ(ψ) * ∂_j h` for
`IsPosDefQC c44 R3 K2`, `0 < rho`, `0 < omega`, and `x ≠ xi`. -/
theorem planarPartial_qcFundSol {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (j : Fin 2) :
    Matrix.of (fun i l ↦ Elasticity.planarPartial j
        (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi i l) x) =
      qcRotationMatrixC (qcAngle c44 R3 K2) *
        Matrix.of (fun i l ↦ Elasticity.planarPartial j
          (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z xi i l) x) := by
  have hdiff (m l : Fin 2) :
      DifferentiableAt ℝ (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z xi m l) x :=
    (contDiffAt_qcDecoupledFundMat_left hpos hrho homega hx m l).differentiableAt (by simp)
  ext i l
  have hfun : (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi i l) =
      fun z ↦ ∑ m : Fin 2, qcRotationMatrixC (qcAngle c44 R3 K2) i m *
        qcDecoupledFundMat c44 R3 K2 rho omega z xi m l := by
    ext z
    rw [qcFundSol_def, Matrix.mul_apply]
  rw [Matrix.of_apply, hfun, Elasticity.planarPartial_sum Finset.univ j
    (fun m _ ↦ (hdiff m l).const_mul _)]
  simp_rw [Elasticity.planarPartial_const_mul]
  rw [Matrix.mul_apply]
  simp

/-- Anti-plane phonon strain `ε_{3ij} = (1 / 2) u*_{3i, j}` of the `i`-th fundamental load mode
in spatial direction `j`. -/
noncomputable def qcFundStrainPhonon (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) : ℂ :=
  phononStrain (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 0 i) x j

/-- Definitional unfolding of `qcFundStrainPhonon`. -/
lemma qcFundStrainPhonon_def (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    qcFundStrainPhonon c44 R3 K2 rho omega x xi i j =
      phononStrain (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 0 i) x j := by rfl

/-- Anti-plane phason strain `ω_{3ij} = w*_{3i, j}` of the `i`-th fundamental load mode in
spatial direction `j`. -/
noncomputable def qcFundStrainPhason (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) : ℂ :=
  phasonStrain (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 1 i) x j

/-- Definitional unfolding of `qcFundStrainPhason`. -/
lemma qcFundStrainPhason_def (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    qcFundStrainPhason c44 R3 K2 rho omega x xi i j =
      phasonStrain (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 1 i) x j := by rfl

/-- Fundamental phonon stress `σ_{3ij} = 2 c44 ε_{3ij} + R3 ω_{3ij}`. -/
noncomputable def qcFundStressPhonon (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) : ℂ :=
  phononStress c44 R3 (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 0 i)
    (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 1 i) x j

/-- Definitional unfolding of `qcFundStressPhonon`. -/
lemma qcFundStressPhonon_def (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    qcFundStressPhonon c44 R3 K2 rho omega x xi i j =
      phononStress c44 R3 (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 0 i)
        (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 1 i) x j := by rfl

/-- Fundamental phason stress `H_{3ij} = 2 R3 ε_{3ij} + K2 ω_{3ij}`. -/
noncomputable def qcFundStressPhason (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) : ℂ :=
  phasonStress R3 K2 (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 0 i)
    (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 1 i) x j

/-- Definitional unfolding of `qcFundStressPhason`. -/
lemma qcFundStressPhason_def (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    qcFundStressPhason c44 R3 K2 rho omega x xi i j =
      phasonStress R3 K2 (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 0 i)
        (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 1 i) x j := by rfl

/-- Fundamental phonon boundary traction `t_{3i} = ∑ j, σ_{3ij} n_j` along normal `n`. -/
noncomputable def qcFundTractionPhonon (c44 R3 K2 rho omega : ℝ)
    (n x xi : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℂ :=
  phononTraction c44 R3 n (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 0 i)
    (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 1 i) x

/-- Definitional unfolding of `qcFundTractionPhonon`. -/
lemma qcFundTractionPhonon_def (c44 R3 K2 rho omega : ℝ)
    (n x xi : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    qcFundTractionPhonon c44 R3 K2 rho omega n x xi i =
      phononTraction c44 R3 n (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 0 i)
        (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 1 i) x := by rfl

/-- Fundamental phason boundary traction `G_{3i} = ∑ j, H_{3ij} n_j` along normal `n`. -/
noncomputable def qcFundTractionPhason (c44 R3 K2 rho omega : ℝ)
    (n x xi : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℂ :=
  phasonTraction R3 K2 n (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 0 i)
    (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 1 i) x

/-- Definitional unfolding of `qcFundTractionPhason`. -/
lemma qcFundTractionPhason_def (c44 R3 K2 rho omega : ℝ)
    (n x xi : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    qcFundTractionPhason c44 R3 K2 rho omega n x xi i =
      phasonTraction R3 K2 n (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 0 i)
        (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi 1 i) x := by rfl

/-- Strain-form constitutive law for the fundamental phonon stress:
`σ_{3ij} = 2 c44 ε_{3ij} + R3 ω_{3ij}`. -/
theorem qcFundStressPhonon_eq_strain (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    qcFundStressPhonon c44 R3 K2 rho omega x xi i j =
      2 * (c44 : ℂ) * qcFundStrainPhonon c44 R3 K2 rho omega x xi i j +
        (R3 : ℂ) * qcFundStrainPhason c44 R3 K2 rho omega x xi i j := by
  rw [qcFundStressPhonon_def, phononStress_def, qcFundStrainPhonon_def, qcFundStrainPhason_def]

/-- Strain-form constitutive law for the fundamental phason stress:
`H_{3ij} = 2 R3 ε_{3ij} + K2 ω_{3ij}`. -/
theorem qcFundStressPhason_eq_strain (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    qcFundStressPhason c44 R3 K2 rho omega x xi i j =
      2 * (R3 : ℂ) * qcFundStrainPhonon c44 R3 K2 rho omega x xi i j +
        (K2 : ℂ) * qcFundStrainPhason c44 R3 K2 rho omega x xi i j := by
  rw [qcFundStressPhason_def, phasonStress_def, qcFundStrainPhonon_def, qcFundStrainPhason_def]

/-- Matrix constitutive relation for the fundamental stresses:
`(σ_{3ij}, H_{3ij}) = C_ℂ *ᵥ (u*_{3i,j}, w*_{3i,j})`. -/
theorem qcFundStress_eq_constitutive (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    (fun k : Fin 2 ↦
        if k = 0 then qcFundStressPhonon c44 R3 K2 rho omega x xi i j
        else qcFundStressPhason c44 R3 K2 rho omega x xi i j) =
      qcConstitutiveMatrixC c44 R3 K2 *ᵥ
        (fun k : Fin 2 ↦
          Elasticity.planarPartial j
            (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi k i) x) := by
  ext k
  fin_cases k
  · simp [qcFundStressPhonon_def, phononStress_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [qcFundStressPhason_def, phasonStress_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Traction–stress summation identity for the fundamental phonon traction:
`t_{3i} = ∑ j, σ_{3ij} n_j`. -/
theorem qcFundTractionPhonon_eq_sum_stress (c44 R3 K2 rho omega : ℝ)
    (n x xi : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    qcFundTractionPhonon c44 R3 K2 rho omega n x xi i =
      ∑ j : Fin 2, qcFundStressPhonon c44 R3 K2 rho omega x xi i j * (n j : ℂ) := by
  rw [qcFundTractionPhonon_def, phononTraction_def]
  rfl

/-- Traction–stress summation identity for the fundamental phason traction:
`G_{3i} = ∑ j, H_{3ij} n_j`. -/
theorem qcFundTractionPhason_eq_sum_stress (c44 R3 K2 rho omega : ℝ)
    (n x xi : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    qcFundTractionPhason c44 R3 K2 rho omega n x xi i =
      ∑ j : Fin 2, qcFundStressPhason c44 R3 K2 rho omega x xi i j * (n j : ℂ) := by
  rw [qcFundTractionPhason_def, phasonTraction_def]
  rfl

end DerivativesStrainsStressesTractions

/-! ### Concrete `(4, 1, 3)` Non-Vacuity Witnesses -/

section Witnesses

private lemma planarRealVecMk_one_zero_ne_zero :
    Elasticity.planarRealVecMk 1 0 ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have h0 := congr_fun (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) h) 0
  simp at h0

/-- Concrete non-vanishing witness for `qcFundSol` at `(4, 1, 3)`, `ρ = 1`, `ω = 1`,
`x = (1, 0)`, and `ξ = 0`. -/
theorem qcFundSol_witness_ne_zero :
    qcFundSol 4 1 3 1 1 (Elasticity.planarRealVecMk 1 0) 0 ≠ 0 := by
  intro hzero
  have ha1 : 0 < qcEigenvaluePos 4 1 3 := qcEigenvaluePos_pos isWellPosedQC_witness.isPosDefQC
  have hpsi : qcAngle 4 1 3 ∈ Set.Ioo 0 (Real.pi / 2) := qcAngle_witness_mem_Ioo
  have hcos : (Real.cos (qcAngle 4 1 3) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith [hpsi.1, Real.pi_pos],
      hpsi.2⟩).ne'
  have hh00 : qcDecoupledFundMat 4 1 3 1 1 (Elasticity.planarRealVecMk 1 0) 0 0 0 ≠ 0 := by
    rw [qcDecoupledFundMat_apply]
    exact qcScalarFundSol_ne_zero ha1 one_pos one_pos hcos planarRealVecMk_one_zero_ne_zero
  have hmul : (qcRotationMatrixC (qcAngle 4 1 3))ᵀ *
      qcFundSol 4 1 3 1 1 (Elasticity.planarRealVecMk 1 0) 0 =
      qcDecoupledFundMat 4 1 3 1 1 (Elasticity.planarRealVecMk 1 0) 0 := by
    rw [qcFundSol_def, ← Matrix.mul_assoc, qcRotationMatrixC_transpose_mul, Matrix.one_mul]
  rw [hzero, Matrix.mul_zero] at hmul
  exact hh00 (congr_fun (congr_fun hmul.symm 0) 0)

/-- Concrete non-vanishing, symmetry, and off-diagonal PDE witness at `(4, 1, 3)`,
`ρ = 1`, `ω = 1`, `x = (1, 0)`, and `ξ = 0`. -/
theorem qcFundSol_witness_pde_and_symm :
    let x := Elasticity.planarRealVecMk 1 0
    qcFundSol 4 1 3 1 1 x 0 ≠ 0 ∧
      (qcFundSol 4 1 3 1 1 x 0).IsSymm ∧
      qcMatrixHelmholtzOp 4 1 3 1 1 (fun z ↦ qcFundSol 4 1 3 1 1 z 0) x = 0 :=
  ⟨qcFundSol_witness_ne_zero, qcFundSol_isSymm 4 1 3 1 1 _ 0,
    qcMatrixHelmholtzOp_qcFundSol_eq_zero isWellPosedQC_witness one_pos one_pos
      planarRealVecMk_one_zero_ne_zero⟩

end Witnesses

end Papers.arxiv_2511_13354

