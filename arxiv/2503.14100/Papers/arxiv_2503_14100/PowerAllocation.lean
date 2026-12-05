module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangjun Ma, Ali Arshad Nasir, Daniel
   Benevides da Costa, "Beamfocusing and Power Allocation for AN-Based PLS in Multiuser XL-MIMO
   with Multiple Eavesdroppers", arXiv:2503.14100 (v1), https://arxiv.org/abs/2503.14100v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.GoldenSectionSearch
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2503_14100.BeamfocusingOptimization

import Mathlib.Analysis.Convex.Deriv

/-!
# Power Allocation Optimization, Stationary Unimodality, GSS, and Algorithm 1

This module formalizes Section III-B (Eqs. (15)–(17) and Algorithm 1) of `arXiv:2503.14100v1`
under standard Lean axioms: the fixed-beamfocusing power allocation subproblem $\mathcal{P}_4$,
the closed-form first-order derivative $\partial S_{e,k} / \partial \epsilon$ and concavity of
$R_{k,k}$, the asymptotic quadratic stationary-point approximation and its unit-interval root
properties, an exact finite-noise quadratic strict unimodality theorem bridging Eq. (16) to
Eq. (17) and golden section search (GSS), the GSS power allocation bracket with explicit
$\mathcal{O}(\ln(1/\eta_{\mathrm{gss}}))$ iteration complexity, and Algorithm 1 (positive
definiteness and invertibility of the regularized initialization matrix plus coupled two-stage
monotonicity).

## Main declarations

* `Papers.arxiv_2503_14100.IsOptimalP4`: optimality predicate for Problem $\mathcal{P}_4$.
* `Papers.arxiv_2503_14100.lueRateParam`, `Papers.arxiv_2503_14100.eveRateParam`,
  `Papers.arxiv_2503_14100.secrecyRateDiffParam`, `Papers.arxiv_2503_14100.secrecyRateParam`:
  parametric spectral efficiency and secrecy rate expressions in terms of $(A_1, B_1, A_2, B_2,
  V)$ and proofs of their coincidence with `lueRate`, `eveRate`, `secrecyRateDiff`, and
  `secrecyRate`.
* `Papers.arxiv_2503_14100.secrecyRateFirstDeriv`,
  `Papers.arxiv_2503_14100.hasDerivAt_secrecyRateDiff`,
  `Papers.arxiv_2503_14100.hasDerivAt_secrecyRate`,
  `Papers.arxiv_2503_14100.concaveOn_lueRateParam`: closed-form first-order derivatives (Eq.
  (16)), exact `HasDerivAt` proofs, and canonical `ConcaveOn` of $R_{k,k}$.
* `Papers.arxiv_2503_14100.stationaryDiscriminant`,
  `Papers.arxiv_2503_14100.stationaryRootPlus`, `Papers.arxiv_2503_14100.stationaryRootMinus`,
  `Papers.arxiv_2503_14100.approxRootPlus`, `Papers.arxiv_2503_14100.approxRootMinus`:
  asymptotic stationary roots (Eq. (17)) and root localization $\epsilon_-^\star < 0$,
  $\epsilon_+^\star \in (0, 1)$.
* `Papers.arxiv_2503_14100.exactStationaryQuad`,
  `Papers.arxiv_2503_14100.exists_isStrictlyUnimodalOn_secrecyRateDiffParam`,
  `Papers.arxiv_2503_14100.exists_isStrictlyUnimodalOn_secrecyRateParam`: exact finite-noise
  interference-free quadratic derivative numerator, zero-noise reduction to `approxRootPlus`, and
  proof of strict unimodality (`Optimization.GoldenSection.IsStrictlyUnimodalOn`).
* `Papers.arxiv_2503_14100.gssPowerAllocIter`,
  `Papers.arxiv_2503_14100.gssPowerAllocIter_width_lt_of_log_lt`,
  `Papers.arxiv_2503_14100.gssPowerAllocIter_converges_of_unimodal`: GSS power allocation
  bracket iteration, explicit $\mathcal{O}(\ln(1/\eta_{\mathrm{gss}}))$ bound, and convergence.
* `Papers.arxiv_2503_14100.initialBeamfocusingMatrix`,
  `Papers.arxiv_2503_14100.isUnit_channelCov_add_noise`,
  `Papers.arxiv_2503_14100.twoStage_step_minSecrecyRate_mono`,
  `Papers.arxiv_2503_14100.twoStage_step_singleUser_mono`: Algorithm 1 initialization,
  unconditional positive-definite invertibility, and coupled two-stage monotonicity.

## Source correspondence

* Problem $\mathcal{P}_4$ and channel power coefficients $(A_1, B_1, A_2, B_2, V)$: Section III-B,
  Eq. (15), `journal.tex`, lines 385–394.
* First-order derivative of $S_{e,k}(\mathbf{W}, \epsilon)$ and concavity of $R_{k,k}$:
  Section III-B, Eq. (16), `journal.tex`, lines 392–420.
* Asymptotic stationary quadratic roots, unimodality, and GSS power allocation: Section III-B,
  Eq. (17), `journal.tex`, lines 395–425, 432.
* Two-stage optimization scheme: Section III-B, Algorithm 1, `journal.tex`, lines 431–451.

## Formalization Notes

None in the declarations of this module (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14100

open PaperLib Filter Topology
open scoped Matrix ComplexConjugate goldenRatio

/-! ### Section III-B: Problem P4, Parametric Rates, and First-Order Derivative (Eqs. (15)–(16)) -/

/-- Optimality predicate for Problem $\mathcal{P}_4$ at a fixed beamfocusing matrix $\mathbf{W}$
and LUE-EUE pair $(e, k)$: $\epsilon^\star \in (0, 1]$ maximizes $S_{e,k}(\mathbf{W}, \epsilon)$
over all $\epsilon \in (0, 1]$. -/
def IsOptimalP4 {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (e : Fin E) (k : Fin K) (epsStar : ℝ) : Prop :=
  IsFeasiblePowerAlloc epsStar ∧
    ∀ eps : ℝ, IsFeasiblePowerAlloc eps →
      secrecyRate Hb He V Pb sigmaSq W eps e k ≤ secrecyRate Hb He V Pb sigmaSq W epsStar e k

@[simp, grind =] theorem isOptimalP4_iff {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (e : Fin E) (k : Fin K) (epsStar : ℝ) :
    IsOptimalP4 Hb He V Pb sigmaSq W e k epsStar ↔
      IsFeasiblePowerAlloc epsStar ∧
        ∀ eps : ℝ, IsFeasiblePowerAlloc eps →
          secrecyRate Hb He V Pb sigmaSq W eps e k ≤
            secrecyRate Hb He V Pb sigmaSq W epsStar e k := Iff.rfl

/-- Parametric legitimate user spectral efficiency
$R_{k,k}(\epsilon) = \ln\left(1 + \frac{A_1 P_{\mathrm{b}} \epsilon}{\sigma^2 K + B_1 P_{\mathrm{b}}
\epsilon}\right)$ as a function of the power allocation factor $\epsilon$. -/
noncomputable def lueRateParam (A1 B1 K Pb sigmaSq eps : ℝ) : ℝ :=
  Real.log (1 + A1 * Pb * eps / (sigmaSq * K + B1 * Pb * eps))

/-- Parametric eavesdropper spectral efficiency
$R_{e,k}(\epsilon) = \ln\left(1 + \frac{A_2 N_{\mathrm{b}} P_{\mathrm{b}} \epsilon}{\sigma^2 K
N_{\mathrm{b}} + B_2 N_{\mathrm{b}} P_{\mathrm{b}} \epsilon + K P_{\mathrm{b}} V (1 -
\epsilon)}\right)$ as a function of the power allocation factor $\epsilon$. -/
noncomputable def eveRateParam (A2 B2 Vjam K Nb Pb sigmaSq eps : ℝ) : ℝ :=
  Real.log (1 + A2 * Nb * Pb * eps /
    (sigmaSq * K * Nb + B2 * Nb * Pb * eps + K * Pb * Vjam * (1 - eps)))

/-- Parametric signed secrecy rate difference $R_{k,k}(\epsilon) - R_{e,k}(\epsilon)$. -/
noncomputable def secrecyRateDiffParam (A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps : ℝ) : ℝ :=
  lueRateParam A1 B1 K Pb sigmaSq eps - eveRateParam A2 B2 Vjam K Nb Pb sigmaSq eps

/-- Parametric secrecy rate $S_{e,k}(\epsilon) = [R_{k,k}(\epsilon) - R_{e,k}(\epsilon)]^+$. -/
noncomputable def secrecyRateParam (A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps : ℝ) : ℝ :=
  posPart (secrecyRateDiffParam A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps)

theorem lueRateParam_def (A1 B1 K Pb sigmaSq eps : ℝ) :
    lueRateParam A1 B1 K Pb sigmaSq eps =
      Real.log (1 + A1 * Pb * eps / (sigmaSq * K + B1 * Pb * eps)) := rfl

theorem eveRateParam_def (A2 B2 Vjam K Nb Pb sigmaSq eps : ℝ) :
    eveRateParam A2 B2 Vjam K Nb Pb sigmaSq eps =
      Real.log (1 + A2 * Nb * Pb * eps /
        (sigmaSq * K * Nb + B2 * Nb * Pb * eps + K * Pb * Vjam * (1 - eps))) := rfl

theorem secrecyRateDiffParam_def (A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps : ℝ) :
    secrecyRateDiffParam A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps =
      lueRateParam A1 B1 K Pb sigmaSq eps - eveRateParam A2 B2 Vjam K Nb Pb sigmaSq eps := rfl

theorem secrecyRateParam_def (A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps : ℝ) :
    secrecyRateParam A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps =
      posPart (secrecyRateDiffParam A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps) := rfl

/-- The matrix-level legitimate user spectral efficiency `lueRate` coincides with the parametric
expression `lueRateParam` evaluated at $A_1 = |\mathbf{h}_{k\mathrm{b}}^{\mathrm{H}}\mathbf{w}_k|^2$
and $B_1 = \|\mathbf{h}_{k\mathrm{b}}^{\mathrm{H}}\mathbf{W}_k\|^2$. -/
theorem lueRate_eq_lueRateParam {Nb K : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb : ℝ} (sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    {eps : ℝ} (k : Fin K) (heps : eps ≠ 0) (hPb : Pb ≠ 0) (hK : K ≠ 0) :
    lueRate Hb V Pb sigmaSq W eps k =
      lueRateParam (signalGainSq (fun m ↦ Hb m k) W k)
        (interfererPower (fun m ↦ Hb m k) W k) (K : ℝ) Pb sigmaSq eps := by
  rw [lueRate_def, lueRateParam_def, spectralEfficiency_def, effectiveNoiseVar_lue_eq,
    signalPowerFactor_def]
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  congr 2
  field_simp [heps, hPb, hKr]
  congr 1
  ring

/-- The matrix-level eavesdropper spectral efficiency `eveRate` coincides with the parametric
expression `eveRateParam` evaluated at
$A_2 = |\mathbf{h}_{e\mathrm{b}}^{\mathrm{H}}\mathbf{w}_k|^2$,
$B_2 = \|\mathbf{h}_{e\mathrm{b}}^{\mathrm{H}}\mathbf{W}_k\|^2$, and
$V = \|\mathbf{h}_{e\mathrm{b}}^{\mathrm{H}}\mathbf{V}\|^2$. -/
theorem eveRate_eq_eveRateParam {Nb K E : ℕ} (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb : ℝ} (sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    {eps : ℝ} (e : Fin E) (k : Fin K) (heps : eps ≠ 0) (hPb : Pb ≠ 0) (hK : K ≠ 0)
    (hNb : Nb ≠ 0) :
    eveRate He V Pb sigmaSq W eps e k =
      eveRateParam (signalGainSq (fun m ↦ He m e) W k)
        (interfererPower (fun m ↦ He m e) W k) (anJammingPower (fun m ↦ He m e) V)
        (K : ℝ) (Nb : ℝ) Pb sigmaSq eps := by
  rw [eveRate_def, eveRateParam_def, spectralEfficiency_def, effectiveNoiseVar_eve_eq,
    signalPowerFactor_def, anPowerFactor_def]
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hNbr : (Nb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNb
  congr 2
  field_simp [heps, hPb, hKr, hNbr]
  congr 1
  ring

/-- The matrix-level signed secrecy rate difference `secrecyRateDiff` coincides with
`secrecyRateDiffParam`. -/
theorem secrecyRateDiff_eq_secrecyRateDiffParam {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb : ℝ} (sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (e : Fin E) (k : Fin K)
    (heps : eps ≠ 0) (hPb : Pb ≠ 0) (hK : K ≠ 0) (hNb : Nb ≠ 0) :
    secrecyRateDiff Hb He V Pb sigmaSq W eps e k =
      secrecyRateDiffParam (signalGainSq (fun m ↦ Hb m k) W k)
        (interfererPower (fun m ↦ Hb m k) W k) (signalGainSq (fun m ↦ He m e) W k)
        (interfererPower (fun m ↦ He m e) W k) (anJammingPower (fun m ↦ He m e) V)
        (K : ℝ) (Nb : ℝ) Pb sigmaSq eps := by
  rw [secrecyRateDiff_def, secrecyRateDiffParam_def,
    lueRate_eq_lueRateParam Hb V sigmaSq W k heps hPb hK,
    eveRate_eq_eveRateParam He V sigmaSq W e k heps hPb hK hNb]

/-- The matrix-level secrecy rate `secrecyRate` coincides with `secrecyRateParam`. -/
theorem secrecyRate_eq_secrecyRateParam {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb : ℝ} (sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (e : Fin E) (k : Fin K)
    (heps : eps ≠ 0) (hPb : Pb ≠ 0) (hK : K ≠ 0) (hNb : Nb ≠ 0) :
    secrecyRate Hb He V Pb sigmaSq W eps e k =
      secrecyRateParam (signalGainSq (fun m ↦ Hb m k) W k)
        (interfererPower (fun m ↦ Hb m k) W k) (signalGainSq (fun m ↦ He m e) W k)
        (interfererPower (fun m ↦ He m e) W k) (anJammingPower (fun m ↦ He m e) V)
        (K : ℝ) (Nb : ℝ) Pb sigmaSq eps := by
  rw [secrecyRate_def, secrecyRateParam_def,
    secrecyRateDiff_eq_secrecyRateDiffParam Hb He V sigmaSq W e k heps hPb hK hNb]

/-- Closed-form first-order derivative
$\frac{\partial R_{k,k}(\mathbf{W}, \epsilon)}{\partial \epsilon} =
\frac{K P_{\mathrm{b}} A_1 \sigma^2}{(\sigma^2 K + B_1 P_{\mathrm{b}} \epsilon)(\sigma^2 K +
(A_1 + B_1) P_{\mathrm{b}} \epsilon)}$ of the legitimate user rate with respect to $\epsilon$. -/
noncomputable def lueRateFirstDeriv (A1 B1 K Pb sigmaSq eps : ℝ) : ℝ :=
  K * Pb * (A1 * sigmaSq /
    ((sigmaSq * K + B1 * Pb * eps) * (sigmaSq * K + (A1 + B1) * Pb * eps)))

/-- Closed-form first-order derivative
$\frac{\partial R_{e,k}(\mathbf{W}, \epsilon)}{\partial \epsilon} =
\frac{K P_{\mathrm{b}} A_2 N_{\mathrm{b}} (\sigma^2 N_{\mathrm{b}} + P_{\mathrm{b}} V)}
{(\sigma^2 K N_{\mathrm{b}} + B_2 N_{\mathrm{b}} P_{\mathrm{b}} \epsilon + K P_{\mathrm{b}} V (1 -
\epsilon))(\sigma^2 K N_{\mathrm{b}} + (A_2 + B_2) N_{\mathrm{b}} P_{\mathrm{b}} \epsilon + K
P_{\mathrm{b}} V (1 - \epsilon))}$ of the eavesdropper rate with respect to $\epsilon$. -/
noncomputable def eveRateFirstDeriv (A2 B2 Vjam K Nb Pb sigmaSq eps : ℝ) : ℝ :=
  K * Pb * (A2 * Nb * (sigmaSq * Nb + Pb * Vjam) /
    ((sigmaSq * K * Nb + B2 * Nb * Pb * eps + K * Pb * Vjam * (1 - eps)) *
     (sigmaSq * K * Nb + (A2 + B2) * Nb * Pb * eps + K * Pb * Vjam * (1 - eps))))

/-- Closed-form first-order derivative $\frac{\partial S_{e,k}(\mathbf{W}, \epsilon)}{\partial
\epsilon}$ of the secrecy rate difference in the active secrecy regime. -/
noncomputable def secrecyRateFirstDeriv
    (A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps : ℝ) : ℝ :=
  K * Pb * (
    A1 * sigmaSq /
      ((sigmaSq * K + B1 * Pb * eps) * (sigmaSq * K + (A1 + B1) * Pb * eps))
    - A2 * Nb * (sigmaSq * Nb + Pb * Vjam) /
      ((sigmaSq * K * Nb + B2 * Nb * Pb * eps + K * Pb * Vjam * (1 - eps)) *
       (sigmaSq * K * Nb + (A2 + B2) * Nb * Pb * eps + K * Pb * Vjam * (1 - eps))))

theorem secrecyRateFirstDeriv_def (A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps : ℝ) :
    secrecyRateFirstDeriv A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps =
      K * Pb * (
        A1 * sigmaSq /
          ((sigmaSq * K + B1 * Pb * eps) * (sigmaSq * K + (A1 + B1) * Pb * eps))
        - A2 * Nb * (sigmaSq * Nb + Pb * Vjam) /
          ((sigmaSq * K * Nb + B2 * Nb * Pb * eps + K * Pb * Vjam * (1 - eps)) *
           (sigmaSq * K * Nb + (A2 + B2) * Nb * Pb * eps + K * Pb * Vjam * (1 - eps)))) := rfl

theorem secrecyRateFirstDeriv_eq_sub (A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps : ℝ) :
    secrecyRateFirstDeriv A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps =
      lueRateFirstDeriv A1 B1 K Pb sigmaSq eps -
        eveRateFirstDeriv A2 B2 Vjam K Nb Pb sigmaSq eps := by
  unfold secrecyRateFirstDeriv lueRateFirstDeriv eveRateFirstDeriv
  ring

private theorem hasDerivAt_log_one_add_linear_div {a c d x : ℝ}
    (hden : 0 < c + d * x) (htot : 0 < c + (a + d) * x) :
    HasDerivAt (fun t ↦ Real.log (1 + a * t / (c + d * t)))
      (a * c / ((c + d * x) * (c + (a + d) * x))) x := by
  have hnum : HasDerivAt (fun t ↦ a * t) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hden_deriv : HasDerivAt (fun t ↦ c + d * t) d x := by
    simpa using ((hasDerivAt_id x).const_mul d).const_add c
  have hdiv : HasDerivAt (fun t ↦ 1 + a * t / (c + d * t))
      ((a * (c + d * x) - a * x * d) / (c + d * x) ^ 2) x := by
    simpa using (hnum.div hden_deriv (ne_of_gt hden)).const_add 1
  have hpos : 1 + a * x / (c + d * x) ≠ 0 := by
    have hrew : 1 + a * x / (c + d * x) = (c + (a + d) * x) / (c + d * x) := by
      rw [one_add_div (ne_of_gt hden)]
      congr 1; ring
    rw [hrew]
    exact ne_of_gt (div_pos htot hden)
  refine (hdiv.log hpos).congr_deriv ?_
  have hne1 : c + d * x ≠ 0 := ne_of_gt hden
  have hne2 : c + (a + d) * x ≠ 0 := ne_of_gt htot
  field_simp [hne1, hne2]
  ring

/-- Exact first-order derivative of the parametric legitimate user rate `lueRateParam` with respect
to $\epsilon$. -/
theorem hasDerivAt_lueRateParam {A1 B1 K Pb sigmaSq eps : ℝ}
    (hA1 : 0 ≤ A1) (hB1 : 0 ≤ B1) (hK : 0 < K) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq)
    (heps : 0 ≤ eps) :
    HasDerivAt (lueRateParam A1 B1 K Pb sigmaSq)
      (lueRateFirstDeriv A1 B1 K Pb sigmaSq eps) eps := by
  have hden : 0 < sigmaSq * K + B1 * Pb * eps :=
    add_pos_of_pos_of_nonneg (mul_pos hsigma hK) (mul_nonneg (mul_nonneg hB1 hPb.le) heps)
  have htot : 0 < sigmaSq * K + (A1 * Pb + B1 * Pb) * eps :=
    add_pos_of_pos_of_nonneg (mul_pos hsigma hK)
      (mul_nonneg (add_nonneg (mul_nonneg hA1 hPb.le) (mul_nonneg hB1 hPb.le)) heps)
  have h := hasDerivAt_log_one_add_linear_div (a := A1 * Pb) (c := sigmaSq * K)
    (d := B1 * Pb) (x := eps) hden htot
  refine h.congr_deriv ?_
  unfold lueRateFirstDeriv
  have hne1 : sigmaSq * K + B1 * Pb * eps ≠ 0 := ne_of_gt hden
  have hne2 : sigmaSq * K + (A1 + B1) * Pb * eps ≠ 0 := by
    convert ne_of_gt htot using 2; ring
  field_simp [hne1, hne2]

/-- Exact first-order derivative of the parametric eavesdropper rate `eveRateParam` with respect to
$\epsilon$. -/
theorem hasDerivAt_eveRateParam {A2 B2 Vjam K Nb Pb sigmaSq eps : ℝ}
    (hA2 : 0 ≤ A2) (hB2 : 0 ≤ B2) (hV : 0 ≤ Vjam) (hK : 0 < K) (hNb : 0 < Nb)
    (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) :
    HasDerivAt (eveRateParam A2 B2 Vjam K Nb Pb sigmaSq)
      (eveRateFirstDeriv A2 B2 Vjam K Nb Pb sigmaSq eps) eps := by
  have hden0 : 0 < sigmaSq * K * Nb + B2 * Nb * Pb * eps + K * Pb * Vjam * (1 - eps) := by
    have h1 : 0 < sigmaSq * K * Nb := mul_pos (mul_pos hsigma hK) hNb
    have h2 : 0 ≤ B2 * Nb * Pb * eps :=
      mul_nonneg (mul_nonneg (mul_nonneg hB2 hNb.le) hPb.le) heps0
    have h3 : 0 ≤ K * Pb * Vjam * (1 - eps) :=
      mul_nonneg (mul_nonneg (mul_nonneg hK.le hPb.le) hV) (sub_nonneg.mpr heps1)
    linarith
  have htot0 :
      0 < sigmaSq * K * Nb + (A2 + B2) * Nb * Pb * eps + K * Pb * Vjam * (1 - eps) := by
    have hextra : 0 ≤ A2 * Nb * Pb * eps :=
      mul_nonneg (mul_nonneg (mul_nonneg hA2 hNb.le) hPb.le) heps0
    linarith
  have hden : 0 < (sigmaSq * K * Nb + K * Pb * Vjam) + (B2 * Nb * Pb - K * Pb * Vjam) * eps := by
    convert hden0 using 1; ring
  have htot : 0 < (sigmaSq * K * Nb + K * Pb * Vjam) +
      (A2 * Nb * Pb + (B2 * Nb * Pb - K * Pb * Vjam)) * eps := by
    convert htot0 using 1; ring
  have h := hasDerivAt_log_one_add_linear_div (a := A2 * Nb * Pb)
    (c := sigmaSq * K * Nb + K * Pb * Vjam) (d := B2 * Nb * Pb - K * Pb * Vjam)
    (x := eps) hden htot
  have hfun : eveRateParam A2 B2 Vjam K Nb Pb sigmaSq =
      fun t ↦ Real.log (1 + A2 * Nb * Pb * t /
        ((sigmaSq * K * Nb + K * Pb * Vjam) + (B2 * Nb * Pb - K * Pb * Vjam) * t)) := by
    ext t; unfold eveRateParam; congr 3; ring
  rw [hfun]
  refine h.congr_deriv ?_
  unfold eveRateFirstDeriv
  have hne1 : sigmaSq * K * Nb + B2 * Nb * Pb * eps + K * Pb * Vjam * (1 - eps) ≠ 0 :=
    ne_of_gt hden0
  have hne2 : sigmaSq * K * Nb + (A2 + B2) * Nb * Pb * eps + K * Pb * Vjam * (1 - eps) ≠ 0 :=
    ne_of_gt htot0
  have hrew1 : (sigmaSq * K * Nb + K * Pb * Vjam) + (B2 * Nb * Pb - K * Pb * Vjam) * eps =
      sigmaSq * K * Nb + B2 * Nb * Pb * eps + K * Pb * Vjam * (1 - eps) := by ring
  have hrew2 : (sigmaSq * K * Nb + K * Pb * Vjam) +
      (A2 * Nb * Pb + (B2 * Nb * Pb - K * Pb * Vjam)) * eps =
      sigmaSq * K * Nb + (A2 + B2) * Nb * Pb * eps + K * Pb * Vjam * (1 - eps) := by ring
  rw [hrew1, hrew2]
  field_simp [hne1, hne2]

/-- Exact first-order derivative of the parametric secrecy rate difference
`secrecyRateDiffParam` with respect to $\epsilon$. -/
theorem hasDerivAt_secrecyRateDiffParam {A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps : ℝ}
    (hA1 : 0 ≤ A1) (hB1 : 0 ≤ B1) (hA2 : 0 ≤ A2) (hB2 : 0 ≤ B2) (hV : 0 ≤ Vjam)
    (hK : 0 < K) (hNb : 0 < Nb) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) :
    HasDerivAt (secrecyRateDiffParam A1 B1 A2 B2 Vjam K Nb Pb sigmaSq)
      (secrecyRateFirstDeriv A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps) eps := by
  rw [secrecyRateFirstDeriv_eq_sub]
  exact (hasDerivAt_lueRateParam hA1 hB1 hK hPb hsigma heps0).sub
    (hasDerivAt_eveRateParam hA2 hB2 hV hK hNb hPb hsigma heps0 heps1)

/-- Exact first-order derivative of the matrix-level secrecy rate difference
$\epsilon \mapsto R_{k,k}(\mathbf{W}, \epsilon) - R_{e,k}(\mathbf{W}, \epsilon)$ at any feasible
power allocation factor $\epsilon \in (0, 1]$. -/
theorem hasDerivAt_secrecyRateDiff {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ}
    (W : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (e : Fin E) (k : Fin K)
    (hK : 0 < K) (hNb : 0 < Nb) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    HasDerivAt (fun x ↦ secrecyRateDiff Hb He V Pb sigmaSq W x e k)
      (secrecyRateFirstDeriv (signalGainSq (fun m ↦ Hb m k) W k)
        (interfererPower (fun m ↦ Hb m k) W k) (signalGainSq (fun m ↦ He m e) W k)
        (interfererPower (fun m ↦ He m e) W k) (anJammingPower (fun m ↦ He m e) V)
        (K : ℝ) (Nb : ℝ) Pb sigmaSq eps) eps := by
  have hparam := hasDerivAt_secrecyRateDiffParam
    (signalGainSq_nonneg (fun m ↦ Hb m k) W k)
    (interfererPower_nonneg (fun m ↦ Hb m k) W k)
    (signalGainSq_nonneg (fun m ↦ He m e) W k)
    (interfererPower_nonneg (fun m ↦ He m e) W k)
    (anJammingPower_nonneg (fun m ↦ He m e) V)
    (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hNb) hPb hsigma heps0.le heps1
  refine hparam.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds heps0] with x hx
  exact secrecyRateDiff_eq_secrecyRateDiffParam Hb He V sigmaSq W e k
    (ne_of_gt hx) (ne_of_gt hPb) (Nat.ne_of_gt hK) (Nat.ne_of_gt hNb)

/-- Exact first-order derivative of the secrecy rate $S_{e,k}(\mathbf{W}, \epsilon) =
[R_{k,k}(\mathbf{W}, \epsilon) - R_{e,k}(\mathbf{W}, \epsilon)]^+$ at any feasible $\epsilon \in
(0, 1]$ in the active secrecy regime $R_{k,k}(\mathbf{W}, \epsilon) > R_{e,k}(\mathbf{W},
\epsilon)$. -/
theorem hasDerivAt_secrecyRate {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ}
    (W : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (e : Fin E) (k : Fin K)
    (hK : 0 < K) (hNb : 0 < Nb) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (hpos : 0 < secrecyRateDiff Hb He V Pb sigmaSq W eps e k) :
    HasDerivAt (fun x ↦ secrecyRate Hb He V Pb sigmaSq W x e k)
      (secrecyRateFirstDeriv (signalGainSq (fun m ↦ Hb m k) W k)
        (interfererPower (fun m ↦ Hb m k) W k) (signalGainSq (fun m ↦ He m e) W k)
        (interfererPower (fun m ↦ He m e) W k) (anJammingPower (fun m ↦ He m e) V)
        (K : ℝ) (Nb : ℝ) Pb sigmaSq eps) eps := by
  have hd := hasDerivAt_secrecyRateDiff Hb He V W e k hK hNb hPb hsigma heps0 heps1
  refine hd.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ x in 𝓝 eps, 0 < secrecyRateDiff Hb He V Pb sigmaSq W x e k :=
    hd.continuousAt.eventually (Ioi_mem_nhds hpos)
  filter_upwards [hev] with x hx
  rw [secrecyRate_def, posPart_eq_self hx.le]

/-- The parametric legitimate user rate `lueRateParam` is monotone nondecreasing in $\epsilon$ on
$[0, \infty)$ for any $A_1 \ge 0$ and $B_1 \ge 0$. -/
theorem monotoneOn_lueRateParam {A1 B1 K Pb sigmaSq : ℝ}
    (hA1 : 0 ≤ A1) (hB1 : 0 ≤ B1) (hK : 0 < K) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    MonotoneOn (lueRateParam A1 B1 K Pb sigmaSq) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold lueRateParam
  have hc : 0 < sigmaSq * K := mul_pos hsigma hK
  have hdx : 0 < sigmaSq * K + B1 * Pb * x :=
    add_pos_of_pos_of_nonneg hc (mul_nonneg (mul_nonneg hB1 hPb.le) hx)
  have hdy : 0 < sigmaSq * K + B1 * Pb * y :=
    add_pos_of_pos_of_nonneg hc (mul_nonneg (mul_nonneg hB1 hPb.le) hy)
  have hpos_x : 0 < 1 + A1 * Pb * x / (sigmaSq * K + B1 * Pb * x) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_nonneg (mul_nonneg hA1 hPb.le) hx) hdx.le)
  apply Real.log_le_log hpos_x
  have hle : A1 * Pb * x / (sigmaSq * K + B1 * Pb * x) ≤
      A1 * Pb * y / (sigmaSq * K + B1 * Pb * y) := by
    rw [div_le_div_iff₀ hdx hdy]
    have hdiff : A1 * Pb * y * (sigmaSq * K + B1 * Pb * x) -
        A1 * Pb * x * (sigmaSq * K + B1 * Pb * y) =
        A1 * Pb * (sigmaSq * K) * (y - x) := by ring
    have hnonneg : 0 ≤ A1 * Pb * (sigmaSq * K) * (y - x) :=
      mul_nonneg (mul_nonneg (mul_nonneg hA1 hPb.le) hc.le) (sub_nonneg.mpr hxy)
    linarith
  linarith

/-- Whenever the desired signal gain satisfies $A_1 > 0$, the legitimate user rate `lueRateParam`
is strictly increasing in $\epsilon$ on $[0, \infty)$. -/
theorem strictMonoOn_lueRateParam {A1 B1 K Pb sigmaSq : ℝ}
    (hA1 : 0 < A1) (hB1 : 0 ≤ B1) (hK : 0 < K) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    StrictMonoOn (lueRateParam A1 B1 K Pb sigmaSq) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold lueRateParam
  have hc : 0 < sigmaSq * K := mul_pos hsigma hK
  have hdx : 0 < sigmaSq * K + B1 * Pb * x :=
    add_pos_of_pos_of_nonneg hc (mul_nonneg (mul_nonneg hB1 hPb.le) hx)
  have hdy : 0 < sigmaSq * K + B1 * Pb * y :=
    add_pos_of_pos_of_nonneg hc (mul_nonneg (mul_nonneg hB1 hPb.le) hy)
  have hpos_x : 0 < 1 + A1 * Pb * x / (sigmaSq * K + B1 * Pb * x) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_nonneg (mul_nonneg hA1.le hPb.le) hx) hdx.le)
  apply Real.log_lt_log hpos_x
  have hlt : A1 * Pb * x / (sigmaSq * K + B1 * Pb * x) <
      A1 * Pb * y / (sigmaSq * K + B1 * Pb * y) := by
    rw [div_lt_div_iff₀ hdx hdy]
    have hdiff : A1 * Pb * y * (sigmaSq * K + B1 * Pb * x) -
        A1 * Pb * x * (sigmaSq * K + B1 * Pb * y) =
        A1 * Pb * (sigmaSq * K) * (y - x) := by ring
    have hpos : 0 < A1 * Pb * (sigmaSq * K) * (y - x) :=
      mul_pos (mul_pos (mul_pos hA1 hPb) hc) (sub_pos.mpr hxy)
    linarith
  linarith

/-- Whenever $A_1 > 0$, the first-order derivative `lueRateFirstDeriv` is strictly decreasing in
$\epsilon$ on $[0, \infty)$. -/
theorem strictAntiOn_lueRateFirstDeriv {A1 B1 K Pb sigmaSq : ℝ}
    (hA1 : 0 < A1) (hB1 : 0 ≤ B1) (hK : 0 < K) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    StrictAntiOn (lueRateFirstDeriv A1 B1 K Pb sigmaSq) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold lueRateFirstDeriv
  have hc : 0 < sigmaSq * K := mul_pos hsigma hK
  have hdx1 : 0 < sigmaSq * K + B1 * Pb * x :=
    add_pos_of_pos_of_nonneg hc (mul_nonneg (mul_nonneg hB1 hPb.le) hx)
  have hdx2 : 0 < sigmaSq * K + (A1 + B1) * Pb * x :=
    add_pos_of_pos_of_nonneg hc (mul_nonneg (mul_nonneg (by linarith) hPb.le) hx)
  have hdy1 : sigmaSq * K + B1 * Pb * x ≤ sigmaSq * K + B1 * Pb * y := by
    nlinarith [mul_nonneg hB1 hPb.le]
  have hdy2 : sigmaSq * K + (A1 + B1) * Pb * x < sigmaSq * K + (A1 + B1) * Pb * y := by
    have hAB : 0 < (A1 + B1) * Pb := mul_pos (by linarith) hPb
    nlinarith
  have hprod_lt :
      (sigmaSq * K + B1 * Pb * x) * (sigmaSq * K + (A1 + B1) * Pb * x) <
        (sigmaSq * K + B1 * Pb * y) * (sigmaSq * K + (A1 + B1) * Pb * y) := by
    nlinarith
  have hdiv_lt :
      A1 * sigmaSq / ((sigmaSq * K + B1 * Pb * y) * (sigmaSq * K + (A1 + B1) * Pb * y)) <
        A1 * sigmaSq / ((sigmaSq * K + B1 * Pb * x) * (sigmaSq * K + (A1 + B1) * Pb * x)) :=
    div_lt_div_of_pos_left (mul_pos hA1 hsigma) (mul_pos hdx1 hdx2) hprod_lt
  exact mul_lt_mul_of_pos_left hdiv_lt (mul_pos hK hPb)

/-- Canonical Mathlib `ConcaveOn` statement for the legitimate user spectral efficiency
$R_{k,k}(\epsilon)$ on $[0, \infty)$. -/
theorem concaveOn_lueRateParam {A1 B1 K Pb sigmaSq : ℝ}
    (hA1 : 0 ≤ A1) (hB1 : 0 ≤ B1) (hK : 0 < K) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    ConcaveOn ℝ (Set.Ici 0) (lueRateParam A1 B1 K Pb sigmaSq) := by
  rcases eq_or_lt_of_le hA1 with rfl | hA1_pos
  · have hzero : lueRateParam 0 B1 K Pb sigmaSq = fun _ ↦ 0 := by
      ext eps; simp [lueRateParam]
    rw [hzero]
    exact concaveOn_const 0 (convex_Ici 0)
  · have hcont : ContinuousOn (lueRateParam A1 B1 K Pb sigmaSq) (Set.Ici 0) :=
      fun x hx ↦ (hasDerivAt_lueRateParam hA1 hB1 hK hPb hsigma hx).continuousAt.continuousWithinAt
    have hderiv_eq : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
        deriv (lueRateParam A1 B1 K Pb sigmaSq) x = lueRateFirstDeriv A1 B1 K Pb sigmaSq x := by
      intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_lueRateParam hA1 hB1 hK hPb hsigma hx.le).deriv
    have hanti : AntitoneOn (deriv (lueRateParam A1 B1 K Pb sigmaSq)) (interior (Set.Ici 0)) := by
      intro x hx y hy hxy
      rw [hderiv_eq x hx, hderiv_eq y hy]
      rw [interior_Ici] at hx hy
      exact (strictAntiOn_lueRateFirstDeriv hA1_pos hB1 hK hPb hsigma).antitoneOn hx.le hy.le hxy
    exact hanti.concaveOn_of_deriv (convex_Ici 0) hcont fun x hx ↦ by
      rw [interior_Ici] at hx
      exact (hasDerivAt_lueRateParam hA1 hB1 hK hPb hsigma
        hx.le).differentiableAt.differentiableWithinAt

/-! ### Section III-B: Asymptotic Stationary Roots and Exact Unimodality Bridge (Eq. (17)) -/

/-- Discriminant
$\Delta = -4 A_2 B_2 K^2 N_{\mathrm{b}}^2 V^2 + B_2^2 K^2 N_{\mathrm{b}}^2 V^2 + 4 A_2 K^3
N_{\mathrm{b}} V^3$ of the asymptotic stationary quadratic equation for $\epsilon^\star$. -/
def stationaryDiscriminant (A2 B2 K Nb Vjam : ℝ) : ℝ :=
  -4 * A2 * B2 * K ^ 2 * Nb ^ 2 * Vjam ^ 2 +
    B2 ^ 2 * K ^ 2 * Nb ^ 2 * Vjam ^ 2 +
    4 * A2 * K ^ 3 * Nb * Vjam ^ 3

/-- Leading coefficient $a = A_2 B_2 N_{\mathrm{b}}^2 - (A_2 + B_2) K N_{\mathrm{b}} V + K^2 V^2$ of
the asymptotic stationary quadratic equation for $\epsilon^\star$. -/
def stationaryQuadA (A2 B2 K Nb Vjam : ℝ) : ℝ :=
  A2 * B2 * Nb ^ 2 - (A2 + B2) * K * Nb * Vjam + K ^ 2 * Vjam ^ 2

/-- Linear coefficient $b = B_2 K N_{\mathrm{b}} V - 2 K^2 V^2$ of the asymptotic stationary
quadratic equation for $\epsilon^\star$. -/
def stationaryQuadB (B2 K Nb Vjam : ℝ) : ℝ :=
  B2 * K * Nb * Vjam - 2 * K ^ 2 * Vjam ^ 2

/-- Constant coefficient $c = K^2 V^2$ of the asymptotic stationary quadratic equation for
$\epsilon^\star$. -/
def stationaryQuadC (K Vjam : ℝ) : ℝ := K ^ 2 * Vjam ^ 2

/-- Positive-branch stationary root approximation
$\epsilon^\star = \frac{-B_2 K N_{\mathrm{b}} V + 2 K^2 V^2 + \sqrt{\Delta}}{2(A_2 B_2
N_{\mathrm{b}}^2 - (A_2 + B_2) K N_{\mathrm{b}} V + K^2 V^2)}$. -/
noncomputable def stationaryRootPlus (A2 B2 K Nb Vjam : ℝ) : ℝ :=
  (-B2 * K * Nb * Vjam + 2 * K ^ 2 * Vjam ^ 2 +
    Real.sqrt (stationaryDiscriminant A2 B2 K Nb Vjam)) /
    (2 * stationaryQuadA A2 B2 K Nb Vjam)

/-- Negative-branch stationary root approximation
$\epsilon^\star = \frac{-B_2 K N_{\mathrm{b}} V + 2 K^2 V^2 - \sqrt{\Delta}}{2(A_2 B_2
N_{\mathrm{b}}^2 - (A_2 + B_2) K N_{\mathrm{b}} V + K^2 V^2)}$. -/
noncomputable def stationaryRootMinus (A2 B2 K Nb Vjam : ℝ) : ℝ :=
  (-B2 * K * Nb * Vjam + 2 * K ^ 2 * Vjam ^ 2 -
    Real.sqrt (stationaryDiscriminant A2 B2 K Nb Vjam)) /
    (2 * stationaryQuadA A2 B2 K Nb Vjam)

/-- Simplified positive-branch root
$\epsilon_+^\star = \frac{-K V + \sqrt{A_2 N_{\mathrm{b}} K V}}{A_2 N_{\mathrm{b}} - K V}$
obtained under the low-interference regime $B_2 \ll A_2$ ($B_2 = 0$). -/
noncomputable def approxRootPlus (A2 K Nb Vjam : ℝ) : ℝ :=
  (-K * Vjam + Real.sqrt (A2 * Nb * K * Vjam)) / (A2 * Nb - K * Vjam)

/-- Simplified negative-branch root
$\epsilon_-^\star = \frac{-K V - \sqrt{A_2 N_{\mathrm{b}} K V}}{A_2 N_{\mathrm{b}} - K V}$
obtained under the low-interference regime $B_2 \ll A_2$ ($B_2 = 0$). -/
noncomputable def approxRootMinus (A2 K Nb Vjam : ℝ) : ℝ :=
  (-K * Vjam - Real.sqrt (A2 * Nb * K * Vjam)) / (A2 * Nb - K * Vjam)

theorem stationaryDiscriminant_eq_sq_sub_four_mul (A2 B2 K Nb Vjam : ℝ) :
    stationaryDiscriminant A2 B2 K Nb Vjam =
      stationaryQuadB B2 K Nb Vjam ^ 2 -
        4 * stationaryQuadA A2 B2 K Nb Vjam * stationaryQuadC K Vjam := by
  unfold stationaryDiscriminant stationaryQuadA stationaryQuadB stationaryQuadC
  ring

theorem stationaryQuad_eval_stationaryRootPlus {A2 B2 K Nb Vjam : ℝ}
    (hdisc : 0 ≤ stationaryDiscriminant A2 B2 K Nb Vjam)
    (ha : stationaryQuadA A2 B2 K Nb Vjam ≠ 0) :
    stationaryQuadA A2 B2 K Nb Vjam * stationaryRootPlus A2 B2 K Nb Vjam ^ 2 +
      stationaryQuadB B2 K Nb Vjam * stationaryRootPlus A2 B2 K Nb Vjam +
      stationaryQuadC K Vjam = 0 := by
  unfold stationaryRootPlus
  have hnb : -B2 * K * Nb * Vjam + 2 * K ^ 2 * Vjam ^ 2 = -stationaryQuadB B2 K Nb Vjam := by
    unfold stationaryQuadB; ring
  rw [hnb]
  have hsq : Real.sqrt (stationaryDiscriminant A2 B2 K Nb Vjam) ^ 2 =
      stationaryQuadB B2 K Nb Vjam ^ 2 -
        4 * stationaryQuadA A2 B2 K Nb Vjam * stationaryQuadC K Vjam := by
    rw [Real.sq_sqrt hdisc, stationaryDiscriminant_eq_sq_sub_four_mul]
  field_simp [ha]
  linear_combination hsq

theorem stationaryQuad_eval_stationaryRootMinus {A2 B2 K Nb Vjam : ℝ}
    (hdisc : 0 ≤ stationaryDiscriminant A2 B2 K Nb Vjam)
    (ha : stationaryQuadA A2 B2 K Nb Vjam ≠ 0) :
    stationaryQuadA A2 B2 K Nb Vjam * stationaryRootMinus A2 B2 K Nb Vjam ^ 2 +
      stationaryQuadB B2 K Nb Vjam * stationaryRootMinus A2 B2 K Nb Vjam +
      stationaryQuadC K Vjam = 0 := by
  unfold stationaryRootMinus
  have hnb : -B2 * K * Nb * Vjam + 2 * K ^ 2 * Vjam ^ 2 = -stationaryQuadB B2 K Nb Vjam := by
    unfold stationaryQuadB; ring
  rw [hnb]
  have hsq : Real.sqrt (stationaryDiscriminant A2 B2 K Nb Vjam) ^ 2 =
      stationaryQuadB B2 K Nb Vjam ^ 2 -
        4 * stationaryQuadA A2 B2 K Nb Vjam * stationaryQuadC K Vjam := by
    rw [Real.sq_sqrt hdisc, stationaryDiscriminant_eq_sq_sub_four_mul]
  field_simp [ha]
  linear_combination hsq

theorem stationaryRootMinus_zero_eq_approxRootPlus {A2 K Nb Vjam : ℝ}
    (hK : 0 < K) (hV : 0 < Vjam) :
    stationaryRootMinus A2 0 K Nb Vjam = approxRootPlus A2 K Nb Vjam := by
  unfold stationaryRootMinus approxRootPlus stationaryDiscriminant stationaryQuadA
  have hdisc :
      -4 * A2 * 0 * K ^ 2 * Nb ^ 2 * Vjam ^ 2 + 0 ^ 2 * K ^ 2 * Nb ^ 2 * Vjam ^ 2 +
        4 * A2 * K ^ 3 * Nb * Vjam ^ 3 = (2 * K * Vjam) ^ 2 * (A2 * Nb * K * Vjam) := by ring
  rw [hdisc, Real.sqrt_mul (sq_nonneg (2 * K * Vjam)),
    Real.sqrt_sq (by positivity : 0 ≤ 2 * K * Vjam)]
  have hKV : 2 * K * Vjam ≠ 0 := by positivity
  have hnum :
      -0 * K * Nb * Vjam + 2 * K ^ 2 * Vjam ^ 2 -
        2 * K * Vjam * Real.sqrt (A2 * Nb * K * Vjam) =
      -(2 * K * Vjam) * (-K * Vjam + Real.sqrt (A2 * Nb * K * Vjam)) := by ring
  have hden :
      2 * (A2 * 0 * Nb ^ 2 - (A2 + 0) * K * Nb * Vjam + K ^ 2 * Vjam ^ 2) =
      -(2 * K * Vjam) * (A2 * Nb - K * Vjam) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (neg_ne_zero.mpr hKV)]

theorem stationaryRootPlus_zero_eq_approxRootMinus {A2 K Nb Vjam : ℝ}
    (hK : 0 < K) (hV : 0 < Vjam) :
    stationaryRootPlus A2 0 K Nb Vjam = approxRootMinus A2 K Nb Vjam := by
  unfold stationaryRootPlus approxRootMinus stationaryDiscriminant stationaryQuadA
  have hdisc :
      -4 * A2 * 0 * K ^ 2 * Nb ^ 2 * Vjam ^ 2 + 0 ^ 2 * K ^ 2 * Nb ^ 2 * Vjam ^ 2 +
        4 * A2 * K ^ 3 * Nb * Vjam ^ 3 = (2 * K * Vjam) ^ 2 * (A2 * Nb * K * Vjam) := by ring
  rw [hdisc, Real.sqrt_mul (sq_nonneg (2 * K * Vjam)),
    Real.sqrt_sq (by positivity : 0 ≤ 2 * K * Vjam)]
  have hKV : 2 * K * Vjam ≠ 0 := by positivity
  have hnum :
      -0 * K * Nb * Vjam + 2 * K ^ 2 * Vjam ^ 2 +
        2 * K * Vjam * Real.sqrt (A2 * Nb * K * Vjam) =
      -(2 * K * Vjam) * (-K * Vjam - Real.sqrt (A2 * Nb * K * Vjam)) := by ring
  have hden :
      2 * (A2 * 0 * Nb ^ 2 - (A2 + 0) * K * Nb * Vjam + K ^ 2 * Vjam ^ 2) =
      -(2 * K * Vjam) * (A2 * Nb - K * Vjam) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (neg_ne_zero.mpr hKV)]

/-- When $A_2 N_{\mathrm{b}} > K V > 0$, the negative-branch root $\epsilon_-^\star$ is strictly
negative. -/
theorem approxRootMinus_lt_zero {A2 K Nb Vjam : ℝ}
    (hK : 0 < K) (hV : 0 < Vjam) (hgt : K * Vjam < A2 * Nb) :
    approxRootMinus A2 K Nb Vjam < 0 := by
  unfold approxRootMinus
  have hKV : 0 < K * Vjam := mul_pos hK hV
  have hsqrt : 0 ≤ Real.sqrt (A2 * Nb * K * Vjam) := Real.sqrt_nonneg _
  have hnum : -K * Vjam - Real.sqrt (A2 * Nb * K * Vjam) < 0 := by linarith
  have hden : 0 < A2 * Nb - K * Vjam := sub_pos.mpr hgt
  exact div_neg_of_neg_of_pos hnum hden

/-- Algebraic rationalization of the positive-branch root:
$\epsilon_+^\star = \frac{\sqrt{K V}}{\sqrt{A_2 N_{\mathrm{b}}} + \sqrt{K V}}$ whenever
$A_2 N_{\mathrm{b}} > K V > 0$. -/
theorem approxRootPlus_eq_div_add {A2 K Nb Vjam : ℝ}
    (hK : 0 < K) (hV : 0 < Vjam) (hgt : K * Vjam < A2 * Nb) :
    approxRootPlus A2 K Nb Vjam =
      Real.sqrt (K * Vjam) / (Real.sqrt (A2 * Nb) + Real.sqrt (K * Vjam)) := by
  unfold approxRootPlus
  have hKV : 0 < K * Vjam := mul_pos hK hV
  have hAN : 0 < A2 * Nb := hKV.trans hgt
  have hsqrt_lt : Real.sqrt (K * Vjam) < Real.sqrt (A2 * Nb) := Real.sqrt_lt_sqrt hKV.le hgt
  have hdiff_ne : Real.sqrt (A2 * Nb) - Real.sqrt (K * Vjam) ≠ 0 :=
    ne_of_gt (sub_pos.mpr hsqrt_lt)
  have hnum :
      -K * Vjam + Real.sqrt (A2 * Nb * K * Vjam) =
        (Real.sqrt (A2 * Nb) - Real.sqrt (K * Vjam)) * Real.sqrt (K * Vjam) := by
    rw [show A2 * Nb * K * Vjam = (A2 * Nb) * (K * Vjam) by ring,
      Real.sqrt_mul hAN.le, sub_mul, Real.mul_self_sqrt hKV.le]
    ring
  have hden :
      A2 * Nb - K * Vjam =
        (Real.sqrt (A2 * Nb) - Real.sqrt (K * Vjam)) *
          (Real.sqrt (A2 * Nb) + Real.sqrt (K * Vjam)) := by
    calc A2 * Nb - K * Vjam
        = Real.sqrt (A2 * Nb) ^ 2 - Real.sqrt (K * Vjam) ^ 2 := by
          rw [Real.sq_sqrt hAN.le, Real.sq_sqrt hKV.le]
      _ = (Real.sqrt (A2 * Nb) - Real.sqrt (K * Vjam)) *
            (Real.sqrt (A2 * Nb) + Real.sqrt (K * Vjam)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hdiff_ne]

theorem approxRootPlus_pos {A2 K Nb Vjam : ℝ}
    (hK : 0 < K) (hV : 0 < Vjam) (hgt : K * Vjam < A2 * Nb) :
    0 < approxRootPlus A2 K Nb Vjam := by
  rw [approxRootPlus_eq_div_add hK hV hgt]
  have hKV : 0 < Real.sqrt (K * Vjam) := Real.sqrt_pos.mpr (mul_pos hK hV)
  have hAN : 0 < Real.sqrt (A2 * Nb) := Real.sqrt_pos.mpr ((mul_pos hK hV).trans hgt)
  exact div_pos hKV (add_pos hAN hKV)

theorem approxRootPlus_lt_one {A2 K Nb Vjam : ℝ}
    (hK : 0 < K) (hV : 0 < Vjam) (hgt : K * Vjam < A2 * Nb) :
    approxRootPlus A2 K Nb Vjam < 1 := by
  rw [approxRootPlus_eq_div_add hK hV hgt]
  have hKV : 0 < Real.sqrt (K * Vjam) := Real.sqrt_pos.mpr (mul_pos hK hV)
  have hAN : 0 < Real.sqrt (A2 * Nb) := Real.sqrt_pos.mpr ((mul_pos hK hV).trans hgt)
  rw [div_lt_one (add_pos hAN hKV)]
  linarith

theorem approxRootPlus_mem_Ioo {A2 K Nb Vjam : ℝ}
    (hK : 0 < K) (hV : 0 < Vjam) (hgt : K * Vjam < A2 * Nb) :
    approxRootPlus A2 K Nb Vjam ∈ Set.Ioo 0 1 :=
  ⟨approxRootPlus_pos hK hV hgt, approxRootPlus_lt_one hK hV hgt⟩

theorem isFeasiblePowerAlloc_approxRootPlus {A2 K Nb Vjam : ℝ}
    (hK : 0 < K) (hV : 0 < Vjam) (hgt : K * Vjam < A2 * Nb) :
    IsFeasiblePowerAlloc (approxRootPlus A2 K Nb Vjam) :=
  ⟨approxRootPlus_pos hK hV hgt, (approxRootPlus_lt_one hK hV hgt).le⟩

/-- Exact numerator quadratic of `secrecyRateFirstDeriv` in the interference-free regime
($B_1 = B_2 = 0$) at finite noise variance $\sigma^2 \ge 0$. -/
def exactStationaryQuad (A1 A2 Vjam K Nb Pb sigmaSq eps : ℝ) : ℝ :=
  A1 * (sigmaSq * K * Nb + K * Pb * Vjam * (1 - eps)) *
      (sigmaSq * K * Nb + A2 * Nb * Pb * eps + K * Pb * Vjam * (1 - eps)) -
    K * A2 * Nb * (sigmaSq * Nb + Pb * Vjam) * (sigmaSq * K + A1 * Pb * eps)

theorem exactStationaryQuad_def (A1 A2 Vjam K Nb Pb sigmaSq eps : ℝ) :
    exactStationaryQuad A1 A2 Vjam K Nb Pb sigmaSq eps =
      A1 * (sigmaSq * K * Nb + K * Pb * Vjam * (1 - eps)) *
          (sigmaSq * K * Nb + A2 * Nb * Pb * eps + K * Pb * Vjam * (1 - eps)) -
        K * A2 * Nb * (sigmaSq * Nb + Pb * Vjam) * (sigmaSq * K + A1 * Pb * eps) := rfl

/-- Exact factorization of `secrecyRateFirstDeriv` in the interference-free regime
($B_1 = B_2 = 0$): its sign equals the sign of `exactStationaryQuad`. -/
theorem secrecyRateFirstDeriv_zero_interf_eq {A1 A2 Vjam K Nb Pb sigmaSq eps : ℝ}
    (hK : 0 < K) (hsigma : 0 < sigmaSq)
    (hden1 : 0 < sigmaSq * K + A1 * Pb * eps)
    (hden2 : 0 < sigmaSq * K * Nb + K * Pb * Vjam * (1 - eps))
    (hden3 : 0 < sigmaSq * K * Nb + A2 * Nb * Pb * eps + K * Pb * Vjam * (1 - eps)) :
    secrecyRateFirstDeriv A1 0 A2 0 Vjam K Nb Pb sigmaSq eps =
      Pb * exactStationaryQuad A1 A2 Vjam K Nb Pb sigmaSq eps /
        ((sigmaSq * K + A1 * Pb * eps) *
          (sigmaSq * K * Nb + K * Pb * Vjam * (1 - eps)) *
          (sigmaSq * K * Nb + A2 * Nb * Pb * eps + K * Pb * Vjam * (1 - eps))) := by
  unfold secrecyRateFirstDeriv exactStationaryQuad
  simp only [zero_mul, add_zero]
  set d1 := sigmaSq * K + A1 * Pb * eps
  set d2 := sigmaSq * K * Nb + K * Pb * Vjam * (1 - eps)
  set d3 := sigmaSq * K * Nb + A2 * Nb * Pb * eps + K * Pb * Vjam * (1 - eps)
  have hs : sigmaSq ≠ 0 := ne_of_gt hsigma
  have hKne : K ≠ 0 := ne_of_gt hK
  have hd1 : d1 ≠ 0 := ne_of_gt hden1
  have hd2 : d2 ≠ 0 := ne_of_gt hden2
  have hd3 : d3 ≠ 0 := ne_of_gt hden3
  have hterm1 : K * Pb * (A1 * sigmaSq / (sigmaSq * K * d1)) = Pb * A1 / d1 := by
    field_simp [hs, hKne, hd1]
  have hterm2 :
      K * Pb * (A2 * Nb * (sigmaSq * Nb + Pb * Vjam) / (d2 * d3)) =
        Pb * (K * A2 * Nb * (sigmaSq * Nb + Pb * Vjam)) / (d2 * d3) := by
    field_simp [hd2, hd3]
  rw [mul_sub, hterm1, hterm2, div_sub_div _ _ hd1 (mul_ne_zero hd2 hd3), ← mul_assoc d1 d2 d3]
  congr 1
  ring

/-- In the high-SNR limit ($\sigma^2 = 0$), `exactStationaryQuad` vanishes identically at the
asymptotic root `approxRootPlus` of Eq. (17). -/
theorem exactStationaryQuad_zero_noise_approxRootPlus {A1 A2 Vjam K Nb Pb : ℝ}
    (hK : 0 < K) (hV : 0 < Vjam) (hgt : K * Vjam < A2 * Nb) :
    exactStationaryQuad A1 A2 Vjam K Nb Pb 0 (approxRootPlus A2 K Nb Vjam) = 0 := by
  have hzero : exactStationaryQuad A1 A2 Vjam K Nb Pb 0 (approxRootPlus A2 K Nb Vjam) =
      A1 * K * Pb ^ 2 * Vjam *
        (-(A2 * Nb - K * Vjam) * approxRootPlus A2 K Nb Vjam ^ 2 -
          2 * K * Vjam * approxRootPlus A2 K Nb Vjam + K * Vjam) := by
    unfold exactStationaryQuad; ring
  rw [hzero]
  have hKV : 0 < K * Vjam := mul_pos hK hV
  have hAN : 0 < A2 * Nb := hKV.trans hgt
  have hden : A2 * Nb - K * Vjam ≠ 0 := ne_of_gt (sub_pos.mpr hgt)
  have hroot :
      -(A2 * Nb - K * Vjam) * approxRootPlus A2 K Nb Vjam ^ 2 -
        2 * K * Vjam * approxRootPlus A2 K Nb Vjam + K * Vjam = 0 := by
    unfold approxRootPlus
    have hprod_nonneg : 0 ≤ A2 * Nb * K * Vjam := by
      rw [show A2 * Nb * K * Vjam = (A2 * Nb) * (K * Vjam) by ring]
      exact mul_nonneg hAN.le hKV.le
    have hsq : Real.sqrt (A2 * Nb * K * Vjam) ^ 2 = A2 * Nb * K * Vjam :=
      Real.sq_sqrt hprod_nonneg
    field_simp [hden]
    linear_combination -hsq
  rw [hroot, mul_zero]

private theorem concave_quadratic_unique_sign_change {c2 c1 c0 a b : ℝ}
    (hc2 : c2 < 0) (hab : a < b)
    (ha : 0 < c2 * a ^ 2 + c1 * a + c0) (hb : c2 * b ^ 2 + c1 * b + c0 < 0) :
    ∃ xStar ∈ Set.Ioo a b,
      (∀ x ∈ Set.Ico a xStar, 0 < c2 * x ^ 2 + c1 * x + c0) ∧
      (∀ x ∈ Set.Ioc xStar b, c2 * x ^ 2 + c1 * x + c0 < 0) := by
  set D := c1 ^ 2 - 4 * c2 * c0
  have h4a : 4 * c2 * (c2 * a ^ 2 + c1 * a + c0) = (2 * c2 * a + c1) ^ 2 - D := by
    dsimp [D]; ring
  have hDpos : 0 < D := by
    have hneg : 4 * c2 * (c2 * a ^ 2 + c1 * a + c0) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) ha
    nlinarith [sq_nonneg (2 * c2 * a + c1)]
  set sD := Real.sqrt D
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hDpos
  have hsD_sq : sD ^ 2 = D := Real.sq_sqrt hDpos.le
  set r1 := (-c1 + sD) / (2 * c2)
  set r2 := (-c1 - sD) / (2 * c2)
  have hc2_ne : c2 ≠ 0 := ne_of_lt hc2
  have hfac : ∀ x : ℝ, c2 * x ^ 2 + c1 * x + c0 = c2 * (x - r1) * (x - r2) := by
    intro x
    dsimp [r1, r2]
    field_simp [hc2_ne]
    dsimp [D] at hsD_sq
    linear_combination hsD_sq
  have hr1_lt_r2 : r1 < r2 := by
    dsimp [r1, r2]
    rw [div_lt_iff_of_neg (by linarith : 2 * c2 < 0),
      div_mul_cancel₀ _ (by linarith : 2 * c2 ≠ 0)]
    linarith
  have ha_prod : (a - r1) * (a - r2) < 0 := by
    rw [hfac a, mul_assoc] at ha
    nlinarith
  have hr1_lt_a : r1 < a := by
    by_contra hle; push Not at hle
    have h1 : a - r1 ≤ 0 := by linarith
    have h2 : a - r2 < 0 := by linarith
    nlinarith
  have ha_lt_r2 : a < r2 := by
    by_contra hle; push Not at hle
    have h1 : 0 < a - r1 := by linarith
    have h2 : 0 ≤ a - r2 := by linarith
    nlinarith
  have hb_prod : 0 < (b - r1) * (b - r2) := by
    rw [hfac b, mul_assoc] at hb
    nlinarith
  have hr2_lt_b : r2 < b := by
    have h1 : 0 < b - r1 := by linarith
    have h2 : 0 < b - r2 := pos_of_mul_pos_right hb_prod h1.le
    linarith
  refine ⟨r2, ⟨ha_lt_r2, hr2_lt_b⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hfac x, mul_assoc]
    have h1 : 0 < x - r1 := by linarith [hx.1]
    have h2 : x - r2 < 0 := by linarith [hx.2]
    exact mul_pos_of_neg_of_neg hc2 (mul_neg_of_pos_of_neg h1 h2)
  · rw [hfac x, mul_assoc]
    have h1 : 0 < x - r1 := by linarith [hx.1]
    have h2 : 0 < x - r2 := by linarith [hx.1]
    exact mul_neg_of_neg_of_pos hc2 (mul_pos h1 h2)

/-- Exact finite-noise strict unimodality theorem for `secrecyRateDiffParam` in the
interference-free regime ($B_1 = B_2 = 0$): whenever $A_2 N_{\mathrm{b}} > K V > 0$,
`exactStationaryQuad` is positive at $\epsilon_{\min} \ge 0$ and negative at $\epsilon = 1$,
the signed secrecy rate difference $\epsilon \mapsto R_{k,k}(\epsilon) - R_{e,k}(\epsilon)$ is
strictly unimodal (`Optimization.GoldenSection.IsStrictlyUnimodalOn`) on $[\epsilon_{\min}, 1]$
with a unique interior maximizer $\epsilon^\star \in (\epsilon_{\min}, 1)$. -/
theorem exists_isStrictlyUnimodalOn_secrecyRateDiffParam
    {A1 A2 Vjam K Nb Pb sigmaSq epsMin : ℝ}
    (hA1 : 0 < A1) (hA2 : 0 < A2) (hV : 0 < Vjam)
    (hK : 0 < K) (hNb : 0 < Nb) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq)
    (hgt : K * Vjam < A2 * Nb) (heps0 : 0 ≤ epsMin) (hlt : epsMin < 1)
    (hq_left : 0 < exactStationaryQuad A1 A2 Vjam K Nb Pb sigmaSq epsMin)
    (hq_right : exactStationaryQuad A1 A2 Vjam K Nb Pb sigmaSq 1 < 0) :
    ∃ epsStar ∈ Set.Ioo epsMin 1,
      Optimization.GoldenSection.IsStrictlyUnimodalOn
        (secrecyRateDiffParam A1 0 A2 0 Vjam K Nb Pb sigmaSq) epsMin 1 epsStar := by
  let c2 : ℝ := -A1 * K * Pb ^ 2 * Vjam * (A2 * Nb - K * Vjam)
  let c1 : ℝ := A1 * K * Pb * ((A2 * Nb - 2 * K * Vjam) * (sigmaSq * Nb + Pb * Vjam) -
      A2 * Nb * (sigmaSq * Nb + Pb * Vjam))
  let c0 : ℝ := K ^ 2 * (sigmaSq * Nb + Pb * Vjam) *
      (A1 * (sigmaSq * Nb + Pb * Vjam) - A2 * Nb * sigmaSq)
  have hpoly : ∀ x : ℝ, exactStationaryQuad A1 A2 Vjam K Nb Pb sigmaSq x =
      c2 * x ^ 2 + c1 * x + c0 := by
    intro x; unfold exactStationaryQuad; dsimp only [c2, c1, c0]; ring
  have hc2 : c2 < 0 := by
    dsimp only [c2]
    have hpos : 0 < A1 * K * Pb ^ 2 * Vjam * (A2 * Nb - K * Vjam) := by
      have hsub : 0 < A2 * Nb - K * Vjam := sub_pos.mpr hgt
      positivity
    linarith
  rw [hpoly epsMin] at hq_left
  rw [hpoly 1] at hq_right
  obtain ⟨epsStar, hepsStar, hpos_left, hneg_right⟩ :=
    concave_quadratic_unique_sign_change hc2 hlt hq_left hq_right
  refine ⟨epsStar, hepsStar, (Optimization.GoldenSection.isStrictlyUnimodalOn_def _ _ _ _).mpr
    ⟨⟨hepsStar.1.le, hepsStar.2.le⟩, ?_, ?_⟩⟩
  · have hcont : ContinuousOn (secrecyRateDiffParam A1 0 A2 0 Vjam K Nb Pb sigmaSq)
        (Set.Icc epsMin epsStar) := fun x hx ↦
      (hasDerivAt_secrecyRateDiffParam hA1.le le_rfl hA2.le le_rfl hV.le hK hNb hPb hsigma
        (heps0.trans hx.1) (hx.2.trans hepsStar.2.le)).continuousAt.continuousWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Icc epsMin epsStar) hcont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hderiv := hasDerivAt_secrecyRateDiffParam hA1.le le_rfl hA2.le le_rfl hV.le hK hNb hPb
      hsigma (heps0.trans hx.1.le) (hx.2.le.trans hepsStar.2.le)
    rw [hderiv.deriv]
    have hden1 : 0 < sigmaSq * K + A1 * Pb * x := by
      have hx0 : 0 ≤ x := heps0.trans hx.1.le
      positivity
    have hden2 : 0 < sigmaSq * K * Nb + K * Pb * Vjam * (1 - x) := by
      have h1x : 0 ≤ 1 - x := by linarith [hx.2, hepsStar.2]
      positivity
    have hden3 : 0 < sigmaSq * K * Nb + A2 * Nb * Pb * x + K * Pb * Vjam * (1 - x) := by
      have hx0 : 0 ≤ x := heps0.trans hx.1.le
      have h1x : 0 ≤ 1 - x := by linarith [hx.2, hepsStar.2]
      positivity
    rw [secrecyRateFirstDeriv_zero_interf_eq hK hsigma hden1 hden2 hden3]
    have hq : 0 < exactStationaryQuad A1 A2 Vjam K Nb Pb sigmaSq x := by
      rw [hpoly x]; exact hpos_left x ⟨hx.1.le, hx.2⟩
    exact div_pos (mul_pos hPb hq) (mul_pos (mul_pos hden1 hden2) hden3)
  · have hcont : ContinuousOn (secrecyRateDiffParam A1 0 A2 0 Vjam K Nb Pb sigmaSq)
        (Set.Icc epsStar 1) := fun x hx ↦
      (hasDerivAt_secrecyRateDiffParam hA1.le le_rfl hA2.le le_rfl hV.le hK hNb hPb hsigma
        (heps0.trans (hepsStar.1.le.trans hx.1)) hx.2).continuousAt.continuousWithinAt
    refine strictAntiOn_of_deriv_neg (convex_Icc epsStar 1) hcont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hderiv := hasDerivAt_secrecyRateDiffParam hA1.le le_rfl hA2.le le_rfl hV.le hK hNb hPb
      hsigma (heps0.trans (hepsStar.1.le.trans hx.1.le)) hx.2.le
    rw [hderiv.deriv]
    have hden1 : 0 < sigmaSq * K + A1 * Pb * x := by
      have hx0 : 0 ≤ x := heps0.trans (hepsStar.1.le.trans hx.1.le)
      positivity
    have hden2 : 0 < sigmaSq * K * Nb + K * Pb * Vjam * (1 - x) := by
      have h1x : 0 ≤ 1 - x := by linarith [hx.2]
      positivity
    have hden3 : 0 < sigmaSq * K * Nb + A2 * Nb * Pb * x + K * Pb * Vjam * (1 - x) := by
      have hx0 : 0 ≤ x := heps0.trans (hepsStar.1.le.trans hx.1.le)
      have h1x : 0 ≤ 1 - x := by linarith [hx.2]
      positivity
    rw [secrecyRateFirstDeriv_zero_interf_eq hK hsigma hden1 hden2 hden3]
    have hq : exactStationaryQuad A1 A2 Vjam K Nb Pb sigmaSq x < 0 := by
      rw [hpoly x]; exact hneg_right x ⟨hx.1, hx.2.le⟩
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hPb hq) (mul_pos (mul_pos hden1 hden2) hden3)

/-- Under the hypotheses of `exists_isStrictlyUnimodalOn_secrecyRateDiffParam`, if the secrecy
rate difference is nonnegative at both endpoints $\epsilon_{\min}$ and $1$, then it is nonnegative
everywhere on $[\epsilon_{\min}, 1]$ and the clipped secrecy rate `secrecyRateParam` is strictly
unimodal on $[\epsilon_{\min}, 1]$. -/
theorem exists_isStrictlyUnimodalOn_secrecyRateParam
    {A1 A2 Vjam K Nb Pb sigmaSq epsMin : ℝ}
    (hA1 : 0 < A1) (hA2 : 0 < A2) (hV : 0 < Vjam)
    (hK : 0 < K) (hNb : 0 < Nb) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq)
    (hgt : K * Vjam < A2 * Nb) (heps0 : 0 ≤ epsMin) (hlt : epsMin < 1)
    (hq_left : 0 < exactStationaryQuad A1 A2 Vjam K Nb Pb sigmaSq epsMin)
    (hq_right : exactStationaryQuad A1 A2 Vjam K Nb Pb sigmaSq 1 < 0)
    (hnonneg_left : 0 ≤ secrecyRateDiffParam A1 0 A2 0 Vjam K Nb Pb sigmaSq epsMin)
    (hnonneg_right : 0 ≤ secrecyRateDiffParam A1 0 A2 0 Vjam K Nb Pb sigmaSq 1) :
    ∃ epsStar ∈ Set.Ioo epsMin 1,
      Optimization.GoldenSection.IsStrictlyUnimodalOn
        (secrecyRateParam A1 0 A2 0 Vjam K Nb Pb sigmaSq) epsMin 1 epsStar := by
  obtain ⟨epsStar, hepsStar, hunim⟩ :=
    exists_isStrictlyUnimodalOn_secrecyRateDiffParam hA1 hA2 hV hK hNb hPb hsigma hgt heps0 hlt
      hq_left hq_right
  rw [Optimization.GoldenSection.isStrictlyUnimodalOn_def] at hunim
  have heq : ∀ x ∈ Set.Icc epsMin 1,
      secrecyRateParam A1 0 A2 0 Vjam K Nb Pb sigmaSq x =
        secrecyRateDiffParam A1 0 A2 0 Vjam K Nb Pb sigmaSq x := by
    intro x hx
    rw [secrecyRateParam_def]
    apply posPart_eq_self
    rcases le_total x epsStar with hle | hge
    · exact hnonneg_left.trans (hunim.2.1.monotoneOn ⟨le_rfl, hepsStar.1.le⟩ ⟨hx.1, hle⟩ hx.1)
    · exact hnonneg_right.trans (hunim.2.2.antitoneOn ⟨hge, hx.2⟩ ⟨hepsStar.2.le, le_rfl⟩ hx.2)
  refine ⟨epsStar, hepsStar, (Optimization.GoldenSection.isStrictlyUnimodalOn_def _ _ _ _).mpr
    ⟨⟨hepsStar.1.le, hepsStar.2.le⟩, ?_, ?_⟩⟩
  · intro x hx y hy hxy
    rw [heq x ⟨hx.1, hx.2.trans hepsStar.2.le⟩, heq y ⟨hy.1, hy.2.trans hepsStar.2.le⟩]
    exact hunim.2.1 hx hy hxy
  · intro x hx y hy hxy
    rw [heq x ⟨hepsStar.1.le.trans hx.1, hx.2⟩, heq y ⟨hepsStar.1.le.trans hy.1, hy.2⟩]
    exact hunim.2.2 hx hy hxy

/-! ### Section III-B: Golden Section Search Power Allocation and Complexity -/

/-- Initial golden section search bracket $[\epsilon_{\min}, 1]$ for Problem $\mathcal{P}_4$. -/
def gssPowerAllocBracket (epsMin : ℝ) : Optimization.GoldenSection.Bracket :=
  ⟨epsMin, 1⟩

/-- The $n$-th golden section search bracket for maximizing the pairwise secrecy rate
$\epsilon \mapsto S_{e,k}(\mathbf{W}, \epsilon)$ over $[\epsilon_{\min}, 1]$. -/
noncomputable def gssPowerAllocIter {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (e : Fin E) (k : Fin K) (epsMin : ℝ) (n : ℕ) :
    Optimization.GoldenSection.Bracket :=
  (gssPowerAllocBracket epsMin).iterMax (fun eps ↦ secrecyRate Hb He V Pb sigmaSq W eps e k) n

theorem gssPowerAllocBracket_left (epsMin : ℝ) :
    (gssPowerAllocBracket epsMin).left = epsMin := rfl

theorem gssPowerAllocBracket_right (epsMin : ℝ) :
    (gssPowerAllocBracket epsMin).right = 1 := rfl

theorem gssPowerAllocBracket_width (epsMin : ℝ) :
    (gssPowerAllocBracket epsMin).width = 1 - epsMin := by
  rw [Optimization.GoldenSection.Bracket.width_def]; rfl

/-- Exact geometric width contraction $(1 - \epsilon_{\min}) / \varphi^n$ of the golden section
search power allocation bracket after $n$ iterations. -/
theorem gssPowerAllocIter_width {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (e : Fin E) (k : Fin K) (epsMin : ℝ) (n : ℕ) :
    (gssPowerAllocIter Hb He V Pb sigmaSq W e k epsMin n).width = (1 - epsMin) / φ ^ n := by
  rw [gssPowerAllocIter, Optimization.GoldenSection.Bracket.width_iterMax,
    gssPowerAllocBracket_width]

/-- Every golden section search iterate bracket has feasible left and right power allocation
endpoints in $(0, 1]$ whenever $0 < \epsilon_{\min} < 1$. -/
theorem gssPowerAllocIter_endpoints_feasible {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (e : Fin E) (k : Fin K) {epsMin : ℝ}
    (hpos : 0 < epsMin) (hlt : epsMin < 1) (n : ℕ) :
    IsFeasiblePowerAlloc (gssPowerAllocIter Hb He V Pb sigmaSq W e k epsMin n).left ∧
      IsFeasiblePowerAlloc (gssPowerAllocIter Hb He V Pb sigmaSq W e k epsMin n).right := by
  let f := fun eps ↦ secrecyRate Hb He V Pb sigmaSq W eps e k
  have hmono := Optimization.GoldenSection.Bracket.left_iterMax_mono f
    (I := gssPowerAllocBracket epsMin) hlt (Nat.zero_le n)
  have hanti := Optimization.GoldenSection.Bracket.right_iterMax_anti f
    (I := gssPowerAllocBracket epsMin) hlt (Nat.zero_le n)
  have hlr := Optimization.GoldenSection.Bracket.left_lt_right_iterMax f
    (I := gssPowerAllocBracket epsMin) hlt n
  dsimp only at hmono hanti
  rw [Optimization.GoldenSection.Bracket.iterMax_zero, gssPowerAllocBracket_left] at hmono
  rw [Optimization.GoldenSection.Bracket.iterMax_zero, gssPowerAllocBracket_right] at hanti
  change epsMin ≤ (gssPowerAllocIter Hb He V Pb sigmaSq W e k epsMin n).left at hmono
  change (gssPowerAllocIter Hb He V Pb sigmaSq W e k epsMin n).right ≤ 1 at hanti
  change (gssPowerAllocIter Hb He V Pb sigmaSq W e k epsMin n).left <
    (gssPowerAllocIter Hb He V Pb sigmaSq W e k epsMin n).right at hlr
  exact ⟨⟨hpos.trans_le hmono, hlr.le.trans hanti⟩, ⟨(hpos.trans_le hmono).trans hlr, hanti⟩⟩

/-- Finite termination of golden section search for power allocation under any precision tolerance
$\eta_{\mathrm{gss}} > 0$. -/
theorem gssPowerAllocIter_exists_width_lt {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (e : Fin E) (k : Fin K) (epsMin : ℝ)
    {etaGss : ℝ} (heta : 0 < etaGss) :
    ∃ N : ℕ, ∀ n ≥ N, (gssPowerAllocIter Hb He V Pb sigmaSq W e k epsMin n).width < etaGss :=
  Optimization.GoldenSection.Bracket.exists_width_lt
    (fun eps ↦ secrecyRate Hb He V Pb sigmaSq W eps e k) (gssPowerAllocBracket epsMin) heta

/-- Explicit $\mathcal{O}(\ln(1 / \eta_{\mathrm{gss}}))$ iteration complexity bound for golden
section search: whenever $n > \ln((1 - \epsilon_{\min}) / \eta_{\mathrm{gss}}) / \ln \varphi$,
the bracket width after $n$ iterations is strictly less than $\eta_{\mathrm{gss}}$. -/
theorem gssPowerAllocIter_width_lt_of_log_lt {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (e : Fin E) (k : Fin K) {epsMin etaGss : ℝ} (n : ℕ)
    (hlt : epsMin < 1) (heta : 0 < etaGss)
    (hn : Real.log ((1 - epsMin) / etaGss) / Real.log φ < (n : ℝ)) :
    (gssPowerAllocIter Hb He V Pb sigmaSq W e k epsMin n).width < etaGss := by
  rw [gssPowerAllocIter_width, div_lt_iff₀ (pow_pos Real.goldenRatio_pos n)]
  have hlog_phi : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have hmul : Real.log ((1 - epsMin) / etaGss) < (n : ℝ) * Real.log φ :=
    (div_lt_iff₀ hlog_phi).mp hn
  have hlog_pow : (n : ℝ) * Real.log φ = Real.log (φ ^ n) := by
    rw [Real.log_pow]
  rw [hlog_pow] at hmul
  have hexp : (1 - epsMin) / etaGss < φ ^ n :=
    (Real.log_lt_log_iff (div_pos (sub_pos.mpr hlt) heta) (pow_pos Real.goldenRatio_pos n)).mp hmul
  have hlt' : 1 - epsMin < φ ^ n * etaGss := (div_lt_iff₀ heta).mp hexp
  linarith

/-- When $\epsilon \mapsto S_{e,k}(\mathbf{W}, \epsilon)$ is strictly unimodal on
$[\epsilon_{\min}, 1]$ with mode $\epsilon^\star$, every golden section search bracket contains
$\epsilon^\star$ and its left interior probe converges to $\epsilon^\star$ at geometric rate
$(1 - \epsilon_{\min}) / \varphi^n$. -/
theorem gssPowerAllocIter_converges_of_unimodal {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (e : Fin E) (k : Fin K) {epsMin epsStar : ℝ}
    (hlt : epsMin < 1)
    (hunimodal : Optimization.GoldenSection.IsStrictlyUnimodalOn
      (fun eps ↦ secrecyRate Hb He V Pb sigmaSq W eps e k) epsMin 1 epsStar) :
    (∀ n : ℕ, epsStar ∈ Set.Icc
      (gssPowerAllocIter Hb He V Pb sigmaSq W e k epsMin n).left
      (gssPowerAllocIter Hb He V Pb sigmaSq W e k epsMin n).right) ∧
    Tendsto (fun n ↦ (gssPowerAllocIter Hb He V Pb sigmaSq W e k epsMin n).leftProbe)
      atTop (𝓝 epsStar) :=
  ⟨Optimization.GoldenSection.mem_Icc_iterMax_of_isStrictlyUnimodalOn hlt hunimodal,
   Optimization.GoldenSection.tendsto_leftProbe_iterMax_of_isStrictlyUnimodalOn hlt hunimodal⟩

/-! ### Section III-B: Algorithm 1 (Two-Stage Optimization Scheme) -/

/-- Regularized zero-forcing initial beamfocusing matrix
$\mathbf{W}^{(0)} = (\mathbf{H}_{\mathrm{b}}\mathbf{H}_{\mathrm{b}}^{\mathrm{H}} +
\sigma^2 \mathbf{I}_{N_{\mathrm{b}}})^{-1}\mathbf{H}_{\mathrm{b}}$ of the two-stage optimization
scheme. -/
noncomputable def initialBeamfocusingMatrix {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (sigmaSq : ℝ) : Matrix (Fin Nb) (Fin K) ℂ :=
  (Hb * Hbᴴ + (sigmaSq : ℂ) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ))⁻¹ * Hb

/-- Initial power allocation factor $\epsilon^{(0)} = 1$ (full signal power) of the two-stage
optimization scheme. -/
def initialPowerAlloc : ℝ := 1

theorem initialBeamfocusingMatrix_def {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (sigmaSq : ℝ) :
    initialBeamfocusingMatrix Hb sigmaSq =
      (Hb * Hbᴴ + (sigmaSq : ℂ) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ))⁻¹ * Hb := rfl

theorem initialPowerAlloc_def : initialPowerAlloc = 1 := rfl

theorem isFeasiblePowerAlloc_initialPowerAlloc : IsFeasiblePowerAlloc initialPowerAlloc :=
  ⟨zero_lt_one, le_rfl⟩

/-- Matrix push-through identity
$(\mathbf{H}_{\mathrm{b}}\mathbf{H}_{\mathrm{b}}^{\mathrm{H}} +
\sigma^2 \mathbf{I}_{N_{\mathrm{b}}})\mathbf{H}_{\mathrm{b}} = \mathbf{H}_{\mathrm{b}}
(\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}\mathbf{H}_{\mathrm{b}} + \sigma^2 \mathbf{I}_K)$ for the
regularized zero-forcing initialization matrix. -/
theorem initialBeamfocusing_pushThrough {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (sigmaSq : ℝ) :
    (Hb * Hbᴴ + (sigmaSq : ℂ) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ)) * Hb =
      Hb * (Hbᴴ * Hb + (sigmaSq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one]

/-- Unconditional invertibility of $\mathbf{H}_{\mathrm{b}}\mathbf{H}_{\mathrm{b}}^{\mathrm{H}} +
\sigma^2 \mathbf{I}_{N_{\mathrm{b}}}$ for any channel matrix $\mathbf{H}_{\mathrm{b}}$ and any
noise variance $\sigma^2 > 0$. -/
theorem isUnit_channelCov_add_noise {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    IsUnit (Hb * Hbᴴ + (sigmaSq : ℂ) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ)) := by
  let M : Matrix (Fin Nb) (Fin Nb) ℂ :=
    Hb * Hbᴴ + (sigmaSq : ℂ) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ)
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero M.mulVecLin).mpr fun x hx ↦ ?_
  have hdot : dotProduct (star x) (M.mulVec x) = 0 := by
    have hx' : M.mulVec x = 0 := hx
    rw [hx', dotProduct_zero]
  have hexpand :
      dotProduct (star x) (M.mulVec x) =
        dotProduct (star (Hbᴴ.mulVec x)) (Hbᴴ.mulVec x) +
          (sigmaSq : ℂ) * dotProduct (star x) x := by
    dsimp only [M]
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    congr 1
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    congr 1
    ext k
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, star_sum, star_mul', mul_comm]
  have hre : vecNormSq (Hbᴴ.mulVec x) + sigmaSq * vecNormSq x = 0 := by
    have hre0 : (dotProduct (star x) (M.mulVec x)).re = 0 := by rw [hdot]; simp
    rw [hexpand, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre0
    rw [← channelInner_eq_dotProduct, channelInner_self_re,
      ← channelInner_eq_dotProduct, channelInner_self_re] at hre0
    exact hre0
  have hxnorm : vecNormSq x = 0 := by
    have h1 : 0 ≤ vecNormSq (Hbᴴ.mulVec x) := vecNormSq_nonneg _
    have h2 : 0 ≤ vecNormSq x := vecNormSq_nonneg _
    nlinarith
  ext i
  have hi : ‖x i‖ ^ 2 = 0 := by
    have hle : ‖x i‖ ^ 2 ≤ vecNormSq x :=
      Finset.single_le_sum (f := fun j ↦ ‖x j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    linarith [sq_nonneg ‖x i‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- For any noise variance $\sigma^2 > 0$, left-multiplying `initialBeamfocusingMatrix Hb sigmaSq`
by the regularized covariance matrix recovers $\mathbf{H}_{\mathrm{b}}$ unconditionally. -/
theorem mul_initialBeamfocusingMatrix {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    (Hb * Hbᴴ + (sigmaSq : ℂ) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ)) *
      initialBeamfocusingMatrix Hb sigmaSq = Hb := by
  unfold initialBeamfocusingMatrix
  have h := isUnit_channelCov_add_noise Hb hsigma
  rw [← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h), Matrix.one_mul]

/-- Outer-loop relative stopping condition $|\xi^{(t)} - \xi^{(t-1)}| / \xi^{(t-1)} <
\eta_{\mathrm{out}}$ of the two-stage optimization scheme. -/
def outerStopCondition (xiPrev xiCurr etaOut : ℝ) : Prop :=
  |xiCurr - xiPrev| / xiPrev < etaOut

@[simp, grind =] theorem outerStopCondition_iff (xiPrev xiCurr etaOut : ℝ) :
    outerStopCondition xiPrev xiCurr etaOut ↔ |xiCurr - xiPrev| / xiPrev < etaOut := Iff.rfl

/-- Coupled two-stage monotonicity of Algorithm 1: if Stage 1 updates $\mathbf{W}^{(t)}$ by solving
the convex SCA Problem $\mathcal{P}_3$ around a feasible iterate $\mathbf{W}^{(t-1)}$ and Stage 2
updates $\epsilon^{(t)}$ without decreasing the worst-case secrecy rate at $\mathbf{W}^{(t)}$,
then the overall worst-case secrecy rate `minSecrecyRate` is nondecreasing across the outer
iteration. -/
theorem twoStage_step_minSecrecyRate_mono {Nb K E : ℕ} [NeZero K] [NeZero E]
    {Hb : Matrix (Fin Nb) (Fin K) ℂ} {He : Matrix (Fin Nb) (Fin E) ℂ}
    {V : Matrix (Fin Nb) (Fin Nb) ℂ} {Pb sigmaSq : ℝ}
    {WPrev WCurr : Matrix (Fin Nb) (Fin K) ℂ} {epsPrev epsCurr xiCurr : ℝ}
    (hWPrev : IsFeasibleBeamfocusing WPrev)
    (hepsPrev : IsFeasiblePowerAlloc epsPrev)
    (hPb : 0 < Pb) (hsigma : 0 < sigmaSq)
    (hStage1 : IsOptimalP3 Hb He V Pb sigmaSq WPrev epsPrev WCurr xiCurr)
    (hStage2 : minSecrecyRate Hb He V Pb sigmaSq WCurr epsPrev ≤
      minSecrecyRate Hb He V Pb sigmaSq WCurr epsCurr) :
    minSecrecyRate Hb He V Pb sigmaSq WPrev epsPrev ≤
      minSecrecyRate Hb He V Pb sigmaSq WCurr epsCurr :=
  (hStage1.minSecrecyRate_mono hWPrev hepsPrev.1 hepsPrev.2 hPb hsigma).trans hStage2

/-- Exact two-stage monotonicity of Algorithm 1 in the single-LUE, single-EUE regime ($K = E = 1$):
solving $\mathcal{P}_3$ in Stage 1 and $\mathcal{P}_4$ in Stage 2 unconditionally yields a
nondecreasing worst-case secrecy rate. -/
theorem twoStage_step_singleUser_mono {Nb K E : ℕ}
    [NeZero K] [NeZero E] [Subsingleton (Fin K)] [Subsingleton (Fin E)]
    {Hb : Matrix (Fin Nb) (Fin K) ℂ} {He : Matrix (Fin Nb) (Fin E) ℂ}
    {V : Matrix (Fin Nb) (Fin Nb) ℂ} {Pb sigmaSq : ℝ}
    {WPrev WCurr : Matrix (Fin Nb) (Fin K) ℂ} {epsPrev epsCurr xiCurr : ℝ}
    (e0 : Fin E) (k0 : Fin K)
    (hWPrev : IsFeasibleBeamfocusing WPrev)
    (hepsPrev : IsFeasiblePowerAlloc epsPrev)
    (hPb : 0 < Pb) (hsigma : 0 < sigmaSq)
    (hStage1 : IsOptimalP3 Hb He V Pb sigmaSq WPrev epsPrev WCurr xiCurr)
    (hStage2 : IsOptimalP4 Hb He V Pb sigmaSq WCurr e0 k0 epsCurr) :
    minSecrecyRate Hb He V Pb sigmaSq WPrev epsPrev ≤
      minSecrecyRate Hb He V Pb sigmaSq WCurr epsCurr := by
  have hStage2_min : minSecrecyRate Hb He V Pb sigmaSq WCurr epsPrev ≤
      minSecrecyRate Hb He V Pb sigmaSq WCurr epsCurr := by
    rw [le_minSecrecyRate_iff]
    intro e k
    have he : e = e0 := Subsingleton.elim e e0
    have hk : k = k0 := Subsingleton.elim k k0
    subst he; subst hk
    exact (minSecrecyRate_le Hb He V Pb sigmaSq WCurr epsPrev e k).trans
      (hStage2.2 epsPrev hepsPrev)
  exact twoStage_step_minSecrecyRate_mono hWPrev hepsPrev hPb hsigma hStage1 hStage2_min

end Papers.arxiv_2503_14100
