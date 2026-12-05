module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumit Roy, "A mathematical model to predict
   growth and treatment for UPS cancer", arXiv:2512.21620 (v3),
   https://arxiv.org/abs/2512.21620. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Core Definitions for the UPS Cancer Mathematical Oncology Model

This module defines the dynamical systems, surgical resection operator, biomarker-driven
switching functions, periodic radiosensitivity, and coupled tumor-immune vector field and Jacobian
studied in Sumit Roy, *A mathematical model to predict growth and treatment for UPS cancer*
(`arXiv:2512.21620v3`).

## Main declarations

* `gompertzNecrosisRhs`, `gompertzReducedRhs`, `gompertzMaxThreshold`: Gompertz proliferation with
  surface-area necrosis `(2.1)` and its reduced `V^{1/3}` factor.
* `resectionOp`, `resectionFixedPoint`, `criticalResectionRatio`, `therapeuticWindowBound`:
  linear surgical resection operator, its unique fixed point, critical ratio, and adjuvant delay
  window `(3.4)`.
* `inflammatoryRhs`, `inflammatoryCubeRootSol`, `inflammatorySol`, `proliferativeRhs`,
  `proliferativePerCapita`: postoperative inflammatory `(4.1)` and proliferative `(4.4)` phase
  dynamics and Bernoulli-type explicit solution `(4.2)`.
* `biomarkerSol`, `hillSwitch`, `logisticSwitch`, `compositeSwitch`, `hybridRecoveryRhs`:
  first-order IL-6 biomarker kinetics and Hill-logistic phase-transition switch `(4.5)`-`(4.6)`.
* `periodicRadiosensitivity`: circadian radiosensitivity function from Section 4.4.
* `immunoTumorRhs`, `immunoEffectorRhs`, `immunoEquilibriumEffector`, `immunoJacobian`:
  coupled tumor-immune system `(4.8)`, equilibrium effector density, and Jacobian.

## Source correspondence

* Equations `(2.1)`, `(3.1)`-`(3.7)`, `(4.1)`-`(4.8)`, Tables `1`-`3` in
  `FINAL_afterreview2_unmarked_.tex` (`arXiv:2512.21620v3`).

## Formalization notes

None in definitions; see `Papers/arxiv_2512_21620/README.md` (`## Formalization Notes`) for
notes on downstream theorem statements in Sections 2, 3.2, and 4.2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_21620

/-- Right-hand side `f(V) = r V ln(K / V) - λ V^{2/3}` of the Gompertz-necrosis tumor growth
equation `(2.1)`. -/
def gompertzNecrosisRhs (r K lam V : ℝ) : ℝ :=
  r * V * Real.log (K / V) - lam * V ^ ((2 : ℝ) / 3)

lemma gompertzNecrosisRhs_def (r K lam : ℝ) :
    gompertzNecrosisRhs r K lam = fun V ↦ r * V * Real.log (K / V) - lam * V ^ ((2 : ℝ) / 3) :=
  rfl

@[simp]
lemma gompertzNecrosisRhs_apply (r K lam V : ℝ) :
    gompertzNecrosisRhs r K lam V = r * V * Real.log (K / V) - lam * V ^ ((2 : ℝ) / 3) :=
  rfl

/-- Reduced per-`V^{2/3}` growth factor `g(V) = r V^{1/3} ln(K / V) - λ` satisfying
`gompertzNecrosisRhs r K lam V = V^{2/3} * g(V)` for `V ≥ 0`. -/
def gompertzReducedRhs (r K lam V : ℝ) : ℝ :=
  r * V ^ ((1 : ℝ) / 3) * Real.log (K / V) - lam

lemma gompertzReducedRhs_def (r K lam : ℝ) :
    gompertzReducedRhs r K lam = fun V ↦ r * V ^ ((1 : ℝ) / 3) * Real.log (K / V) - lam :=
  rfl

@[simp]
lemma gompertzReducedRhs_apply (r K lam V : ℝ) :
    gompertzReducedRhs r K lam V = r * V ^ ((1 : ℝ) / 3) * Real.log (K / V) - lam :=
  rfl

/-- Critical necrosis threshold `3 r e^{-1} K^{1/3}` separating persistence of a positive
equilibrium (`lam < gompertzMaxThreshold r K`) from unconditional finite-time extinction. -/
def gompertzMaxThreshold (r K : ℝ) : ℝ :=
  3 * r * Real.exp (-1) * K ^ ((1 : ℝ) / 3)

lemma gompertzMaxThreshold_def (r K : ℝ) :
    gompertzMaxThreshold r K = 3 * r * Real.exp (-1) * K ^ ((1 : ℝ) / 3) :=
  rfl

/-- Linear surgical resection operator `R(V) = (1 - η) V + ε` mapping preoperative volume `V`
to immediate postoperative residual volume. -/
def resectionOp (eta eps V : ℝ) : ℝ :=
  (1 - eta) * V + eps

lemma resectionOp_def (eta eps : ℝ) :
    resectionOp eta eps = fun V ↦ (1 - eta) * V + eps :=
  rfl

@[simp]
lemma resectionOp_apply (eta eps V : ℝ) :
    resectionOp eta eps V = (1 - eta) * V + eps :=
  rfl

/-- Unique fixed point `V* = ε / η` of the surgical resection operator `resectionOp eta eps`. -/
def resectionFixedPoint (eta eps : ℝ) : ℝ :=
  eps / eta

lemma resectionFixedPoint_def (eta eps : ℝ) :
    resectionFixedPoint eta eps = eps / eta :=
  rfl

/-- Dimensionless critical resection ratio `ζ = η V_pre / ε` comparing intended debulking to
the irreducible residual constant `ε`. -/
def criticalResectionRatio (eta eps Vpre : ℝ) : ℝ :=
  eta * Vpre / eps

lemma criticalResectionRatio_def (eta eps Vpre : ℝ) :
    criticalResectionRatio eta eps Vpre = eta * Vpre / eps :=
  rfl

/-- Conservative Gompertz upper bound `(1 / r_p) ln(ln(K_post / V_res) / ln(K_post / V_limit))`
on the allowable postoperative delay before initiating adjuvant therapy `(3.4)`. -/
def therapeuticWindowBound (rp Kpost Vres Vlimit : ℝ) : ℝ :=
  (1 / rp) * Real.log (Real.log (Kpost / Vres) / Real.log (Kpost / Vlimit))

lemma therapeuticWindowBound_def (rp Kpost Vres Vlimit : ℝ) :
    therapeuticWindowBound rp Kpost Vres Vlimit =
      (1 / rp) * Real.log (Real.log (Kpost / Vres) / Real.log (Kpost / Vlimit)) :=
  rfl

/-- Right-hand side `r V - κ V^{2/3}` of the postoperative inflammatory phase ODE `(4.1)`,
where `r = r_inflam - δ_immune` is the net effective growth rate. -/
def inflammatoryRhs (r kappa V : ℝ) : ℝ :=
  r * V - kappa * V ^ ((2 : ℝ) / 3)

lemma inflammatoryRhs_def (r kappa : ℝ) :
    inflammatoryRhs r kappa = fun V ↦ r * V - kappa * V ^ ((2 : ℝ) / 3) :=
  rfl

@[simp]
lemma inflammatoryRhs_apply (r kappa V : ℝ) :
    inflammatoryRhs r kappa V = r * V - kappa * V ^ ((2 : ℝ) / 3) :=
  rfl

/-- Cube-root linear ODE solution `W(t) = (V_res^{1/3} - κ / r) e^{r t / 3} + κ / r` used to
integrate the inflammatory phase Bernoulli equation `(4.1)`. -/
def inflammatoryCubeRootSol (r kappa Vres t : ℝ) : ℝ :=
  (Vres ^ ((1 : ℝ) / 3) - kappa / r) * Real.exp (r * t / 3) + kappa / r

lemma inflammatoryCubeRootSol_def (r kappa Vres : ℝ) :
    inflammatoryCubeRootSol r kappa Vres =
      fun t ↦ (Vres ^ ((1 : ℝ) / 3) - kappa / r) * Real.exp (r * t / 3) + kappa / r :=
  rfl

@[simp]
lemma inflammatoryCubeRootSol_apply (r kappa Vres t : ℝ) :
    inflammatoryCubeRootSol r kappa Vres t =
      (Vres ^ ((1 : ℝ) / 3) - kappa / r) * Real.exp (r * t / 3) + kappa / r :=
  rfl

/-- Explicit volume trajectory `V(t) = [(V_res^{1/3} - κ / r) e^{r t / 3} + κ / r]^3`
solving the postoperative inflammatory phase ODE `(4.2)`. -/
def inflammatorySol (r kappa Vres t : ℝ) : ℝ :=
  (inflammatoryCubeRootSol r kappa Vres t) ^ 3

lemma inflammatorySol_def (r kappa Vres : ℝ) :
    inflammatorySol r kappa Vres = fun t ↦ (inflammatoryCubeRootSol r kappa Vres t) ^ 3 :=
  rfl

@[simp]
lemma inflammatorySol_apply (r kappa Vres t : ℝ) :
    inflammatorySol r kappa Vres t = (inflammatoryCubeRootSol r kappa Vres t) ^ 3 :=
  rfl

/-- Right-hand side `G(V) = r_p V (1 - V / K) - γ V^{3/4} + η V^{1/2}` of the postoperative
proliferative phase dynamics `(4.4)`. -/
def proliferativeRhs (rp K gamma eta V : ℝ) : ℝ :=
  rp * V * (1 - V / K) - gamma * V ^ ((3 : ℝ) / 4) + eta * V ^ ((1 : ℝ) / 2)

lemma proliferativeRhs_def (rp K gamma eta : ℝ) :
    proliferativeRhs rp K gamma eta =
      fun V ↦ rp * V * (1 - V / K) - gamma * V ^ ((3 : ℝ) / 4) + eta * V ^ ((1 : ℝ) / 2) :=
  rfl

@[simp]
lemma proliferativeRhs_apply (rp K gamma eta V : ℝ) :
    proliferativeRhs rp K gamma eta V =
      rp * V * (1 - V / K) - gamma * V ^ ((3 : ℝ) / 4) + eta * V ^ ((1 : ℝ) / 2) :=
  rfl

/-- Per-capita proliferative growth rate `f(V) = G(V) / V` for `V > 0`. -/
def proliferativePerCapita (rp K gamma eta V : ℝ) : ℝ :=
  rp * (1 - V / K) - gamma * V ^ (-(1 : ℝ) / 4) + eta * V ^ (-(1 : ℝ) / 2)

lemma proliferativePerCapita_def (rp K gamma eta : ℝ) :
    proliferativePerCapita rp K gamma eta =
      fun V ↦ rp * (1 - V / K) - gamma * V ^ (-(1 : ℝ) / 4) + eta * V ^ (-(1 : ℝ) / 2) :=
  rfl

@[simp]
lemma proliferativePerCapita_apply (rp K gamma eta V : ℝ) :
    proliferativePerCapita rp K gamma eta V =
      rp * (1 - V / K) - gamma * V ^ (-(1 : ℝ) / 4) + eta * V ^ (-(1 : ℝ) / 2) :=
  rfl

/-- Explicit solution `c(t) = β / μ + (c₀ - β / μ) e^{-μ t}` of the first-order IL-6
biomarker kinetics `dc/dt = β - μ c`. -/
def biomarkerSol (beta mu c0 t : ℝ) : ℝ :=
  beta / mu + (c0 - beta / mu) * Real.exp (-mu * t)

lemma biomarkerSol_def (beta mu c0 : ℝ) :
    biomarkerSol beta mu c0 = fun t ↦ beta / mu + (c0 - beta / mu) * Real.exp (-mu * t) :=
  rfl

@[simp]
lemma biomarkerSol_apply (beta mu c0 t : ℝ) :
    biomarkerSol beta mu c0 t = beta / mu + (c0 - beta / mu) * Real.exp (-mu * t) :=
  rfl

/-- Hill biochemical gating factor `c^n / (c^n + θ^n)` in `(4.6)`. -/
def hillSwitch (n : ℕ) (theta c : ℝ) : ℝ :=
  c ^ n / (c ^ n + theta ^ n)

lemma hillSwitch_def (n : ℕ) (theta : ℝ) :
    hillSwitch n theta = fun c ↦ c ^ n / (c ^ n + theta ^ n) :=
  rfl

@[simp]
lemma hillSwitch_apply (n : ℕ) (theta c : ℝ) :
    hillSwitch n theta c = c ^ n / (c ^ n + theta ^ n) :=
  rfl

/-- Temporal logistic smoothing factor `1 / (1 + e^{-k (t - t₀)})` in `(4.6)`. -/
def logisticSwitch (k t0 t : ℝ) : ℝ :=
  1 / (1 + Real.exp (-k * (t - t0)))

lemma logisticSwitch_def (k t0 : ℝ) :
    logisticSwitch k t0 = fun t ↦ 1 / (1 + Real.exp (-k * (t - t0))) :=
  rfl

@[simp]
lemma logisticSwitch_apply (k t0 t : ℝ) :
    logisticSwitch k t0 t = 1 / (1 + Real.exp (-k * (t - t0))) :=
  rfl

/-- Composite biomarker-driven phase-transition switching function `φ(t)` in `(4.6)`. -/
def compositeSwitch (n : ℕ) (theta beta mu c0 k t0 t : ℝ) : ℝ :=
  hillSwitch n theta (biomarkerSol beta mu c0 t) * logisticSwitch k t0 t

lemma compositeSwitch_def (n : ℕ) (theta beta mu c0 k t0 : ℝ) :
    compositeSwitch n theta beta mu c0 k t0 =
      fun t ↦ hillSwitch n theta (biomarkerSol beta mu c0 t) * logisticSwitch k t0 t :=
  rfl

@[simp]
lemma compositeSwitch_apply (n : ℕ) (theta beta mu c0 k t0 t : ℝ) :
    compositeSwitch n theta beta mu c0 k t0 t =
      hillSwitch n theta (biomarkerSol beta mu c0 t) * logisticSwitch k t0 t :=
  rfl

/-- Blended hybrid recovery vector field `(1 - φ(t)) G_inf(V) + φ(t) G_pro(V)` in `(4.5)`. -/
def hybridRecoveryRhs (Ginf Gpro : ℝ → ℝ) (phi : ℝ → ℝ) (t V : ℝ) : ℝ :=
  (1 - phi t) * Ginf V + phi t * Gpro V

lemma hybridRecoveryRhs_def (Ginf Gpro : ℝ → ℝ) (phi : ℝ → ℝ) :
    hybridRecoveryRhs Ginf Gpro phi = fun t V ↦ (1 - phi t) * Ginf V + phi t * Gpro V :=
  rfl

@[simp]
lemma hybridRecoveryRhs_apply (Ginf Gpro : ℝ → ℝ) (phi : ℝ → ℝ) (t V : ℝ) :
    hybridRecoveryRhs Ginf Gpro phi t V = (1 - phi t) * Ginf V + phi t * Gpro V :=
  rfl

/-- Periodic circadian radiosensitivity function `Ψ(t) = α + β sin(2π t / τ)` from Section 4.4. -/
def periodicRadiosensitivity (alpha beta tau t : ℝ) : ℝ :=
  alpha + beta * Real.sin (2 * Real.pi * t / tau)

lemma periodicRadiosensitivity_def (alpha beta tau : ℝ) :
    periodicRadiosensitivity alpha beta tau =
      fun t ↦ alpha + beta * Real.sin (2 * Real.pi * t / tau) :=
  rfl

@[simp]
lemma periodicRadiosensitivity_apply (alpha beta tau t : ℝ) :
    periodicRadiosensitivity alpha beta tau t =
      alpha + beta * Real.sin (2 * Real.pi * t / tau) :=
  rfl

/-- Tumor-volume component `r V ln(K / V) - δ E V / (m + V)` of the coupled tumor-immune ODE
system `(4.8)`. -/
def immunoTumorRhs (r K delta m V E : ℝ) : ℝ :=
  r * V * Real.log (K / V) - delta * E * V / (m + V)

lemma immunoTumorRhs_def (r K delta m : ℝ) :
    immunoTumorRhs r K delta m =
      fun V E ↦ r * V * Real.log (K / V) - delta * E * V / (m + V) :=
  rfl

@[simp]
lemma immunoTumorRhs_apply (r K delta m V E : ℝ) :
    immunoTumorRhs r K delta m V E = r * V * Real.log (K / V) - delta * E * V / (m + V) :=
  rfl

/-- Effector immune-cell component `s + ρ E V^2 / (η^2 + V^2) - μ E` of the coupled tumor-immune
ODE system `(4.8)`. -/
def immunoEffectorRhs (s rho eta mu V E : ℝ) : ℝ :=
  s + rho * E * V ^ 2 / (eta ^ 2 + V ^ 2) - mu * E

lemma immunoEffectorRhs_def (s rho eta mu : ℝ) :
    immunoEffectorRhs s rho eta mu =
      fun V E ↦ s + rho * E * V ^ 2 / (eta ^ 2 + V ^ 2) - mu * E :=
  rfl

@[simp]
lemma immunoEffectorRhs_apply (s rho eta mu V E : ℝ) :
    immunoEffectorRhs s rho eta mu V E = s + rho * E * V ^ 2 / (eta ^ 2 + V ^ 2) - mu * E :=
  rfl

/-- Equilibrium effector immune cell density `E* = s (η^2 + V*^2) / (μ (η^2 + V*^2) - ρ V*^2)`
in Theorem 4.5. -/
def immunoEquilibriumEffector (s rho eta mu Vstar : ℝ) : ℝ :=
  s * (eta ^ 2 + Vstar ^ 2) / (mu * (eta ^ 2 + Vstar ^ 2) - rho * Vstar ^ 2)

lemma immunoEquilibriumEffector_def (s rho eta mu Vstar : ℝ) :
    immunoEquilibriumEffector s rho eta mu Vstar =
      s * (eta ^ 2 + Vstar ^ 2) / (mu * (eta ^ 2 + Vstar ^ 2) - rho * Vstar ^ 2) :=
  rfl

/-- `2 × 2` Jacobian matrix `J` of the coupled tumor-immune system `(4.8)` evaluated at
`(V*, E*)`. -/
def immunoJacobian (r K delta m rho eta mu Vstar Estar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => r * Real.log (K / Vstar) - r - delta * Estar * m / (m + Vstar) ^ 2
    | 0, 1 => -delta * Vstar / (m + Vstar)
    | 1, 0 => 2 * rho * eta ^ 2 * Estar * Vstar / (eta ^ 2 + Vstar ^ 2) ^ 2
    | 1, 1 => rho * Vstar ^ 2 / (eta ^ 2 + Vstar ^ 2) - mu

@[simp]
lemma immunoJacobian_zero_zero (r K delta m rho eta mu Vstar Estar : ℝ) :
    immunoJacobian r K delta m rho eta mu Vstar Estar 0 0 =
      r * Real.log (K / Vstar) - r - delta * Estar * m / (m + Vstar) ^ 2 :=
  rfl

@[simp]
lemma immunoJacobian_zero_one (r K delta m rho eta mu Vstar Estar : ℝ) :
    immunoJacobian r K delta m rho eta mu Vstar Estar 0 1 =
      -delta * Vstar / (m + Vstar) :=
  rfl

@[simp]
lemma immunoJacobian_one_zero (r K delta m rho eta mu Vstar Estar : ℝ) :
    immunoJacobian r K delta m rho eta mu Vstar Estar 1 0 =
      2 * rho * eta ^ 2 * Estar * Vstar / (eta ^ 2 + Vstar ^ 2) ^ 2 :=
  rfl

@[simp]
lemma immunoJacobian_one_one (r K delta m rho eta mu Vstar Estar : ℝ) :
    immunoJacobian r K delta m rho eta mu Vstar Estar 1 1 =
      rho * Vstar ^ 2 / (eta ^ 2 + Vstar ^ 2) - mu :=
  rfl

/-! ### Factorization & Derivative Helpers -/

lemma gompertzNecrosisRhs_eq_rpow_mul_reduced (r K lam : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    gompertzNecrosisRhs r K lam V = V ^ ((2 : ℝ) / 3) * gompertzReducedRhs r K lam V := by
  simp only [gompertzNecrosisRhs_apply, gompertzReducedRhs_apply]
  have hpow : V ^ ((2 : ℝ) / 3) * V ^ ((1 : ℝ) / 3) = V := by
    rw [← Real.rpow_add_of_nonneg hV (by norm_num) (by norm_num)]
    norm_num
  calc
    r * V * Real.log (K / V) - lam * V ^ ((2 : ℝ) / 3)
        = r * (V ^ ((2 : ℝ) / 3) * V ^ ((1 : ℝ) / 3)) * Real.log (K / V) -
            V ^ ((2 : ℝ) / 3) * lam := by rw [hpow]; ring
    _ = V ^ ((2 : ℝ) / 3) * (r * V ^ ((1 : ℝ) / 3) * Real.log (K / V) - lam) := by ring

lemma hasDerivAt_gompertzNecrosisRhs {r K lam V : ℝ} (hK : 0 < K) (hV : 0 < V) :
    HasDerivAt (gompertzNecrosisRhs r K lam)
      (r * Real.log (K / V) - r - ((2 : ℝ) / 3) * lam * V ^ (-(1 : ℝ) / 3)) V := by
  have hlog : HasDerivAt (fun x ↦ Real.log (K / x)) (-V⁻¹) V := by
    have hdiv : HasDerivAt (fun x ↦ K / x) (K * (-V ^ 2)⁻¹) V := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id V).inv hV.ne').const_mul K
    convert hdiv.log (div_ne_zero hK.ne' hV.ne') using 1
    field_simp [hK.ne', hV.ne']
  have h1 : HasDerivAt (fun x ↦ r * x * Real.log (K / x))
      (r * 1 * Real.log (K / V) + r * V * (-V⁻¹)) V :=
    ((hasDerivAt_id V).const_mul r).mul hlog
  have h2 : HasDerivAt (fun x ↦ lam * x ^ ((2 : ℝ) / 3))
      (lam * (((2 : ℝ) / 3) * V ^ (((2 : ℝ) / 3) - 1))) V :=
    (Real.hasDerivAt_rpow_const (Or.inl hV.ne')).const_mul lam
  convert h1.sub h2 using 1
  · ext x
    simp [gompertzNecrosisRhs_apply]
  · have hsub : ((2 : ℝ) / 3) - 1 = -(1 : ℝ) / 3 := by norm_num
    rw [hsub]
    field_simp [hV.ne']
    ring

lemma hasDerivAt_gompertzReducedRhs {r K lam V : ℝ} (hK : 0 < K) (hV : 0 < V) :
    HasDerivAt (gompertzReducedRhs r K lam)
      (((1 : ℝ) / 3) * r * V ^ (-(2 : ℝ) / 3) * (Real.log (K / V) - 3)) V := by
  have hlog : HasDerivAt (fun x ↦ Real.log (K / x)) (-V⁻¹) V := by
    have hdiv : HasDerivAt (fun x ↦ K / x) (K * (-V ^ 2)⁻¹) V := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id V).inv hV.ne').const_mul K
    convert hdiv.log (div_ne_zero hK.ne' hV.ne') using 1
    field_simp [hK.ne', hV.ne']
  have hp : HasDerivAt (fun x ↦ r * x ^ ((1 : ℝ) / 3))
      (r * (((1 : ℝ) / 3) * V ^ (((1 : ℝ) / 3) - 1))) V :=
    (Real.hasDerivAt_rpow_const (Or.inl hV.ne')).const_mul r
  convert (hp.mul hlog).sub_const lam using 1
  · ext x
    simp [gompertzReducedRhs_apply]
  · have hsub : ((1 : ℝ) / 3) - 1 = -(2 : ℝ) / 3 := by norm_num
    have hsplit : V ^ ((1 : ℝ) / 3) * V⁻¹ = V ^ (-(2 : ℝ) / 3) := by
      rw [← Real.rpow_neg_one V, ← Real.rpow_add hV]
      norm_num
    rw [hsub]
    calc
      ((1 : ℝ) / 3) * r * V ^ (-(2 : ℝ) / 3) * (Real.log (K / V) - 3)
          = (1 / 3) * r * V ^ (-(2 : ℝ) / 3) * Real.log (K / V) -
              r * V ^ (-(2 : ℝ) / 3) := by ring
      _ = (1 / 3) * r * V ^ (-(2 : ℝ) / 3) * Real.log (K / V) -
            r * (V ^ ((1 : ℝ) / 3) * V⁻¹) := by rw [hsplit]
      _ = r * ((1 / 3) * V ^ (-(2 : ℝ) / 3)) * Real.log (K / V) +
            r * V ^ ((1 : ℝ) / 3) * -V⁻¹ := by ring

lemma proliferativeRhs_eq_mul_perCapita (rp K gamma eta : ℝ) {V : ℝ} (hV : 0 < V) :
    proliferativeRhs rp K gamma eta V = V * proliferativePerCapita rp K gamma eta V := by
  simp only [proliferativeRhs_apply, proliferativePerCapita_apply]
  have h34 : V * V ^ (-(1 : ℝ) / 4) = V ^ ((3 : ℝ) / 4) := by
    calc
      V * V ^ (-(1 : ℝ) / 4) = V ^ (1 : ℝ) * V ^ (-(1 : ℝ) / 4) := by rw [Real.rpow_one]
      _ = V ^ ((1 : ℝ) + -(1 : ℝ) / 4) := (Real.rpow_add hV _ _).symm
      _ = V ^ ((3 : ℝ) / 4) := by norm_num
  have h12 : V * V ^ (-(1 : ℝ) / 2) = V ^ ((1 : ℝ) / 2) := by
    calc
      V * V ^ (-(1 : ℝ) / 2) = V ^ (1 : ℝ) * V ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
      _ = V ^ ((1 : ℝ) + -(1 : ℝ) / 2) := (Real.rpow_add hV _ _).symm
      _ = V ^ ((1 : ℝ) / 2) := by norm_num
  calc
    rp * V * (1 - V / K) - gamma * V ^ ((3 : ℝ) / 4) + eta * V ^ ((1 : ℝ) / 2)
        = rp * V * (1 - V / K) - gamma * (V * V ^ (-(1 : ℝ) / 4)) +
            eta * (V * V ^ (-(1 : ℝ) / 2)) := by rw [h34, h12]
    _ = V * (rp * (1 - V / K) - gamma * V ^ (-(1 : ℝ) / 4) + eta * V ^ (-(1 : ℝ) / 2)) := by
          ring

lemma hasDerivAt_proliferativePerCapita {rp K gamma eta V : ℝ} (hV : 0 < V) :
    HasDerivAt (proliferativePerCapita rp K gamma eta)
      (-rp / K + ((1 : ℝ) / 4) * gamma * V ^ (-(5 : ℝ) / 4) -
        ((1 : ℝ) / 2) * eta * V ^ (-(3 : ℝ) / 2)) V := by
  have h1 : HasDerivAt (fun x ↦ rp * (1 - x / K)) (-rp / K) V := by
    have hsub : HasDerivAt (fun x ↦ 1 - x / K) (0 - 1 / K) V :=
      (hasDerivAt_const V (1 : ℝ)).sub ((hasDerivAt_id V).div_const K)
    convert hsub.const_mul rp using 1
    ring
  have h2 : HasDerivAt (fun x ↦ gamma * x ^ (-(1 : ℝ) / 4))
      (gamma * ((-(1 : ℝ) / 4) * V ^ ((-(1 : ℝ) / 4) - 1))) V :=
    (Real.hasDerivAt_rpow_const (Or.inl hV.ne')).const_mul gamma
  have h3 : HasDerivAt (fun x ↦ eta * x ^ (-(1 : ℝ) / 2))
      (eta * ((-(1 : ℝ) / 2) * V ^ ((-(1 : ℝ) / 2) - 1))) V :=
    (Real.hasDerivAt_rpow_const (Or.inl hV.ne')).const_mul eta
  convert (h1.sub h2).add h3 using 1
  · ext x
    simp [proliferativePerCapita_apply]
  · have hs1 : (-(1 : ℝ) / 4) - 1 = -(5 : ℝ) / 4 := by norm_num
    have hs2 : (-(1 : ℝ) / 2) - 1 = -(3 : ℝ) / 2 := by norm_num
    rw [hs1, hs2]
    ring

lemma hasDerivAt_proliferativeRhs {rp K gamma eta V : ℝ} (hV : 0 < V) :
    HasDerivAt (proliferativeRhs rp K gamma eta)
      (proliferativePerCapita rp K gamma eta V +
        V * (-rp / K + ((1 : ℝ) / 4) * gamma * V ^ (-(5 : ℝ) / 4) -
          ((1 : ℝ) / 2) * eta * V ^ (-(3 : ℝ) / 2))) V := by
  have hmul : HasDerivAt (fun x ↦ x * proliferativePerCapita rp K gamma eta x)
      (1 * proliferativePerCapita rp K gamma eta V +
        V * (-rp / K + ((1 : ℝ) / 4) * gamma * V ^ (-(5 : ℝ) / 4) -
          ((1 : ℝ) / 2) * eta * V ^ (-(3 : ℝ) / 2))) V :=
    (hasDerivAt_id V).mul (hasDerivAt_proliferativePerCapita hV)
  have hev : proliferativeRhs rp K gamma eta =ᶠ[nhds V]
      fun x ↦ x * proliferativePerCapita rp K gamma eta x := by
    filter_upwards [eventually_gt_nhds hV] with x hx
    exact proliferativeRhs_eq_mul_perCapita rp K gamma eta hx
  convert hmul.congr_of_eventuallyEq hev using 1
  ring

lemma hasDerivAt_biomarkerSol (beta mu c0 t : ℝ) :
    HasDerivAt (biomarkerSol beta mu c0) (-mu * (c0 - beta / mu) * Real.exp (-mu * t)) t := by
  have hlin : HasDerivAt (fun s ↦ -mu * s) (-mu * 1) t := (hasDerivAt_id t).const_mul (-mu)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-mu * s)) (Real.exp (-mu * t) * (-mu * 1)) t :=
    hlin.exp
  convert (hasDerivAt_const t (beta / mu)).add (hexp.const_mul (c0 - beta / mu)) using 1
  · ext s
    simp [biomarkerSol_apply]
  · ring

lemma hasDerivAt_logisticSwitch (k t0 t : ℝ) :
    HasDerivAt (logisticSwitch k t0)
      (k * Real.exp (-k * (t - t0)) / (1 + Real.exp (-k * (t - t0))) ^ 2) t := by
  have hlin : HasDerivAt (fun s ↦ -k * (s - t0)) (-k * 1) t :=
    ((hasDerivAt_id t).sub_const t0).const_mul (-k)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-k * (s - t0)))
      (Real.exp (-k * (t - t0)) * (-k * 1)) t := hlin.exp
  have hden : HasDerivAt (fun s ↦ 1 + Real.exp (-k * (s - t0)))
      (0 + Real.exp (-k * (t - t0)) * (-k * 1)) t :=
    (hasDerivAt_const t (1 : ℝ)).add hexp
  have hpos : 1 + Real.exp (-k * (t - t0)) ≠ 0 := by positivity
  convert hden.inv hpos using 1
  · ext s
    simp [logisticSwitch_apply]
  · field_simp [hpos]
    ring

end Papers.arxiv_2512_21620
