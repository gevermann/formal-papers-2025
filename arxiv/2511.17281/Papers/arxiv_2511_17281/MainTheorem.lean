module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Kac-Stroock
   type approximations for the Brownian motion", arXiv:2511.17281,
   https://arxiv.org/abs/2511.17281. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2511_17281.BrokenLineApproximation
public import Papers.arxiv_2511_17281.ProcessDefinitions

import PaperLib.Probability.FunctionalLimit.PathSlutsky
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Papers.arxiv_2511_17281.RemainderBounds
import TauCeti.Probability.Independence.InfinitePi

/-!
# Main Theorem: Weak Convergence of Kac-Stroock Renewal Processes to Brownian Motion

Formalizes Theorem 2.1 (`\label{main theorem}`, `main.tex`
lines 111–227): for an i.i.d. sequence $\{U_k : k \in \mathbb{N}\}$ of nonnegative inter-arrival
times with $\mathbb{P}(U_1 = 0) < 1$, $\mathbb{E}[U_1^p] < \infty$ for some $p > 2$,
$\mathrm{Var}(U_1) > 0$, and normalizing constant $C \in \mathbb{R}$ satisfying
$C^2 = \mathbb{E}[U_1] / \mathrm{Var}(U_1)$, the Kac-Stroock renewal processes
$$X_n(t) = C\sqrt{n} \int_0^t (-1)^{L(nu)}\,du, \qquad t \in [0, 1],$$
converge weakly in $\mathcal{C}([0, 1])$ (equipped with the uniform norm topology) to standard
Wiener measure as $n \to \infty$.

## Main declarations

* `Papers.«arxiv-2511.17281».tendsto_kacStroockProcess_stdWienerMeasure`: Theorem 2.1
  (`\label{main theorem}`) stated in `MeasureTheory.ProbabilityMeasure C(unitInterval, ℝ)`.
* `Papers.«arxiv-2511.17281».tendstoInDistribution_kacStroockProcess`: `TendstoInDistribution`
  version of Theorem 2.1 into the canonical glued Brownian motion on `C(unitInterval, ℝ)`.
* `Papers.«arxiv-2511.17281».tendsto_kacStroockProcess_of_one_lt_mean`: specialization of
  Theorem 2.1 to $\mu = \mathbb{E}[U_1] > 1$ (`main.tex` lines 148–227).
* `Papers.«arxiv-2511.17281».tendsto_kacStroockProcess_via_scaling`: the scaling reduction
  $\tilde{U}_k = U_k / (\rho \mu)$ ($\rho \in (0, 1)$) deducing the general $\mu > 0$ case from
  the $\mu > 1$ case (`main.tex` lines 134–146).
* `Papers.«arxiv-2511.17281».exists_kacStroock_renewal_witness`: non-vacuity witness verifying
  all hypotheses simultaneously on an i.i.d. $\{1, 3\}$-valued renewal process.

## Source correspondence

Corresponds to Section 2 of `arXiv:2511.17281` (`main.tex`):
* Theorem 2.1 (`\label{main theorem}`, lines 111–117):
  `tendsto_kacStroockProcess_stdWienerMeasure`, `tendstoInDistribution_kacStroockProcess`.
* Scaling argument (lines 134–146): `tendsto_kacStroockProcess_via_scaling`.
* Main proof for $\mu > 1$ and path-space Slutsky combination (lines 148–227):
  `tendsto_kacStroockProcess_of_one_lt_mean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2511_17281

/-! ### 1. Theorem 2.1 (`\label{main theorem}`) on `C(unitInterval, ℝ)` -/

section MainResult

variable {Ω : Type*}

/-- **Theorem 2.1 (`\label{main theorem}`, `arXiv:2511.17281`)**: let $\{U_k\}$ be i.i.d.
nonnegative inter-arrival times with $\mathbb{P}(U_0 = 0) < 1$, $\mathbb{E}[U_0^p] < \infty$ for
some $p > 2$, $\mathrm{Var}(U_0) > 0$, $\mu = \mathbb{E}[U_0] > 0$, and
$C^2 = \mathbb{E}[U_0] / \mathrm{Var}(U_0)$. Then the laws of the Kac-Stroock renewal processes
$$X_n(t) = C\sqrt{n} \int_0^t (-1)^{L(nu)}\,du, \qquad t \in [0, 1],$$
converge weakly in `C(unitInterval, ℝ)` (with the uniform topology) to `stdWienerMeasure`. -/
theorem tendsto_kacStroockProcess_stdWienerMeasure
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P)
    (hv : 0 < Var[fun ω ↦ (T 0 ω : ℝ); P])
    (hμ : 0 < P[fun ω ↦ (T 0 ω : ℝ)])
    {C : ℝ} (hC : C ^ 2 = P[fun ω ↦ (T 0 ω : ℝ)] / Var[fun ω ↦ (T 0 ω : ℝ); P]) :
    Tendsto (fun n ↦ (P.map (kacStroockProcess T C n)).toProbabilityMeasure) atTop
      (𝓝 stdWienerMeasure) := by
  let μ : ℝ := P[fun ω ↦ (T 0 ω : ℝ)]
  have hT_meas : ∀ k, AEMeasurable (T k) P := fun k ↦ (hid k).aemeasurable_fst
  let W : ℕ → Ω → C(unitInterval, ℝ) := fun n ω ↦ evenDiffBrokenLine T C μ n ω
  let R : ℕ → Ω → C(unitInterval, ℝ) := fun n ω ↦
    kacStroockProcess T C n ω - evenDiffBrokenLine T C μ n ω
  have hW_meas : ∀ n, AEMeasurable (W n) P := fun n ↦
    aemeasurable_evenDiffBrokenLine hT_meas C μ n
  have hW_lim : Tendsto (fun n ↦ (P.map (W n)).toProbabilityMeasure) atTop
      (𝓝 stdWienerMeasure) :=
    tendsto_evenDiffBrokenLine_stdWienerMeasure hindep hid hp hLp hv hμ hC
  have hR_meas : ∀ n, AEMeasurable (R n) P := fun n ↦
    (aemeasurable_kacStroockProcess hT_meas C n).sub (hW_meas n)
  have hR_lim : ∀ ε > 0, Tendsto (fun n ↦ P {ω | ε ≤ ‖R n ω‖}) atTop (𝓝 0) := fun _ hε ↦
    tendstoInMeasure_norm_kacStroockProcess_sub_evenDiffBrokenLine hindep hid hzero hp hLp hv hμ
      hC hε
  have hslutsky := ProbabilityMeasure.tendsto_add_of_tendsto_measure_norm_ge
    hW_meas hW_lim hR_meas hR_lim
  refine hslutsky.congr fun n ↦
    congrArg (fun f ↦ (P.map f).toProbabilityMeasure) (funext fun ω ↦ ?_)
  exact add_sub_cancel (W n ω) (kacStroockProcess T C n ω)

/-- **`TendstoInDistribution` formulation of Theorem 2.1 (`\label{main theorem}`)**:
`kacStroockProcess T C n` converges in distribution on `C(unitInterval, ℝ)` to the canonical
glued standard Brownian motion
`unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess` under
`stdWienerInfinitePi`. -/
theorem tendstoInDistribution_kacStroockProcess
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P)
    (hv : 0 < Var[fun ω ↦ (T 0 ω : ℝ); P])
    (hμ : 0 < P[fun ω ↦ (T 0 ω : ℝ)])
    {C : ℝ} (hC : C ^ 2 = P[fun ω ↦ (T 0 ω : ℝ)] / Var[fun ω ↦ (T 0 ω : ℝ); P]) :
    TendstoInDistribution (kacStroockProcess T C) atTop
      (unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess)
      (fun _ ↦ P) stdWienerInfinitePi := by
  have hT_meas : ∀ k, AEMeasurable (T k) P := fun k ↦ (hid k).aemeasurable_fst
  refine ⟨fun n ↦ aemeasurable_kacStroockProcess hT_meas C n,
    (measurable_unitIntervalRestrict continuous_gluedWienerProcess
      measurable_gluedWienerProcess).aemeasurable, ?_⟩
  have hlaw : (⟨stdWienerInfinitePi.map
      (unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess),
      inferInstance⟩ : ProbabilityMeasure C(unitInterval, ℝ)) = stdWienerMeasure :=
    ProbabilityMeasure.toMeasure_injective
      (hasLaw_unitIntervalRestrict_stdWienerMeasure
        isPreBrownianReal_gluedWienerProcess continuous_gluedWienerProcess).map_eq
  rw [hlaw]
  exact tendsto_kacStroockProcess_stdWienerMeasure hindep hid hzero hp hLp hv hμ hC

/-- **Theorem 2.1 (`\label{main theorem}`) in the regime $\mu = \mathbb{E}[U_0] > 1$**
(`main.tex` lines 148–227). -/
theorem tendsto_kacStroockProcess_of_one_lt_mean
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P)
    (hv : 0 < Var[fun ω ↦ (T 0 ω : ℝ); P])
    (hμ : 1 < P[fun ω ↦ (T 0 ω : ℝ)])
    {C : ℝ} (hC : C ^ 2 = P[fun ω ↦ (T 0 ω : ℝ)] / Var[fun ω ↦ (T 0 ω : ℝ); P]) :
    Tendsto (fun n ↦ (P.map (kacStroockProcess T C n)).toProbabilityMeasure) atTop
      (𝓝 stdWienerMeasure) :=
  tendsto_kacStroockProcess_stdWienerMeasure hindep hid hzero hp hLp hv (zero_lt_one.trans hμ) hC

/-! ### 2. Scaling reduction $\tilde{U}_k = U_k / (\rho \mu)$ (`main.tex` lines 134–146) -/

/-- **Scaling reduction (`main.tex` lines 134–146)**: given the convergence result for renewal
processes with mean strictly greater than $1$, rescaling $\tilde{U}_k = U_k / (\rho \mu)$ for any
$\rho \in (0, 1)$ gives mean $1 / \rho > 1$ and transfers the Wiener limit to any $\mu > 0$. -/
theorem tendsto_kacStroockProcess_via_scaling
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ}
    (h_one_lt : ∀ {T' : ℕ → Ω → ℝ≥0}, iIndepFun T' P →
      (∀ k, IdentDistrib (T' k) (T' 0) P P) →
      P {ω | T' 0 ω = 0} < 1 →
      Integrable (fun ω ↦ (T' 0 ω : ℝ) ^ p) P →
      0 < Var[fun ω ↦ (T' 0 ω : ℝ); P] →
      1 < P[fun ω ↦ (T' 0 ω : ℝ)] →
      ∀ {C' : ℝ}, C' ^ 2 = P[fun ω ↦ (T' 0 ω : ℝ)] / Var[fun ω ↦ (T' 0 ω : ℝ); P] →
      Tendsto (fun n ↦ (P.map (kacStroockProcess T' C' n)).toProbabilityMeasure) atTop
        (𝓝 stdWienerMeasure))
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P)
    (hv : 0 < Var[fun ω ↦ (T 0 ω : ℝ); P])
    (hμ : 0 < P[fun ω ↦ (T 0 ω : ℝ)])
    {C : ℝ} (hC : C ^ 2 = P[fun ω ↦ (T 0 ω : ℝ)] / Var[fun ω ↦ (T 0 ω : ℝ); P])
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (P.map (fun ω ↦
        ({ toFun := fun s : unitInterval ↦
            (√(ρ * P[fun ω' ↦ (T 0 ω' : ℝ)]))⁻¹ *
              kacStroockEval T C n ω ((ρ * P[fun ω' ↦ (T 0 ω' : ℝ)]) * (s : ℝ))
           continuous_toFun := continuous_const.mul ((continuous_kacStroockEval T C n ω).comp
            (continuous_const.mul continuous_subtype_val)) } :
          C(unitInterval, ℝ)))).toProbabilityMeasure)
      atTop (𝓝 stdWienerMeasure) := by
  let μ : ℝ := P[fun ω ↦ (T 0 ω : ℝ)]
  let a : ℝ := ρ * μ
  have ha : 0 < a := mul_pos hρ.1 hμ
  let aNN : ℝ≥0 := Real.toNNReal a
  have haNN : 0 < aNN := Real.toNNReal_pos.mpr ha
  have ha_coe : (aNN : ℝ) = a := Real.coe_toNNReal a ha.le
  let T_tilde : ℕ → Ω → ℝ≥0 := fun k ω ↦ T k ω / aNN
  let C_tilde : ℝ := √a * C
  have h_tilde_indep : iIndepFun T_tilde P :=
    hindep.comp (fun _ x ↦ x / aNN) fun _ ↦ measurable_id.div_const aNN
  have h_tilde_id : ∀ k, IdentDistrib (T_tilde k) (T_tilde 0) P P := fun k ↦
    (hid k).comp (measurable_id.div_const aNN)
  have h_tilde_zero : P {ω | T_tilde 0 ω = 0} < 1 := by
    have hset : {ω | T_tilde 0 ω = 0} = {ω | T 0 ω = 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, T_tilde, div_eq_zero_iff, haNN.ne', or_false]
    rwa [hset]
  have h_tilde_Lp : Integrable (fun ω ↦ (T_tilde 0 ω : ℝ) ^ p) P := by
    have hfn : (fun ω ↦ (T_tilde 0 ω : ℝ) ^ p) =
        fun ω ↦ a⁻¹ ^ p * (T 0 ω : ℝ) ^ p := by
      ext ω
      have hdiv : ((T_tilde 0 ω : ℝ)) = a⁻¹ * (T 0 ω : ℝ) := by
        calc ((T_tilde 0 ω : ℝ)) = (T 0 ω : ℝ) / (aNN : ℝ) := NNReal.coe_div (T 0 ω) aNN
          _ = a⁻¹ * (T 0 ω : ℝ) := by rw [ha_coe, div_eq_inv_mul]
      rw [hdiv]
      exact Real.mul_rpow (inv_nonneg.mpr ha.le) (T 0 ω).coe_nonneg
    rw [hfn]
    exact hLp.const_mul (a⁻¹ ^ p)
  have h_tilde_mean : P[fun ω ↦ (T_tilde 0 ω : ℝ)] = ρ⁻¹ := by
    change ∫ ω, (T_tilde 0 ω : ℝ) ∂P = ρ⁻¹
    have hfn : (fun ω ↦ (T_tilde 0 ω : ℝ)) = fun ω ↦ a⁻¹ * (T 0 ω : ℝ) := by
      ext ω
      calc ((T_tilde 0 ω : ℝ)) = (T 0 ω : ℝ) / (aNN : ℝ) := NNReal.coe_div (T 0 ω) aNN
        _ = a⁻¹ * (T 0 ω : ℝ) := by rw [ha_coe, div_eq_inv_mul]
    rw [hfn, integral_const_mul]
    change a⁻¹ * μ = ρ⁻¹
    dsimp only [a]
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hμ.ne', mul_one]
  have h_tilde_one_lt : 1 < P[fun ω ↦ (T_tilde 0 ω : ℝ)] := by
    rw [h_tilde_mean]
    exact (one_lt_inv₀ hρ.1).mpr hρ.2
  have h_tilde_var : Var[fun ω ↦ (T_tilde 0 ω : ℝ); P] =
      a⁻¹ ^ 2 * Var[fun ω ↦ (T 0 ω : ℝ); P] := by
    have hfn : (fun ω ↦ (T_tilde 0 ω : ℝ)) = fun ω ↦ a⁻¹ * (T 0 ω : ℝ) := by
      ext ω
      calc ((T_tilde 0 ω : ℝ)) = (T 0 ω : ℝ) / (aNN : ℝ) := NNReal.coe_div (T 0 ω) aNN
        _ = a⁻¹ * (T 0 ω : ℝ) := by rw [ha_coe, div_eq_inv_mul]
    rw [hfn, variance_const_mul]
  have h_tilde_hv : 0 < Var[fun ω ↦ (T_tilde 0 ω : ℝ); P] := by
    rw [h_tilde_var]
    exact mul_pos (sq_pos_of_pos (inv_pos.mpr ha)) hv
  have h_tilde_C : C_tilde ^ 2 =
      P[fun ω ↦ (T_tilde 0 ω : ℝ)] / Var[fun ω ↦ (T_tilde 0 ω : ℝ); P] := by
    rw [h_tilde_mean, h_tilde_var]
    dsimp only [C_tilde]
    rw [mul_pow, Real.sq_sqrt ha.le, hC]
    change a * (μ / Var[fun ω ↦ (T 0 ω : ℝ); P]) =
      ρ⁻¹ / (a⁻¹ ^ 2 * Var[fun ω ↦ (T 0 ω : ℝ); P])
    dsimp only [a]
    field_simp [hρ.1.ne', hμ.ne', hv.ne']
  have hlim_tilde := h_one_lt h_tilde_indep h_tilde_id h_tilde_zero h_tilde_Lp h_tilde_hv
    h_tilde_one_lt h_tilde_C
  refine hlim_tilde.congr fun n ↦
    congrArg (fun f ↦ (P.map f).toProbabilityMeasure) (funext fun ω ↦ ?_)
  ext s
  simp only [kacStroockProcess_apply, ContinuousMap.coe_mk, T_tilde, C_tilde, aNN]
  have hsc := kacStroockEval_scale (T := T) (C := C) ha n ω
    (mul_nonneg ha.le (unitInterval.nonneg s))
  rw [mul_div_cancel_left₀ _ ha.ne'] at hsc
  rw [hsc, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr ha).ne', one_mul]

/-- **Full-interval transfer for `1 ≤ ρ * μ`** (`main.tex` line 144): when `1 ≤ a = ρ * μ`,
evaluating the rescaled process at `t / a ∈ [0, 1]` yields weak convergence of
`kacStroockProcess T C n` on `[0, 1]`. -/
theorem tendsto_kacStroockProcess_of_one_le_mul_scaling
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ}
    (h_one_lt : ∀ {T' : ℕ → Ω → ℝ≥0}, iIndepFun T' P →
      (∀ k, IdentDistrib (T' k) (T' 0) P P) →
      P {ω | T' 0 ω = 0} < 1 →
      Integrable (fun ω ↦ (T' 0 ω : ℝ) ^ p) P →
      0 < Var[fun ω ↦ (T' 0 ω : ℝ); P] →
      1 < P[fun ω ↦ (T' 0 ω : ℝ)] →
      ∀ {C' : ℝ}, C' ^ 2 = P[fun ω ↦ (T' 0 ω : ℝ)] / Var[fun ω ↦ (T' 0 ω : ℝ); P] →
      Tendsto (fun n ↦ (P.map (kacStroockProcess T' C' n)).toProbabilityMeasure) atTop
        (𝓝 stdWienerMeasure))
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P)
    (hv : 0 < Var[fun ω ↦ (T 0 ω : ℝ); P])
    (hμ : 0 < P[fun ω ↦ (T 0 ω : ℝ)])
    {C : ℝ} (hC : C ^ 2 = P[fun ω ↦ (T 0 ω : ℝ)] / Var[fun ω ↦ (T 0 ω : ℝ); P])
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_ge1 : 1 ≤ ρ * P[fun ω ↦ (T 0 ω : ℝ)]) :
    Tendsto (fun n ↦ (P.map (kacStroockProcess T C n)).toProbabilityMeasure) atTop
      (𝓝 stdWienerMeasure) := by
  let μ : ℝ := P[fun ω ↦ (T 0 ω : ℝ)]
  let a : ℝ := ρ * μ
  have ha : 0 < a := mul_pos hρ.1 hμ
  have ha_ge1' : 1 ≤ a := ha_ge1
  have h_rescaled := tendsto_kacStroockProcess_via_scaling h_one_lt hindep hid hzero hLp hv hμ
    hC hρ
  let X_resc : ℕ → Ω → C(unitInterval, ℝ) := fun n ω ↦
    { toFun := fun s : unitInterval ↦ (√a)⁻¹ * kacStroockEval T C n ω (a * (s : ℝ))
      continuous_toFun := continuous_const.mul ((continuous_kacStroockEval T C n ω).comp
        (continuous_const.mul continuous_subtype_val)) }
  have hX_eq : ∀ n ω, X_resc n ω =
      kacStroockProcess (fun k ω' ↦ T k ω' / Real.toNNReal a) (√a * C) n ω := by
    intro n ω
    ext s
    simp only [X_resc, kacStroockProcess_apply, ContinuousMap.coe_mk]
    have hsc := kacStroockEval_scale (T := T) (C := C) ha n ω
      (mul_nonneg ha.le (unitInterval.nonneg s))
    rw [mul_div_cancel_left₀ _ ha.ne'] at hsc
    rw [hsc, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr ha).ne', one_mul]
  have hX_meas : ∀ n, AEMeasurable (X_resc n) P := fun n ↦ by
    have hfun : X_resc n =
        kacStroockProcess (fun k ω' ↦ T k ω' / Real.toNNReal a) (√a * C) n :=
      funext (hX_eq n)
    rw [hfun]
    exact aemeasurable_kacStroockProcess
      (fun k ↦ ((hid k).comp (measurable_id.div_const (Real.toNNReal a))).aemeasurable_fst)
      (√a * C) n
  let τ : C(unitInterval, unitInterval) :=
    { toFun := fun t ↦ ⟨(t : ℝ) / a, div_nonneg (unitInterval.nonneg t) ha.le,
        (div_le_one ha).mpr ((unitInterval.le_one t).trans ha_ge1')⟩
      continuous_toFun :=
        Continuous.subtype_mk (continuous_subtype_val.div_const a) _ }
  let Φ : C(unitInterval, ℝ) → C(unitInterval, ℝ) := fun γ ↦ (√a) • γ.comp τ
  have hΦ_cont : Continuous Φ :=
    (continuous_const_smul (√a)).comp (ContinuousMap.continuous_precomp τ)
  have htid : TendstoInDistribution X_resc atTop id
      (fun _ ↦ P) (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
    refine ⟨hX_meas, aemeasurable_id, ?_⟩
    have hlaw : (⟨(stdWienerMeasure : Measure C(unitInterval, ℝ)).map id,
        inferInstance⟩ : ProbabilityMeasure C(unitInterval, ℝ)) = stdWienerMeasure :=
      ProbabilityMeasure.toMeasure_injective (by simp)
    rw [hlaw]
    exact h_rescaled
  have hpush := (htid.continuous_comp hΦ_cont).tendsto
  have hWiener_Φ : (stdWienerMeasure : Measure C(unitInterval, ℝ)).map Φ =
      (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
    rcases eq_or_lt_of_le ha_ge1' with ha1 | ha_gt1
    · have hΦ_id : Φ = id := by
        ext γ t
        simp [Φ, τ, ← ha1]
      rw [hΦ_id, Measure.map_id]
    · let K : ℝ≥0 := Real.toNNReal (1 / a)
      have hK_ne : K ≠ 0 := (Real.toNNReal_pos.mpr (one_div_pos.mpr ha)).ne'
      have hK_coe : (K : ℝ) = 1 / a := Real.coe_toNNReal _ (one_div_nonneg.mpr ha.le)
      let hcont : ∀ ω' : ℕ → C(unitInterval, ℝ),
          Continuous (fun u : ℝ≥0 ↦ (√(K : ℝ))⁻¹ * gluedWienerProcess (K * u) ω') :=
        fun ω' ↦ continuous_const.mul ((continuous_gluedWienerProcess ω').comp
          (continuous_const.mul continuous_id))
      have h_ae_zero : ∀ᵐ ω' ∂stdWienerInfinitePi, (ω' 0) 0 = 0 := by
        have h0 : ∀ᵐ γ ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)), γ 0 = 0 :=
          ae_eval_zero_wienerMeasure 1
        have hmarg : stdWienerInfinitePi.map (fun ω' : ℕ → C(unitInterval, ℝ) ↦ ω' 0) =
            (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
          rw [stdWienerInfinitePi_def, Measure.infinitePi_map_eval]
        rw [← hmarg] at h0
        exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h0
      have hcomp_ae : (Φ ∘ fun ω' : ℕ → C(unitInterval, ℝ) ↦ ω' 0) =ᵐ[stdWienerInfinitePi]
          unitIntervalRestrict (fun u ω' ↦ (√(K : ℝ))⁻¹ * gluedWienerProcess (K * u) ω') hcont := by
        filter_upwards [h_ae_zero] with ω' hω0
        ext t
        let uNN : ℝ≥0 := ⟨(t : ℝ), unitInterval.nonneg t⟩
        have hKu_le1 : K * uNN ≤ (0 : ℕ) + 1 := by
          rw [← NNReal.coe_le_coe, NNReal.coe_mul, hK_coe]
          dsimp only [uNN]
          calc (1 / a) * (t : ℝ) ≤ (1 / a) * 1 :=
                mul_le_mul_of_nonneg_left (unitInterval.le_one t) (by positivity)
            _ ≤ 1 := by rw [mul_one, div_le_one ha]; exact ha_gt1.le
            _ = (((0 : ℕ) + 1 : ℝ≥0) : ℝ) := by simp
        simp only [Function.comp_apply, Φ, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
          smul_eq_mul, unitIntervalRestrict_apply]
        change √a * (ω' 0 (τ t)) = (√(K : ℝ))⁻¹ * gluedWienerProcess (K * uNN) ω'
        rw [gluedWienerProcess_eq_on_Icc 0 ⟨by simp, hKu_le1⟩ ω', Finset.range_zero,
          Finset.sum_empty, zero_add, hω0, sub_zero]
        have hsqrt_eq : (√(K : ℝ))⁻¹ = √a := by
          rw [hK_coe, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]
        rw [hsqrt_eq]
        congr 2
        apply Subtype.ext
        calc ((τ t : unitInterval) : ℝ) = (t : ℝ) / a := rfl
          _ = ((K * uNN : ℝ≥0) : ℝ) - (0 : ℕ) := by
              rw [NNReal.coe_mul, hK_coe, Nat.cast_zero, sub_zero, one_div_mul_eq_div]
              rfl
      have hmarg : stdWienerInfinitePi.map (fun ω' : ℕ → C(unitInterval, ℝ) ↦ ω' 0) =
          (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
        rw [stdWienerInfinitePi_def, Measure.infinitePi_map_eval]
      conv_lhs => rw [← hmarg]
      rw [Measure.map_map hΦ_cont.measurable (measurable_pi_apply 0),
        Measure.map_congr hcomp_ae]
      exact (hasLaw_unitIntervalRestrict_stdWienerMeasure
        (isPreBrownianReal_gluedWienerProcess.smul hK_ne) hcont).map_eq
  have hpush' : Tendsto (fun n ↦ (P.map (Φ ∘ X_resc n)).toProbabilityMeasure)
      atTop (𝓝 stdWienerMeasure) := by
    have hcomp_eq : (⟨(stdWienerMeasure : Measure C(unitInterval, ℝ)).map (Φ ∘ id),
        inferInstance⟩ : ProbabilityMeasure C(unitInterval, ℝ)) = stdWienerMeasure :=
      ProbabilityMeasure.toMeasure_injective (by simpa [Function.comp_def] using hWiener_Φ)
    rw [hcomp_eq] at hpush
    exact hpush
  refine hpush'.congr fun n ↦
    congrArg (fun f ↦ (P.map f).toProbabilityMeasure) (funext fun ω ↦ ?_)
  ext t
  simp only [Function.comp_apply, Φ, X_resc, τ, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, smul_eq_mul, kacStroockProcess_apply]
  rw [mul_div_cancel₀ _ ha.ne', ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr ha).ne', one_mul]

/-! ### 3. Non-vacuity witness on an i.i.d. `{1, 3}` renewal process -/

/-- **Non-vacuity witness**: on the canonical product space `ℕ → Bool` equipped with fair
Bernoulli trials and i.i.d. `{1, 3}`-valued inter-arrival times `T k ω = if ω k then 3 else 1`,
every hypothesis of `tendsto_kacStroockProcess_stdWienerMeasure` holds simultaneously (`μ = 2`,
`Var(T_0) = 1`, `C = √2`, `E[T_0^3] = 14 < ∞`), and `kacStroockProcess T (√2) n` converges weakly
to `stdWienerMeasure`. -/
theorem exists_kacStroock_renewal_witness :
    let Ω₀ : Type := ℕ → Bool
    let p₀ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let P₀ : Measure Ω₀ := Measure.infinitePi fun _ : ℕ ↦ p₀
    let T₀ : ℕ → Ω₀ → ℝ≥0 := fun k ω ↦ if ω k then 3 else 1
    let C₀ : ℝ := √2
    IsProbabilityMeasure P₀ ∧
      iIndepFun T₀ P₀ ∧
      (∀ k, IdentDistrib (T₀ k) (T₀ 0) P₀ P₀) ∧
      P₀ {ω | T₀ 0 ω = 0} < 1 ∧
      Integrable (fun ω ↦ (T₀ 0 ω : ℝ) ^ (3 : ℝ)) P₀ ∧
      0 < Var[fun ω ↦ (T₀ 0 ω : ℝ); P₀] ∧
      0 < P₀[fun ω ↦ (T₀ 0 ω : ℝ)] ∧
      C₀ ^ 2 = P₀[fun ω ↦ (T₀ 0 ω : ℝ)] / Var[fun ω ↦ (T₀ 0 ω : ℝ); P₀] ∧
      ∀ F : Set C(unitInterval, ℝ), IsClosed F →
        limsup (fun n ↦ P₀ (kacStroockProcess T₀ C₀ n ⁻¹' F)) atTop ≤
          (stdWienerMeasure : Measure C(unitInterval, ℝ)) F := by
  intro Ω₀ p₀ P₀ T₀ C₀
  have : IsProbabilityMeasure p₀ := by
    refine ⟨?_⟩
    simp only [p₀, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have hP₀_prob : IsProbabilityMeasure P₀ := inferInstance
  let f_step : Bool → ℝ≥0 := fun b ↦ if b then 3 else 1
  have hindep : iIndepFun T₀ P₀ :=
    (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ p₀)).comp
      (fun _ b ↦ f_step b) (fun _ ↦ measurable_of_finite _)
  have hid : ∀ k, IdentDistrib (T₀ k) (T₀ 0) P₀ P₀ := fun k ↦
    (Measure.identDistrib_eval_infinitePi p₀ k 0).comp (measurable_of_finite f_step)
  have hzero : P₀ {ω | T₀ 0 ω = 0} < 1 := by
    have hemp : {ω : Ω₀ | T₀ 0 ω = 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, T₀]
      split_ifs <;> norm_num
    rw [hemp, measure_empty]
    exact zero_lt_one
  have hT0_meas : Measurable (fun ω : Ω₀ ↦ (T₀ 0 ω : ℝ)) :=
    (measurable_coe_nnreal_real.comp (measurable_of_finite f_step)).comp (measurable_pi_apply 0)
  have hLp : Integrable (fun ω ↦ (T₀ 0 ω : ℝ) ^ (3 : ℝ)) P₀ := by
    refine Integrable.of_bound (hT0_meas.pow_const (3 : ℝ)).aestronglyMeasurable 27
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, T₀]
    split_ifs <;> norm_num
  have hmean : P₀[fun ω ↦ (T₀ 0 ω : ℝ)] = 2 := by
    let g : Bool → ℝ := fun b ↦ (f_step b : ℝ)
    change ∫ ω, g (ω 0) ∂P₀ = 2
    rw [← integral_map (measurable_pi_apply 0).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable, Measure.infinitePi_map_eval]
    dsimp only [p₀]
    rw [integral_add_measure
      ((integrable_dirac (by norm_num)).smul_measure (by norm_num))
      ((integrable_dirac (by norm_num)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [g, f_step, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hsq_mean : P₀[fun ω ↦ ((T₀ 0 ω : ℝ)) ^ 2] = 5 := by
    let g : Bool → ℝ := fun b ↦ ((f_step b : ℝ)) ^ 2
    change ∫ ω, g (ω 0) ∂P₀ = 5
    rw [← integral_map (measurable_pi_apply 0).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable, Measure.infinitePi_map_eval]
    dsimp only [p₀]
    rw [integral_add_measure
      ((integrable_dirac (by norm_num)).smul_measure (by norm_num))
      ((integrable_dirac (by norm_num)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [g, f_step, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hmem2 : MemLp (fun ω ↦ (T₀ 0 ω : ℝ)) 2 P₀ := by
    refine MemLp.of_bound hT0_meas.aestronglyMeasurable 3 (Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, T₀]
    split_ifs <;> norm_num
  have hvar : Var[fun ω ↦ (T₀ 0 ω : ℝ); P₀] = 1 := by
    rw [variance_eq_sub hmem2]
    change P₀[fun ω ↦ ((T₀ 0 ω : ℝ)) ^ 2] - (P₀[fun ω ↦ (T₀ 0 ω : ℝ)]) ^ 2 = 1
    rw [hsq_mean, hmean]
    norm_num
  have hv_pos : 0 < Var[fun ω ↦ (T₀ 0 ω : ℝ); P₀] := by
    rw [hvar]
    exact zero_lt_one
  have hμ_pos : 0 < P₀[fun ω ↦ (T₀ 0 ω : ℝ)] := by
    rw [hmean]
    exact zero_lt_two
  have hC_eq : C₀ ^ 2 = P₀[fun ω ↦ (T₀ 0 ω : ℝ)] / Var[fun ω ↦ (T₀ 0 ω : ℝ); P₀] := by
    rw [hmean, hvar]
    dsimp only [C₀]
    norm_num
  have hlim := tendsto_kacStroockProcess_stdWienerMeasure hindep hid hzero
    (by norm_num : (2 : ℝ) < 3) hLp hv_pos hμ_pos hC_eq
  refine ⟨hP₀_prob, hindep, hid, hzero, hLp, hv_pos, hμ_pos, hC_eq, fun F hF ↦ ?_⟩
  have hclosed := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF
  refine le_trans ?_ hclosed
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ le_of_eq ?_)
  exact (Measure.map_apply_of_aemeasurable
    (aemeasurable_kacStroockProcess (fun k ↦ (hid k).aemeasurable_fst) C₀ n)
    hF.measurableSet).symm

end MainResult

end Papers.arxiv_2511_17281
