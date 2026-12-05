module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicheng Tang, Pradip Kattel, J. H. Pixley,
   Natan Andrei, "Two Channel Kondo behavior in the quantum XX chain with a boundary defect",
   arXiv:2501.16415 (v1), https://arxiv.org/abs/2501.16415v1, DOI:
   https://doi.org/10.1103/t78z-pyfr. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2501_16415.FockSpectrum
public import Papers.arxiv_2501_16415.BoundaryCFT

import PaperLib.Analysis.SpecialFunctions.HyperbolicIntegrals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Thermodynamic Free Energy, Impurity Entropy, and $g$-Theorem Flow

Formalizes the finite-temperature free energy, thermodynamic-limit impurity free energy (for both
$0 < J < \sqrt{2}$ and $J > \sqrt{2}$), exact impurity thermal entropy, $\mathcal{O}(T^3)$
free-energy and $\mathcal{O}(T^2)$ entropy low-temperature expansions for all $J > 0$,
$J \ne \sqrt{2}$, infrared and ultraviolet entropy limits, and $g$-theorem monotonicity dichotomy
for the boundary-defect quantum $XX$ chain (Eqs. (7)–(9) and `main.tex:279–290` of
Tang–Kattel–Pixley–Andrei, `arXiv:2501.16415v1`).

All definitions and theorems use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2501_16415

open Asymptotics Filter MeasureTheory Set
open scoped Topology

private lemma sq_lt_two_of_lt_sqrt {J : ℝ} (h0 : 0 ≤ J) (h2 : J < Real.sqrt 2) : J ^ 2 < 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
private lemma two_lt_sq_of_sqrt_lt {J : ℝ} (h2 : Real.sqrt 2 < J) : 2 < J ^ 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
private lemma sq_ne_two_of_ne_sqrt {J : ℝ} (h0 : 0 < J) (hne : J ≠ Real.sqrt 2) : J ^ 2 ≠ 2 :=
  fun h ↦ hne <| by rw [← Real.sqrt_sq h0.le, h]
private lemma phaseShiftDeriv_denom_pos_lower {J : ℝ} (h0 : 0 < J) (h2 : J ^ 2 ≠ 2) :
    ∃ m : ℝ, 0 < m ∧ ∀ k : ℝ, m ≤ (2 - J ^ 2) ^ 2 * Real.cos k ^ 2 + J ^ 4 * Real.sin k ^ 2 := by
  refine ⟨min ((2 - J ^ 2) ^ 2) (J ^ 4),
    lt_min (sq_pos_of_ne_zero (sub_ne_zero.mpr h2.symm)) (by positivity), fun k ↦ ?_⟩
  nlinarith [Real.cos_sq_add_sin_sq k, min_le_left ((2 - J ^ 2) ^ 2) (J ^ 4),
    min_le_right ((2 - J ^ 2) ^ 2) (J ^ 4), sq_nonneg (Real.cos k), sq_nonneg (Real.sin k)]
private lemma abs_phaseShiftDeriv_le {J : ℝ} (h0 : 0 < J) (h2 : J ^ 2 ≠ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, |phaseShiftDeriv J k| ≤ C := by
  obtain ⟨m, hm, hden⟩ := phaseShiftDeriv_denom_pos_lower h0 h2
  refine ⟨(|J ^ 2 * (2 - J ^ 2)| + 1) / m, by positivity, fun k ↦ ?_⟩
  rw [phaseShiftDeriv_def, abs_div, abs_of_pos (lt_of_lt_of_le hm (hden k))]
  exact div_le_div₀ (by positivity) (by linarith) hm (hden k)
private lemma continuous_phaseShiftDeriv {J : ℝ} (h0 : 0 < J) (h2 : J ^ 2 ≠ 2) :
    Continuous (phaseShiftDeriv J) := by
  obtain ⟨_, _, hden⟩ := phaseShiftDeriv_denom_pos_lower h0 h2
  exact funext (phaseShiftDeriv_def J) ▸
    continuous_const.div (by fun_prop) fun k h ↦ by linarith [hden k]
private lemma one_add_exp_ne_zero (u : ℝ) : 1 + Real.exp u ≠ 0 := by positivity
private lemma log_one_add_exp_le_exp (u : ℝ) : Real.log (1 + Real.exp u) ≤ Real.exp u :=
  (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
private lemma log_one_add_exp_le_log_two {u : ℝ} (hu : u ≤ 0) :
    Real.log (1 + Real.exp u) ≤ Real.log 2 :=
  Real.log_le_log (by positivity) (by linarith [Real.exp_le_one_iff.mpr hu])
private lemma hasDerivAt_log_one_add_exp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ Real.log (1 + Real.exp (f t))) (f' / (1 + Real.exp (-f x))) x := by
  refine ((((Real.hasDerivAt_exp _).comp x hf).const_add 1).log
    (one_add_exp_ne_zero _)).congr_deriv ?_
  rw [Function.comp_apply, div_eq_div_iff (one_add_exp_ne_zero _) (one_add_exp_ne_zero _)]
  linear_combination f' * (by simp [← Real.exp_add] : Real.exp (f x) * Real.exp (-f x) = 1)
private lemma hasDerivAt_const_div (c : ℝ) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (fun t ↦ c / t) (-c / T ^ 2) T :=
  ((hasDerivAt_const T c).div (hasDerivAt_id T) hT).congr_deriv (by simp)
private lemma cos_nonneg_halfPi {k : ℝ} (hk : k ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ 2 * Real.cos k :=
  mul_nonneg zero_le_two (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hk.1], hk.2⟩)
private lemma log_sqrt_two_eq : Real.log (Real.sqrt 2) = (1 / 2 : ℝ) * Real.log 2 := by
  rw [Real.log_sqrt (by norm_num)]; ring
private lemma tendsto_log_one_add_exp_div_atTop (c : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.log (1 + Real.exp (c / T))) atTop (nhds (Real.log 2)) :=
  (Real.continuousAt_log (by norm_num)).tendsto.comp <| by
    simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((Real.continuous_exp.tendsto 0).comp ((tendsto_const_nhds (x := c)).div_atTop tendsto_id))
private lemma tendsto_log_one_add_exp_neg_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ ↦ Real.log (1 + Real.exp (-c / T))) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h : Tendsto (fun T : ℝ ↦ Real.log (1 + Real.exp (-(c * T⁻¹)))) (nhdsWithin 0 (Ioi 0))
      (nhds (Real.log 1)) := (Real.continuousAt_log one_ne_zero).tendsto.comp <| by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero)))
  simpa [Real.log_one, div_eq_mul_inv, neg_mul] using h

/-! ### 1. Single-Mode Free Energy and Fermi Entropy -/
/-- Single-mode thermal factor $f_T(k) = \ln(1 + e^{-(2/T)\cos k})$ (Eq. (7)).
Eqs. (7)–(8) use the half-normalized $H_s / 2$ excitation energy $2 \cos k$ (whereas
`spinHamiltonian` has commutator excitation gap $4 \cos k$); the dimensionless entropy
`impurityEntropy` $S_{\mathrm{imp}}$ and ratio $T / T_K$ are scale-invariant under rescaling
energies and temperature by $2$ (up to $T \mapsto T / 2$ / $T \mapsto 2 T$). -/
noncomputable def modeFreeEnergy (T k : ℝ) : ℝ := Real.log (1 + Real.exp (-2 * Real.cos k / T))
/-- Definitional expansion of `modeFreeEnergy`. -/
theorem modeFreeEnergy_def (T k : ℝ) : modeFreeEnergy T k =
    Real.log (1 + Real.exp (-2 * Real.cos k / T)) := by rfl
/-- Strict positivity of `modeFreeEnergy T k`. -/
theorem modeFreeEnergy_pos (T k : ℝ) : 0 < modeFreeEnergy T k :=
  (modeFreeEnergy_def T k).symm ▸ Real.log_pos (by linarith [Real.exp_pos (-2 * Real.cos k / T)])
/-- Value of `modeFreeEnergy` at the Fermi point $k = \pi / 2$. -/
@[simp] theorem modeFreeEnergy_pi_div_two (T : ℝ) :
    modeFreeEnergy T (Real.pi / 2) = Real.log 2 := by
  rw [modeFreeEnergy_def, Real.cos_pi_div_two]; norm_num
private lemma continuous_modeFreeEnergy (T : ℝ) : Continuous (modeFreeEnergy T) :=
  (funext (modeFreeEnergy_def T)) ▸ ((by fun_prop : Continuous fun k : ℝ ↦
    1 + Real.exp (-2 * Real.cos k / T)).log fun _ ↦ one_add_exp_ne_zero _)
private lemma modeFreeEnergy_le_log_two {T k : ℝ} (hT : 0 < T) (hk : k ∈ Icc 0 (Real.pi / 2)) :
    modeFreeEnergy T k ≤ Real.log 2 := (modeFreeEnergy_def T k).symm ▸ log_one_add_exp_le_log_two
  (div_nonpos_of_nonpos_of_nonneg (by linarith [cos_nonneg_halfPi hk]) hT.le)
/-- Momentum derivative $\partial_k f_T(k) = \frac{(2/T)\sin k}{1 + e^{(2/T)\cos k}}$. -/
theorem hasDerivAt_modeFreeEnergy_k (T k : ℝ) : HasDerivAt (modeFreeEnergy T)
    ((2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))) k := by
  have hcos : HasDerivAt (fun x ↦ -2 * Real.cos x / T) ((2 / T) * Real.sin k) k := by
    convert ((Real.hasDerivAt_cos k).const_mul (-2 : ℝ)).div_const T using 1; ring
  exact ((hasDerivAt_log_one_add_exp hcos).congr_of_eventuallyEq (Eventually.of_forall fun x ↦
    (modeFreeEnergy_def T x).symm)).congr_deriv
    (by rw [show -(-2 * Real.cos k / T) = 2 * Real.cos k / T by ring])
/-- High-temperature limit $\lim_{T \to \infty} f_T(k) = \ln 2$. -/
theorem tendsto_modeFreeEnergy_atTop (k : ℝ) :
    Tendsto (fun T ↦ modeFreeEnergy T k) atTop (nhds (Real.log 2)) :=
  (tendsto_log_one_add_exp_div_atTop (-2 * Real.cos k)).congr fun T ↦
    (modeFreeEnergy_def T k).symm
/-- Low-temperature limit $\lim_{T \to 0^+} f_T(k) = 0$ for $k \in [0, \pi / 2)$. -/
theorem tendsto_modeFreeEnergy_nhdsGT_zero {k : ℝ} (hk0 : 0 ≤ k) (hkpi : k < Real.pi / 2) :
    Tendsto (fun T ↦ modeFreeEnergy T k) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  (tendsto_log_one_add_exp_neg_div_nhdsGT_zero (mul_pos zero_lt_two
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hkpi⟩))).congr fun T ↦ by
    rw [modeFreeEnergy_def, show -2 * Real.cos k / T = -(2 * Real.cos k) / T by ring]
/-- Vanishing of $T f_T(k)$ as $T \to 0^+$ for $k \in [0, \pi / 2]$. -/
theorem tendsto_mul_modeFreeEnergy_nhdsGT_zero {k : ℝ} (hk0 : 0 ≤ k) (hkpi : k ≤ Real.pi / 2) :
    Tendsto (fun T ↦ T * modeFreeEnergy T k) (nhdsWithin 0 (Ioi 0)) (nhds 0) := squeeze_zero'
  (by filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      exact mul_nonneg hT.le (modeFreeEnergy_pos T k).le)
  (by filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      exact mul_le_mul_of_nonneg_left (modeFreeEnergy_le_log_two hT ⟨hk0, hkpi⟩) hT.le)
  (by simpa using
    ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const (Real.log 2))
/-- Single-mode fermionic entropy $s_{\mathrm{F}}(T, E)$ (`main.tex:279–290`). -/
noncomputable def fermiModeEntropy (T E : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-E / T)) + (E / T) / (1 + Real.exp (E / T))
/-- Definitional expansion of `fermiModeEntropy`. -/
theorem fermiModeEntropy_def (T E : ℝ) : fermiModeEntropy T E =
    Real.log (1 + Real.exp (-E / T)) + (E / T) / (1 + Real.exp (E / T)) := by rfl
private lemma continuous_fermiModeEntropy_two_cos (T : ℝ) :
    Continuous (fun k : ℝ ↦ fermiModeEntropy T (2 * Real.cos k)) :=
  (funext fun k ↦ fermiModeEntropy_def T (2 * Real.cos k)) ▸ (((by fun_prop : Continuous fun
    k : ℝ ↦ 1 + Real.exp (-(2 * Real.cos k) / T)).log fun _ ↦ one_add_exp_ne_zero _).add
      ((by fun_prop : Continuous fun k : ℝ ↦ 2 * Real.cos k / T).div (by fun_prop)
        fun _ ↦ one_add_exp_ne_zero _))
/-- Non-negativity of `fermiModeEntropy T E` for $T > 0$ and $E \ge 0$. -/
theorem fermiModeEntropy_nonneg {T E : ℝ} (hT : 0 < T) (hE : 0 ≤ E) : 0 ≤ fermiModeEntropy T E :=
  (fermiModeEntropy_def T E).symm ▸
    add_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-E / T)])) (by positivity)
private lemma abs_fermiModeEntropy_two_cos_le {T k : ℝ} (hT : 0 < T)
    (hk : k ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    |fermiModeEntropy T (2 * Real.cos k)| ≤ Real.log 2 + 1 := by
  have hc := cos_nonneg_halfPi hk
  rw [abs_of_nonneg (fermiModeEntropy_nonneg hT hc), fermiModeEntropy_def]
  exact add_le_add (log_one_add_exp_le_log_two (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hc) hT.le)) ((div_le_one (by positivity)).mpr
      (by linarith [Real.add_one_le_exp (2 * Real.cos k / T)]))
/-- Zero-energy fermionic entropy $s_{\mathrm{F}}(T, 0) = \ln 2$. -/
@[simp] theorem fermiModeEntropy_zero_energy (T : ℝ) : fermiModeEntropy T 0 = Real.log 2 := by
  rw [fermiModeEntropy_def]; norm_num
private theorem hasDerivAt_neg_mul_log_one_add_exp {T : ℝ} (hT : 0 < T) (E : ℝ) :
    HasDerivAt (fun t ↦ -t * Real.log (1 + Real.exp (-E / t))) (-fermiModeEntropy T E) T := by
  refine (((hasDerivAt_id T).neg).mul (hasDerivAt_log_one_add_exp
    (by simpa [neg_neg] using hasDerivAt_const_div (-E) hT.ne'))).congr_deriv ?_
  rw [fermiModeEntropy_def, Pi.neg_apply, id_eq]; simp only [neg_div, neg_neg]
  field_simp [hT.ne', one_add_exp_ne_zero (E / T)]; ring
/-- Derivative $\partial_T [-T f_T(k)] = -s_{\mathrm{F}}(T, 2 \cos k)$ ($T > 0$). -/
theorem hasDerivAt_neg_mul_modeFreeEnergy_T {T : ℝ} (hT : 0 < T) (k : ℝ) :
    HasDerivAt (fun t ↦ -t * modeFreeEnergy t k) (-fermiModeEntropy T (2 * Real.cos k)) T :=
  (hasDerivAt_neg_mul_log_one_add_exp hT (2 * Real.cos k)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by dsimp only; rw [modeFreeEnergy_def]; ring_nf)
/-- High-temperature limit $\lim_{T \to \infty} s_{\mathrm{F}}(T, E) = \ln 2$. -/
theorem tendsto_fermiModeEntropy_atTop (E : ℝ) :
    Tendsto (fun T ↦ fermiModeEntropy T E) atTop (nhds (Real.log 2)) := by
  have h0 : Tendsto (fun T : ℝ ↦ E / T) atTop (nhds 0) :=
    (tendsto_const_nhds (x := E)).div_atTop tendsto_id
  have h2 : Tendsto (fun T : ℝ ↦ (E / T) / (1 + Real.exp (E / T))) atTop (nhds 0) := by
    simpa [Pi.div_def] using h0.div ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((Real.continuous_exp.tendsto 0).comp h0)) (by norm_num)
  simpa [fermiModeEntropy_def] using (tendsto_log_one_add_exp_div_atTop (-E)).add h2
/-- Low-temperature limit $\lim_{T \to 0^+} s_{\mathrm{F}}(T, E) = 0$ for $E > 0$. -/
theorem tendsto_fermiModeEntropy_nhdsGT_zero {E : ℝ} (hE : 0 < E) :
    Tendsto (fun T ↦ fermiModeEntropy T E) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h2 : Tendsto (fun T : ℝ ↦ (E / T) / (1 + Real.exp (E / T)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine squeeze_zero' ?_ ?_ ((by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 :
        Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (nhds 0)).comp
        (Tendsto.const_mul_atTop hE tendsto_inv_nhdsGT_zero)) <;>
      filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    · positivity
    · rw [Function.comp_apply, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv E T]
      exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (by linarith)
  simpa [fermiModeEntropy_def] using (tendsto_log_one_add_exp_neg_div_nhdsGT_zero hE).add h2
/-- Temperature derivative
$\partial_T s_{\mathrm{F}}(T, E) = \frac{E^2 e^{E/T}}{T^3 (1 + e^{E/T})^2}$ for $T > 0$. -/
theorem hasDerivAt_fermiModeEntropy_T {T : ℝ} (hT : 0 < T) (E : ℝ) :
    HasDerivAt (fun t ↦ fermiModeEntropy t E)
      (E ^ 2 * Real.exp (E / T) / (T ^ 3 * (1 + Real.exp (E / T)) ^ 2)) T := by
  have hqp := hasDerivAt_const_div E hT.ne'
  refine (((hasDerivAt_log_one_add_exp
      (by simpa [neg_neg] using hasDerivAt_const_div (-E) hT.ne')).add
    (hqp.div (((Real.hasDerivAt_exp _).comp T hqp).const_add 1)
      (one_add_exp_ne_zero _))).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (fermiModeEntropy_def t E).symm)).congr_deriv ?_
  simp only [Function.comp_apply, neg_div, neg_neg]
  field_simp [hT.ne', one_add_exp_ne_zero (E / T)]; ring
/-- For any $E > 0$, $T \mapsto s_{\mathrm{F}}(T, E)$ is strictly increasing on $(0, \infty)$. -/
theorem fermiModeEntropy_strictMonoOn_T {E : ℝ} (hE : 0 < E) :
    StrictMonoOn (fun t ↦ fermiModeEntropy t E) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t (ht : 0 < t) ↦ (hasDerivAt_fermiModeEntropy_T ht E).continuousAt.continuousWithinAt)
    fun t ht ↦ by
      rw [interior_Ioi] at ht; change 0 < t at ht
      rw [(hasDerivAt_fermiModeEntropy_T ht E).deriv]; positivity

/-! ### 2. Thermodynamic-Limit Impurity Free Energy and Entropy -/
/-- Scattering-continuum impurity free energy (Eq. (8)).
Uses the half-normalized $H_s / 2$ excitation energies $2 \cos k$ (whereas `spinHamiltonian`
has commutator excitation gaps $4 \cos k$ and $2 J^2 / \sqrt{J^2 - 1}$); dimensionless
`impurityEntropy` and $T_K$ are invariant under rescaling energies and temperature together
(up to $T \mapsto T / 2$ / $T \mapsto 2 T$). -/
noncomputable def scatteringImpurityFreeEnergy (J T : ℝ) : ℝ := -(T / 2) * Real.log 2 -
  (T / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), modeFreeEnergy T k * phaseShiftDeriv J k
/-- Definitional expansion of `scatteringImpurityFreeEnergy`. -/
theorem scatteringImpurityFreeEnergy_def (J T : ℝ) : scatteringImpurityFreeEnergy J T =
    -(T / 2) * Real.log 2 - (T / Real.pi) *
      ∫ k in (0 : ℝ)..(Real.pi / 2), modeFreeEnergy T k * phaseShiftDeriv J k := by rfl
private lemma scatteringImpurityFreeEnergy_ibp_aux {J T : ℝ} (hJ0 : 0 < J) (hJsq : J ^ 2 ≠ 2) :
    ∫ k in (0 : ℝ)..(Real.pi / 2), modeFreeEnergy T k * phaseShiftDeriv J k =
      Real.log 2 * phaseShift J (Real.pi / 2) -
        ∫ k in (0 : ℝ)..(Real.pi / 2),
          phaseShift J k * ((2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b :=
    Real.pi / 2) (fun k _ ↦ (hasDerivAt_modeFreeEnergy_k T k).continuousAt.continuousWithinAt)
    (by simpa [uIcc_of_le hpi] using continuousOn_phaseShift hJsq)
    (fun k _ ↦ hasDerivAt_modeFreeEnergy_k T k)
    (fun k hk ↦ hasDerivAt_phaseShift hJ0.ne' (by rw [min_eq_left hpi] at hk; exact hk.1)
      (by rw [max_eq_right hpi] at hk; linarith [hk.2, Real.pi_pos]))
    (((by fun_prop : Continuous fun k : ℝ ↦ (2 / T) * Real.sin k).div (by fun_prop)
      fun _ ↦ one_add_exp_ne_zero _).intervalIntegrable 0 _)
    ((continuous_phaseShiftDeriv hJ0 hJsq).intervalIntegrable 0 _)
  rw [hibp, modeFreeEnergy_pi_div_two, phaseShift_zero, mul_zero, sub_zero,
    intervalIntegral.integral_congr fun k _ ↦ mul_comm _ (phaseShift J k)]
/-- Integration-by-parts equivalence with Eq. (8) for $0 < J < \sqrt{2}$. -/
theorem scatteringImpurityFreeEnergy_eq_ibp {J T : ℝ} (hJ0 : 0 < J) (hJ2 : J < Real.sqrt 2)
    (hT : 0 < T) : scatteringImpurityFreeEnergy J T = -T * Real.log 2 + (T / Real.pi) *
      ∫ k in (0 : ℝ)..(Real.pi / 2),
        phaseShift J k * ((2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))) := by
  have hJsq := sq_lt_two_of_lt_sqrt hJ0.le hJ2
  rw [scatteringImpurityFreeEnergy_def, scatteringImpurityFreeEnergy_ibp_aux hJ0 hJsq.ne,
    phaseShift_pi_div_two hJ0.ne', ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hJsq.le))]
  field_simp [Real.pi_ne_zero]; ring
/-- Integration-by-parts equivalence with Eq. (8) for $J > \sqrt{2}$, where
$\delta_J(\pi/2) = -\pi/2$ cancels the $-\frac{T}{2} \ln 2$ constant term. -/
theorem scatteringImpurityFreeEnergy_eq_ibp_gt_sqrt_two {J T : ℝ} (hJ2 : Real.sqrt 2 < J)
    (hT : 0 < T) : scatteringImpurityFreeEnergy J T = (T / Real.pi) *
      ∫ k in (0 : ℝ)..(Real.pi / 2),
        phaseShift J k * ((2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))) := by
  have hJ0 : 0 < J := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hJ2
  have hJsq := two_lt_sq_of_sqrt_lt hJ2
  rw [scatteringImpurityFreeEnergy_def, scatteringImpurityFreeEnergy_ibp_aux hJ0 hJsq.ne',
    phaseShift_pi_div_two hJ0.ne', ite_eq_left_iff.mpr (fun h ↦ absurd hJsq h)]
  field_simp [Real.pi_ne_zero]; ring
/-- Bound-mode excitation energy $E_B(J) = J^2 / \sqrt{J^2 - 1} = 2 \cosh t_\infty$ for
$J > \sqrt{2}$, where $t_\infty = \frac{1}{2} \ln(J^2 - 1)$. Uses the half-normalized $H_s / 2$
energy scale (`spinHamiltonian` has commutator gap $2 J^2 / \sqrt{J^2 - 1}$), under which
`impurityEntropy` and $T_K$ are scale-invariant up to $T \mapsto T / 2$ / $T \mapsto 2 T$. -/
noncomputable def boundModeEnergy (J : ℝ) : ℝ := J ^ 2 / Real.sqrt (J ^ 2 - 1)
/-- Definitional expansion of `boundModeEnergy`. -/
theorem boundModeEnergy_def (J : ℝ) : boundModeEnergy J = J ^ 2 / Real.sqrt (J ^ 2 - 1) := by rfl
/-- Identification $E_B(J) = 2 \cosh t_\infty$ with $t_\infty = \frac{1}{2} \ln(J^2 - 1)$
for $J > \sqrt{2}$. -/
theorem boundModeEnergy_eq_two_mul_cosh {J : ℝ} (hJ2 : Real.sqrt 2 < J) :
    boundModeEnergy J = 2 * Real.cosh ((1 / 2) * Real.log (J ^ 2 - 1)) := by
  have hJsq : 1 < J ^ 2 - 1 := by linarith [two_lt_sq_of_sqrt_lt hJ2]
  have hs : 0 < Real.sqrt (J ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith)
  rw [boundModeEnergy_def, Real.cosh_eq, Real.exp_neg,
    show Real.exp ((1 / 2) * Real.log (J ^ 2 - 1)) = Real.sqrt (J ^ 2 - 1) by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; congr 1; ring]
  field_simp [hs.ne']; rw [Real.sq_sqrt (by linarith)]; ring
private lemma boundModeEnergy_pos {J : ℝ} (h2 : Real.sqrt 2 < J) : 0 < boundModeEnergy J :=
  (boundModeEnergy_def J).symm ▸ div_pos (by linarith [two_lt_sq_of_sqrt_lt h2])
    (Real.sqrt_pos.mpr (by linarith [two_lt_sq_of_sqrt_lt h2]))
/-- Bound-mode impurity free energy $-T \ln(1 + e^{-E_B(J)/T})$ for $J > \sqrt{2}$. -/
noncomputable def boundModeFreeEnergy (J T : ℝ) : ℝ :=
  -T * Real.log (1 + Real.exp (-boundModeEnergy J / T))
/-- Definitional expansion of `boundModeFreeEnergy`. -/
theorem boundModeFreeEnergy_def (J T : ℝ) : boundModeFreeEnergy J T =
    -T * Real.log (1 + Real.exp (-boundModeEnergy J / T)) := by rfl
/-- Full impurity free energy $F_{\mathrm{imp}}(J, T)$ with the bound mode for $J > \sqrt{2}$
(Eq. (8)). -/
noncomputable def impurityFreeEnergy (J T : ℝ) : ℝ :=
  scatteringImpurityFreeEnergy J T + if Real.sqrt 2 < J then boundModeFreeEnergy J T else 0
/-- Definitional expansion of `impurityFreeEnergy`. -/
theorem impurityFreeEnergy_def (J T : ℝ) : impurityFreeEnergy J T =
    scatteringImpurityFreeEnergy J T +
      if Real.sqrt 2 < J then boundModeFreeEnergy J T else 0 := by rfl
/-- Exact thermodynamic impurity entropy $S_{\mathrm{imp}}(J, T)$ (`main.tex:279–290`). -/
noncomputable def impurityEntropy (J T : ℝ) : ℝ := (1 / 2) * Real.log 2 + (1 / Real.pi) *
  (∫ k in (0 : ℝ)..(Real.pi / 2), fermiModeEntropy T (2 * Real.cos k) * phaseShiftDeriv J k) +
  if Real.sqrt 2 < J then fermiModeEntropy T (boundModeEnergy J) else 0
/-- Definitional expansion of `impurityEntropy`. -/
theorem impurityEntropy_def (J T : ℝ) : impurityEntropy J T = (1 / 2) * Real.log 2 +
    (1 / Real.pi) * (∫ k in (0 : ℝ)..(Real.pi / 2),
      fermiModeEntropy T (2 * Real.cos k) * phaseShiftDeriv J k) +
    if Real.sqrt 2 < J then fermiModeEntropy T (boundModeEnergy J) else 0 := by rfl
private theorem hasDerivAt_scatteringImpurityFreeEnergy_T {J T : ℝ} (hJ0 : 0 < J)
    (hJne : J ≠ Real.sqrt 2) (hT : 0 < T) :
    HasDerivAt (scatteringImpurityFreeEnergy J) (-(1 / 2) * Real.log 2 - (1 / Real.pi) *
      ∫ k in (0 : ℝ)..(Real.pi / 2),
        fermiModeEntropy T (2 * Real.cos k) * phaseShiftDeriv J k) T := by
  have hJsq := sq_ne_two_of_ne_sqrt hJ0 hJne; have hvc := continuous_phaseShiftDeriv hJ0 hJsq
  obtain ⟨C, _, hC_bound⟩ := abs_phaseShiftDeriv_le hJ0 hJsq
  have hint := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := Real.pi / 2) (F := fun t k ↦ (-t * modeFreeEnergy t k) * phaseShiftDeriv J k)
    (F' := fun t k ↦ (-fermiModeEntropy t (2 * Real.cos k)) * phaseShiftDeriv J k)
    (bound := fun _ ↦ (Real.log 2 + 1) * C) (Ioi_mem_nhds hT)
    ((eventually_gt_nhds hT).mono fun t _ ↦
      ((continuous_const.mul (continuous_modeFreeEnergy t)).mul hvc).aestronglyMeasurable)
    (((continuous_const.mul (continuous_modeFreeEnergy T)).mul hvc).intervalIntegrable 0 _)
    ((continuous_fermiModeEntropy_two_cos T).neg.mul hvc).aestronglyMeasurable
    (Eventually.of_forall fun k hk t (ht : 0 < t) ↦ by
      rw [uIoc_of_le (by positivity)] at hk; rw [Real.norm_eq_abs, abs_mul, abs_neg]
      exact mul_le_mul (abs_fermiModeEntropy_two_cos_le ht ⟨hk.1.le, hk.2⟩) (hC_bound k)
        (abs_nonneg _) (by positivity [Real.log_pos one_lt_two]))
    (intervalIntegrable_const (μ := volume)) (Eventually.of_forall fun k _ t (ht : 0 < t) ↦
      (hasDerivAt_neg_mul_modeFreeEnergy_T ht k).mul_const (phaseShiftDeriv J k))).2
  refine (((hasDerivAt_id T).const_mul (-(1 / 2) * Real.log 2)).add
    (hint.const_mul (1 / Real.pi))).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      rw [scatteringImpurityFreeEnergy_def]; dsimp only [Pi.add_apply, id_eq]
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring) |>.congr_deriv
    (by simp_rw [neg_mul, intervalIntegral.integral_neg]; ring)
/-- First thermodynamic relation $S_{\mathrm{imp}}(J, T) = -\partial_T F_{\mathrm{imp}}(J, T)$
for all $J > 0$, $J \ne \sqrt{2}$, and $T > 0$ (`main.tex:279`). -/
theorem hasDerivAt_impurityFreeEnergy_T {J T : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2)
    (hT : 0 < T) : HasDerivAt (impurityFreeEnergy J) (-impurityEntropy J T) T := by
  have hbnd : HasDerivAt (fun t ↦ if Real.sqrt 2 < J then boundModeFreeEnergy J t else 0)
      (-(if Real.sqrt 2 < J then fermiModeEntropy T (boundModeEnergy J) else 0)) T := by
    split_ifs with hgt
    · exact (hasDerivAt_neg_mul_log_one_add_exp hT (boundModeEnergy J)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ (boundModeFreeEnergy_def J t).symm)
    · simpa using hasDerivAt_const T (0 : ℝ)
  refine ((hasDerivAt_scatteringImpurityFreeEnergy_T hJ0 hJne hT).add hbnd).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (impurityFreeEnergy_def J t).symm) |>.congr_deriv ?_
  rw [impurityEntropy_def]; ring

/-! ### 3. Thermodynamic-Limit Convergence from Finite Chains -/
/-- Free energy of the uncoupled $N = 2M$ Majorana chain (Eq. (7)). -/
noncomputable def discreteUncoupledFreeEnergy (T : ℝ) (M : ℕ) : ℝ :=
  -T * ∑ j ∈ Finset.Icc 1 M, modeFreeEnergy T (uncoupledMomentum (2 * M) j)
/-- Definitional expansion of `discreteUncoupledFreeEnergy`. -/
theorem discreteUncoupledFreeEnergy_def (T : ℝ) (M : ℕ) : discreteUncoupledFreeEnergy T M =
    -T * ∑ j ∈ Finset.Icc 1 M, modeFreeEnergy T (uncoupledMomentum (2 * M) j) := by rfl
/-- Finite-chain boundary bound-mode free energy $-T \ln(1 + e^{-(2 \cosh t_{2M}) / T})$ when
$M \ge 1$ and $2 + 2 / (2M) < J^2$ ($0$ otherwise). -/
noncomputable def discreteBoundFreeEnergy (J T : ℝ) (M : ℕ) : ℝ :=
  if 1 ≤ M ∧ 2 + 2 / (2 * (M : ℝ)) < J ^ 2 then
    -T * Real.log (1 + Real.exp (-(2 * Real.cosh (boundModeDecay J (2 * M))) / T))
  else 0
/-- Definitional expansion of `discreteBoundFreeEnergy`. -/
theorem discreteBoundFreeEnergy_def (J T : ℝ) (M : ℕ) : discreteBoundFreeEnergy J T M =
    if 1 ≤ M ∧ 2 + 2 / (2 * (M : ℝ)) < J ^ 2 then
      -T * Real.log (1 + Real.exp (-(2 * Real.cosh (boundModeDecay J (2 * M))) / T))
    else 0 := by rfl
/-- Free energy of the coupled $(2M + 1)$-site Majorana chain (Eq. (7)): includes the Majorana zero
mode, the $M - 1$ supercritical scattering modes plus the boundary bound mode when $M \ge 1$ and
$2 + 2 / (2M) < J^2$, and the $M$ subcritical scattering modes otherwise. -/
noncomputable def discreteCoupledFreeEnergy (J T : ℝ) (M : ℕ) : ℝ :=
  if 1 ≤ M ∧ 2 + 2 / (2 * (M : ℝ)) < J ^ 2 then
    -T * (Real.log 2 +
      Real.log (1 + Real.exp (-(2 * Real.cosh (boundModeDecay J (2 * M))) / T)) +
      ∑ j ∈ Finset.Icc 1 (M - 1),
        modeFreeEnergy T (quantizedMomentumSupercritical J (2 * M) j))
  else
    -T * (Real.log 2 + ∑ j ∈ Finset.Icc 1 M, modeFreeEnergy T (quantizedMomentum J (2 * M) j))
/-- Definitional expansion of `discreteCoupledFreeEnergy`. -/
theorem discreteCoupledFreeEnergy_def (J T : ℝ) (M : ℕ) : discreteCoupledFreeEnergy J T M =
    if 1 ≤ M ∧ 2 + 2 / (2 * (M : ℝ)) < J ^ 2 then
      -T * (Real.log 2 +
        Real.log (1 + Real.exp (-(2 * Real.cosh (boundModeDecay J (2 * M))) / T)) +
        ∑ j ∈ Finset.Icc 1 (M - 1),
          modeFreeEnergy T (quantizedMomentumSupercritical J (2 * M) j))
    else
      -T * (Real.log 2 +
        ∑ j ∈ Finset.Icc 1 M, modeFreeEnergy T (quantizedMomentum J (2 * M) j)) := by rfl
/-- Free energy of the $N = 2M$ bulk spin chain without impurity ($2M$ bulk Dirac modes). -/
noncomputable def discreteBulkFreeEnergy (T : ℝ) (M : ℕ) : ℝ :=
  -T * (2 * ∑ j ∈ Finset.Icc 1 M, modeFreeEnergy T (uncoupledMomentum (2 * M) j))
/-- Definitional expansion of `discreteBulkFreeEnergy`. -/
theorem discreteBulkFreeEnergy_def (T : ℝ) (M : ℕ) : discreteBulkFreeEnergy T M =
    -T * (2 * ∑ j ∈ Finset.Icc 1 M, modeFreeEnergy T (uncoupledMomentum (2 * M) j)) := by rfl
/-- Finite-size impurity free energy $F_{\mathrm{imp}}(J, T, 2M)$ (Eqs. (7)–(8)). -/
noncomputable def discreteImpurityFreeEnergy (J T : ℝ) (M : ℕ) : ℝ :=
  discreteUncoupledFreeEnergy T M + discreteCoupledFreeEnergy J T M - discreteBulkFreeEnergy T M
/-- Definitional expansion of `discreteImpurityFreeEnergy`. -/
theorem discreteImpurityFreeEnergy_def (J T : ℝ) (M : ℕ) :
    discreteImpurityFreeEnergy J T M = discreteUncoupledFreeEnergy T M +
      discreteCoupledFreeEnergy J T M - discreteBulkFreeEnergy T M := by rfl
private lemma compact_Icc_uc_bound {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 (Real.pi / 2))) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ Icc 0 (Real.pi / 2), |φ x| ≤ C) ∧ ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Icc 0 (Real.pi / 2), ∀ y ∈ Icc 0 (Real.pi / 2), |x - y| < δ → |φ x - φ y| < ε := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine ⟨max C₀ 1, by positivity, fun x hx ↦
    le_trans (by simpa [Real.norm_eq_abs] using hC₀ x hx) (le_max_left _ _), fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ) ε hε
  exact ⟨δ, hδ, fun x hx y hy hxy ↦ by
    simpa [Real.dist_eq] using h x hx y hy (by rwa [Real.dist_eq])⟩
private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ C ε : ℝ} (hC : 0 < C)
    (ha : |a₂ - a₁| ≤ ε / (2 * C)) (hb : |b₂ - b₁| ≤ ε / (2 * C))
    (hb₂ : |b₂| ≤ C) (ha₁ : |a₁| ≤ C) : |a₂ * b₂ - a₁ * b₁| ≤ ε := by
  rw [show a₂ * b₂ - a₁ * b₁ = (a₂ - a₁) * b₂ + a₁ * (b₂ - b₁) by ring]
  have hε : ε / (2 * C) * C + C * (ε / (2 * C)) = ε := by field_simp [hC.ne']; ring
  linarith [abs_add_le ((a₂ - a₁) * b₂) (a₁ * (b₂ - b₁)), abs_mul (a₂ - a₁) b₂,
    abs_mul a₁ (b₂ - b₁), mul_le_mul ha hb₂ (abs_nonneg _) ((abs_nonneg _).trans ha),
    mul_le_mul ha₁ hb (abs_nonneg _) hC.le]
private lemma tendsto_riemannSum_phaseShift {J T : ℝ} (hJsq : J ^ 2 ≠ 2) (hT : 0 < T)
    (m : ℕ → ℕ) (hm_tail : ∀ᶠ M in atTop, M - 1 ≤ m M ∧ m M ≤ M) (k₂ : ℕ → ℕ → ℝ)
    (hk₂_spec : ∀ᶠ M in atTop, ∀ j ∈ Finset.Icc 1 (m M),
      k₂ M j ∈ Ioo 0 (Real.pi / 2) ∧
        (2 * (M : ℝ) + 1) * k₂ M j + phaseShift J (k₂ M j) = Real.pi * (j : ℝ))
    (hk₂_diff : ∀ᶠ M in atTop, ∀ j ∈ Finset.Icc 1 (m M),
      |k₂ M j - uncoupledMomentum (2 * M) j| ≤ (Real.pi / 2) / (2 * (M : ℝ) + 1)) :
    Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.Icc 1 (m M),
        -(modeFreeEnergy T (k₂ M j) - modeFreeEnergy T (uncoupledMomentum (2 * M) j)))
      atTop (nhds ((1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2),
        phaseShift J k * ((2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))))) := by
  let f := modeFreeEnergy T
  let f' (k : ℝ) : ℝ := (2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))
  let g (k : ℝ) : ℝ := phaseShift J k * f' k
  have hf'_on : ContinuousOn f' (Icc 0 (Real.pi / 2)) := ((by fun_prop : Continuous fun k : ℝ ↦
    (2 / T) * Real.sin k).div (by fun_prop) fun _ ↦ one_add_exp_ne_zero _).continuousOn
  have hps_on := continuousOn_phaseShift hJsq; have hg_on := hps_on.mul hf'_on
  obtain ⟨C₁, _, hC₁, hps_uc⟩ := compact_Icc_uc_bound hps_on
  obtain ⟨C₂, _, hC₂, hf'_uc⟩ := compact_Icc_uc_bound hf'_on
  let C : ℝ := max C₁ C₂; have hC_pos : 0 < C := lt_max_of_lt_left (by positivity)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hps_uc ((ε / 2) / (2 * C)) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hf'_uc ((ε / 2) / (2 * C)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max ((3 * Real.pi / 2) / min δ₁ δ₂) (3 * C ^ 2 / ε))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hm_tail.and (hk₂_spec.and hk₂_diff))
  refine ⟨max (max N₀ N₁) 1, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  have hM_gt := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left _ _).trans
    ((le_max_left _ _).trans hM)))
  obtain ⟨⟨hm_lo, hm_hi⟩, hspecM, hdiffM⟩ := hN₁ M ((le_max_right _ _).trans
    ((le_max_left _ _).trans hM))
  let d : ℝ := 2 * (M : ℝ) + 1; have hd_pos : 0 < d := by positivity
  have hstep : (3 * Real.pi / 2) / d < min δ₁ δ₂ := (div_lt_iff₀ hd_pos).mpr (by
    nlinarith [(div_lt_iff₀ (lt_min hδ₁_pos hδ₂_pos)).mp (lt_of_le_of_lt (le_max_left _ _)
      hM_gt), Real.pi_pos, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
  let x (j : ℕ) : ℝ := Real.pi * (j : ℝ) / d
  have hx_mem {j : ℕ} (hj : j ≤ M) : x j ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by positivity,
    (div_le_div_iff₀ hd_pos (by norm_num)).mpr <| by
      nlinarith [Real.pi_pos, (Nat.cast_le.mpr hj : (j : ℝ) ≤ M)]⟩
  have hx_le (j : ℕ) : x j ≤ x (j + 1) := by dsimp only [x]; gcongr; exact Nat.le_succ j
  have hsub (j : ℕ) : x (j + 1) - x j = Real.pi / d := by dsimp only [x]; push_cast; ring
  have hint {a b : ℝ} (ha : a ∈ Icc 0 (Real.pi / 2)) (hb : b ∈ Icc 0 (Real.pi / 2)) :
      IntervalIntegrable g volume a b := (hg_on.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := x) (n := m M)
    fun j hj ↦ hint (hx_mem (hj.le.trans hm_hi)) (hx_mem (hj.trans_le hm_hi))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hint (hx_mem (Nat.zero_le _)) (hx_mem hm_hi)) (hint (hx_mem hm_hi) ⟨by positivity, le_rfl⟩)
  rw [show x 0 = 0 by simp [x]] at h1 h2
  rw [dist_eq_norm, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Order.succ_eq_add_one, Nat.add_sub_cancel]; simp_rw [add_comm 1]
  rw [← h2, ← h1, mul_add, Finset.mul_sum, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (norm_sub_le _ _)
    ((add_lt_add_of_le_of_lt (b := ε / 2) (d := ε / 2) ?_ ?_).trans_eq (add_halves ε))
  · refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ (ε / 2) / d)
        fun k hk ↦ ?_).trans (by
      have hmR : (m M : ℝ) ≤ M := Nat.cast_le.mpr hm_hi
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc',
        div_le_div_iff₀ hd_pos (by norm_num)]
      nlinarith [hε, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
    have hkM := Finset.mem_range.mp hk
    have hk_mem : k + 1 ∈ Finset.Icc 1 (m M) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let k₁ := uncoupledMomentum (2 * M) (k + 1); let k₂' := k₂ M (k + 1)
    have hk₁_eq : k₁ = x (k + 1) := by
      dsimp only [k₁, x]; rw [uncoupledMomentum_def]; push_cast; ring
    obtain ⟨hk₂_ioo, hk₂_eq⟩ := hspecM (k + 1) hk_mem
    have hk_diff : k₂' - k₁ = -phaseShift J k₂' / d := by
      rw [hk₁_eq, eq_div_iff hd_pos.ne', sub_mul]; dsimp only [x]
      rw [div_mul_cancel₀ _ hd_pos.ne']; dsimp only [d, k₂'] at hk₂_eq ⊢; linarith
    have hk_abs : |k₂' - k₁| ≤ (Real.pi / 2) / d := hdiffM (k + 1) hk_mem
    have hmvt {a b : ℝ} (hab : a < b) := exists_hasDerivAt_eq_slope f f' hab
      (fun t _ ↦ (hasDerivAt_modeFreeEnergy_k T t).continuousAt.continuousWithinAt)
      fun t _ ↦ hasDerivAt_modeFreeEnergy_k T t
    have hξ_ex : ∃ ξ ∈ Icc (0 : ℝ) (Real.pi / 2), |ξ - k₁| ≤ |k₂' - k₁| ∧
        f k₂' - f k₁ = f' ξ * (k₂' - k₁) := by
      have hk₁_mem : k₁ ∈ Icc (0 : ℝ) (Real.pi / 2) := hk₁_eq ▸ hx_mem (by omega)
      rcases lt_trichotomy k₂' k₁ with hlt | heq | hgt
      · obtain ⟨ξ, hξ, hs⟩ := hmvt hlt
        refine ⟨ξ, ⟨hk₂_ioo.1.le.trans hξ.1.le, hξ.2.le.trans hk₁_mem.2⟩,
          by rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr hlt)]; linarith [hξ.1],
          by have := ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hs).symm; linarith⟩
      · exact ⟨k₁, hk₁_mem, by simp [heq], by simp [heq]⟩
      · obtain ⟨ξ, hξ, hs⟩ := hmvt hgt
        refine ⟨ξ, ⟨hk₁_mem.1.trans hξ.1.le, hξ.2.le.trans hk₂_ioo.2.le⟩,
          by rw [abs_of_nonneg (sub_nonneg.mpr hξ.1.le),
              abs_of_nonneg (sub_nonneg.mpr hgt.le)]; linarith [hξ.2],
          ((eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hs).symm⟩
    obtain ⟨ξ, hξ_mem, hξ_dist, hξ_eq⟩ := hξ_ex
    have hterm : -(f k₂' - f k₁) - (1 / Real.pi) * ∫ y in x k..x (k + 1), g y =
        (1 / Real.pi) * ∫ y in x k..x (k + 1), (phaseShift J k₂' * f' ξ - g y) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hint (hx_mem (by omega))
        (hx_mem (by omega))), mul_sub, intervalIntegral.integral_const, smul_eq_mul, hsub k,
        hξ_eq, hk_diff]; dsimp only [f']; field_simp [Real.pi_ne_zero]
    rw [hterm, norm_mul, Real.norm_of_nonneg (one_div_nonneg.mpr Real.pi_pos.le)]
    refine (mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ε / 2) fun y hy ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr (hx_le k)),
        hsub k])) (one_div_nonneg.mpr Real.pi_pos.le)).trans_eq
      (by field_simp [Real.pi_ne_zero, hd_pos.ne'])
    rw [uIoc_of_le (hx_le k)] at hy
    have hy_mem := Icc_subset_Icc (hx_mem (by omega)).1 (hx_mem (by omega)).2 ⟨hy.1.le, hy.2⟩
    have hy_dist : |k₁ - y| ≤ Real.pi / d := by
      rw [hk₁_eq, abs_of_nonneg (sub_nonneg.mpr hy.2)]; linarith [hsub k, hy.1]
    have hrad : (Real.pi / 2) / d + Real.pi / d = (3 * Real.pi / 2) / d := by ring
    exact Real.norm_eq_abs _ ▸ abs_mul_sub_mul_le hC_pos (hδ₁ k₂' ⟨hk₂_ioo.1.le, hk₂_ioo.2.le⟩ y
      hy_mem (lt_of_le_of_lt ((abs_sub_le k₂' k₁ y).trans (by linarith))
        (lt_of_lt_of_le hstep (min_le_left _ _)))).le (hδ₂ ξ hξ_mem y hy_mem
      (lt_of_le_of_lt ((abs_sub_le ξ k₁ y).trans (by linarith [hξ_dist]))
        (lt_of_lt_of_le hstep (min_le_right _ _)))).le
      ((hC₂ ξ hξ_mem).trans (le_max_right _ _)) ((hC₁ y hy_mem).trans (le_max_left _ _))
  · rw [norm_mul, Real.norm_of_nonneg (one_div_nonneg.mpr Real.pi_pos.le)]
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C ^ 2) fun y hy ↦ ?_) (one_div_nonneg.mpr Real.pi_pos.le)).trans_lt ?_
    · rw [uIoc_of_le (hx_mem hm_hi).2] at hy
      have hy_mem : y ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨(hx_mem hm_hi).1.trans hy.1.le, hy.2⟩
      rw [Real.norm_eq_abs]; dsimp only [g]; rw [abs_mul, sq]
      exact mul_le_mul ((hC₁ y hy_mem).trans (le_max_left _ _))
        ((hC₂ y hy_mem).trans (le_max_right _ _)) (abs_nonneg _) hC_pos.le
    · have hm_ge : (M : ℝ) - 1 ≤ (m M : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hm_lo; rwa [Nat.cast_sub hM1, Nat.cast_one] at this
      have htail : Real.pi / 2 - x (m M) ≤ 3 * Real.pi / (2 * d) := by
        dsimp only [x, d]
        rw [show Real.pi / 2 - Real.pi * (m M : ℝ) / (2 * (M : ℝ) + 1) =
            Real.pi * (2 * (M : ℝ) + 1 - 2 * (m M : ℝ)) / (2 * (2 * (M : ℝ) + 1)) by
          field_simp [hd_pos.ne']]
        exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
          (show 2 * (M : ℝ) + 1 - 2 * (m M : ℝ) ≤ 3 by linarith) Real.pi_pos.le).trans_eq
          (by ring)) (by positivity)
      have h1 : (1 / Real.pi) * (C ^ 2 * |Real.pi / 2 - x (m M)|) ≤ 3 * C ^ 2 / (2 * d) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hx_mem hm_hi).2)]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail (sq_nonneg C))
          (one_div_nonneg.mpr Real.pi_pos.le)).trans_eq ?_
        field_simp [Real.pi_ne_zero, hd_pos.ne']
      refine h1.trans_lt ?_; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hM_lt := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hM_gt)
      nlinarith [show (M : ℝ) < d by dsimp only [d]; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]]
/-- Thermodynamic limit $\lim_{M \to \infty} F_{\mathrm{imp}}(J, T, 2M) = F_{\mathrm{imp}}(J, T)$
for $0 < J < \sqrt{2}$ and $T > 0$ (Eqs. (7)–(8)). -/
theorem tendsto_discreteImpurityFreeEnergy {J T : ℝ} (hJ0 : 0 < J) (hJ2 : J < Real.sqrt 2)
    (hT : 0 < T) :
    Tendsto (discreteImpurityFreeEnergy J T) atTop (nhds (impurityFreeEnergy J T)) := by
  have hJsq := sq_lt_two_of_lt_sqrt hJ0.le hJ2
  rw [impurityFreeEnergy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hJ2.le)),
    add_zero, scatteringImpurityFreeEnergy_eq_ibp hJ0 hJ2 hT]
  have hsum_lim := tendsto_riemannSum_phaseShift hJsq.ne hT (fun M ↦ M)
    (Eventually.of_forall fun M ↦ ⟨Nat.sub_le M 1, le_rfl⟩)
    (fun M j ↦ quantizedMomentum J (2 * M) j)
    (Eventually.of_forall fun M j hj ↦ by
      obtain ⟨h1, h2⟩ := quantizedMomentum_spec hJ0 hJ2 (N := 2 * M) (Finset.mem_Icc.mp hj).1
        (by have := (Finset.mem_Icc.mp hj).2; omega)
      exact ⟨h1, by push_cast at h2; exact h2⟩)
    (Eventually.of_forall fun M j hj ↦ by
      exact_mod_cast abs_quantizedMomentum_sub_uncoupledMomentum_le hJ0 hJ2
        (Finset.mem_Icc.mp hj).1 (N := 2 * M) (by have := (Finset.mem_Icc.mp hj).2; omega))
  have hmul := hsum_lim.const_mul T; rw [← mul_assoc, mul_one_div] at hmul
  refine ((tendsto_const_nhds (x := -T * Real.log 2)).add hmul).congr fun M ↦ ?_
  have hnot : ¬(1 ≤ M ∧ 2 + 2 / (2 * (M : ℝ)) < J ^ 2) := fun ⟨_, h⟩ ↦
    by linarith [show (0 : ℝ) ≤ 2 / (2 * (M : ℝ)) by positivity]
  rw [discreteImpurityFreeEnergy_def, discreteUncoupledFreeEnergy_def,
    discreteCoupledFreeEnergy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
    discreteBulkFreeEnergy_def]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
/-- Thermodynamic limit $\lim_{M \to \infty} F_{\mathrm{imp}}(J, T, 2M) = F_{\mathrm{imp}}(J, T)$
for $J > \sqrt{2}$ and $T > 0$ (Eqs. (7)–(8), including the boundary bound mode). -/
theorem tendsto_discreteImpurityFreeEnergy_gt_sqrt_two {J T : ℝ} (hJ2 : Real.sqrt 2 < J)
    (hT : 0 < T) :
    Tendsto (discreteImpurityFreeEnergy J T) atTop (nhds (impurityFreeEnergy J T)) := by
  have hJ0 : 0 < J := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hJ2
  have hJsq := two_lt_sq_of_sqrt_lt hJ2
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / (J ^ 2 - 2))
  have hev : ∀ᶠ M : ℕ in atTop, 1 ≤ M ∧ 2 + 2 / (2 * (M : ℝ)) < J ^ 2 := by
    refine eventually_atTop.mpr ⟨max M₀ 1, fun M hM ↦ ⟨(le_max_right _ _).trans hM, ?_⟩⟩
    have hlt := (div_lt_iff₀ (sub_pos.mpr hJsq)).mp
      (lt_of_lt_of_le hM₀ (Nat.cast_le.mpr ((le_max_left _ _).trans hM)))
    rw [show (2 : ℝ) / (2 * (M : ℝ)) = 1 / (M : ℝ) by ring, ← lt_sub_iff_add_lt',
      div_lt_iff₀ (Nat.cast_pos.mpr ((le_max_right M₀ 1).trans hM))]; linarith
  have hzero_lim : Tendsto (fun M : ℕ ↦
      -T * (Real.log 2 - modeFreeEnergy T (uncoupledMomentum (2 * M) M))) atTop (nhds 0) := by
    have hkM : Tendsto (fun M : ℕ ↦ uncoupledMomentum (2 * M) M) atTop (nhds (Real.pi / 2)) := by
      have hsub : Tendsto (fun M : ℕ ↦ Real.pi / 2 - Real.pi / (2 * (2 * (M : ℝ) + 1)))
          atTop (nhds (Real.pi / 2 - 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add
          tendsto_const_nhds).const_mul_atTop two_pos))
      rw [sub_zero] at hsub
      exact hsub.congr fun M ↦ by rw [uncoupledMomentum_def]; push_cast; field_simp; ring
    simpa [modeFreeEnergy_pi_div_two] using ((tendsto_const_nhds (x := Real.log 2)).sub
      ((continuous_modeFreeEnergy T).tendsto _ |>.comp hkM)).const_mul (-T)
  have hsum_lim := tendsto_riemannSum_phaseShift hJsq.ne' hT (fun M ↦ M - 1)
    (Eventually.of_forall fun M ↦ ⟨le_rfl, Nat.sub_le M 1⟩)
    (fun M j ↦ quantizedMomentumSupercritical J (2 * M) j)
    (hev.mono fun M ⟨_, hJM⟩ j hj ↦ by
      obtain ⟨h1, h2⟩ := quantizedMomentumSupercritical_spec (by omega : 1 ≤ 2 * M)
        (by push_cast; exact hJM) (Finset.mem_Icc.mp hj).1
        (by have := (Finset.mem_Icc.mp hj).2; omega)
      exact ⟨h1, by push_cast at h2; exact h2⟩)
    (hev.mono fun M ⟨_, hJM⟩ j hj ↦ by
      exact_mod_cast abs_quantizedMomentumSupercritical_sub_uncoupledMomentum_le
        (by omega : 1 ≤ 2 * M) (by push_cast; exact hJM) (Finset.mem_Icc.mp hj).1
        (by have := (Finset.mem_Icc.mp hj).2; omega))
  have hscatt_lim := hsum_lim.const_mul T; rw [← mul_assoc, mul_one_div] at hscatt_lim
  rw [← scatteringImpurityFreeEnergy_eq_ibp_gt_sqrt_two hJ2 hT] at hscatt_lim
  have hbnd_lim : Tendsto (discreteBoundFreeEnergy J T) atTop
      (nhds (boundModeFreeEnergy J T)) := by
    have hE := (tendsto_two_mul_cosh_boundModeDecay hJ2).comp
      (tendsto_atTop_mono (fun M : ℕ ↦ show M ≤ 2 * M by omega) tendsto_id)
    have hcont : Continuous fun x : ℝ ↦ -T * Real.log (1 + Real.exp (-x / T)) :=
      continuous_const.mul ((by fun_prop : Continuous fun x : ℝ ↦
        1 + Real.exp (-x / T)).log fun _ ↦ one_add_exp_ne_zero _)
    rw [boundModeFreeEnergy_def, boundModeEnergy_def]
    exact ((hcont.tendsto _).comp hE).congr' (hev.mono fun M hM ↦ by
      dsimp only [Function.comp_apply]
      rw [discreteBoundFreeEnergy_def, ite_eq_left_iff.mpr (fun h ↦ absurd hM h)])
  rw [impurityFreeEnergy_def, ite_eq_left_iff.mpr (fun h ↦ absurd hJ2 h)]
  have htot := (hzero_lim.add hscatt_lim).add hbnd_lim; rw [zero_add] at htot
  refine htot.congr' (hev.mono fun M ⟨hM1, hJM⟩ ↦ ?_)
  have hsplit : ∑ j ∈ Finset.Icc 1 M, modeFreeEnergy T (uncoupledMomentum (2 * M) j) =
      (∑ j ∈ Finset.Icc 1 (M - 1), modeFreeEnergy T (uncoupledMomentum (2 * M) j)) +
        modeFreeEnergy T (uncoupledMomentum (2 * M) M) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM1]
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos _), Nat.sub_add_cancel hM1]
  rw [discreteImpurityFreeEnergy_def, discreteUncoupledFreeEnergy_def,
    discreteCoupledFreeEnergy_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hM1, hJM⟩ h),
    discreteBulkFreeEnergy_def, discreteBoundFreeEnergy_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hM1, hJM⟩ h), hsplit]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring

/-! ### 4. Sommerfeld Integrals, Low-Temperature Asymptotics, and $g$-Theorem Flow -/
private lemma integrableOn_log_one_add_exp_neg_two :
    IntegrableOn (fun x : ℝ ↦ Real.log (1 + Real.exp (-2 * x))) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).mono'
    (Continuous.log (by fun_prop) fun _ ↦ one_add_exp_ne_zero _).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x _ ↦ by
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-2 * x)]))]
      exact log_one_add_exp_le_exp _)
private lemma integrableOn_two_mul_x_div_one_add_exp_two_mul_x :
    IntegrableOn (fun x : ℝ ↦ (2 * x) / (Real.exp (2 * x) + 1)) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul 2).mono'
    (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      refine (div_le_div₀ (by positivity) (show 2 * x ≤ 2 * Real.exp x by
        linarith [Real.add_one_le_exp x]) (Real.exp_pos _) (by linarith)).trans_eq ?_
      rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring)
/-- Fermi–Dirac moment integral
$\int_0^\infty \frac{2x}{e^{2x} + 1}\,dx = \frac{\pi^2}{24}$ (`main.tex:279–284`). -/
theorem integral_two_mul_x_div_one_add_exp_two_mul_x :
    ∫ x in Ioi (0 : ℝ), (2 * x) / (Real.exp (2 * x) + 1) = Real.pi ^ 2 / 24 := by
  have hcomp := integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ (2 * x) / (Real.exp (2 * x) + 1)) 0 Real.pi_pos
  rw [mul_zero, smul_eq_mul, show ∫ t in Ioi (0 : ℝ), (2 * (Real.pi * t)) /
      (Real.exp (2 * (Real.pi * t)) + 1) = (2 * Real.pi) * (1 / 48) by
    rw [← Real.integral_t_div_exp_two_pi_add_one, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf,
    eq_comm, inv_mul_eq_iff_eq_mul₀ Real.pi_ne_zero] at hcomp
  exact hcomp.trans (by ring)
/-- Sommerfeld integral $\int_0^\infty \ln(1 + e^{-2x})\,dx = \frac{\pi^2}{24}$ (Eq. (9)). -/
theorem integral_log_one_add_exp_neg_two :
    ∫ x in Ioi (0 : ℝ), Real.log (1 + Real.exp (-2 * x)) = Real.pi ^ 2 / 24 := by
  let g (x : ℝ) : ℝ := x * Real.log (1 + Real.exp (-2 * x))
  have hderiv (x : ℝ) : HasDerivAt g (Real.log (1 + Real.exp (-2 * x)) -
      (2 * x) / (Real.exp (2 * x) + 1)) x := by
    refine ((hasDerivAt_id x).mul
      (hasDerivAt_log_one_add_exp ((hasDerivAt_id x).const_mul (-2 : ℝ)))).congr_deriv ?_
    simp only [id_eq, one_mul, neg_mul, neg_neg, add_comm 1 (Real.exp (2 * x))]; ring
  have hg_lim : Tendsto g atTop (nhds 0) := squeeze_zero'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x (hx : 0 < x) ↦
      mul_nonneg hx.le (Real.log_nonneg (by linarith [Real.exp_pos (-2 * x)])))
    ((eventually_gt_atTop (0 : ℝ)).mono fun x (hx : 0 < x) ↦
      mul_le_mul_of_nonneg_left (log_one_add_exp_le_exp _) hx.le)
    (by simpa only [mul_zero] using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop two_pos)).const_mul (1 / 2 : ℝ)).congr fun x ↦ by
          simp only [Function.comp_apply, pow_one, id_eq, neg_mul]; ring)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x)
    (integrableOn_log_one_add_exp_neg_two.sub integrableOn_two_mul_x_div_one_add_exp_two_mul_x)
    hg_lim
  rw [show g 0 = 0 by simp [g], sub_zero, integral_sub integrableOn_log_one_add_exp_neg_two
    integrableOn_two_mul_x_div_one_add_exp_two_mul_x, sub_eq_zero] at hftc
  exact hftc.trans integral_two_mul_x_div_one_add_exp_two_mul_x
/-- Scaled fermionic entropy integral $\int_0^\infty s_{\mathrm{F}}(1, 2x)\,dx = \frac{\pi^2}{12}$
(`main.tex:279–284`). -/
theorem integral_fermiModeEntropy_one_two_mul :
    ∫ x in Ioi (0 : ℝ), fermiModeEntropy 1 (2 * x) = Real.pi ^ 2 / 12 := by
  have heq : (fun x : ℝ ↦ fermiModeEntropy 1 (2 * x)) = fun x ↦
      Real.log (1 + Real.exp (-2 * x)) + (2 * x) / (Real.exp (2 * x) + 1) := by
    ext x; rw [fermiModeEntropy_def]; simp only [div_one, neg_mul, add_comm 1 (Real.exp (2 * x))]
  rw [heq, integral_add integrableOn_log_one_add_exp_neg_two
      integrableOn_two_mul_x_div_one_add_exp_two_mul_x,
    integral_log_one_add_exp_neg_two, integral_two_mul_x_div_one_add_exp_two_mul_x]
  ring
private lemma x_sub_sin_le_half_sq {x : ℝ} (hx : 0 ≤ x) : x - Real.sin x ≤ x ^ 2 / 2 := by
  have hg₁ : MonotoneOn (fun t : ℝ ↦ t + Real.cos t - 1) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s + Real.cos s - 1) (1 - Real.sin t) t :=
        (((hasDerivAt_id t).add (Real.hasDerivAt_cos t)).sub_const 1).congr_deriv (by ring)
      rw [hd.deriv]; linarith [Real.sin_le_one t]
  have hg₂ : MonotoneOn (fun t : ℝ ↦ t ^ 2 / 2 + Real.sin t - t) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ by
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 + Real.sin s - s) (t + Real.cos t - 1) t :=
        ((((hasDerivAt_pow 2 t).div_const 2).add (Real.hasDerivAt_sin t)).sub
          (hasDerivAt_id t)).congr_deriv (by ring)
      rw [hd.deriv]; simpa using hg₁ (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht.le
  have h2 := hg₂ (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx; norm_num at h2; linarith
private lemma exp_neg_div_le {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    Real.exp (-(a / T)) ≤ T / a := by
  have h1 : a / T ≤ Real.exp (a / T) := by linarith [Real.add_one_le_exp (a / T)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) ha]
  nlinarith [div_mul_cancel₀ a hT.ne']
private lemma abs_phaseShiftDeriv_sub_pi_div_two_le {J : ℝ} (hJ0 : 0 < J) (hJ2 : J ^ 2 ≠ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ,
      |phaseShiftDeriv J (Real.pi / 2 - x) - phaseShiftDeriv J (Real.pi / 2)| ≤ K * x ^ 2 := by
  obtain ⟨m, hm, hden⟩ := phaseShiftDeriv_denom_pos_lower hJ0 hJ2
  refine ⟨|(2 - J ^ 2) * (J ^ 4 - (2 - J ^ 2) ^ 2)| / (J ^ 2 * m), by positivity, fun x ↦ ?_⟩
  let D : ℝ := (2 - J ^ 2) ^ 2 * Real.cos (Real.pi / 2 - x) ^ 2 +
    J ^ 4 * Real.sin (Real.pi / 2 - x) ^ 2
  have hD_pos : 0 < D := lt_of_lt_of_le hm (hden (Real.pi / 2 - x))
  have hdiff : phaseShiftDeriv J (Real.pi / 2 - x) - phaseShiftDeriv J (Real.pi / 2) =
      ((2 - J ^ 2) * (J ^ 4 - (2 - J ^ 2) ^ 2) * Real.sin x ^ 2) / (J ^ 2 * D) := by
    rw [phaseShiftDeriv_def, phaseShiftDeriv_pi_div_two hJ0.ne']
    change J ^ 2 * (2 - J ^ 2) / D - (2 - J ^ 2) / J ^ 2 = _
    field_simp [hD_pos.ne', hJ0.ne']; dsimp only [D]
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      show Real.cos x ^ 2 = 1 - Real.sin x ^ 2 by linarith [Real.sin_sq_add_cos_sq x]]; ring
  rw [hdiff, abs_div, abs_mul, abs_sq, abs_of_pos (mul_pos (sq_pos_of_pos hJ0) hD_pos)]
  have hsin2 : Real.sin x ^ 2 ≤ x ^ 2 := by
    simpa [abs_sq] using sq_le_sq.mpr (Real.abs_sin_le_abs (x := x))
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsin2 (abs_nonneg _))
    (mul_pos (sq_pos_of_pos hJ0) hm) (mul_le_mul_of_nonneg_left (hden _) (sq_nonneg J))).trans_eq
    (by ring)
private lemma abs_log_one_add_exp_neg_sub_le {y₁ y₂ : ℝ} (h12 : y₁ ≤ y₂) :
    |Real.log (1 + Real.exp (-y₁)) - Real.log (1 + Real.exp (-y₂))| ≤
      Real.exp (-y₁) * (y₂ - y₁) := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp
  · let φ (y : ℝ) : ℝ := Real.log (1 + Real.exp (-y))
    have hderiv (y : ℝ) : HasDerivAt φ (-1 / (1 + Real.exp y)) y := by
      simpa [φ, neg_neg] using hasDerivAt_log_one_add_exp ((hasDerivAt_id y).neg)
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope φ _ hlt
      (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt) fun y _ ↦ hderiv y
    have hEq : φ y₁ - φ y₂ = (1 / (1 + Real.exp ξ)) * (y₂ - y₁) := by
      linear_combination (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hs
    have hbound : 1 / (1 + Real.exp ξ) ≤ Real.exp (-y₁) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos y₁) (by linarith [Real.exp_le_exp.mpr hξ.1.le])
    rw [abs_of_nonneg (hEq ▸ mul_nonneg (by positivity) (sub_nonneg.mpr h12)), hEq]
    exact mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr h12)
private lemma abs_fermiModeEntropy_one_sub_le {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (h12 : y₁ ≤ y₂) :
    |fermiModeEntropy 1 y₁ - fermiModeEntropy 1 y₂| ≤ y₂ * Real.exp (-y₁) * (y₂ - y₁) := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp
  · let ψ (y : ℝ) : ℝ := fermiModeEntropy 1 y
    have hderiv (y : ℝ) : HasDerivAt ψ (-y * Real.exp y / (1 + Real.exp y) ^ 2) y := by
      have h1 := hasDerivAt_log_one_add_exp ((hasDerivAt_id y).neg)
      have h2 := (hasDerivAt_id y).div ((Real.hasDerivAt_exp y).const_add 1)
        (one_add_exp_ne_zero y)
      refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        simp [ψ, fermiModeEntropy_def])).congr_deriv ?_
      simp only [Pi.neg_apply, id_eq, neg_neg, one_mul]; field_simp [one_add_exp_ne_zero y]; ring
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope ψ _ hlt
      (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt) fun y _ ↦ hderiv y
    have hEq : ψ y₁ - ψ y₂ = (ξ * Real.exp ξ / (1 + Real.exp ξ) ^ 2) * (y₂ - y₁) := by
      linear_combination (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hs
    have hξ_pos : 0 < ξ := hy₁.trans_lt hξ.1
    have hbound : ξ * Real.exp ξ / (1 + Real.exp ξ) ^ 2 ≤ y₂ * Real.exp (-y₁) := calc
      ξ * Real.exp ξ / (1 + Real.exp ξ) ^ 2 ≤ ξ * Real.exp ξ / (Real.exp ξ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (Real.exp_pos ξ))
          (by nlinarith [Real.exp_pos ξ])
      _ = ξ * Real.exp (-ξ) := by
        rw [Real.exp_neg, sq, mul_div_mul_right _ _ (Real.exp_pos ξ).ne', div_eq_mul_inv]
      _ ≤ y₂ * Real.exp (-y₁) := mul_le_mul hξ.2.le
        (Real.exp_le_exp.mpr (by linarith [hξ.1])) (Real.exp_pos _).le (hy₁.trans h12)
    rw [abs_of_nonneg (hEq ▸ mul_nonneg (by positivity) (sub_nonneg.mpr h12)), hEq]
    exact mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr h12)
private lemma fermiModeEntropy_one_le {y : ℝ} (hy : 0 ≤ y) :
    fermiModeEntropy 1 y ≤ 3 * Real.exp (-y / 2) := by
  rw [fermiModeEntropy_def, div_one, div_one]
  have h2 : y / (1 + Real.exp y) ≤ 2 * Real.exp (-y / 2) := by
    rw [div_le_iff₀ (by positivity)]
    have hexp : Real.exp (-y / 2) * Real.exp y = Real.exp (y / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.add_one_le_exp (y / 2), Real.exp_pos (-y / 2)]
  linarith [(log_one_add_exp_le_exp _).trans (Real.exp_le_exp.mpr (by linarith) :
    Real.exp (-y) ≤ Real.exp (-y / 2))]
private lemma integrableOn_pow_mul_exp_neg_mul (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-b * x)) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := b)
    (by exact_mod_cast (by omega : (-1 : ℤ) < n)) one_pos hb).congr_fun
    (fun x (hx : 0 < x) ↦ by simp [Real.rpow_natCast, Real.rpow_one]) measurableSet_Ioi
private lemma norm_setIntegral_Ioc_le_Ioi {a : ℝ} {F G : ℝ → ℝ}
    (hG_int : IntegrableOn G (Ioi 0)) (hG_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ G u)
    (hFG : ∀ u ∈ Ioc (0 : ℝ) a, ‖F u‖ ≤ G u) :
    ‖∫ u in Ioc 0 a, F u‖ ≤ ∫ u in Ioi (0 : ℝ), G u :=
  (norm_integral_le_of_norm_le (hG_int.mono_set Ioc_subset_Ioi_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hFG u hu)).trans
    (setIntegral_mono_set hG_int ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
      hG_nn u hu) (Eventually.of_forall Ioc_subset_Ioi_self))
private lemma intervalIntegral_halfPi_eq_mul_Ioc (g : ℝ → ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ k in (0 : ℝ)..(Real.pi / 2), g k =
      T * ∫ u in Ioc 0 (Real.pi / (2 * T)), g (Real.pi / 2 - T * u) := by
  have hsub := intervalIntegral.integral_comp_sub_mul (f := g) (d := Real.pi / 2) hT.ne'
    (a := 0) (b := Real.pi / (2 * T))
  rw [mul_zero, sub_zero, smul_eq_mul,
    show Real.pi / 2 - T * (Real.pi / (2 * T)) = 0 by field_simp [hT.ne']; ring,
    intervalIntegral.integral_of_le (by positivity : 0 ≤ Real.pi / (2 * T))] at hsub
  rw [hsub, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
private lemma pow_three_div_six_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 3 / 6 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h; nlinarith [sq_nonneg u]
private lemma fermiModeEntropy_le_quadratic {T E : ℝ} (hT : 0 < T) (hTE : T < E) :
    fermiModeEntropy T E ≤ (12 / E ^ 2) * T ^ 2 := by
  let u : ℝ := E / T; have hu : 1 < u := (one_lt_div hT).mpr hTE
  have hexp := pow_three_div_six_le_exp (by positivity : 0 ≤ u)
  have h1 : Real.exp (-u) ≤ 6 / u ^ 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]; nlinarith
  have h2 : u / (1 + Real.exp u) ≤ 6 / u ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [fermiModeEntropy_def, show -E / T = -u by ring]
  exact (add_le_add ((log_one_add_exp_le_exp _).trans h1) h2).trans_eq
    (by dsimp only [u]; field_simp [(hT.trans hTE).ne', hT.ne']; ring)
private lemma abs_boundModeFreeEnergy_le {J T : ℝ} (hJ2 : Real.sqrt 2 < J) (hT : 0 < T) :
    |boundModeFreeEnergy J T| ≤ (6 / boundModeEnergy J ^ 3) * T ^ 4 := by
  let E := boundModeEnergy J; have hE : 0 < E := boundModeEnergy_pos hJ2
  let u : ℝ := E / T; have hexp := pow_three_div_six_le_exp (by positivity : 0 ≤ u)
  have hle : Real.exp (-E / T) ≤ (6 / E ^ 3) * T ^ 3 := by
    rw [show -E / T = -u by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos u)]
    have h6 : 1 ≤ (6 / u ^ 3) * Real.exp u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (div_pos hE hT) 3)]; linarith
    rwa [show (6 / E ^ 3) * T ^ 3 = 6 / u ^ 3 by dsimp only [u]; field_simp [hE.ne', hT.ne']]
  rw [boundModeFreeEnergy_def, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hT.le
    (Real.log_nonneg (by linarith [Real.exp_pos (-E / T)])))]
  exact (mul_le_mul_of_nonneg_left (log_one_add_exp_le_exp _) hT.le).trans
    ((mul_le_mul_of_nonneg_left hle hT.le).trans_eq (by ring))
private lemma sin_scaled_bounds {T u : ℝ} (hT : 0 < T) (hu : u ∈ Ioc 0 (Real.pi / (2 * T))) :
    (4 / Real.pi) * u ≤ (2 / T) * Real.sin (T * u) ∧
      (2 / T) * Real.sin (T * u) ≤ 2 * u ∧ 2 * u - (2 / T) * Real.sin (T * u) ≤ T * u ^ 2 := by
  have hTu_nn : 0 ≤ T * u := (mul_pos hT hu.1).le
  have hTu_le : T * u ≤ Real.pi / 2 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * T)).mp hu.2]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (Real.mul_le_sin hTu_nn hTu_le)
      (div_nonneg zero_le_two hT.le), show (2 / T) * ((2 / Real.pi) * (T * u)) =
        (4 / Real.pi) * u by field_simp [hT.ne']; ring]
  · nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le hTu_nn) (div_nonneg zero_le_two hT.le),
      show (2 / T) * (T * u) = 2 * u by field_simp [hT.ne']]
  · nlinarith [mul_le_mul_of_nonneg_left (x_sub_sin_le_half_sq hTu_nn)
      (div_nonneg zero_le_two hT.le), show (2 / T) * (T * u - Real.sin (T * u)) =
        2 * u - (2 / T) * Real.sin (T * u) by field_simp [hT.ne'],
      show (2 / T) * ((T * u) ^ 2 / 2) = T * u ^ 2 by field_simp [hT.ne']]
private lemma lowTemp_phaseShift_integral_diff_le {J T : ℝ} (hJ0 : 0 < J) (hJsq : J ^ 2 ≠ 2)
    (hT : 0 < T) (hT1 : T < 1) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK : ∀ x : ℝ, |phaseShiftDeriv J (Real.pi / 2 - x) - phaseShiftDeriv J (Real.pi / 2)| ≤
      K * x ^ 2)
    {φ g B D : ℝ → ℝ} {I_val C_tail : ℝ} (hφ : Continuous φ) (hg_int : IntegrableOn g (Ioi 0))
    (hI : ∫ u in Ioi (0 : ℝ), g u = I_val) (hB_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ B u)
    (hD_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ D u)
    (hB_int : IntegrableOn (fun u : ℝ ↦ u ^ 2 * B u) (Ioi 0)) (hD_int : IntegrableOn D (Ioi 0))
    (hφ_bd : ∀ u ∈ Ioc (0 : ℝ) (Real.pi / (2 * T)), |φ (Real.pi / 2 - T * u)| ≤ B u)
    (hφ_diff : ∀ u ∈ Ioc (0 : ℝ) (Real.pi / (2 * T)), |φ (Real.pi / 2 - T * u) - g u| ≤ T * D u)
    (hTail : ‖∫ u in Ioi (Real.pi / (2 * T)), g u‖ ≤ C_tail * T) :
    ‖(1 / Real.pi) * (∫ k in (0 : ℝ)..(Real.pi / 2), φ k * phaseShiftDeriv J k) -
        (I_val / (Real.pi * kondoTemp J)) * T‖ ≤
      ((K * (∫ u in Ioi (0 : ℝ), u ^ 2 * B u) +
        |phaseShiftDeriv J (Real.pi / 2)| * (∫ u in Ioi (0 : ℝ), D u) +
        |phaseShiftDeriv J (Real.pi / 2)| * C_tail) / Real.pi) * T ^ 2 := by
  let d₀ := phaseShiftDeriv J (Real.pi / 2); let a : ℝ := Real.pi / (2 * T)
  let F (u : ℝ) : ℝ := φ (Real.pi / 2 - T * u) * phaseShiftDeriv J (Real.pi / 2 - T * u)
  let G (u : ℝ) : ℝ := g u * d₀; let G_dom (u : ℝ) : ℝ := K * (u ^ 2 * B u) + |d₀| * D u
  have hF_int : IntegrableOn F (Ioc 0 a) := ((hφ.comp (by fun_prop)).mul
    ((continuous_phaseShiftDeriv hJ0 hJsq).comp (by fun_prop))).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  have hG_int : IntegrableOn G (Ioi 0) := hg_int.mul_const d₀
  have hG_dom_int : IntegrableOn G_dom (Ioi 0) := (hB_int.const_mul K).add (hD_int.const_mul |d₀|)
  have hsplit : ∫ u in Ioi (0 : ℝ), G u = (∫ u in Ioc 0 a, G u) + ∫ u in Ioi a, G u := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hG_int.mono_set Ioc_subset_Ioi_self) (hG_int.mono_set (Ioi_subset_Ioi (by positivity))),
      Ioc_union_Ioi_eq_Ioi (by positivity)]
  have hdiff : (∫ u in Ioc 0 a, F u) - I_val * d₀ =
      (∫ u in Ioc 0 a, (F u - G u)) - ∫ u in Ioi a, G u := by
    rw [← show ∫ u in Ioi (0 : ℝ), G u = I_val * d₀ by dsimp only [G]; rw [integral_mul_const, hI],
      hsplit, ← sub_sub, ← integral_sub hF_int (hG_int.mono_set Ioc_subset_Ioi_self)]
  have h1 : ‖∫ u in Ioc 0 a, (F u - G u)‖ ≤ (∫ u in Ioi (0 : ℝ), G_dom u) * T := by
    refine (norm_setIntegral_Ioc_le_Ioi (hG_dom_int.const_mul T)
      (fun u hu ↦ mul_nonneg hT.le (add_nonneg (mul_nonneg hK_nn (mul_nonneg (sq_nonneg u)
        (hB_nn u hu))) (mul_nonneg (abs_nonneg d₀) (hD_nn u hu)))) fun u hu ↦ ?_).trans_eq
      (by rw [integral_const_mul, mul_comm])
    rw [Real.norm_eq_abs, show F u - G u =
        φ (Real.pi / 2 - T * u) * (phaseShiftDeriv J (Real.pi / 2 - T * u) - d₀) +
        (φ (Real.pi / 2 - T * u) - g u) * d₀ by dsimp only [F, G]; ring]
    have hA : |φ (Real.pi / 2 - T * u) * (phaseShiftDeriv J (Real.pi / 2 - T * u) - d₀)| ≤
        T * (K * (u ^ 2 * B u)) := by
      rw [abs_mul]
      have hT2 : (T * u) ^ 2 ≤ T * u ^ 2 := (mul_pow T u 2).trans_le
        (mul_le_mul_of_nonneg_right (by nlinarith : T ^ 2 ≤ T) (sq_nonneg u))
      exact (mul_le_mul (hφ_bd u hu) ((hK (T * u)).trans (mul_le_mul_of_nonneg_left hT2 hK_nn))
        (abs_nonneg _) (hB_nn u hu.1)).trans_eq (by ring)
    have hB : |(φ (Real.pi / 2 - T * u) - g u) * d₀| ≤ T * (|d₀| * D u) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hφ_diff u hu) (abs_nonneg d₀)).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add hA hB).trans_eq (by dsimp only [G_dom]; ring))
  have h2 : ‖∫ u in Ioi a, G u‖ ≤ (|d₀| * C_tail) * T := by
    dsimp only [G]; rw [integral_mul_const, norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hTail (abs_nonneg d₀)).trans_eq (by ring)
  have hEq : (1 / Real.pi) * (∫ k in (0 : ℝ)..(Real.pi / 2), φ k * phaseShiftDeriv J k) -
      (I_val / (Real.pi * kondoTemp J)) * T =
      (T / Real.pi) * ((∫ u in Ioc 0 a, F u) - I_val * d₀) := by
    rw [intervalIntegral_halfPi_eq_mul_Ioc _ hT]; dsimp only [F, a, d₀]
    rw [phaseShiftDeriv_pi_div_two hJ0.ne', kondoTemp_def]
    field_simp [hT.ne', hJ0.ne', sub_ne_zero.mpr hJsq, Real.pi_ne_zero]
  have hG_int_eq : ∫ u in Ioi (0 : ℝ), G_dom u = K * (∫ u in Ioi (0 : ℝ), u ^ 2 * B u) +
      |d₀| * (∫ u in Ioi (0 : ℝ), D u) := by
    dsimp only [G_dom]; rw [integral_add (hB_int.const_mul K) (hD_int.const_mul |d₀|),
      integral_const_mul, integral_const_mul]
  have h12 : ‖(∫ u in Ioc 0 a, F u - G u) - ∫ u in Ioi a, G u‖ ≤
      ((∫ u in Ioi (0 : ℝ), G_dom u) + |d₀| * C_tail) * T :=
    (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  rw [hEq, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ T / Real.pi), hdiff]
  exact (mul_le_mul_of_nonneg_left h12 (by positivity)).trans_eq (by rw [hG_int_eq]; ring)
/-- Universal $\mathcal{O}(T^3)$ low-temperature Sommerfeld expansion (Eq. (9)) for all
$J > 0$, $J \ne \sqrt{2}$:
$F_{\mathrm{imp}}(J, T) = -\frac{T}{2}\ln 2 - \frac{\pi}{24 T_K} T^2 + \mathcal{O}(T^3)$
as $T \to 0^+$. -/
theorem isBigO_impurityFreeEnergy_lowTemp {J : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2) :
    (fun T : ℝ ↦ impurityFreeEnergy J T -
        (-(T / 2) * Real.log 2 - (Real.pi / (24 * kondoTemp J)) * T ^ 2))
      =O[nhdsWithin 0 (Ioi 0)] (fun T : ℝ ↦ T ^ 3) := by
  have hJsq := sq_ne_two_of_ne_sqrt hJ0 hJne
  obtain ⟨K, hK_nn, hK⟩ := abs_phaseShiftDeriv_sub_pi_div_two_le hJ0 hJsq
  let d₀ := phaseShiftDeriv J (Real.pi / 2)
  let B (u : ℝ) : ℝ := Real.exp (-(4 / Real.pi) * u)
  let D (u : ℝ) : ℝ := u ^ 2 * Real.exp (-(4 / Real.pi) * u)
  have hD_int : IntegrableOn D (Ioi 0) :=
    integrableOn_pow_mul_exp_neg_mul 2 (by positivity : 0 < 4 / Real.pi)
  let C_scatt := (K * (∫ u in Ioi (0 : ℝ), u ^ 2 * B u) + |d₀| * (∫ u in Ioi (0 : ℝ), D u) +
    |d₀| * (1 / (2 * Real.pi))) / Real.pi
  let C_bnd := if Real.sqrt 2 < J then 6 / boundModeEnergy J ^ 3 else 0
  refine IsBigO.of_bound (C_scatt + C_bnd) ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
    with T (hT1 : T < 1) (hT : 0 < T)
  let a : ℝ := Real.pi / (2 * T)
  have hTail : ‖∫ u in Ioi a, Real.log (1 + Real.exp (-2 * u))‖ ≤ (1 / (2 * Real.pi)) * T := by
    have h_exp : ∫ u in Ioi a, Real.exp (-2 * u) = Real.exp (-Real.pi / T) / 2 := by
      rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) a, neg_div_neg_eq]
      congr 2; dsimp only [a]; field_simp [hT.ne']
    refine (norm_integral_le_of_norm_le (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) a)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ by
        rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-2 * u)]))]
        exact log_one_add_exp_le_exp _)).trans ?_
    rw [h_exp]
    exact (div_le_div_of_nonneg_right (by simpa [neg_div] using exp_neg_div_le Real.pi_pos hT)
      (by norm_num)).trans_eq (by ring)
  have hscatt_bd := lowTemp_phaseShift_integral_diff_le hJ0 hJsq hT hT1 hK_nn hK (B := B)
    (D := D) (continuous_modeFreeEnergy T) integrableOn_log_one_add_exp_neg_two
    integral_log_one_add_exp_neg_two (fun u _ ↦ (Real.exp_pos _).le)
    (fun u hu ↦ mul_nonneg (sq_nonneg u) (Real.exp_pos _).le) hD_int hD_int
    (fun u hu ↦ by
      obtain ⟨hy12, _, _⟩ := sin_scaled_bounds hT hu
      rw [abs_of_pos (modeFreeEnergy_pos _ _), modeFreeEnergy_def, Real.cos_pi_div_two_sub,
        show -2 * Real.sin (T * u) / T = -((2 / T) * Real.sin (T * u)) by ring]
      exact (log_one_add_exp_le_exp _).trans
        (Real.exp_le_exp.mpr ((neg_le_neg hy12).trans_eq (by ring))))
    (fun u hu ↦ by
      obtain ⟨hy12, hy_le, hy_diff⟩ := sin_scaled_bounds hT hu
      have habs : |Real.log (1 + Real.exp (-((2 / T) * Real.sin (T * u)))) -
          Real.log (1 + Real.exp (-2 * u))| ≤
          Real.exp (-((2 / T) * Real.sin (T * u))) * (2 * u - (2 / T) * Real.sin (T * u)) := by
        simpa [neg_mul] using abs_log_one_add_exp_neg_sub_le hy_le
      have hexp : Real.exp (-((2 / T) * Real.sin (T * u))) ≤ B u :=
        Real.exp_le_exp.mpr ((neg_le_neg hy12).trans_eq (by ring))
      rw [modeFreeEnergy_def, Real.cos_pi_div_two_sub,
        show -2 * Real.sin (T * u) / T = -((2 / T) * Real.sin (T * u)) by ring]
      exact (habs.trans (mul_le_mul hexp hy_diff (sub_nonneg.mpr hy_le)
        (Real.exp_pos _).le)).trans_eq (by dsimp only [B, D]; ring)) hTail
  have hscatt_bd' : ‖scatteringImpurityFreeEnergy J T -
      (-(T / 2) * Real.log 2 - (Real.pi / (24 * kondoTemp J)) * T ^ 2)‖ ≤ C_scatt * T ^ 3 := by
    rw [show scatteringImpurityFreeEnergy J T -
        (-(T / 2) * Real.log 2 - (Real.pi / (24 * kondoTemp J)) * T ^ 2) =
        -T * ((1 / Real.pi) * (∫ k in (0 : ℝ)..(Real.pi / 2),
          modeFreeEnergy T k * phaseShiftDeriv J k) -
          ((Real.pi ^ 2 / 24) / (Real.pi * kondoTemp J)) * T) by
        rw [scatteringImpurityFreeEnergy_def]; field_simp [Real.pi_ne_zero]; ring,
      norm_mul, norm_neg, Real.norm_of_nonneg hT.le]
    exact (mul_le_mul_of_nonneg_left hscatt_bd hT.le).trans_eq (by dsimp only [C_scatt, d₀]; ring)
  have hbnd_bd : ‖if Real.sqrt 2 < J then boundModeFreeEnergy J T else 0‖ ≤ C_bnd * T ^ 3 := by
    dsimp only [C_bnd]; split_ifs with hgt
    · have hT43 : T ^ 4 ≤ T ^ 3 := by
        rw [show T ^ 4 = T * T ^ 3 by ring]; exact mul_le_of_le_one_left (pow_nonneg hT.le 3) hT1.le
      exact (Real.norm_eq_abs _ ▸ abs_boundModeFreeEnergy_le hgt hT).trans
        (mul_le_mul_of_nonneg_left hT43
          (div_nonneg (by norm_num) (pow_nonneg (boundModeEnergy_pos hgt).le 3)))
    · simp
  rw [impurityFreeEnergy_def, add_sub_right_comm, Real.norm_of_nonneg (pow_nonneg hT.le 3)]
  exact (norm_add_le _ _).trans ((add_le_add hscatt_bd' hbnd_bd).trans_eq (by ring))
/-- Low-temperature Sommerfeld expansion (Eq. (9), all $J > 0$, $J \ne \sqrt{2}$):
$F_{\mathrm{imp}}(J, T) = -\frac{T}{2}\ln 2 - \frac{\pi}{24 T_K} T^2 + o(T^2)$ as $T \to 0^+$. -/
theorem tendsto_impurityFreeEnergy_lowTemp {J : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2) :
    Tendsto (fun T ↦ (impurityFreeEnergy J T -
        (-(T / 2) * Real.log 2 - (Real.pi / (24 * kondoTemp J)) * T ^ 2)) / T ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨C, hC⟩ := (isBigO_impurityFreeEnergy_lowTemp hJ0 hJne).bound
  refine squeeze_zero_norm' (a := fun T : ℝ ↦ C * T) ?_
    (by simpa using ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul C)
  filter_upwards [hC, self_mem_nhdsWithin] with T hT_bd (hT : 0 < T)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hT), div_le_iff₀ (sq_pos_of_pos hT)]
  exact (by rwa [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hT.le 3)] at hT_bd :
    |_| ≤ C * T ^ 3).trans_eq (by ring)
/-- IR free-energy slope $\lim_{T \to 0^+} F_{\mathrm{imp}}(J, T) / T = -\ln \sqrt{2}$
for all $J > 0$, $J \ne \sqrt{2}$. -/
theorem tendsto_impurityFreeEnergy_div_T_nhdsGT_zero {J : ℝ} (hJ0 : 0 < J)
    (hJne : J ≠ Real.sqrt 2) : Tendsto (fun T ↦ impurityFreeEnergy J T / T)
      (nhdsWithin 0 (Ioi 0)) (nhds (-Real.log (Real.sqrt 2))) := by
  have hid : Tendsto (fun T : ℝ ↦ T) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := ((hid.mul (tendsto_impurityFreeEnergy_lowTemp hJ0 hJne)).sub
    (by simpa using hid.const_mul (Real.pi / (24 * kondoTemp J)))).add_const
      (-(1 / 2 * Real.log 2))
  rw [zero_mul, sub_self, zero_add] at hlim; rw [log_sqrt_two_eq]
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  field_simp [hT.ne']; ring
/-- Universal low-temperature impurity entropy expansion (`main.tex:279, 283` and `S.pdf` inset)
for all $J > 0$, $J \ne \sqrt{2}$:
$S_{\mathrm{imp}}(J, T) = \frac{1}{2}\ln 2 + \frac{\pi}{12 T_K} T + \mathcal{O}(T^2)$
as $T \to 0^+$. -/
theorem isBigO_impurityEntropy_lowTemp {J : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2) :
    (fun T : ℝ ↦ impurityEntropy J T -
        ((1 / 2) * Real.log 2 + (Real.pi / (12 * kondoTemp J)) * T))
      =O[nhdsWithin 0 (Ioi 0)] (fun T : ℝ ↦ T ^ 2) := by
  have hJsq := sq_ne_two_of_ne_sqrt hJ0 hJne
  obtain ⟨K, hK_nn, hK⟩ := abs_phaseShiftDeriv_sub_pi_div_two_le hJ0 hJsq
  let d₀ := phaseShiftDeriv J (Real.pi / 2)
  let B (u : ℝ) : ℝ := 3 * Real.exp (-(2 / Real.pi) * u)
  let D (u : ℝ) : ℝ := 2 * (u ^ 3 * Real.exp (-(4 / Real.pi) * u))
  have hB_int : IntegrableOn (fun u : ℝ ↦ u ^ 2 * B u) (Ioi 0) := IntegrableOn.congr_fun
    ((integrableOn_pow_mul_exp_neg_mul 2 (by positivity : 0 < 2 / Real.pi)).const_mul 3)
    (fun u _ ↦ by dsimp only [B]; ring) measurableSet_Ioi
  have hD_int : IntegrableOn D (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul 3 (by positivity : 0 < 4 / Real.pi)).const_mul 2
  have hg_int : IntegrableOn (fun x : ℝ ↦ fermiModeEntropy 1 (2 * x)) (Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_log_one_add_exp_neg_two.add
      integrableOn_two_mul_x_div_one_add_exp_two_mul_x) (fun x _ ↦ by
        dsimp only [Pi.add_apply]; rw [fermiModeEntropy_def]
        simp only [div_one, neg_mul, add_comm 1 (Real.exp (2 * x))]) measurableSet_Ioi
  let C_scatt := (K * (∫ u in Ioi (0 : ℝ), u ^ 2 * B u) + |d₀| * (∫ u in Ioi (0 : ℝ), D u) +
    |d₀| * (6 / Real.pi)) / Real.pi
  let C_bnd := if Real.sqrt 2 < J then 12 / boundModeEnergy J ^ 2 else 0
  let threshold := min 1 (if Real.sqrt 2 < J then boundModeEnergy J else 1)
  have hthresh_pos : 0 < threshold := lt_min one_pos
    (by split_ifs with hgt; exacts [boundModeEnergy_pos hgt, one_pos])
  refine IsBigO.of_bound (C_scatt + C_bnd) ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hthresh_pos), self_mem_nhdsWithin]
    with T hT_lt (hT : 0 < T)
  have hT1 : T < 1 := lt_of_lt_of_le hT_lt (min_le_left _ _)
  let a : ℝ := Real.pi / (2 * T)
  have hTail : ‖∫ u in Ioi a, fermiModeEntropy 1 (2 * u)‖ ≤ (6 / Real.pi) * T := by
    have h_exp : ∫ u in Ioi a, Real.exp (-1 * u) = Real.exp (-(Real.pi / 2) / T) := by
      rw [integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a, neg_div_neg_eq, div_one]
      congr 1; dsimp only [a]; field_simp [hT.ne']
    refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0)
      a).const_mul 3) ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : a < u) ↦ by
        have hu0 : 0 ≤ 2 * u := by linarith [(by positivity : 0 < a)]
        rw [Real.norm_of_nonneg (fermiModeEntropy_nonneg one_pos hu0)]
        exact (fermiModeEntropy_one_le hu0).trans_eq (by ring_nf))).trans ?_
    rw [integral_const_mul, h_exp]
    have hexp_bd : Real.exp (-(Real.pi / 2) / T) ≤ T / (Real.pi / 2) := by
      simpa [neg_div] using exp_neg_div_le (by positivity : 0 < Real.pi / 2) hT
    exact (mul_le_mul_of_nonneg_left hexp_bd (by norm_num)).trans_eq (by ring)
  have hf_eq (u : ℝ) : fermiModeEntropy T (2 * Real.cos (Real.pi / 2 - T * u)) =
      fermiModeEntropy 1 ((2 / T) * Real.sin (T * u)) := by
    rw [fermiModeEntropy_def, fermiModeEntropy_def, Real.cos_pi_div_two_sub, div_one, div_one,
      show -(2 * Real.sin (T * u)) / T = -((2 / T) * Real.sin (T * u)) by ring,
      show 2 * Real.sin (T * u) / T = (2 / T) * Real.sin (T * u) by ring]
  have hscatt_bd := lowTemp_phaseShift_integral_diff_le hJ0 hJsq hT hT1 hK_nn hK (B := B)
    (D := D) (continuous_fermiModeEntropy_two_cos T) hg_int integral_fermiModeEntropy_one_two_mul
    (fun u _ ↦ by dsimp only [B]; positivity) (fun u hu ↦ by dsimp only [D]; positivity [hu.le])
    hB_int hD_int
    (fun u hu ↦ by
      obtain ⟨hy12, _, _⟩ := sin_scaled_bounds hT hu
      have hy_nn : 0 ≤ (2 / T) * Real.sin (T * u) := le_trans (by positivity [hu.1.le]) hy12
      rw [hf_eq u, abs_of_nonneg (fermiModeEntropy_nonneg one_pos hy_nn)]
      exact (fermiModeEntropy_one_le hy_nn).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((div_le_div_of_nonneg_right (neg_le_neg hy12) (by norm_num)).trans_eq (by ring)))
        (by norm_num)))
    (fun u hu ↦ by
      obtain ⟨hy12, hy_le, hy_diff⟩ := sin_scaled_bounds hT hu
      have hy_nn : 0 ≤ (2 / T) * Real.sin (T * u) := le_trans (by positivity [hu.1.le]) hy12
      have hexp : 2 * u * Real.exp (-((2 / T) * Real.sin (T * u))) ≤
          2 * u * Real.exp (-(4 / Real.pi) * u) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((neg_le_neg hy12).trans_eq (by ring)))
          (by positivity [hu.1.le])
      rw [hf_eq u]
      exact ((abs_fermiModeEntropy_one_sub_le hy_nn hy_le).trans (mul_le_mul hexp hy_diff
        (sub_nonneg.mpr hy_le) (by positivity [hu.1.le]))).trans_eq
        (by dsimp only [D]; ring)) hTail
  have hscatt_bd' : ‖(1 / 2) * Real.log 2 + (1 / Real.pi) * (∫ k in (0 : ℝ)..(Real.pi / 2),
        fermiModeEntropy T (2 * Real.cos k) * phaseShiftDeriv J k) -
      ((1 / 2) * Real.log 2 + (Real.pi / (12 * kondoTemp J)) * T)‖ ≤ C_scatt * T ^ 2 := by
    convert hscatt_bd using 2; field_simp [Real.pi_ne_zero]; ring
  have hbnd_bd : ‖if Real.sqrt 2 < J then fermiModeEntropy T (boundModeEnergy J) else 0‖ ≤
      C_bnd * T ^ 2 := by
    dsimp only [C_bnd]; split_ifs with hgt
    · have hTE : T < boundModeEnergy J := by
        simpa [threshold, hgt] using lt_of_lt_of_le hT_lt (min_le_right _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg
        (fermiModeEntropy_nonneg hT (boundModeEnergy_pos hgt).le)]
      exact fermiModeEntropy_le_quadratic hT hTE
    · simp
  rw [impurityEntropy_def, add_sub_right_comm, Real.norm_of_nonneg (sq_nonneg T)]
  exact (norm_add_le _ _).trans ((add_le_add hscatt_bd' hbnd_bd).trans_eq (by ring))
private lemma integral_phaseShiftDeriv {J : ℝ} (hJ0 : 0 < J) (hJ2 : J ^ 2 ≠ 2) :
    ∫ k in (0 : ℝ)..(Real.pi / 2), phaseShiftDeriv J k = phaseShift J (Real.pi / 2) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  simpa [phaseShift_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (a := 0) (b := Real.pi / 2) (f := phaseShift J) (f' := phaseShiftDeriv J) (by positivity)
    (fun k hk ↦ hasDerivAt_phaseShift hJ0.ne' hk.1 (lt_trans hk.2 (by linarith [Real.pi_pos])))
    ((continuous_phaseShiftDeriv hJ0 hJ2).intervalIntegrable 0 _)
    ((continuousOn_phaseShift hJ2 0 ⟨le_rfl, hpi⟩).mono_left <| (nhdsWithin_le_of_mem
      (Ioo_mem_nhdsGT (by positivity))).trans (nhdsWithin_mono 0 Ioo_subset_Icc_self))
    ((continuousOn_phaseShift hJ2 (Real.pi / 2) ⟨hpi, le_rfl⟩).mono_left <|
      (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT (by positivity))).trans
        (nhdsWithin_mono (Real.pi / 2) Ioo_subset_Icc_self))
private theorem tendsto_integral_mul_phaseShiftDeriv {J : ℝ} (hJ0 : 0 < J)
    (hJne : J ≠ Real.sqrt 2) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hF_cont : ∀ᶠ i in l, Continuous (F i))
    (hF_bound : ∀ᶠ i in l, ∀ k ∈ Icc (0 : ℝ) (Real.pi / 2), |F i k| ≤ B)
    (g : ℝ → ℝ) (hpt : ∀ᵐ k : ℝ, k ∈ uIoc 0 (Real.pi / 2) →
      Tendsto (fun i ↦ F i k * phaseShiftDeriv J k) l (nhds (g k))) :
    Tendsto (fun i ↦ ∫ k in (0 : ℝ)..(Real.pi / 2), F i k * phaseShiftDeriv J k)
      l (nhds (∫ k in (0 : ℝ)..(Real.pi / 2), g k)) := by
  have hJsq := sq_ne_two_of_ne_sqrt hJ0 hJne; obtain ⟨C, _, hC⟩ := abs_phaseShiftDeriv_le hJ0 hJsq
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B * C)
    (hF_cont.mono fun _ hi ↦ (hi.mul (continuous_phaseShiftDeriv hJ0 hJsq)).aestronglyMeasurable)
    (hF_bound.mono fun _ hi ↦ Eventually.of_forall fun k hk ↦ by
      rw [uIoc_of_le (by positivity)] at hk; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hi k ⟨hk.1.le, hk.2⟩) (hC k) (abs_nonneg _) hB)
    intervalIntegrable_const hpt
private lemma tendsto_phaseShift_avg_atTop {J : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2)
    {F : ℝ → ℝ → ℝ} (hF_cont : ∀ T : ℝ, Continuous (F T))
    (hF_bound : ∀ᶠ T in atTop, ∀ k ∈ Icc (0 : ℝ) (Real.pi / 2), |F T k| ≤ Real.log 2 + 1)
    (hF_lim : ∀ k : ℝ, Tendsto (fun T ↦ F T k) atTop (nhds (Real.log 2))) :
    Tendsto (fun T ↦ (1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), F T k * phaseShiftDeriv J k)
      atTop (nhds (if Real.sqrt 2 < J then -(1 / 2) * Real.log 2 else (1 / 2) * Real.log 2)) := by
  have hJsq := sq_ne_two_of_ne_sqrt hJ0 hJne
  have hdct := (tendsto_integral_mul_phaseShiftDeriv hJ0 hJne
    (by positivity [Real.log_pos one_lt_two] : 0 ≤ Real.log 2 + 1)
    (Eventually.of_forall hF_cont) hF_bound (fun k ↦ Real.log 2 * phaseShiftDeriv J k)
    (Eventually.of_forall fun k _ ↦ (hF_lim k).mul_const _)).const_mul (1 / Real.pi)
  rw [intervalIntegral.integral_const_mul, integral_phaseShiftDeriv hJ0 hJsq,
    phaseShift_pi_div_two hJ0.ne'] at hdct
  convert hdct using 2; by_cases hgt : Real.sqrt 2 < J <;> simp only [hgt, ↓reduceIte]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (two_lt_sq_of_sqrt_lt hgt) h]
    field_simp [Real.pi_ne_zero]
  · have hlt := sq_lt_two_of_lt_sqrt hJ0.le (lt_of_le_of_ne (not_lt.mp hgt) hJne)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le)]; field_simp [Real.pi_ne_zero]
/-- UV free-energy slope $\lim_{T \to \infty} F_{\mathrm{imp}}(J, T) / T = -\ln 2$. -/
theorem tendsto_impurityFreeEnergy_div_T_atTop {J : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2) :
    Tendsto (fun T ↦ impurityFreeEnergy J T / T) atTop (nhds (-Real.log 2)) := by
  have havg := tendsto_phaseShift_avg_atTop hJ0 hJne continuous_modeFreeEnergy
    ((eventually_gt_atTop (0 : ℝ)).mono fun T (hT : 0 < T) k hk ↦
      (abs_of_pos (modeFreeEnergy_pos T k)).symm ▸ (modeFreeEnergy_le_log_two hT hk).trans
        (by linarith)) tendsto_modeFreeEnergy_atTop
  have hscatt : Tendsto (fun T ↦ scatteringImpurityFreeEnergy J T / T) atTop (nhds (-(1 / 2) *
      Real.log 2 - if Real.sqrt 2 < J then -(1 / 2) * Real.log 2 else (1 / 2) * Real.log 2)) :=
    ((tendsto_const_nhds (x := -(1 / 2 : ℝ) * Real.log 2)).sub havg).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun T (hT : 0 < T) ↦ by
        dsimp only; rw [scatteringImpurityFreeEnergy_def]; field_simp [hT.ne', Real.pi_ne_zero])
  have hbnd : Tendsto (fun T ↦ (if Real.sqrt 2 < J then boundModeFreeEnergy J T else 0) / T)
      atTop (nhds (if Real.sqrt 2 < J then -Real.log 2 else 0)) := by
    split_ifs with hgt
    · exact ((tendsto_log_one_add_exp_div_atTop (-boundModeEnergy J)).neg).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun T (hT : 0 < T) ↦ by
          dsimp only; rw [boundModeFreeEnergy_def]; field_simp [hT.ne'])
    · simp only [zero_div]; exact tendsto_const_nhds
  simpa only [show -(1 / 2 : ℝ) * Real.log 2 - (if Real.sqrt 2 < J then -(1 / 2) * Real.log 2
      else (1 / 2) * Real.log 2) + (if Real.sqrt 2 < J then -Real.log 2 else 0) = -Real.log 2 by
    split_ifs <;> ring] using (hscatt.add hbnd).congr fun T ↦ by
      rw [impurityFreeEnergy_def, add_div]
/-- IR entropy $\lim_{T \to 0^+} S_{\mathrm{imp}}(J, T) = \ln \sqrt{2}$ (`main.tex:279–286`). -/
theorem tendsto_impurityEntropy_nhdsGT_zero {J : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2) :
    Tendsto (impurityEntropy J) (nhdsWithin 0 (Ioi 0)) (nhds (Real.log (Real.sqrt 2))) := by
  have hint := (tendsto_integral_mul_phaseShiftDeriv hJ0 hJne (l := nhdsWithin 0 (Ioi 0))
    (by positivity [Real.log_pos one_lt_two] : 0 ≤ Real.log 2 + 1)
    (Eventually.of_forall continuous_fermiModeEntropy_two_cos)
    (by filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T) k hk
        exact abs_fermiModeEntropy_two_cos_le hT hk) (fun _ ↦ 0) (by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (Real.pi / 2))] with k hne hk
      rw [uIoc_of_le (by positivity)] at hk
      have hcos : 0 < 2 * Real.cos k := mul_pos zero_lt_two (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, hk.1], lt_of_le_of_ne hk.2 (mem_compl_singleton_iff.mp hne)⟩)
      simpa using (tendsto_fermiModeEntropy_nhdsGT_zero hcos).mul_const
        (phaseShiftDeriv J k))).const_mul (1 / Real.pi)
  have hbnd : Tendsto (fun T ↦ if Real.sqrt 2 < J then fermiModeEntropy T (boundModeEnergy J)
      else 0) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    split_ifs with hgt <;> [exact tendsto_fermiModeEntropy_nhdsGT_zero (boundModeEnergy_pos hgt);
      exact tendsto_const_nhds]
  rw [intervalIntegral.integral_zero, mul_zero] at hint
  simpa [log_sqrt_two_eq] using (((tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.log 2)).add
    hint).add hbnd).congr fun T ↦ (impurityEntropy_def J T).symm
/-- Boundary CFT match $\lim_{T \to 0^+} S_{\mathrm{imp}} = S_{\mathrm{imp}}^{\mathrm{bCFT}}$. -/
theorem tendsto_impurityEntropy_nhdsGT_zero_eq_isingBoundaryEntropy {J : ℝ} (hJ0 : 0 < J)
    (hJne : J ≠ Real.sqrt 2) :
    Tendsto (impurityEntropy J) (nhdsWithin 0 (Ioi 0)) (nhds isingBoundaryEntropy) := by
  rw [isingBoundaryEntropy_eq_log_sqrt_two]; exact tendsto_impurityEntropy_nhdsGT_zero hJ0 hJne
/-- UV entropy $\lim_{T \to \infty} S_{\mathrm{imp}}(J, T) = \ln 2$ (`main.tex:279–286`). -/
theorem tendsto_impurityEntropy_atTop {J : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2) :
    Tendsto (impurityEntropy J) atTop (nhds (Real.log 2)) := by
  have havg := tendsto_phaseShift_avg_atTop hJ0 hJne continuous_fermiModeEntropy_two_cos
    ((eventually_gt_atTop (0 : ℝ)).mono fun T (hT : 0 < T) k hk ↦
      abs_fermiModeEntropy_two_cos_le hT hk)
    fun k ↦ tendsto_fermiModeEntropy_atTop (2 * Real.cos k)
  have hbnd : Tendsto (fun T ↦ if Real.sqrt 2 < J then fermiModeEntropy T (boundModeEnergy J)
      else 0) atTop (nhds (if Real.sqrt 2 < J then Real.log 2 else 0)) := by
    split_ifs with hgt <;>
      [exact tendsto_fermiModeEntropy_atTop (boundModeEnergy J); exact tendsto_const_nhds]
  simpa only [show (1 / 2 : ℝ) * Real.log 2 + (if Real.sqrt 2 < J then -(1 / 2) * Real.log 2 else
      (1 / 2) * Real.log 2) + (if Real.sqrt 2 < J then Real.log 2 else 0) = Real.log 2 by
    split_ifs <;> ring] using (((tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.log 2)).add
      havg).add hbnd).congr fun T ↦ (impurityEntropy_def J T).symm
/-- $g$-theorem monotonicity of $S_{\mathrm{imp}}(J, \cdot)$ on $(0, \infty)$ ($J < \sqrt{2}$). -/
theorem impurityEntropy_strictMonoOn_of_lt_sqrt_two {J : ℝ} (hJ0 : 0 < J)
    (hJ2 : J < Real.sqrt 2) : StrictMonoOn (impurityEntropy J) (Ioi 0) := by
  have hJsq := sq_lt_two_of_lt_sqrt hJ0.le hJ2; have hps := continuous_phaseShiftDeriv hJ0 hJsq.ne
  intro T₁ (hT₁ : 0 < T₁) T₂ (hT₂ : 0 < T₂) hT12
  simp only [impurityEntropy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hJ2.le)),
    add_zero]
  refine add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left ?_ (div_pos one_pos Real.pi_pos))
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
    ((continuous_fermiModeEntropy_two_cos T₁).mul hps).continuousOn
    ((continuous_fermiModeEntropy_two_cos T₂).mul hps).continuousOn (fun k hk ↦
      (cos_nonneg_halfPi ⟨hk.1.le, hk.2⟩).eq_or_lt.elim (fun h0 ↦ by simp [← h0]) fun hpos ↦
        mul_le_mul_of_nonneg_right ((fermiModeEntropy_strictMonoOn_T hpos) hT₁ hT₂ hT12).le
          (phaseShiftDeriv_pos hJ0 hJsq k).le)
    ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, mul_lt_mul_of_pos_right
      ((fermiModeEntropy_strictMonoOn_T (mul_pos zero_lt_two (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩))) hT₁ hT₂ hT12)
      (phaseShiftDeriv_pos hJ0 hJsq (Real.pi / 4))⟩
/-- RG flow bounds $\ln\sqrt{2} < S_{\mathrm{imp}}(J,T) < \ln 2$ ($0 < J < \sqrt{2}$, $T > 0$). -/
theorem log_sqrt_two_lt_impurityEntropy_and_lt_log_two {J T : ℝ} (hJ0 : 0 < J)
    (hJ2 : J < Real.sqrt 2) (hT : 0 < T) :
    Real.log (Real.sqrt 2) < impurityEntropy J T ∧ impurityEntropy J T < Real.log 2 := by
  have hm := impurityEntropy_strictMonoOn_of_lt_sqrt_two hJ0 hJ2
  exact ⟨lt_of_le_of_lt (le_of_tendsto (tendsto_impurityEntropy_nhdsGT_zero hJ0 hJ2.ne)
      (eventually_nhdsWithin_iff.mpr <| (eventually_lt_nhds (half_pos hT)).mono fun t ht htp ↦
        (hm htp (half_pos hT) ht).le)) (hm (half_pos hT) hT (half_lt_self hT)),
    lt_of_lt_of_le (hm hT (add_pos hT zero_lt_one) (lt_add_one T)) (ge_of_tendsto
      (tendsto_impurityEntropy_atTop hJ0 hJ2.ne) ((eventually_gt_atTop (T + 1)).mono fun t ht ↦
        (hm (add_pos hT zero_lt_one) (lt_trans (add_pos hT zero_lt_one) ht) ht).le))⟩
/-- Violation of $g$-theorem monotonicity in the bound-mode regime $J > \sqrt{2}$ (Fig. 3):
there exists $T > 0$ at which $S_{\mathrm{imp}}(J, T) < \ln \sqrt{2}$. -/
theorem exists_impurityEntropy_lt_ir_of_gt_sqrt_two {J : ℝ} (hJ2 : Real.sqrt 2 < J) :
    ∃ T : ℝ, 0 < T ∧ impurityEntropy J T < Real.log (Real.sqrt 2) := by
  have hJ0 : 0 < J := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hJ2
  have hJsq := two_lt_sq_of_sqrt_lt hJ2; have hps := continuous_phaseShiftDeriv hJ0 hJsq.ne'
  obtain ⟨m, hm, hden⟩ := phaseShiftDeriv_denom_pos_lower hJ0 hJsq.ne'
  let c : ℝ := J ^ 2 * (J ^ 2 - 2) / max ((2 - J ^ 2) ^ 2) (J ^ 4)
  have hc : 0 < c := div_pos (by positivity) (lt_max_of_lt_left (sq_pos_of_ne_zero (by linarith)))
  have hps_b (k : ℝ) : c ≤ -phaseShiftDeriv J k := by
    rw [phaseShiftDeriv_def, ← neg_div, show -(J ^ 2 * (2 - J ^ 2)) = J ^ 2 * (J ^ 2 - 2) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (lt_of_lt_of_le hm (hden k)) <| by
      nlinarith [Real.cos_sq_add_sin_sq k, le_max_left ((2 - J ^ 2) ^ 2) (J ^ 4),
        le_max_right ((2 - J ^ 2) ^ 2) (J ^ 4), sq_nonneg (Real.cos k), sq_nonneg (Real.sin k)]
  let E := boundModeEnergy J; have hE : 0 < E := boundModeEnergy_pos hJ2
  let α : ℝ := Real.log (1 + Real.exp (-2)) * c / Real.pi; let β : ℝ := 12 / E ^ 2
  have hα : 0 < α := div_pos (mul_pos (Real.log_pos (by linarith [Real.exp_pos (-2)])) hc)
    Real.pi_pos
  let T : ℝ := min (Real.pi / 4) (min (E / 2) (α / (2 * β)))
  have hT : 0 < T := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hT_pi : T ≤ Real.pi / 4 := min_le_left _ _
  refine ⟨T, hT, ?_⟩
  have hi := ((continuous_fermiModeEntropy_two_cos T).mul hps.neg).intervalIntegrable (μ := volume)
  have hint_ge : α * T ≤ (1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2),
      fermiModeEntropy T (2 * Real.cos k) * (-phaseShiftDeriv J k) := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi / 2 - T))
      (hi (Real.pi / 2 - T) (Real.pi / 2))
    simp only [Pi.mul_apply, Pi.neg_apply] at hsp
    have hn1 : 0 ≤ ∫ k in (0 : ℝ)..(Real.pi / 2 - T),
        fermiModeEntropy T (2 * Real.cos k) * (-phaseShiftDeriv J k) :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun k hk ↦ mul_nonneg
        (fermiModeEntropy_nonneg hT (cos_nonneg_halfPi ⟨hk.1, by linarith [hk.2]⟩))
        (hc.le.trans (hps_b k))
    have hg2 : Real.log (1 + Real.exp (-2)) * c * T ≤ ∫ k in (Real.pi / 2 - T)..(Real.pi / 2),
        fermiModeEntropy T (2 * Real.cos k) * (-phaseShiftDeriv J k) := by
      refine (show Real.log (1 + Real.exp (-2)) * c * T =
          ∫ _ in (Real.pi / 2 - T)..(Real.pi / 2), Real.log (1 + Real.exp (-2)) * c by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring).trans_le
        (intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hi _ _)
          fun k hk ↦ ?_)
      have hnn := cos_nonneg_halfPi ⟨by linarith [Real.pi_pos, hk.1], hk.2⟩
      have hle : 2 * Real.cos k ≤ 2 * T := by
        rw [← Real.sin_pi_div_two_sub]
        linarith [Real.sin_le (show 0 ≤ Real.pi / 2 - k by linarith [hk.2]), hk.1]
      refine mul_le_mul (fermiModeEntropy_def T _ ▸ le_add_of_le_of_nonneg (Real.log_le_log
        (by positivity) (add_le_add_right (Real.exp_le_exp.mpr ((le_div_iff₀ hT).mpr
          (by linarith))) 1)) (by positivity)) (hps_b k) hc.le (fermiModeEntropy_nonneg hT hnn)
    rw [show α * T = (1 / Real.pi) * (Real.log (1 + Real.exp (-2)) * c * T) by
      dsimp only [α]; ring, ← hsp]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hb := fermiModeEntropy_le_quadratic hT (by
    linarith [min_le_right (Real.pi / 4) (min (E / 2) (α / (2 * β))),
      min_le_left (E / 2) (α / (2 * β))] : T < E)
  rw [impurityEntropy_def, ite_eq_left_iff.mpr (fun h ↦ absurd hJ2 h), log_sqrt_two_eq,
    show ∫ k in (0 : ℝ)..(Real.pi / 2), fermiModeEntropy T (2 * Real.cos k) *
      phaseShiftDeriv J k = -(∫ k in (0 : ℝ)..(Real.pi / 2), fermiModeEntropy T (2 * Real.cos k)
      * (-phaseShiftDeriv J k)) by simp_rw [mul_neg, intervalIntegral.integral_neg, neg_neg]]
  nlinarith [mul_pos (by positivity : 0 < β) (sq_pos_of_pos hT),
    (le_div_iff₀' (by positivity)).mp (le_trans (min_le_right _ _) (min_le_right _ _) :
      T ≤ α / (2 * β))]

end Papers.arxiv_2501_16415

end
