module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignon Oussa, "Translation--Modulation
   Identities, Ergodic Log-Products and a Conditional Obstruction for Schwartz Functions",
   arXiv:2508.18529, https://arxiv.org/abs/2508.18529. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2508_18529.RotationModel

import PaperLib.Dynamics.Ergodic.AtkinsonRecurrence

/-!
# Exponential-Scale Trichotomy, Atkinson Recurrence Obstruction, and Finite-Orbit Vanishing

This module formalizes the exponential-scale comparison against Schwartz decay, the recurrent
zero-mean obstruction, the degenerate open-regime classification, and unconditional finite-subgroup
vanishing under standard Lean axioms:

- **Shift invariance and shifted Birkhoff sums**: when $e^{\tau A} \in H$, left Haar invariance
  yields $C(\xi + \tau) = C(\xi)$, and Birkhoff sums of $\varphi_\xi$ at $e^{\tau A}$ equal finite
  sums of $\log \lvert p(\xi + \tau + k b) \rvert$.
- **Positive and negative space-average exclusions**: convergence to $C(\xi) > 0$ forces forward
  exponential growth contradicting Schwartz decay for $b \neq 0$, while $C(\xi) < 0$
  unconditionally forces backward exponential growth along $\xi - m b$, giving $0 \le C(\xi)$ on
  $\Theta_{\widehat{f}}$ when $b \neq 0$.
- **Atkinson recurrence set and recurrent obstruction**: `atkinsonRecurrenceSet` defines
  $\Omega = \{h \in H : \liminf_{m \to \infty} \lvert \sum_{k=0}^{m-1} \varphi_\xi(T^k h) \rvert
  = 0\}$ in `EReal`, has Haar probability `1` when $C(\xi) = 0$, and rules out nonzero Schwartz
  solutions whenever $\Omega$ meets $\{e^{\tau A}\}$ with $\xi + \tau \in \Theta_{\widehat{f}}$
  and $b \neq 0$ (or `translateComboCLM c x ≠ modulateCLM b`).
- **Degenerate subcase, summary trichotomy, and finite-orbit vanishing**: defines
  `oneParamOrbitSet` and `degenerateSubcaseSet`, proves the summary trichotomy on
  $\Theta_{\widehat{f}}$, and deduces unconditionally that $f = 0$ whenever $b \neq 0$ and $H$ is
  finite (in particular when every $x_k b \in \mathbb{Q}$).

## Main declarations

* `Papers.«arxiv-2508.18529».lyapunovExponent_add_of_mem_closedZpowers`,
  `Papers.«arxiv-2508.18529».birkhoffSum_phiObservable_eq_sum_log_trigPoly`
* `Papers.«arxiv-2508.18529».eventually_norm_fourier_add_ge_exp_of_tendsto_lyapunovExponent`,
  `Papers.«arxiv-2508.18529».lyapunovExponent_nonpos_of_forall_ne_zero`,
  `Papers.«arxiv-2508.18529».lyapunovExponent_nonpos_of_mem_birkhoffConvSet`
* `Papers.«arxiv-2508.18529».eventually_norm_fourier_sub_ge_exp_of_lyapunovExponent_neg`,
  `Papers.«arxiv-2508.18529».lyapunovExponent_nonneg_of_mem_nonvanishingProgSet`,
  `Papers.«arxiv-2508.18529».lyapunovExponent_eq_zero_of_forall_ne_zero`,
  `Papers.«arxiv-2508.18529».lyapunovExponent_eq_zero_of_one_mem_birkhoffConvSet`
* `Papers.«arxiv-2508.18529».atkinsonRecurrenceSet`,
  `Papers.«arxiv-2508.18529».haarProb_atkinsonRecurrenceSet_eq_one`,
  `Papers.«arxiv-2508.18529».rawAtkinsonRecurrenceSet`,
  `Papers.«arxiv-2508.18529».exists_rawAtkinsonRecurrenceSet_measure_ne_one`
* `Papers.«arxiv-2508.18529».recurrent_obstruction`,
  `Papers.«arxiv-2508.18529».recurrent_obstruction_of_ne_modulateCLM`,
  `Papers.«arxiv-2508.18529».not_exists_ne_zero_schwartz_recurrent`,
  `Papers.«arxiv-2508.18529».exists_ne_zero_schwartz_recurrent_at_zero`
* `Papers.«arxiv-2508.18529».oneParamOrbitSet`, `Papers.«arxiv-2508.18529».degenerateSubcaseSet`,
  `Papers.«arxiv-2508.18529».summary_trichotomy_of_ne_zero`,
  `Papers.«arxiv-2508.18529».eq_zero_of_finite_closedZpowers`,
  `Papers.«arxiv-2508.18529».eq_zero_of_forall_mul_mem_range_ratCast`

## Source correspondence

* `hrt.tex` (`arXiv:2508.18529`, Sections 3--4, lines 196--362):
  - Section 3.1 (lines 200--214): `eventually_norm_fourier_add_ge_exp_of_tendsto_lyapunovExponent`,
    `tendsto_norm_fourier_add_atTop_of_tendsto_lyapunovExponent`,
    `lyapunovExponent_nonpos_of_tendsto`, `lyapunovExponent_nonpos_of_forall_ne_zero`,
    `lyapunovExponent_nonpos_of_mem_birkhoffConvSet`.
  - Section 3.2 (lines 215--226): `eventually_norm_fourier_sub_ge_exp_of_lyapunovExponent_neg`,
    `tendsto_norm_fourier_sub_atTop_of_lyapunovExponent_neg`,
    `lyapunovExponent_nonneg_of_mem_nonvanishingProgSet`.
  - Section 3.3 and Theorem 3.1 (`\label{thm:recurrent-obstruction}`, lines 227--303):
    `atkinsonRecurrenceSet`, `haarProb_atkinsonRecurrenceSet_eq_one`,
    `birkhoffSum_phiObservable_eq_sum_log_trigPoly`,
    `exists_strictMono_tendsto_norm_fourier_of_mem_atkinsonRecurrenceSet`,
    `recurrent_obstruction`, `recurrent_obstruction_of_ne_modulateCLM`,
    `not_exists_ne_zero_schwartz_recurrent`.
  - Subcase B, Remark 3.2 (`\label{rem:open}`, lines 304--342), and Section 4 (lines 344--362):
    `oneParamOrbitSet`, `degenerateSubcaseSet`,
    `haarProb_atkinsonRecurrenceSet_eq_one_of_mem_degenerateSubcaseSet`,
    `summary_trichotomy_of_ne_zero`, `eq_zero_of_finite_closedZpowers`,
    `eq_zero_of_forall_mul_mem_range_ratCast`.

## Formalization notes

* Absolute value in $\Omega$ (lines 234--241): Atkinson's theorem yields full measure for
  $\liminf_{n \to \infty} \lvert \sum_{k=0}^{n-1} \varphi_\xi(T^k h) \rvert = 0$
  (`atkinsonRecurrenceSet`) rather than the signed $\liminf$ (`rawAtkinsonRecurrenceSet`), which
  has Haar measure $1 / 2 \neq 1$ in `exists_rawAtkinsonRecurrenceSet_measure_ne_one`.
* Formalization note on nonzero modulation frequency $b \neq 0$ in Theorem 3.1
  (`\label{thm:recurrent-obstruction}`, lines 293--302): requires $b \neq 0$ (or
  `translateComboCLM c x ≠ modulateCLM b`); see the $b = 0$ Gaussian sharpness witness
  `exists_ne_zero_schwartz_recurrent_at_zero`.
-/

public section
noncomputable section

open Filter Set Function MeasureTheory
open scoped FourierTransform SchwartzMap Topology ENNReal

namespace Papers.arxiv_2508_18529

section ShiftInvariance

private lemma rotationGenerator_zero {n : ℕ} (x : Fin n → ℝ) : rotationGenerator x 0 = 1 := by
  rw [rotationGenerator_def, neg_zero, zero_smul, torusExpVec_zero]

private lemma rotationGenerator_int_mul {n : ℕ} (x : Fin n → ℝ) (b : ℝ) (m : ℤ) :
    rotationGenerator x ((m : ℝ) * b) = (rotationGenerator x b) ^ m := by
  rw [rotationGenerator_def, rotationGenerator_def, ← torusExpVec_zsmul]
  congr 1; ext k; simp [zsmul_eq_mul]; ring

private lemma rotationGenerator_int_mul_mem {n : ℕ} (x : Fin n → ℝ) (b : ℝ) (m : ℤ) :
    rotationGenerator x ((m : ℝ) * b) ∈ TauCeti.closedZpowers (rotationGenerator x b) := by
  rw [rotationGenerator_int_mul, TauCeti.closedZpowers_def]
  exact Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers _ m)

private lemma torusLinearForm_rotatedCoeffVec_add {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ)
    (ξ τ : ℝ) (z : Fin n → Circle) :
    torusLinearForm (rotatedCoeffVec c x (ξ + τ)) z =
      torusLinearForm (rotatedCoeffVec c x ξ) (rotationGenerator x τ * z) := by
  rw [torusLinearForm_def, torusLinearForm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rotatedCoeffVec_apply, rotatedCoeffVec_apply, Pi.mul_apply, Circle.coe_mul,
    coe_rotationGenerator_apply]
  have hexp : -2 * (Real.pi : ℂ) * Complex.I * (x k : ℂ) * ((ξ + τ : ℝ) : ℂ) =
      (-2 * (Real.pi : ℂ) * Complex.I * (x k : ℂ) * (ξ : ℂ)) +
        (-2 * (Real.pi : ℂ) * Complex.I * (x k : ℂ) * (τ : ℂ)) := by push_cast; ring
  rw [hexp, Complex.exp_add]; ring

/-- Shifting $\xi$ by $\tau$ when $e^{\tau A} \in H$ left-translates $\varphi_\xi$ by $e^{\tau A}$.
-/
theorem phiObservable_add_eq_mul_left {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ τ : ℝ)
    (hτ_mem : rotationGenerator x τ ∈ TauCeti.closedZpowers (rotationGenerator x b))
    (h : TauCeti.closedZpowers (rotationGenerator x b)) :
    phiObservable c x b (ξ + τ) h =
      phiObservable c x b ξ (⟨rotationGenerator x τ, hτ_mem⟩ * h) := by
  rw [phiObservable_eq_torusLinearForm, phiObservable_eq_torusLinearForm]
  congr 2; exact torusLinearForm_rotatedCoeffVec_add c x ξ τ h.1

/-- Left Haar invariance of `TauCeti.haarProb` yields $C(\xi + \tau) = C(\xi)$ when
$e^{\tau A} \in H$. -/
theorem lyapunovExponent_add_of_mem_closedZpowers {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ)
    (b ξ τ : ℝ)
    (hτ_mem : rotationGenerator x τ ∈ TauCeti.closedZpowers (rotationGenerator x b)) :
    lyapunovExponent c x b (ξ + τ) = lyapunovExponent c x b ξ := by
  let hτ : TauCeti.closedZpowers (rotationGenerator x b) := ⟨rotationGenerator x τ, hτ_mem⟩
  rw [lyapunovExponent_def, lyapunovExponent_def,
    funext (phiObservable_add_eq_mul_left c x b ξ τ hτ_mem),
    integral_mul_left_eq_self (phiObservable c x b ξ) hτ]

/-- Integer multiples of $b$ leave the space average invariant: $C(\xi + m b) = C(\xi)$. -/
theorem lyapunovExponent_add_int_mul {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ) (m : ℤ) :
    lyapunovExponent c x b (ξ + (m : ℝ) * b) = lyapunovExponent c x b ξ :=
  lyapunovExponent_add_of_mem_closedZpowers c x b ξ ((m : ℝ) * b)
    (rotationGenerator_int_mul_mem x b m)

/-- Along the forward rotation orbit of $e^{\tau A} \in H$, $\varphi_\xi(T^k e^{\tau A}) =
\log \lvert p(\xi + \tau + k b) \rvert$. -/
theorem phiObservable_iterate_monotheticRotation_of_mem {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ)
    (b ξ τ : ℝ)
    (hτ_mem : rotationGenerator x τ ∈ TauCeti.closedZpowers (rotationGenerator x b)) (k : ℕ) :
    phiObservable c x b ξ
        ((monotheticRotation (rotationGenerator x b))^[k] ⟨rotationGenerator x τ, hτ_mem⟩) =
      Real.log ‖trigPoly c x (ξ + τ + (k : ℝ) * b)‖ := by
  rw [monotheticRotation_iterate_apply, mul_comm,
    ← phiObservable_add_eq_mul_left c x b ξ τ hτ_mem,
    ← mul_one ((⟨rotationGenerator x b, TauCeti.mem_closedZpowers _⟩ :
      TauCeti.closedZpowers (rotationGenerator x b)) ^ k),
    ← monotheticRotation_iterate_apply, phiObservable_iterate_monotheticRotation_one]

/-- The $m$-step Birkhoff sum of $\varphi_\xi$ at $e^{\tau A} \in H$ equals
$\sum_{k=0}^{m-1} \log \lvert p(\xi + \tau + k b) \rvert$. -/
theorem birkhoffSum_phiObservable_eq_sum_log_trigPoly {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ)
    (b ξ τ : ℝ)
    (hτ_mem : rotationGenerator x τ ∈ TauCeti.closedZpowers (rotationGenerator x b)) (m : ℕ) :
    birkhoffSum (monotheticRotation (rotationGenerator x b)) (phiObservable c x b ξ) m
        ⟨rotationGenerator x τ, hτ_mem⟩ =
      ∑ k ∈ Finset.range m, Real.log ‖trigPoly c x (ξ + τ + (k : ℝ) * b)‖ :=
  Finset.sum_congr rfl fun k _ ↦
    phiObservable_iterate_monotheticRotation_of_mem c x b ξ τ hτ_mem k

end ShiftInvariance

section PositiveLyapunov

/-- When $m^{-1} \log \lvert \widehat{f}(\xi + m b) \rvert \to C(\xi) > 0$, eventually
$\lvert \widehat{f}(\xi + m b) \rvert \ge \exp(\tfrac{1}{2} m C(\xi))$. -/
theorem eventually_norm_fourier_add_ge_exp_of_tendsto_lyapunovExponent {n : ℕ}
    {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ} {f : 𝓢(ℝ, ℂ)} {ξ : ℝ}
    (htend : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log ‖𝓕 f (ξ + (m : ℝ) * b)‖)
      atTop (𝓝 (lyapunovExponent c x b ξ)))
    (hC : 0 < lyapunovExponent c x b ξ) :
    ∀ᶠ m : ℕ in atTop,
      Real.exp ((1 / 2 : ℝ) * (m : ℝ) * lyapunovExponent c x b ξ) ≤
        ‖𝓕 f (ξ + (m : ℝ) * b)‖ := by
  have hev := htend.eventually (lt_mem_nhds (show (1 / 2 : ℝ) * lyapunovExponent c x b ξ <
    lyapunovExponent c x b ξ by linarith))
  filter_upwards [eventually_ge_atTop 1, hev] with m hm hlt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmul := mul_lt_mul_of_pos_left hlt hm_pos
  rw [mul_inv_cancel_left₀ hm_pos.ne'] at hmul
  have hlog_pos : 0 < Real.log ‖𝓕 f (ξ + (m : ℝ) * b)‖ :=
    lt_trans (by positivity) hmul
  have hnorm_pos : 0 < ‖𝓕 f (ξ + (m : ℝ) * b)‖ :=
    lt_of_le_of_ne (norm_nonneg _) fun h0 ↦
      lt_irrefl (0 : ℝ) (by rw [← h0, Real.log_zero] at hlog_pos; exact hlog_pos)
  rw [← Real.exp_log hnorm_pos]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Under convergence of $m^{-1} \log \lvert \widehat{f}(\xi + m b) \rvert$ to $C(\xi) > 0$,
$\lvert \widehat{f}(\xi + m b) \rvert \to \infty$ as $m \to \infty$. -/
theorem tendsto_norm_fourier_add_atTop_of_tendsto_lyapunovExponent {n : ℕ}
    {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ} {f : 𝓢(ℝ, ℂ)} {ξ : ℝ}
    (htend : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log ‖𝓕 f (ξ + (m : ℝ) * b)‖)
      atTop (𝓝 (lyapunovExponent c x b ξ)))
    (hC : 0 < lyapunovExponent c x b ξ) :
    Tendsto (fun m : ℕ ↦ ‖𝓕 f (ξ + (m : ℝ) * b)‖) atTop atTop := by
  have hpos : 0 < (1 / 2 : ℝ) * lyapunovExponent c x b ξ := by positivity
  have hlin : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (m : ℝ) * lyapunovExponent c x b ξ)
      atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hpos).congr fun m ↦ by ring
  exact tendsto_atTop_mono' atTop
    (eventually_norm_fourier_add_ge_exp_of_tendsto_lyapunovExponent htend hC)
    (Real.tendsto_exp_atTop.comp hlin)

/-- For $b \neq 0$, Schwartz decay rules out $C(\xi) > 0$ whenever $m^{-1} \log \lvert
\widehat{f}(\xi + m b) \rvert \to C(\xi)$. -/
theorem lyapunovExponent_nonpos_of_tendsto {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ}
    {b : ℝ} (hb : b ≠ 0) {f : 𝓢(ℝ, ℂ)} {ξ : ℝ}
    (htend : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log ‖𝓕 f (ξ + (m : ℝ) * b)‖)
      atTop (𝓝 (lyapunovExponent c x b ξ))) :
    lyapunovExponent c x b ξ ≤ 0 := by
  by_contra! hC
  obtain ⟨m, hm1, hm0⟩ :=
    (((tendsto_norm_fourier_add_atTop_of_tendsto_lyapunovExponent htend hC).eventually_ge_atTop
      1).and ((tendsto_norm_fourier_add_nat_mul_atTop hb f ξ).eventually
      (gt_mem_nhds zero_lt_one))).exists
  linarith

/-- For $b \neq 0$, if $\langle e^{\xi A} h c, \mathbf{1} \rangle$ has no zeros on $H$, then
$C(\xi) \le 0$ at every $\xi \in \Theta_{\widehat{f}}$. -/
theorem lyapunovExponent_nonpos_of_forall_ne_zero {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ}
    {b : ℝ} (hb : b ≠ 0) {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f)
    (hne : ∀ h : TauCeti.closedZpowers (rotationGenerator x b),
      torusLinearForm (rotatedCoeffVec c x ξ) h.1 ≠ 0) :
    lyapunovExponent c x b ξ ≤ 0 :=
  lyapunovExponent_nonpos_of_tendsto hb
    (tendsto_average_log_norm_fourier_of_forall_ne_zero hTM hξ hne)

/-- If $e^{\tau A} \in H$ lies in `birkhoffConvSet c x b ξ` and $\xi + \tau \in
\Theta_{\widehat{f}}$, then $m^{-1} \log \lvert \widehat{f}(\xi + \tau + m b) \rvert \to C(\xi)$.
-/
theorem tendsto_average_log_norm_fourier_of_mem_birkhoffConvSet {n : ℕ} {c : Fin n → ℂ}
    {x : Fin n → ℝ} {b : ℝ} {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ τ : ℝ}
    (hξτ : ξ + τ ∈ nonvanishingProgSet b f)
    (hτ_mem : rotationGenerator x τ ∈ TauCeti.closedZpowers (rotationGenerator x b))
    (hBirk : ⟨rotationGenerator x τ, hτ_mem⟩ ∈ birkhoffConvSet c x b ξ) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log ‖𝓕 f (ξ + τ + (m : ℝ) * b)‖)
      atTop (𝓝 (lyapunovExponent c x b ξ)) := by
  let hτ : TauCeti.closedZpowers (rotationGenerator x b) := ⟨rotationGenerator x τ, hτ_mem⟩
  have hB := (mem_birkhoffConvSet_iff c x b ξ hτ).mp hBirk
  have htail : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log ‖𝓕 f (ξ + τ)‖) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (Real.log ‖𝓕 f (ξ + τ)‖)
  have hsum := hB.add htail; rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [average_log_norm_fourier_add_nat_mul hTM hξτ hm]
  simp only [birkhoffAverage, smul_eq_mul, hτ,
    birkhoffSum_phiObservable_eq_sum_log_trigPoly c x b ξ τ hτ_mem m]

/-- For $b \neq 0$, if $e^{\tau A} \in H$ lies in `birkhoffConvSet c x b ξ` and
$\xi + \tau \in \Theta_{\widehat{f}}$, then $C(\xi) \le 0$. -/
theorem lyapunovExponent_nonpos_of_mem_birkhoffConvSet {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ}
    {b : ℝ} (hb : b ≠ 0) {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ τ : ℝ}
    (hξτ : ξ + τ ∈ nonvanishingProgSet b f)
    (hτ_mem : rotationGenerator x τ ∈ TauCeti.closedZpowers (rotationGenerator x b))
    (hBirk : ⟨rotationGenerator x τ, hτ_mem⟩ ∈ birkhoffConvSet c x b ξ) :
    lyapunovExponent c x b ξ ≤ 0 := by
  have htend := tendsto_average_log_norm_fourier_of_mem_birkhoffConvSet hTM hξτ hτ_mem hBirk
  rw [← lyapunovExponent_add_of_mem_closedZpowers c x b ξ τ hτ_mem] at htend ⊢
  exact lyapunovExponent_nonpos_of_tendsto hb htend

/-- When $1 \in H$ belongs to `birkhoffConvSet c x b ξ` and $\xi \in \Theta_{\widehat{f}}$,
$m^{-1} \log \lvert \widehat{f}(\xi + m b) \rvert \to C(\xi)$. -/
theorem tendsto_average_log_norm_fourier_of_one_mem_birkhoffConvSet {n : ℕ} {c : Fin n → ℂ}
    {x : Fin n → ℝ} {b : ℝ} {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f)
    (hBirk : (1 : TauCeti.closedZpowers (rotationGenerator x b)) ∈ birkhoffConvSet c x b ξ) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log ‖𝓕 f (ξ + (m : ℝ) * b)‖)
      atTop (𝓝 (lyapunovExponent c x b ξ)) := by
  have h0_mem : rotationGenerator x 0 ∈ TauCeti.closedZpowers (rotationGenerator x b) := by
    rw [rotationGenerator_zero]; exact Subgroup.one_mem _
  have h0_eq :
      (⟨rotationGenerator x 0, h0_mem⟩ : TauCeti.closedZpowers (rotationGenerator x b)) = 1 :=
    Subtype.ext (rotationGenerator_zero x)
  simpa using tendsto_average_log_norm_fourier_of_mem_birkhoffConvSet hTM
    (τ := 0) (by simpa using hξ) h0_mem (h0_eq.symm ▸ hBirk)

/-- For $b \neq 0$, if $1 \in H$ belongs to `birkhoffConvSet c x b ξ` and $\xi \in
\Theta_{\widehat{f}}$, then $C(\xi) \le 0$. -/
theorem lyapunovExponent_nonpos_of_one_mem_birkhoffConvSet {n : ℕ} {c : Fin n → ℂ}
    {x : Fin n → ℝ} {b : ℝ} (hb : b ≠ 0) {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f)
    (hBirk : (1 : TauCeti.closedZpowers (rotationGenerator x b)) ∈ birkhoffConvSet c x b ξ) :
    lyapunovExponent c x b ξ ≤ 0 :=
  lyapunovExponent_nonpos_of_tendsto hb
    (tendsto_average_log_norm_fourier_of_one_mem_birkhoffConvSet hTM hξ hBirk)

end PositiveLyapunov

section NegativeLyapunov

/-- Unconditional backward exponential growth: if $C(\xi) < 0$ at $\xi \in \Theta_{\widehat{f}}$,
eventually $\lvert \widehat{f}(\xi - m b) \rvert \ge \exp(\tfrac{1}{2} m (-C(\xi)))$. -/
theorem eventually_norm_fourier_sub_ge_exp_of_lyapunovExponent_neg {n : ℕ} {c : Fin n → ℂ}
    {x : Fin n → ℝ} {b : ℝ} {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f) (hC : lyapunovExponent c x b ξ < 0) :
    ∀ᶠ m : ℕ in atTop,
      Real.exp ((1 / 2 : ℝ) * (m : ℝ) * (-lyapunovExponent c x b ξ)) ≤
        ‖𝓕 f (ξ - (m : ℝ) * b)‖ := by
  have hev := eventually_average_log_norm_fourier_sub_gt hTM hξ
    (show 0 < (-lyapunovExponent c x b ξ) / 2 by linarith)
  filter_upwards [eventually_ge_atTop 1, hev] with m hm hgt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hhalf : (1 / 2 : ℝ) * (-lyapunovExponent c x b ξ) <
      (m : ℝ)⁻¹ * Real.log ‖𝓕 f (ξ - (m : ℝ) * b)‖ := by linarith
  have hmul := mul_lt_mul_of_pos_left hhalf hm_pos
  rw [mul_inv_cancel_left₀ hm_pos.ne'] at hmul
  have hnorm_pos : 0 < ‖𝓕 f (ξ - (m : ℝ) * b)‖ := by
    rw [show ξ - (m : ℝ) * b = ξ + ((-(m : ℤ) : ℤ) : ℝ) * b by push_cast; ring]
    exact norm_fourier_pos_of_mem_nonvanishingProgSet hξ (-(m : ℤ))
  rw [← Real.exp_log hnorm_pos]
  exact Real.exp_le_exp.mpr (by linarith)

/-- If $C(\xi) < 0$ at $\xi \in \Theta_{\widehat{f}}$, then $\lvert \widehat{f}(\xi - m b) \rvert
\to \infty$ as $m \to \infty$. -/
theorem tendsto_norm_fourier_sub_atTop_of_lyapunovExponent_neg {n : ℕ} {c : Fin n → ℂ}
    {x : Fin n → ℝ} {b : ℝ} {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f) (hC : lyapunovExponent c x b ξ < 0) :
    Tendsto (fun m : ℕ ↦ ‖𝓕 f (ξ - (m : ℝ) * b)‖) atTop atTop := by
  have hpos : 0 < (1 / 2 : ℝ) * (-lyapunovExponent c x b ξ) := by linarith
  have hlin : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (m : ℝ) * (-lyapunovExponent c x b ξ))
      atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hpos).congr fun m ↦ by ring
  exact tendsto_atTop_mono' atTop
    (eventually_norm_fourier_sub_ge_exp_of_lyapunovExponent_neg hTM hξ hC)
    (Real.tendsto_exp_atTop.comp hlin)

/-- Unconditional nonnegativity: for $b \neq 0$, any Schwartz solution $f$, and $\xi \in
\Theta_{\widehat{f}}$, $0 \le C(\xi)$. -/
theorem lyapunovExponent_nonneg_of_mem_nonvanishingProgSet {n : ℕ} {c : Fin n → ℂ}
    {x : Fin n → ℝ} {b : ℝ} (hb : b ≠ 0) {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f) :
    0 ≤ lyapunovExponent c x b ξ := by
  by_contra! hC
  obtain ⟨m, hm1, hm0⟩ :=
    (((tendsto_norm_fourier_sub_atTop_of_lyapunovExponent_neg hTM hξ hC).eventually_ge_atTop
      1).and ((tendsto_norm_fourier_sub_nat_mul_atTop hb f ξ).eventually
      (gt_mem_nhds zero_lt_one))).exists
  linarith

/-- For $b \neq 0$ and $\xi \in \Theta_{\widehat{f}}$, if $\langle e^{\xi A} h c, \mathbf{1}
\rangle$ never vanishes on $H$, then $C(\xi) = 0$. -/
theorem lyapunovExponent_eq_zero_of_forall_ne_zero {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ}
    {b : ℝ} (hb : b ≠ 0) {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f)
    (hne : ∀ h : TauCeti.closedZpowers (rotationGenerator x b),
      torusLinearForm (rotatedCoeffVec c x ξ) h.1 ≠ 0) :
    lyapunovExponent c x b ξ = 0 :=
  le_antisymm (lyapunovExponent_nonpos_of_forall_ne_zero hb hTM hξ hne)
    (lyapunovExponent_nonneg_of_mem_nonvanishingProgSet hb hTM hξ)

/-- For $b \neq 0$ and $\xi \in \Theta_{\widehat{f}}$, if $1 \in H$ lies in
`birkhoffConvSet c x b ξ`, then $C(\xi) = 0$. -/
theorem lyapunovExponent_eq_zero_of_one_mem_birkhoffConvSet {n : ℕ} {c : Fin n → ℂ}
    {x : Fin n → ℝ} {b : ℝ} (hb : b ≠ 0) {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f)
    (hBirk : (1 : TauCeti.closedZpowers (rotationGenerator x b)) ∈ birkhoffConvSet c x b ξ) :
    lyapunovExponent c x b ξ = 0 :=
  le_antisymm (lyapunovExponent_nonpos_of_one_mem_birkhoffConvSet hb hTM hξ hBirk)
    (lyapunovExponent_nonneg_of_mem_nonvanishingProgSet hb hTM hξ)

end NegativeLyapunov

section AtkinsonRecurrenceSet

/-- The Atkinson recurrence set $\Omega = \{h \in H : \liminf_{m \to \infty} \lvert \sum_{k=0}^{m-1}
\varphi_\xi(T^k h) \rvert = 0\}$ in `EReal`. -/
def atkinsonRecurrenceSet {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ) :
    Set (TauCeti.closedZpowers (rotationGenerator x b)) :=
  {h | Filter.liminf
    (fun m : ℕ ↦
      ((|birkhoffSum (monotheticRotation (rotationGenerator x b))
          (phiObservable c x b ξ) m h| : ℝ) : EReal))
    atTop = 0}

/-- Definitional formula for `atkinsonRecurrenceSet`. -/
lemma atkinsonRecurrenceSet_def {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ) :
    atkinsonRecurrenceSet c x b ξ =
      {h | Filter.liminf
        (fun m : ℕ ↦
          ((|birkhoffSum (monotheticRotation (rotationGenerator x b))
              (phiObservable c x b ξ) m h| : ℝ) : EReal))
        atTop = 0} := by
  rfl

/-- Membership characterization for `atkinsonRecurrenceSet`. -/
@[simp, grind =]
lemma mem_atkinsonRecurrenceSet_iff {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ)
    (h : TauCeti.closedZpowers (rotationGenerator x b)) :
    h ∈ atkinsonRecurrenceSet c x b ξ ↔
      Filter.liminf
        (fun m : ℕ ↦
          ((|birkhoffSum (monotheticRotation (rotationGenerator x b))
              (phiObservable c x b ξ) m h| : ℝ) : EReal))
        atTop = 0 :=
  Iff.rfl

/-- Characterization of `atkinsonRecurrenceSet` by infinitely many positive return times to
$(-\varepsilon, \varepsilon)$ for every $\varepsilon > 0$. -/
theorem mem_atkinsonRecurrenceSet_iff_infinite {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ)
    (b ξ : ℝ) (h : TauCeti.closedZpowers (rotationGenerator x b)) :
    h ∈ atkinsonRecurrenceSet c x b ξ ↔
      ∀ ε : ℝ, 0 < ε →
        {m : ℕ | 1 ≤ m ∧
          |birkhoffSum (monotheticRotation (rotationGenerator x b))
            (phiObservable c x b ξ) m h| < ε}.Infinite := by
  rw [mem_atkinsonRecurrenceSet_iff]
  set a : ℕ → ℝ := fun m ↦
    |birkhoffSum (monotheticRotation (rotationGenerator x b)) (phiObservable c x b ξ) m h|
  have hnonneg : (0 : EReal) ≤ Filter.liminf (fun m : ℕ ↦ ((a m : ℝ) : EReal)) atTop :=
    le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦
      EReal.coe_nonneg.mpr (abs_nonneg _))
  refine ⟨fun hlim ε hε ↦ ?_, fun hinf ↦ le_antisymm ?_ hnonneg⟩
  · have hlt : Filter.liminf (fun m : ℕ ↦ ((a m : ℝ) : EReal)) atTop < (ε : EReal) :=
      hlim.trans_lt (EReal.coe_pos.mpr hε)
    have hfreq : ∃ᶠ m : ℕ in atTop, a m < ε := by
      simpa only [EReal.coe_lt_coe_iff] using
        frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    exact Nat.frequently_atTop_iff_infinite.mp
      ((hfreq.and_eventually (eventually_ge_atTop 1)).mono fun _ hm ↦ ⟨hm.2, hm.1⟩)
  · rw [liminf_le_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact (not_lt_bot hy).elim
    | top => exact Frequently.of_forall fun m ↦ EReal.coe_lt_top (a m)
    | coe ε =>
      exact (Nat.frequently_atTop_iff_infinite.mpr (hinf ε (EReal.coe_pos.mp hy))).mono
        fun _ hm ↦ EReal.coe_lt_coe_iff.mpr hm.2

/-- Subsequence characterization of `atkinsonRecurrenceSet`: $h \in \Omega$ iff some strictly
increasing sequence $n_r \to \infty$ satisfies $\sum_{k=0}^{n_r - 1} \varphi_\xi(T^k h) \to 0$. -/
theorem mem_atkinsonRecurrenceSet_iff_exists_strictMono_tendsto {n : ℕ} (c : Fin n → ℂ)
    (x : Fin n → ℝ) (b ξ : ℝ) (h : TauCeti.closedZpowers (rotationGenerator x b)) :
    h ∈ atkinsonRecurrenceSet c x b ξ ↔
      ∃ nr : ℕ → ℕ, StrictMono nr ∧
        Tendsto (fun r : ℕ ↦
          birkhoffSum (monotheticRotation (rotationGenerator x b))
            (phiObservable c x b ξ) (nr r) h)
          atTop (𝓝 0) := by
  rw [mem_atkinsonRecurrenceSet_iff_infinite]
  set S : ℕ → ℝ := fun m ↦
    birkhoffSum (monotheticRotation (rotationGenerator x b)) (phiObservable c x b ξ) m h
  refine ⟨fun hinf ↦ ?_, ?_⟩
  · classical
    have hstep (r M : ℕ) : ∃ m : ℕ, M < m ∧ |S m| < ((r + 1 : ℕ) : ℝ)⁻¹ := by
      obtain ⟨m, hm_mem, hm_gt⟩ :=
        (hinf _ (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos r)))).exists_gt M
      exact ⟨m, hm_gt, hm_mem.2⟩
    choose next hnext_gt hnext_lt using hstep
    let nr : ℕ → ℕ := fun r ↦ Nat.rec (next 0 0) (fun k prev ↦ next (k + 1) prev) r
    have hnr_mono : StrictMono nr := strictMono_nat_of_lt_succ fun r ↦ hnext_gt (r + 1) (nr r)
    have hnr_bound (r : ℕ) : |S (nr r)| ≤ ((r + 1 : ℕ) : ℝ)⁻¹ := by
      cases r with
      | zero => exact (hnext_lt 0 0).le
      | succ k => exact (hnext_lt (k + 1) (nr k)).le
    have hinv_zero : Tendsto (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact ⟨nr, hnr_mono, tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (fun _ ↦ norm_nonneg _) (fun r ↦ by simpa [Real.norm_eq_abs] using hnr_bound r) hinv_zero)⟩
  · rintro ⟨nr, hnr, htend⟩ ε hε
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((tendsto_zero_iff_norm_tendsto_zero.mp htend).eventually (gt_mem_nhds hε))
    refine infinite_of_injOn_mapsTo (f := fun k : ℕ ↦ nr (R + k + 1)) (s := univ) ?_ ?_
      infinite_univ
    · intro a _ b _ hab
      dsimp only at hab
      have hEq := hnr.injective hab
      omega
    · intro k _
      exact ⟨le_trans (show 1 ≤ R + k + 1 by omega) (hnr.id_le (R + k + 1)),
        by simpa [Real.norm_eq_abs] using hR (R + k + 1) (by omega)⟩

/-- Atkinson's recurrence theorem on $(H, T, \mu)$: whenever $C(\xi) = 0$, the recurrence set
`atkinsonRecurrenceSet c x b ξ` has full Haar probability measure `1`. -/
theorem haarProb_atkinsonRecurrenceSet_eq_one {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ}
    {b ξ : ℝ} (hC : lyapunovExponent c x b ξ = 0) :
    TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b))
      (atkinsonRecurrenceSet c x b ξ) = 1 := by
  let u := rotationGenerator x b
  let μ := TauCeti.haarProb (TauCeti.closedZpowers u)
  have hmean : ∫ h, phiObservable c x b ξ h ∂μ = 0 := by rwa [← lyapunovExponent_def]
  have hae_k : ∀ k : ℕ, ∀ᵐ h ∂μ,
      {m : ℕ | 1 ≤ m ∧
        |birkhoffSum (monotheticRotation u) (phiObservable c x b ξ) m h| <
          ((k + 1 : ℕ) : ℝ)⁻¹}.Infinite := fun k ↦
    (ergodic_monotheticRotation u).ae_infinite_birkhoffSum_abs_lt
      (integrable_phiObservable c x b ξ) hmean
      (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k)))
  have hae : ∀ᵐ h ∂μ, h ∈ atkinsonRecurrenceSet c x b ξ := by
    filter_upwards [ae_all_iff.mpr hae_k] with h hk
    rw [mem_atkinsonRecurrenceSet_iff_infinite]
    intro ε hε
    obtain ⟨k, hk_lt⟩ := exists_nat_one_div_lt hε
    refine (hk k).mono fun m hm ↦ ?_
    rcases hm with ⟨hm1, hm2⟩
    exact ⟨hm1, hm2.trans (by simpa [one_div] using hk_lt)⟩
  have hcompl : μ (atkinsonRecurrenceSet c x b ξ)ᶜ = 0 := ae_iff.mp hae
  refine le_antisymm prob_le_one ?_
  calc
    (1 : ℝ≥0∞) = μ univ := measure_univ.symm
    _ ≤ μ (atkinsonRecurrenceSet c x b ξ) + μ (atkinsonRecurrenceSet c x b ξ)ᶜ :=
      measure_univ_le_add_compl _
    _ = μ (atkinsonRecurrenceSet c x b ξ) := by rw [hcompl, add_zero]

/-- The unguarded signed `liminf` set $\{h \in H : \liminf_{m \to \infty}
\sum_{k=0}^{m-1} \varphi_\xi(T^k h) = 0\}$ without absolute values. -/
def rawAtkinsonRecurrenceSet {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ) :
    Set (TauCeti.closedZpowers (rotationGenerator x b)) :=
  {h | Filter.liminf
    (fun m : ℕ ↦
      ((birkhoffSum (monotheticRotation (rotationGenerator x b))
          (phiObservable c x b ξ) m h : ℝ) : EReal))
    atTop = 0}

/-- Definitional formula for `rawAtkinsonRecurrenceSet`. -/
lemma rawAtkinsonRecurrenceSet_def {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ) :
    rawAtkinsonRecurrenceSet c x b ξ =
      {h | Filter.liminf
        (fun m : ℕ ↦
          ((birkhoffSum (monotheticRotation (rotationGenerator x b))
              (phiObservable c x b ξ) m h : ℝ) : EReal))
        atTop = 0} := by
  rfl

/-- Membership characterization for `rawAtkinsonRecurrenceSet`. -/
@[simp, grind =]
lemma mem_rawAtkinsonRecurrenceSet_iff {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ)
    (h : TauCeti.closedZpowers (rotationGenerator x b)) :
    h ∈ rawAtkinsonRecurrenceSet c x b ξ ↔
      Filter.liminf
        (fun m : ℕ ↦
          ((birkhoffSum (monotheticRotation (rotationGenerator x b))
              (phiObservable c x b ξ) m h : ℝ) : EReal))
        atTop = 0 :=
  Iff.rfl

/-- Every point whose signed Birkhoff sums have `liminf` equal to `0` also belongs to
`atkinsonRecurrenceSet`. -/
theorem rawAtkinsonRecurrenceSet_subset_atkinsonRecurrenceSet {n : ℕ} (c : Fin n → ℂ)
    (x : Fin n → ℝ) (b ξ : ℝ) :
    rawAtkinsonRecurrenceSet c x b ξ ⊆ atkinsonRecurrenceSet c x b ξ := by
  intro h hh
  rw [mem_rawAtkinsonRecurrenceSet_iff] at hh
  rw [mem_atkinsonRecurrenceSet_iff_infinite]
  set S : ℕ → ℝ := fun m ↦
    birkhoffSum (monotheticRotation (rotationGenerator x b)) (phiObservable c x b ξ) m h
  intro ε hε
  have hev_gt : ∀ᶠ m : ℕ in atTop, -ε < S m := by
    have hlt : ((-ε : ℝ) : EReal) < Filter.liminf (fun m : ℕ ↦ ((S m : ℝ) : EReal)) atTop :=
      (EReal.coe_neg'.mpr (neg_neg_of_pos hε)).trans_eq hh.symm
    simpa only [EReal.coe_lt_coe_iff] using eventually_lt_of_lt_liminf hlt
  have hfreq_lt : ∃ᶠ m : ℕ in atTop, S m < ε := by
    have hlt : Filter.liminf (fun m : ℕ ↦ ((S m : ℝ) : EReal)) atTop < (ε : EReal) :=
      hh.trans_lt (EReal.coe_pos.mpr hε)
    simpa only [EReal.coe_lt_coe_iff] using frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  exact Nat.frequently_atTop_iff_infinite.mp
    ((hfreq_lt.and_eventually ((eventually_ge_atTop 1).and hev_gt)).mono fun _ hm ↦
      ⟨hm.2.1, abs_lt.mpr ⟨hm.2.2, hm.1⟩⟩)

/-- Genuine counterexample showing `rawAtkinsonRecurrenceSet` need not have full Haar measure when
$C(\xi) = 0$: on a zero-free two-element subgroup $H = \{1, g\}$ with $b = 1 \neq 0$,
`atkinsonRecurrenceSet` has measure `1` while `rawAtkinsonRecurrenceSet` has measure `1 / 2`. -/
theorem exists_rawAtkinsonRecurrenceSet_measure_ne_one :
    ∃ (c : Fin 2 → ℂ) (x : Fin 2 → ℝ) (b ξ : ℝ),
      b ≠ 0 ∧
      (∀ h : TauCeti.closedZpowers (rotationGenerator x b),
        torusLinearForm (rotatedCoeffVec c x ξ) h.1 ≠ 0) ∧
      (∀ j : ℤ, trigPoly c x (ξ + (j : ℝ) * b) ≠ 0) ∧
      lyapunovExponent c x b ξ = 0 ∧
      TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b))
        (atkinsonRecurrenceSet c x b ξ) = 1 ∧
      TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b))
        (rawAtkinsonRecurrenceSet c x b ξ) = 1 / 2 ∧
      TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b))
        (rawAtkinsonRecurrenceSet c x b ξ) ≠ 1 := by
  let c : Fin 2 → ℂ :=
    ![((Real.exp 1 + Real.exp (-1)) / 2 : ℂ), ((Real.exp 1 - Real.exp (-1)) / 2 : ℂ)]
  let x : Fin 2 → ℝ := ![(0 : ℝ), 1 / 2]
  refine ⟨c, x, 1, 0, one_ne_zero, ?_⟩
  let u := rotationGenerator x 1
  let g : TauCeti.closedZpowers u := ⟨u, TauCeti.mem_closedZpowers u⟩
  have hu0 : (u 0 : ℂ) = 1 := by simp [u, x]
  have hu1 : (u 1 : ℂ) = -1 := by
    rw [coe_rotationGenerator_apply]
    have hexp : -2 * (Real.pi : ℂ) * Complex.I * (x 1 : ℂ) * ((1 : ℝ) : ℂ) =
        -(Real.pi * Complex.I) := by push_cast; simp [x]; ring
    rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hu_sq : u ^ 2 = 1 := by ext k; fin_cases k <;> simp [Pi.pow_apply, hu0, hu1]
  have hg_sq : g * g = 1 := Subtype.ext (by change u * u = 1; rw [← sq, hu_sq])
  have hg_ne_one : g ≠ 1 := fun hEq ↦ by
    have h1 := congrArg (fun h : TauCeti.closedZpowers u ↦ (h.1 1 : ℂ)) hEq
    change (u 1 : ℂ) = 1 at h1; rw [hu1] at h1; norm_num at h1
  have hcarrier : ∀ h : TauCeti.closedZpowers u, h = 1 ∨ h = g := by
    have hzpow_sub : (Subgroup.zpowers u : Set (Fin 2 → Circle)) ⊆ {1} ∪ {u} := by
      rintro _ ⟨j, rfl⟩
      dsimp only
      rcases Int.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; rw [show m + m = 2 * m by ring, zpow_mul, zpow_two, ← sq, hu_sq, one_zpow]; rfl
      · right; rw [zpow_add, zpow_one, zpow_mul, zpow_two, ← sq, hu_sq, one_zpow, one_mul]; rfl
    have htop : (TauCeti.closedZpowers u : Set (Fin 2 → Circle)) ⊆ {1} ∪ {u} := by
      rw [TauCeti.closedZpowers_def]
      exact closure_minimal hzpow_sub ((finite_singleton 1).union (finite_singleton u)).isClosed
    intro h
    rcases htop h.2 with h1 | hu_eq
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext hu_eq)
  have hlin1 : torusLinearForm (rotatedCoeffVec c x 0) (1 : TauCeti.closedZpowers u).1 =
      (Real.exp 1 : ℂ) := by
    rw [torusLinearForm_def, Fin.sum_univ_two]
    simp only [rotatedCoeffVec_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Subgroup.coe_one, Pi.one_apply, c]
    push_cast; ring
  have hling : torusLinearForm (rotatedCoeffVec c x 0) g.1 = (Real.exp (-1) : ℂ) := by
    rw [torusLinearForm_def, Fin.sum_univ_two]
    have hg0 : (g.1 0 : ℂ) = 1 := hu0
    have hg1 : (g.1 1 : ℂ) = -1 := hu1
    simp only [rotatedCoeffVec_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      hg0, hg1, c]
    push_cast; ring
  have hphi1 : phiObservable c x 1 0 1 = 1 := by
    rw [phiObservable_eq_torusLinearForm, hlin1, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos 1).le, Real.log_exp]
  have hphig : phiObservable c x 1 0 g = -1 := by
    rw [phiObservable_eq_torusLinearForm, hling, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos (-1)).le, Real.log_exp]
  have hne_all : ∀ h : TauCeti.closedZpowers u,
      torusLinearForm (rotatedCoeffVec c x 0) h.1 ≠ 0 := fun h ↦ by
    rcases hcarrier h with rfl | rfl
    · rw [hlin1]; exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero 1)
    · rw [hling]; exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-1))
  have hnz_prog : ∀ j : ℤ, trigPoly c x (0 + (j : ℝ) * 1) ≠ 0 := fun j ↦ by
    rw [← torusLinearForm_rotatedCoeffVec_zpow]; exact hne_all (g ^ j)
  let μ := TauCeti.haarProb (TauCeti.closedZpowers u)
  have huniv_eq : (univ : Set (TauCeti.closedZpowers u)) = {1} ∪ {g} := by
    ext h; simp only [mem_univ, mem_union, mem_singleton_iff, true_iff]; exact hcarrier h
  have hdisj : Disjoint ({1} : Set (TauCeti.closedZpowers u)) {g} :=
    disjoint_singleton.mpr hg_ne_one.symm
  have hμ_eq : μ {g} = μ {1} := by
    rw [← (measurePreserving_monotheticRotation u).measure_preimage
      (MeasurableSet.singleton g).nullMeasurableSet]
    congr 1; ext h
    simp only [mem_preimage, mem_singleton_iff, monotheticRotation_apply]
    exact ⟨fun hh ↦ by
      have hmul := congrArg (g * ·) hh
      rwa [← mul_assoc, hg_sq, one_mul] at hmul, fun hh ↦ by rw [hh, mul_one]⟩
  have hμ1 : μ {1} = 1 / 2 := by
    have hsum : μ {1} + μ {g} = 1 := by
      rw [← measure_union hdisj (MeasurableSet.singleton g), ← huniv_eq, measure_univ]
    rw [hμ_eq, ← two_mul] at hsum
    exact (ENNReal.eq_div_iff (by norm_num) (by norm_num)).mpr hsum
  have hC0 : lyapunovExponent c x 1 0 = 0 := by
    have hphi_ind : ∀ h : TauCeti.closedZpowers u, phiObservable c x 1 0 h =
        ({1} : Set (TauCeti.closedZpowers u)).indicator (fun _ ↦ (1 : ℝ)) h +
          ({g} : Set (TauCeti.closedZpowers u)).indicator (fun _ ↦ (-1 : ℝ)) h := fun h ↦ by
      rcases hcarrier h with rfl | rfl
      · rw [hphi1]; simp [hg_ne_one.symm]
      · rw [hphig]; simp [hg_ne_one]
    rw [lyapunovExponent_def]
    simp only [hphi_ind]
    rw [integral_add
      ((integrable_const (1 : ℝ)).indicator (MeasurableSet.singleton 1))
      ((integrable_const (-1 : ℝ)).indicator (MeasurableSet.singleton g)),
      integral_indicator_const _ (MeasurableSet.singleton 1),
      integral_indicator_const _ (MeasurableSet.singleton g)]
    simp only [smul_eq_mul, measureReal_def]
    dsimp only [μ] at hμ_eq
    rw [hμ_eq]; ring
  have hrot1 : monotheticRotation u 1 = g := mul_one g
  have hrotg : monotheticRotation u g = 1 := hg_sq
  have hiter2 : ∀ (k : ℕ) (h : TauCeti.closedZpowers u),
      (monotheticRotation u)^[2 * k] h = h := by
    intro k
    induction k with
    | zero => intro h; rfl
    | succ k ih =>
      intro h
      rw [show 2 * (k + 1) = 2 + 2 * k by ring, Function.iterate_add_apply, ih]
      rcases hcarrier h with rfl | rfl
      · rw [Function.iterate_succ_apply', Function.iterate_one, hrot1, hrotg]
      · rw [Function.iterate_succ_apply', Function.iterate_one, hrotg, hrot1]
  have hS_even : ∀ q : ℕ,
      birkhoffSum (monotheticRotation u) (phiObservable c x 1 0) (2 * q) 1 = 0 ∧
      birkhoffSum (monotheticRotation u) (phiObservable c x 1 0) (2 * q) g = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2 * (q + 1) = 2 * q + 2 by ring, birkhoffSum_add_right_apply,
        birkhoffSum_add_right_apply, ih.1, ih.2, zero_add, zero_add, hiter2 q 1, hiter2 q g]
      simp only [birkhoffSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Function.iterate_zero, id_eq, Function.iterate_one, hrot1, hrotg, hphi1, hphig]
      norm_num
  have h1_raw : (1 : TauCeti.closedZpowers u) ∈ rawAtkinsonRecurrenceSet c x 1 0 := by
    rw [mem_rawAtkinsonRecurrenceSet_iff]
    have hnonneg : ∀ m : ℕ,
        0 ≤ birkhoffSum (monotheticRotation u) (phiObservable c x 1 0) m 1 := fun m ↦ by
      rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rw [show q + q = 2 * q by ring, (hS_even q).1]
      · rw [birkhoffSum_add_right_apply, (hS_even q).1, zero_add, hiter2 q 1,
          birkhoffSum_one_apply, hphi1]; norm_num
    refine le_antisymm (liminf_le_of_frequently_le (Nat.frequently_atTop_iff_infinite.mpr ?_))
      (le_liminf_of_le (by isBoundedDefault)
        (Eventually.of_forall fun m ↦ EReal.coe_nonneg.mpr (hnonneg m)))
    refine infinite_of_injOn_mapsTo (f := fun q : ℕ ↦ 2 * q) (s := univ)
      (fun a _ b _ h ↦ by dsimp only at h; omega) (fun q _ ↦ ?_) infinite_univ
    change (((birkhoffSum (monotheticRotation u) (phiObservable c x 1 0) (2 * q) 1 : ℝ) : EReal))
      ≤ 0
    rw [(hS_even q).1]; rfl
  have hg_not_raw : g ∉ rawAtkinsonRecurrenceSet c x 1 0 := by
    rw [mem_rawAtkinsonRecurrenceSet_iff]
    intro hlim
    have hlt : ((-1 / 2 : ℝ) : EReal) < Filter.liminf (fun m : ℕ ↦
        ((birkhoffSum (monotheticRotation u) (phiObservable c x 1 0) m g : ℝ) : EReal)) atTop :=
      (EReal.coe_neg'.mpr (by norm_num)).trans_eq hlim.symm
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (by simpa only [EReal.coe_lt_coe_iff] using eventually_lt_of_lt_liminf hlt)
    have hodd := hN (2 * N + 1) (by omega)
    rw [birkhoffSum_add_right_apply, (hS_even N).2, zero_add, hiter2 N g, birkhoffSum_one_apply,
      hphig] at hodd
    linarith
  have hraw_eq : rawAtkinsonRecurrenceSet c x 1 0 = {1} := by
    ext h; rcases hcarrier h with rfl | rfl <;> simp [h1_raw, hg_not_raw, hg_ne_one]
  have hμ_raw : μ (rawAtkinsonRecurrenceSet c x 1 0) = 1 / 2 := by rw [hraw_eq, hμ1]
  exact ⟨hne_all, hnz_prog, hC0, haarProb_atkinsonRecurrenceSet_eq_one hC0, hμ_raw,
    by rw [hμ_raw]; norm_num⟩

end AtkinsonRecurrenceSet

section RecurrentObstruction

/-- When $e^{\tau A}$ belongs to the image of `atkinsonRecurrenceSet c x b ξ` and $\xi + \tau \in
\Theta_{\widehat{f}}$, some strictly increasing sequence $n_r \to \infty$ satisfies
$\log \lvert \widehat{f}(\xi + \tau + n_r b) \rvert \to \log \lvert \widehat{f}(\xi + \tau)
\rvert$ and $\lvert \widehat{f}(\xi + \tau + n_r b) \rvert \to \lvert \widehat{f}(\xi + \tau)
\rvert \neq 0$. -/
theorem exists_strictMono_tendsto_norm_fourier_of_mem_atkinsonRecurrenceSet {n : ℕ}
    {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ} {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ τ : ℝ}
    (hξτ : ξ + τ ∈ nonvanishingProgSet b f)
    (hrec : rotationGenerator x τ ∈ Subtype.val '' atkinsonRecurrenceSet c x b ξ) :
    ∃ nr : ℕ → ℕ, StrictMono nr ∧
      Tendsto (fun r : ℕ ↦ Real.log ‖𝓕 f (ξ + τ + (nr r : ℝ) * b)‖)
        atTop (𝓝 (Real.log ‖𝓕 f (ξ + τ)‖)) ∧
      Tendsto (fun r : ℕ ↦ ‖𝓕 f (ξ + τ + (nr r : ℝ) * b)‖)
        atTop (𝓝 ‖𝓕 f (ξ + τ)‖) ∧
      ‖𝓕 f (ξ + τ)‖ ≠ 0 := by
  obtain ⟨hτ, hhτ_mem, hhτ_val⟩ := hrec
  have hτ_sub : rotationGenerator x τ ∈ TauCeti.closedZpowers (rotationGenerator x b) :=
    hhτ_val ▸ hτ.2
  have hhτ_eq : hτ = ⟨rotationGenerator x τ, hτ_sub⟩ := Subtype.ext hhτ_val
  rw [hhτ_eq, mem_atkinsonRecurrenceSet_iff_exists_strictMono_tendsto] at hhτ_mem
  obtain ⟨nr, hnr, htend_sum⟩ := hhτ_mem
  have htend_log : Tendsto (fun r : ℕ ↦ Real.log ‖𝓕 f (ξ + τ + (nr r : ℝ) * b)‖)
      atTop (𝓝 (Real.log ‖𝓕 f (ξ + τ)‖)) := by
    have hadd := htend_sum.add_const (Real.log ‖𝓕 f (ξ + τ)‖); rw [zero_add] at hadd
    exact hadd.congr fun r ↦ by
      rw [birkhoffSum_phiObservable_eq_sum_log_trigPoly c x b ξ τ hτ_sub (nr r),
        ← log_norm_fourier_add_nat_mul hTM hξτ (nr r)]
  have hpos_base : 0 < ‖𝓕 f (ξ + τ)‖ := norm_fourier_self_pos_of_mem_nonvanishingProgSet hξτ
  have htend_norm : Tendsto (fun r : ℕ ↦ ‖𝓕 f (ξ + τ + (nr r : ℝ) * b)‖)
      atTop (𝓝 ‖𝓕 f (ξ + τ)‖) := by
    have hexp := (Real.continuous_exp.tendsto _).comp htend_log
    rw [Real.exp_log hpos_base] at hexp
    exact hexp.congr fun r ↦ Real.exp_log
      (by simpa using norm_fourier_pos_of_mem_nonvanishingProgSet hξτ (nr r : ℤ))
  exact ⟨nr, hnr, htend_log, htend_norm, hpos_base.ne'⟩

/-- **Obstruction in the recurrent case**: for $b \neq 0$, no Schwartz solution $f$ of the
translation--modulation identity can satisfy $\xi + \tau \in \Theta_{\widehat{f}}$ when
$e^{\tau A}$ belongs to the Atkinson recurrence set `atkinsonRecurrenceSet c x b ξ`. -/
theorem recurrent_obstruction {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ} (hb : b ≠ 0)
    {f : 𝓢(ℝ, ℂ)} (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ τ : ℝ}
    (hξτ : ξ + τ ∈ nonvanishingProgSet b f)
    (hrec : rotationGenerator x τ ∈ Subtype.val '' atkinsonRecurrenceSet c x b ξ) :
    False := by
  obtain ⟨nr, hnr, _, htend_norm, hne0⟩ :=
    exists_strictMono_tendsto_norm_fourier_of_mem_atkinsonRecurrenceSet hTM hξτ hrec
  exact hne0 (tendsto_nhds_unique htend_norm
    ((tendsto_norm_fourier_add_nat_mul_atTop hb f (ξ + τ)).comp hnr.tendsto_atTop))

/-- Corollary of `recurrent_obstruction` for `rawAtkinsonRecurrenceSet`. -/
theorem recurrent_obstruction_of_mem_rawAtkinsonRecurrenceSet {n : ℕ} {c : Fin n → ℂ}
    {x : Fin n → ℝ} {b : ℝ} (hb : b ≠ 0) {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ τ : ℝ}
    (hξτ : ξ + τ ∈ nonvanishingProgSet b f)
    (hrec : rotationGenerator x τ ∈ Subtype.val '' rawAtkinsonRecurrenceSet c x b ξ) :
    False :=
  recurrent_obstruction hb hTM hξτ
    (image_mono (rawAtkinsonRecurrenceSet_subset_atkinsonRecurrenceSet c x b ξ) hrec)

/-- Operator-distinctness formulation of the recurrent obstruction valid for all $b \in \mathbb{R}$
whenever `translateComboCLM c x ≠ modulateCLM b`. -/
theorem recurrent_obstruction_of_ne_modulateCLM {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ}
    {b : ℝ} (hne : translateComboCLM c x ≠ modulateCLM b) {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ τ : ℝ}
    (hξτ : ξ + τ ∈ nonvanishingProgSet b f)
    (hrec : rotationGenerator x τ ∈ Subtype.val '' atkinsonRecurrenceSet c x b ξ) :
    False := by
  by_cases hb : b = 0
  · subst hb; rw [← translateComboCLM_eq_sum] at hTM
    exact ne_zero_of_mem_nonvanishingProgSet hξτ
      (eq_zero_of_translateComboCLM_eq_modulateCLM_zero hne hTM)
  · exact recurrent_obstruction hb hTM hξτ hrec

/-- Negated-existential formulation of the recurrent $C(\xi) = 0$ obstruction for $b \neq 0$. -/
theorem not_exists_ne_zero_schwartz_recurrent {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ)
    {b : ℝ} (hb : b ≠ 0) :
    ¬ ∃ (f : 𝓢(ℝ, ℂ)) (ξ τ : ℝ),
      f ≠ 0 ∧
      (∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) ∧
      ξ ∈ nonvanishingProgSet b f ∧
      lyapunovExponent c x b ξ = 0 ∧
      ξ + τ ∈ nonvanishingProgSet b f ∧
      rotationGenerator x τ ∈ Subtype.val '' atkinsonRecurrenceSet c x b ξ := by
  rintro ⟨f, ξ, τ, _, hTM, _, _, hξτ, hrec⟩
  exact recurrent_obstruction hb hTM hξτ hrec

/-- Sharpness of $b \neq 0$ in `not_exists_ne_zero_schwartz_recurrent`: at $b = 0$, $n = 1$,
$c = (1)$, and $x = (0)$, the Gaussian witness satisfies the full recurrence conjunction. -/
theorem exists_ne_zero_schwartz_recurrent_at_zero :
    ∃ (f : 𝓢(ℝ, ℂ)) (ξ τ : ℝ),
      f ≠ 0 ∧
      (∑ k : Fin 1, (![1] k : ℂ) • f.compSubConstCLM ℂ (![0] k) = modulateCLM 0 f) ∧
      ξ ∈ nonvanishingProgSet 0 f ∧
      lyapunovExponent (![(1 : ℂ)]) (![(0 : ℝ)]) 0 ξ = 0 ∧
      ξ + τ ∈ nonvanishingProgSet 0 f ∧
      rotationGenerator (![(0 : ℝ)]) τ ∈
        Subtype.val '' atkinsonRecurrenceSet (![(1 : ℂ)]) (![(0 : ℝ)]) 0 ξ := by
  obtain ⟨f, hf_ne, hf_TM, hf_prog, _, _⟩ := exists_schwartz_ne_zero_not_tendsto_prog_zero
  let c : Fin 1 → ℂ := ![(1 : ℂ)]
  let x : Fin 1 → ℝ := ![(0 : ℝ)]
  have hphi_zero : phiObservable c x 0 0 = fun _ ↦ 0 := by
    ext h
    have hh1 : h.1 = 1 := by
      have hsub : (TauCeti.closedZpowers (rotationGenerator x 0) : Set (Fin 1 → Circle)) ⊆ {1} := by
        rw [TauCeti.closedZpowers_def, rotationGenerator_zero]
        exact closure_minimal (by rintro _ ⟨j, rfl⟩; simp) isClosed_singleton
      exact hsub h.2
    rw [phiObservable_eq_torusLinearForm, hh1, torusLinearForm_def, Fin.sum_univ_one]
    simp [c, x]
  have hC0 : lyapunovExponent c x 0 0 = 0 := by rw [lyapunovExponent_def, hphi_zero, integral_zero]
  have h1_rec : (1 : TauCeti.closedZpowers (rotationGenerator x 0)) ∈
      atkinsonRecurrenceSet c x 0 0 := by
    rw [mem_atkinsonRecurrenceSet_iff_infinite]
    intro ε hε
    refine infinite_of_injOn_mapsTo (f := fun k : ℕ ↦ k + 1) (s := univ)
      (fun a _ b _ h ↦ by dsimp only at h; omega) (fun k _ ↦ ?_) infinite_univ
    simp only [mem_ofPred_eq, hphi_zero, birkhoffSum, Finset.sum_const_zero, abs_zero]
    exact ⟨by omega, hε⟩
  exact ⟨f, 0, 0, hf_ne, hf_TM, hf_prog 0, hC0, by simpa using hf_prog 0,
    ⟨1, h1_rec, (rotationGenerator_zero x).symm⟩⟩

end RecurrentObstruction

section SummaryAndFiniteSubgroup

/-- The one-parameter torus curve $\{e^{\tau A} : \tau \in \mathbb{R}\} \subseteq (S^1)^n$. -/
def oneParamOrbitSet {n : ℕ} (x : Fin n → ℝ) : Set (Fin n → Circle) :=
  Set.range (rotationGenerator x)

/-- Definitional formula for `oneParamOrbitSet`. -/
lemma oneParamOrbitSet_def {n : ℕ} (x : Fin n → ℝ) :
    oneParamOrbitSet x = Set.range (rotationGenerator x) := by
  rfl

/-- Membership characterization for `oneParamOrbitSet`. -/
@[simp, grind =]
lemma mem_oneParamOrbitSet_iff {n : ℕ} (x : Fin n → ℝ) (z : Fin n → Circle) :
    z ∈ oneParamOrbitSet x ↔ ∃ τ : ℝ, rotationGenerator x τ = z :=
  Iff.rfl

/-- The degenerate zero-Lyapunov frequency set of $\xi \in \Theta_{\widehat{f}}$ with $C(\xi) = 0$
whose Atkinson recurrence set $\Omega$ is disjoint from $\{e^{\tau A} : \tau \in \mathbb{R}\}$. -/
def degenerateSubcaseSet {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b : ℝ) (f : 𝓢(ℝ, ℂ)) :
    Set ℝ :=
  {ξ ∈ nonvanishingProgSet b f |
    lyapunovExponent c x b ξ = 0 ∧
      Disjoint (Subtype.val '' atkinsonRecurrenceSet c x b ξ) (oneParamOrbitSet x)}

/-- Definitional formula for `degenerateSubcaseSet`. -/
lemma degenerateSubcaseSet_def {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b : ℝ) (f : 𝓢(ℝ, ℂ)) :
    degenerateSubcaseSet c x b f =
      {ξ ∈ nonvanishingProgSet b f |
        lyapunovExponent c x b ξ = 0 ∧
          Disjoint (Subtype.val '' atkinsonRecurrenceSet c x b ξ) (oneParamOrbitSet x)} := by
  rfl

/-- Membership characterization for `degenerateSubcaseSet`. -/
@[simp, grind =]
lemma mem_degenerateSubcaseSet_iff {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b : ℝ)
    (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    ξ ∈ degenerateSubcaseSet c x b f ↔
      ξ ∈ nonvanishingProgSet b f ∧
        lyapunovExponent c x b ξ = 0 ∧
        Disjoint (Subtype.val '' atkinsonRecurrenceSet c x b ξ) (oneParamOrbitSet x) :=
  Iff.rfl

/-- Even in the degenerate subcase $\xi \in \mathrm{degenerateSubcaseSet}$, Atkinson's recurrence
theorem guarantees $\mu(\Omega) = 1$. -/
theorem haarProb_atkinsonRecurrenceSet_eq_one_of_mem_degenerateSubcaseSet {n : ℕ}
    {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ} {f : 𝓢(ℝ, ℂ)} {ξ : ℝ}
    (hξ : ξ ∈ degenerateSubcaseSet c x b f) :
    TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b))
      (atkinsonRecurrenceSet c x b ξ) = 1 :=
  haarProb_atkinsonRecurrenceSet_eq_one ((mem_degenerateSubcaseSet_iff c x b f ξ).mp hξ).2.1

/-- **Summary reduction for nonzero Schwartz solutions**: when $b \neq 0$ and $f \neq 0$ satisfies
the translation--modulation identity, $\Theta_{\widehat{f}}$ is nonempty, $0 \le C(\xi)$ on
$\Theta_{\widehat{f}}$, and at every zero-free or Birkhoff-typical $\xi \in \Theta_{\widehat{f}}$
one has $C(\xi) = 0$, $\mu(\Omega) = 1$, and avoidance by $\Omega$ of all shifted progressions
$\xi + \tau \in \Theta_{\widehat{f}}$ (including every generator power $u^m$, $m \in \mathbb{Z}$).
-/
theorem summary_trichotomy_of_ne_zero {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ}
    (hb : b ≠ 0) {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0)
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) :
    (nonvanishingProgSet b f).Nonempty ∧
      (∀ ξ ∈ nonvanishingProgSet b f, 0 ≤ lyapunovExponent c x b ξ) ∧
      (∀ ξ ∈ nonvanishingProgSet b f,
        ((∀ h : TauCeti.closedZpowers (rotationGenerator x b),
            torusLinearForm (rotatedCoeffVec c x ξ) h.1 ≠ 0) ∨
          (1 : TauCeti.closedZpowers (rotationGenerator x b)) ∈ birkhoffConvSet c x b ξ) →
        lyapunovExponent c x b ξ = 0 ∧
          TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b))
            (atkinsonRecurrenceSet c x b ξ) = 1 ∧
          (∀ τ : ℝ, ξ + τ ∈ nonvanishingProgSet b f →
            rotationGenerator x τ ∉ Subtype.val '' atkinsonRecurrenceSet c x b ξ) ∧
          (∀ m : ℤ,
            (⟨rotationGenerator x b, TauCeti.mem_closedZpowers _⟩ :
              TauCeti.closedZpowers (rotationGenerator x b)) ^ m ∉
              atkinsonRecurrenceSet c x b ξ)) := by
  refine ⟨nonempty_nonvanishingProgSet_of_ne_zero hTM hf,
    fun ξ hξ ↦ lyapunovExponent_nonneg_of_mem_nonvanishingProgSet hb hTM hξ, fun ξ hξ hcase ↦ ?_⟩
  have hC0 : lyapunovExponent c x b ξ = 0 :=
    hcase.elim (lyapunovExponent_eq_zero_of_forall_ne_zero hb hTM hξ)
      (lyapunovExponent_eq_zero_of_one_mem_birkhoffConvSet hb hTM hξ)
  have havoid : ∀ τ : ℝ, ξ + τ ∈ nonvanishingProgSet b f →
      rotationGenerator x τ ∉ Subtype.val '' atkinsonRecurrenceSet c x b ξ :=
    fun τ hξτ hrec ↦ recurrent_obstruction hb hTM hξτ hrec
  refine ⟨hC0, haarProb_atkinsonRecurrenceSet_eq_one hC0, havoid, fun m hm ↦ ?_⟩
  let u := rotationGenerator x b
  let g : TauCeti.closedZpowers u := ⟨u, TauCeti.mem_closedZpowers u⟩
  have hval : ((g ^ m : TauCeti.closedZpowers u) : Fin n → Circle) =
      rotationGenerator x ((m : ℝ) * b) := by
    rw [Subgroup.coe_zpow, rotationGenerator_int_mul]
  exact havoid ((m : ℝ) * b) ((add_int_mul_mem_nonvanishingProgSet_iff b f ξ m).mpr hξ)
    ⟨g ^ m, hm, hval⟩

private lemma eq_univ_of_haarProb_eq_one_of_finite {n : ℕ} (u : Fin n → Circle)
    [Finite (TauCeti.closedZpowers u)] {s : Set (TauCeti.closedZpowers u)}
    (hs : TauCeti.haarProb (TauCeti.closedZpowers u) s = 1) : s = univ := by
  have : DiscreteTopology (TauCeti.closedZpowers u) := Finite.instDiscreteTopology
  ext h
  simp only [mem_univ, iff_true]
  by_contra hh
  have hpos : 0 < TauCeti.haarProb (TauCeti.closedZpowers u) {h} :=
    (isOpen_discrete {h}).measure_pos
      (TauCeti.haarProb (TauCeti.closedZpowers u)) (singleton_nonempty h)
  have hle :
      (1 : ℝ≥0∞) ≤
        TauCeti.haarProb (TauCeti.closedZpowers u) ({h} : Set (TauCeti.closedZpowers u))ᶜ :=
    hs ▸ measure_mono fun y hy hyeq ↦ hh ((mem_singleton_iff.mp hyeq) ▸ hy)
  have hadd : 1 + TauCeti.haarProb (TauCeti.closedZpowers u) {h} ≤ 1 := by
    have h1 : 1 + TauCeti.haarProb (TauCeti.closedZpowers u) {h} ≤
        TauCeti.haarProb (TauCeti.closedZpowers u) ({h} : Set (TauCeti.closedZpowers u))ᶜ +
          TauCeti.haarProb (TauCeti.closedZpowers u) {h} :=
      add_le_add_left hle _
    rwa [add_comm
        (TauCeti.haarProb (TauCeti.closedZpowers u) ({h} : Set (TauCeti.closedZpowers u))ᶜ),
      measure_add_measure_compl (MeasurableSet.singleton h), measure_univ] at h1
  have hadd' : 1 + TauCeti.haarProb (TauCeti.closedZpowers u) {h} ≤ 1 + 0 := by simpa using hadd
  exact hpos.ne' (nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hadd'))

/-- **Unconditional finite-subgroup vanishing**: if $b \neq 0$ and the compact monothetic subgroup
$H = \overline{\langle e^{b A} \rangle}$ is finite, then every Schwartz solution of the
translation--modulation identity vanishes identically ($f = 0$). -/
theorem eq_zero_of_finite_closedZpowers {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ}
    (hb : b ≠ 0) [Finite (TauCeti.closedZpowers (rotationGenerator x b))] {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) :
    f = 0 := by
  by_contra hf
  obtain ⟨ξ, hξ⟩ := nonempty_nonvanishingProgSet_of_ne_zero hTM hf
  have h1_birk :
      (1 : TauCeti.closedZpowers (rotationGenerator x b)) ∈ birkhoffConvSet c x b ξ := by
    rw [eq_univ_of_haarProb_eq_one_of_finite (rotationGenerator x b)
      (haarProb_birkhoffConvSet_eq_one c x b ξ)]; trivial
  have hC0 : lyapunovExponent c x b ξ = 0 :=
    lyapunovExponent_eq_zero_of_one_mem_birkhoffConvSet hb hTM hξ h1_birk
  have h1_rec :
      (1 : TauCeti.closedZpowers (rotationGenerator x b)) ∈ atkinsonRecurrenceSet c x b ξ := by
    rw [eq_univ_of_haarProb_eq_one_of_finite (rotationGenerator x b)
      (haarProb_atkinsonRecurrenceSet_eq_one hC0)]; trivial
  exact recurrent_obstruction hb hTM (by simpa using hξ)
    ⟨1, h1_rec, (rotationGenerator_zero x).symm⟩

/-- **Unconditional rational-product vanishing**: if $b \neq 0$ and every product $x_k b$ is
rational, then every Schwartz solution of the translation--modulation identity vanishes ($f = 0$).
-/
theorem eq_zero_of_forall_mul_mem_range_ratCast {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ}
    {b : ℝ} (hb : b ≠ 0) (h_rat : ∀ k : Fin n, ∃ q : ℚ, x k * b = q) {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) :
    f = 0 := by
  classical
  choose q hq using h_rat
  let D : ℕ := ∏ k : Fin n, (q k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ ↦ (q k).pos
  let u := rotationGenerator x b
  have huD : u ^ (D : ℤ) = 1 := by
    change rotationGenerator x b ^ (D : ℤ) = 1
    rw [rotationGenerator_def, ← torusExpVec_zsmul]
    ext k
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j : Fin n ↦ (q j).den) (Finset.mem_univ k)
    let N : ℤ := (q k).num * (m : ℤ)
    have hval : ((D : ℤ) • (-b • x)) k = (-N : ℤ) := by
      simp only [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_natCast]
      have hden : (q k : ℝ) * ((q k).den : ℝ) = ((q k).num : ℝ) := by
        exact_mod_cast Rat.mul_den_eq_num (q k)
      calc
        (D : ℝ) * (-b * x k) = -((q k : ℝ) * (D : ℝ)) := by rw [← hq k]; ring
        _ = -(((q k : ℝ) * ((q k).den : ℝ)) * (m : ℝ)) := by
          dsimp only [D]; rw [hm]; push_cast; ring
        _ = ((-N : ℤ) : ℝ) := by rw [hden]; simp [N]
    change ((torusExpVec ((D : ℤ) • (-b • x)) k : Circle) : ℂ) = 1
    rw [torusExpVec_apply, hval, Circle.coe_exp,
      show ((2 * Real.pi * ((-N : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I =
        ((-N : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hzpow_sub : (Subgroup.zpowers u : Set (Fin n → Circle)) ⊆
      Set.range (fun r : Fin D ↦ u ^ (r.1 : ℤ)) := by
    rintro _ ⟨j, rfl⟩
    have hD_int : (0 : ℤ) < (D : ℤ) := Nat.cast_pos.mpr hD_pos
    have hmod_nonneg : 0 ≤ j % (D : ℤ) := Int.emod_nonneg j hD_int.ne'
    have hmod_lt : j % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos j hD_int
    refine ⟨⟨(j % (D : ℤ)).toNat, by omega⟩, ?_⟩
    dsimp only
    rw [Int.toNat_of_nonneg hmod_nonneg, ← Int.mul_ediv_add_emod j (D : ℤ), zpow_add, zpow_mul,
      huD, one_zpow, one_mul, Int.mul_ediv_add_emod]
  have hfin_zpow : (Subgroup.zpowers u : Set (Fin n → Circle)).Finite :=
    (finite_range _).subset hzpow_sub
  have hfin_top : (TauCeti.closedZpowers u : Set (Fin n → Circle)).Finite := by
    rw [TauCeti.closedZpowers_def]
    exact hfin_zpow.subset (closure_minimal subset_rfl hfin_zpow.isClosed)
  have : Finite (TauCeti.closedZpowers (rotationGenerator x b)) := hfin_top.to_subtype
  exact eq_zero_of_finite_closedZpowers hb hTM

end SummaryAndFiniteSubgroup

end Papers.arxiv_2508_18529

end
