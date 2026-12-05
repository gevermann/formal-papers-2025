module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Andreou, Nan Chen, "Bridging
   Prediction and Attribution: Identifying Forward and Backward Causal Influence Ranges Using
   Assimilative Causal Inference", arXiv:2510.21889 (v1), https://arxiv.org/abs/2510.21889v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21889.BackwardCIR
public import Papers.arxiv_2510_21889.ForwardCIR

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Backward CIR Upper-Bound Approximation (Theorem 1) and Forward–Backward Duality

Formalization of Theorem 1 (`\label{thm:obj_backward_CIR_approx}`, Eqs. (20)–(21), Remark
`\label{rmk:approx_obj_back_CIR_interval}`, and Appendix E `\label{sec:Comp_Back_CIR_Thm_Proof}`),
near-zero maximum scale-invariance, and the time-reversal duality
between forward and backward CIRs (Appendix D `\label{sec:CIR_Connections}`).

## Main declarations

* `Papers.arxiv_2510_21889.approxObjBackwardCirLen_eq_integral_rescaled`,
  `Papers.arxiv_2510_21889.approxObjBackwardCirLen_eq_integral_natTime`,
  `Papers.arxiv_2510_21889.approxObjBackwardCirLen_eq_integral_one_sub_meas_le`:
  integral and survival-function representations in Eq. (20).
* `Papers.arxiv_2510_21889.objBackwardCirLen_le_approxObjBackwardCirLen`,
  `Papers.arxiv_2510_21889.objBackwardCirInterval_subset_approxObjBackwardCirInterval`,
  `Papers.arxiv_2510_21889.maxBackwardCir_eq_one_of_monotoneOn`,
  `Papers.arxiv_2510_21889.approxObjBackwardCirLen_eq_objBackwardCirLen_of_monotoneOn`,
  `Papers.arxiv_2510_21889.approxObjBackwardCirLen_eq_objBackwardCirLen_iff_monotoneOn`:
  Theorem 1 upper-bound inequality, Eq. (21), and sharp equality characterization.
* `Papers.arxiv_2510_21889.backward_approx_forward_chain_of_timeRev`: forward–backward duality
  chain under time reversal.
* `Papers.arxiv_2510_21889.smallAciBackwardGaussianFamily`,
  `Papers.arxiv_2510_21889.smallAciBackwardGaussianFamily_inflation`: Gaussian posterior witness
  showing scale-invariant objective backward CIR length $T / 2$ at arbitrarily small positive
  maximum deficit $M^{\mathrm{b}}(T) = \eta < \zeta$.

## Source correspondence

* `main.tex` (`arXiv:2510.21889v1`):
  - Section 2.3.5, Theorem 1, Eqs. (20)–(21), and Remark
    `\label{rmk:approx_obj_back_CIR_interval}`.
  - Appendix C, Remark `\label{rmk:caveat_back_CIR}`.
  - Appendix D and Appendix E.

## Formalization notes

* Theorem 1 (`main.tex:450-456`) asserts that equality in Eq. (20) holds if and only if
  $\lim_{T' \to T^-} \delta^{\mathrm{b}}(\cdot; T')$ is nondecreasing on $[0, 1]$, in which case
  Eq. (21) holds, under measurability alone (`main.tex:438`) and weak continuity in `t` for each
  `T'`. Sufficiency holds unconditionally, while the converse requires lower semicontinuity on
  `[0, 1]` as proved in `approxObjBackwardCirLen_eq_objBackwardCirLen_iff_monotoneOn` (see
  `ErrataBackward.lean` for a continuous-in-`t` Gaussian counterexample where equality in Eq. (20)
  holds while both `MonotoneOn` and Eq. (21) fail).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2510_21889

section BackwardCIRApprox

variable {E : Type*} [MeasurableSpace E]

private lemma zero_mem_sublevel_approx (P : ℝ → ℝ → ProbabilityMeasure E) (T : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (0 : ℝ) ∈ {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε} := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [completeBackwardCirMetric_zero]
  exact hε

/-! ### 1. Theorem 1: Upper-Bound Approximation and Monotonicity Exactness -/

/-- Rescaled natural-time integral identity for `approxObjBackwardCirLen`:
$$\frac{T}{M^{\mathrm{b}}(T)} \int_0^1 \lim_{T' \to T^-} \delta^{\mathrm{b}}(\tau; T')\,d\tau =
\frac{1}{M^{\mathrm{b}}(T)} \int_0^T \lim_{T' \to T^-} \delta^{\mathrm{b}}(t / T; T')\,dt.$$ -/
theorem approxObjBackwardCirLen_eq_integral_rescaled {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hT : T ≠ 0) :
    approxObjBackwardCirLen P T =
      (maxBackwardCir P T)⁻¹ * ∫ t in (0 : ℝ)..T, completeBackwardCirMetric P T (t / T) := by
  have hcomp := intervalIntegral.integral_comp_div
    (f := completeBackwardCirMetric P T) (a := (0 : ℝ)) (b := T) hT
  simp only [zero_div, div_self hT, smul_eq_mul] at hcomp
  rw [approxObjBackwardCirLen_def, div_eq_mul_inv, mul_comm T _, mul_assoc, hcomp]

/-- Natural-time representation of `approxObjBackwardCirLen`:
$\frac{1}{M^{\mathrm{b}}(T)} \int_0^T \lim_{T' \to T^-} |\delta(t, T') - \delta(0, T')|\,dt$
whenever `(s, T') ↦ cirMetric P T s T'` admits a joint limit as `(s, T') → (t, T⁻)` for every
`t ∈ [0, T]`. -/
theorem approxObjBackwardCirLen_eq_integral_natTime {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hT : 0 < T)
    (hlim : ∀ t ∈ Icc (0 : ℝ) T, ∃ L,
      Tendsto (fun p : ℝ × ℝ ↦ cirMetric P T p.1 p.2) (𝓝 t ×ˢ 𝓝[<] T) (𝓝 L)) :
    approxObjBackwardCirLen P T =
      (maxBackwardCir P T)⁻¹ * ∫ t in (0 : ℝ)..T,
        limUnder (𝓝[<] T) (fun T' ↦ |cirMetric P T t T' - cirMetric P T 0 T'|) := by
  rw [approxObjBackwardCirLen_eq_integral_rescaled hT.ne']
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT.le] at ht
  obtain ⟨Lt, hLt⟩ := hlim t ht
  obtain ⟨L₀, hL₀⟩ := hlim 0 ⟨le_rfl, hT.le⟩
  have h0 : Tendsto (fun T' ↦ cirMetric P T 0 T') (𝓝[<] T) (𝓝 L₀) :=
    hL₀.comp (tendsto_const_nhds.prodMk tendsto_id)
  have ht_diag : Tendsto (fun T' ↦ cirMetric P T t T') (𝓝[<] T) (𝓝 Lt) :=
    hLt.comp (tendsto_const_nhds.prodMk tendsto_id)
  have ht_rescaled : Tendsto (fun T' ↦ cirMetric P T ((t / T) * T') T') (𝓝[<] T) (𝓝 Lt) := by
    refine hLt.comp (Filter.Tendsto.prodMk ?_ tendsto_id)
    have hmul : Tendsto (fun T' : ℝ ↦ (t / T) * T') (𝓝 T) (𝓝 ((t / T) * T)) :=
      (continuous_const.mul continuous_id').continuousAt.tendsto
    rw [div_mul_cancel₀ t hT.ne'] at hmul
    exact hmul.mono_left (nhdsWithin_le_nhds (s := Iio T))
  have h_lhs : Tendsto (fun T' ↦ backwardCirMetric P T T' (t / T)) (𝓝[<] T) (𝓝 |Lt - L₀|) := by
    simpa only [backwardCirMetric_def] using (ht_rescaled.sub h0).abs
  have h_rhs : Tendsto (fun T' ↦ |cirMetric P T t T' - cirMetric P T 0 T'|)
      (𝓝[<] T) (𝓝 |Lt - L₀|) :=
    (ht_diag.sub h0).abs
  rw [completeBackwardCirMetric_eq_of_tendsto h_lhs, h_rhs.limUnder_eq]

/-- Whenever the left limit as $T' \to T^-$ exists at every $\tau \in [0, 1]$,
`completeBackwardCirMetric P T τ` is nonnegative on `[0, 1]`. -/
theorem completeBackwardCirMetric_nonneg_of_tendsto {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hlim : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ L,
      Tendsto (fun T' ↦ backwardCirMetric P T T' τ) (𝓝[<] T) (𝓝 L)) :
    ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ completeBackwardCirMetric P T τ := fun τ hτ ↦ by
  obtain ⟨L, hL⟩ := hlim τ hτ
  rw [completeBackwardCirMetric_eq_of_tendsto hL]
  exact ge_of_tendsto' hL fun T' ↦ backwardCirMetric_nonneg P T T' τ

/-- Survival-function integral representation of `approxObjBackwardCirLen`:
$$\tau^{\mathrm{b}}_{\mathrm{approx}}(T) = \frac{T}{M^{\mathrm{b}}(T)}
\int_0^{M^{\mathrm{b}}(T)} \Big(1 - \lambda_{\mathrm{I}}\Big(\Big\{\tau \in \mathrm{I} :
  \lim_{T' \to T^-} \delta^{\mathrm{b}}(\tau; T')
  \le \varepsilon\Big\}\Big)\Big)\,d\varepsilon.$$ -/
theorem approxObjBackwardCirLen_eq_integral_one_sub_meas_le {P : ℝ → ℝ → ProbabilityMeasure E}
    {T : ℝ} (hM : 0 < maxBackwardCir P T)
    (hnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ completeBackwardCirMetric P T τ)
    (hmeas : AEMeasurable (completeBackwardCirMetric P T) (volume.restrict (Icc (0 : ℝ) 1))) :
    approxObjBackwardCirLen P T =
      (T / maxBackwardCir P T) *
        ∫ ε in (0 : ℝ)..maxBackwardCir P T,
          (1 - volume.real {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε}) := by
  have hbdd := bddAbove_of_maxBackwardCir_pos hM
  rw [approxObjBackwardCirLen_def,
    intervalIntegral_zero_one_eq_one_sub_meas_le hM hmeas hnn
      (fun τ hτ ↦ completeBackwardCirMetric_le_maxBackwardCir hbdd hτ)]

/-- Time-integral upper-bound inequality $\tau^{\mathrm{b}}(T) \le
\tau^{\mathrm{b}}_{\mathrm{approx}}(T)$. -/
theorem objBackwardCirLen_le_approxObjBackwardCirLen {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hT : 0 ≤ T) (hM : 0 < maxBackwardCir P T)
    (hnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ completeBackwardCirMetric P T τ)
    (hmeas : AEMeasurable (completeBackwardCirMetric P T) (volume.restrict (Icc (0 : ℝ) 1))) :
    objBackwardCirLen P T ≤ approxObjBackwardCirLen P T := by
  set M := maxBackwardCir P T
  have hsurv := approxObjBackwardCirLen_eq_integral_one_sub_meas_le hM hnn hmeas
  have hint_surv : IntervalIntegrable
      (fun ε ↦ T * (1 - volume.real {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε}))
      volume 0 M := by
    refine IntervalIntegrable.const_mul ?_ T
    have hanti : Antitone (fun ε : ℝ ↦
        1 - volume.real {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε}) := by
      intro ε₁ ε₂ hε
      refine sub_le_sub_left ?_ 1
      refine ENNReal.toReal_mono
        (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun τ hτ ↦ hτ.1))
        (measure_mono ?_)
      exact fun τ ⟨hτ1, hτ2⟩ ↦ ⟨hτ1, hτ2.trans hε⟩
    exact hanti.intervalIntegrable
  have hint_le : ∫ ε in (0 : ℝ)..M, subjBackwardCirLen P T ε ≤
      ∫ ε in (0 : ℝ)..M,
        T * (1 - volume.real {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε}) := by
    refine intervalIntegral.integral_mono_on hM.le (intervalIntegrable_subjBackwardCirLen P hT)
      hint_surv fun ε hε ↦ subjBackwardCirLen_le_mul_one_sub_meas hT hε.1
  calc objBackwardCirLen P T
      = M⁻¹ * ∫ ε in (0 : ℝ)..M, subjBackwardCirLen P T ε := rfl
    _ ≤ M⁻¹ * ∫ ε in (0 : ℝ)..M,
          T * (1 - volume.real {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε}) :=
        mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hM).le
    _ = M⁻¹ * (T * ∫ ε in (0 : ℝ)..M,
          (1 - volume.real {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε})) := by
        rw [intervalIntegral.integral_const_mul]
    _ = approxObjBackwardCirLen P T := by
        rw [hsurv, div_eq_mul_inv]
        ring

/-- Upper-bound inequality $\tau^{\mathrm{b}}(T) \le \tau^{\mathrm{b}}_{\mathrm{approx}}(T)$
directly under pointwise existence of the left limit as $T' \to T^-$. -/
theorem objBackwardCirLen_le_approxObjBackwardCirLen_of_tendsto
    {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ} (hT : 0 ≤ T) (hM : 0 < maxBackwardCir P T)
    (hlim : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ L,
      Tendsto (fun T' ↦ backwardCirMetric P T T' τ) (𝓝[<] T) (𝓝 L))
    (hmeas : AEMeasurable (completeBackwardCirMetric P T) (volume.restrict (Icc (0 : ℝ) 1))) :
    objBackwardCirLen P T ≤ approxObjBackwardCirLen P T :=
  objBackwardCirLen_le_approxObjBackwardCirLen hT hM
    (completeBackwardCirMetric_nonneg_of_tendsto hlim) hmeas

/-- The exact objective backward CIR interval is contained in the approximate objective backward
CIR interval. -/
theorem objBackwardCirInterval_subset_approxObjBackwardCirInterval
    {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hT : 0 ≤ T) (hM : 0 < maxBackwardCir P T)
    (hnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ completeBackwardCirMetric P T τ)
    (hmeas : AEMeasurable (completeBackwardCirMetric P T) (volume.restrict (Icc (0 : ℝ) 1))) :
    objBackwardCirInterval P T ⊆ approxObjBackwardCirInterval P T := by
  intro x hx
  exact ⟨by linarith [objBackwardCirLen_le_approxObjBackwardCirLen hT hM hnn hmeas, hx.1], hx.2⟩

/-- When the complete backward CIR metric is nondecreasing on `[0, 1]`, its supremum occurs at
$\tau = 1$. -/
theorem maxBackwardCir_eq_one_of_monotoneOn {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hmono : MonotoneOn (completeBackwardCirMetric P T) (Icc 0 1)) :
    maxBackwardCir P T = completeBackwardCirMetric P T 1 := by
  rw [maxBackwardCir_def]
  apply le_antisymm
  · refine csSup_le ⟨completeBackwardCirMetric P T 1,
      mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact hmono hτ ⟨zero_le_one, le_rfl⟩ hτ.2
  · refine le_csSup ⟨completeBackwardCirMetric P T 1, ?_⟩
      (mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩)
    rintro _ ⟨τ, hτ, rfl⟩
    exact hmono hτ ⟨zero_le_one, le_rfl⟩ hτ.2

/-- Expanded limit formula for `maxBackwardCir` at $\tau = 1$ under `MonotoneOn`:
$M^{\mathrm{b}}(T) = \lim_{T' \to T^-} |\mathcal{P}(p_{T'}^{\mathrm{s}}, p_{T'}^{\mathrm{f}}) -
\delta(0, T')|$. -/
theorem maxBackwardCir_eq_limUnder_one_of_monotoneOn {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hmono : MonotoneOn (completeBackwardCirMetric P T) (Icc 0 1)) :
    maxBackwardCir P T =
      limUnder (𝓝[<] T) (fun T' ↦ |aciMetric (P T' T) (P T' T') - cirMetric P T 0 T'|) := by
  rw [maxBackwardCir_eq_one_of_monotoneOn hmono, completeBackwardCirMetric_def]
  congr 1
  ext T'
  exact backwardCirMetric_one_eq P T T'

private lemma subjBackwardCirLen_eq_mul_one_sub_meas_of_monotoneOn
    {P : ℝ → ℝ → ProbabilityMeasure E} {T ε : ℝ}
    (hmono : MonotoneOn (completeBackwardCirMetric P T) (Icc 0 1))
    (hε0 : 0 ≤ ε) :
    subjBackwardCirLen P T ε =
      T * (1 - volume.real {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε}) := by
  set S : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P T τ ≤ ε}
  have hS_ne : S.Nonempty := ⟨0, zero_mem_sublevel_approx P T hε0⟩
  set s := sSup S
  have hs0 : 0 ≤ s := Real.sSup_nonneg fun τ ⟨hτI, _⟩ ↦ hτI.1
  have hIco : Ico (0 : ℝ) s ⊆ S := by
    intro τ ⟨hτ0, hτs⟩
    obtain ⟨τ', hτ'S, hττ'⟩ := exists_lt_of_lt_csSup hS_ne hτs
    have hτ1 : τ ≤ 1 := hττ'.le.trans hτ'S.1.2
    exact ⟨⟨hτ0, hτ1⟩, (hmono ⟨hτ0, hτ1⟩ hτ'S.1 hττ'.le).trans hτ'S.2⟩
  have hIcc : S ⊆ Icc (0 : ℝ) s := fun τ hτ ↦
    ⟨hτ.1.1, le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ hτ⟩
  have hvol_lo : ENNReal.ofReal s ≤ volume S := by
    rw [← sub_zero s, ← Real.volume_Ico]
    exact measure_mono hIco
  have hvol_hi : volume S ≤ ENNReal.ofReal s := by
    rw [← sub_zero s, ← Real.volume_Icc]
    exact measure_mono hIcc
  have hvol : volume.real S = s := by
    rw [measureReal_def, le_antisymm hvol_hi hvol_lo, ENNReal.toReal_ofReal hs0]
  rw [subjBackwardCirLen_def, ite_eq_right (not_lt.mpr hε0), hvol]

/-- Sufficiency of monotonicity for exactness of the backward time-integral approximation: if
`completeBackwardCirMetric P T` is nondecreasing on `[0, 1]`, then
`approxObjBackwardCirLen P T = objBackwardCirLen P T`. -/
theorem approxObjBackwardCirLen_eq_objBackwardCirLen_of_monotoneOn
    {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ} (hM : 0 < maxBackwardCir P T)
    (hmono : MonotoneOn (completeBackwardCirMetric P T) (Icc 0 1)) :
    approxObjBackwardCirLen P T = objBackwardCirLen P T := by
  set M := maxBackwardCir P T
  have hnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ completeBackwardCirMetric P T τ := fun τ hτ ↦ by
    calc (0 : ℝ) = completeBackwardCirMetric P T 0 := (completeBackwardCirMetric_zero P T).symm
      _ ≤ completeBackwardCirMetric P T τ := hmono ⟨le_rfl, zero_le_one⟩ hτ hτ.1
  have hmeas : AEMeasurable (completeBackwardCirMetric P T) (volume.restrict (Icc (0 : ℝ) 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Icc hmono
  have hsurv := approxObjBackwardCirLen_eq_integral_one_sub_meas_le hM hnn hmeas
  rw [hsurv, objBackwardCirLen_def, div_eq_mul_inv, mul_comm T M⁻¹, mul_assoc,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun ε hε ↦ ?_
  rw [uIcc_of_le hM.le] at hε
  exact (subjBackwardCirLen_eq_mul_one_sub_meas_of_monotoneOn hmono hε.1).symm

/-- Sharp equality characterization under lower semicontinuity:
equality `approxObjBackwardCirLen P T = objBackwardCirLen P T` holds if and only if
`completeBackwardCirMetric P T` is nondecreasing on `[0, 1]`. -/
theorem approxObjBackwardCirLen_eq_objBackwardCirLen_iff_monotoneOn
    {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ} (hT : 0 < T) (hM : 0 < maxBackwardCir P T)
    (hlsc : LowerSemicontinuousOn (completeBackwardCirMetric P T) (Icc 0 1))
    (hmeas : AEMeasurable (completeBackwardCirMetric P T) (volume.restrict (Icc (0 : ℝ) 1)))
    (hnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ completeBackwardCirMetric P T τ) :
    approxObjBackwardCirLen P T = objBackwardCirLen P T ↔
      MonotoneOn (completeBackwardCirMetric P T) (Icc 0 1) := by
  have hbdd := bddAbove_of_maxBackwardCir_pos hM
  refine ⟨fun heq ↦ ?_,
    fun hmono ↦ approxObjBackwardCirLen_eq_objBackwardCirLen_of_monotoneOn hM hmono⟩
  by_contra hnot
  simp only [MonotoneOn, not_forall, not_le] at hnot
  rcases hnot with ⟨a, ha, b, hb, hab_le, hba_lt⟩
  let f := completeBackwardCirMetric P T
  let M := maxBackwardCir P T
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne ha.1 ?_
    rintro rfl
    have hf0 : f 0 = 0 := completeBackwardCirMetric_zero P T
    have hfb : 0 ≤ f b := hnn b hb
    dsimp only [f] at hf0
    linarith
  let ε₁ := (f b + f a) / 2
  have hfb_lt : f b < ε₁ := by dsimp only [f, ε₁]; linarith
  have hε₁_lt : ε₁ < f a := by dsimp only [f, ε₁]; linarith
  have hnhds : ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1] a, ε₁ < f x := hlsc a ha ε₁ hε₁_lt
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  set η := min a (r / 2)
  have hη : 0 < η := lt_min ha0 (half_pos hr0)
  set c := a - η
  have hc0 : 0 ≤ c := sub_nonneg.mpr (min_le_left a (r / 2))
  have hca : c < a := sub_lt_self a hη
  have hsub_ball : Ioc c a ⊆ Metric.ball a r ∩ Icc (0 : ℝ) 1 := by
    intro x hx
    refine ⟨?_, ⟨hc0.trans hx.1.le, hx.2.trans ha.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
    have hx_diff : a - x < η := sub_lt_iff_lt_add'.mpr (by linarith [hx.1])
    exact hx_diff.trans_le ((min_le_right a (r / 2)).trans (by linarith))
  have hJ_gt : ∀ x ∈ Ioc c a, ε₁ < f x := fun x hx ↦ hr (hsub_ball hx)
  have hgap : ∀ ε ∈ Ioo (f b) ε₁,
      subjBackwardCirLen P T ε + T * η ≤
        T * (1 - volume.real {τ ∈ Icc (0 : ℝ) 1 | f τ ≤ ε}) := by
    intro ε hε
    set S : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | f τ ≤ ε}
    have hε0 : 0 ≤ ε := (hnn b hb).trans hε.1.le
    have h0S : (0 : ℝ) ∈ S := zero_mem_sublevel_approx P T hε0
    have hbS : b ∈ S := ⟨hb, hε.1.le⟩
    have hbs : b ≤ sSup S := le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ hbS
    have hS_sub : S ⊆ Icc (0 : ℝ) (sSup S) \ Ioc c a := by
      intro τ hτ
      refine ⟨⟨hτ.1.1, le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ hτ⟩, fun hτJ ↦ ?_⟩
      exact absurd (hε.2.trans (hJ_gt τ hτJ)) (not_lt.mpr hτ.2)
    have hJ_sub : Ioc c a ⊆ Icc (0 : ℝ) (sSup S) := by
      intro x hx
      exact ⟨hc0.trans hx.1.le, hx.2.trans (hab_le.trans hbs)⟩
    have hs0 : 0 ≤ sSup S := Real.sSup_nonneg fun x ⟨hxI, _⟩ ↦ hxI.1
    have hvol_le : volume.real S ≤ sSup S - η := by
      calc volume.real S ≤ volume.real (Icc (0 : ℝ) (sSup S) \ Ioc c a) :=
            ENNReal.toReal_mono
              (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono sdiff_subset))
              (measure_mono hS_sub)
        _ = volume.real (Icc (0 : ℝ) (sSup S)) - volume.real (Ioc c a) :=
            measureReal_sdiff hJ_sub measurableSet_Ioc measure_Icc_lt_top.ne
        _ = sSup S - η := by
            rw [Real.volume_real_Icc, sub_zero, max_eq_left hs0, Real.volume_real_Ioc,
              show a - c = η by ring, max_eq_left hη.le]
    rw [subjBackwardCirLen_def, ite_eq_right (not_lt.mpr hε0)]
    nlinarith
  have hsurv := approxObjBackwardCirLen_eq_integral_one_sub_meas_le hM hnn hmeas
  let rhsFn : ℝ → ℝ := fun ε ↦ T * (1 - volume.real {τ ∈ Icc (0 : ℝ) 1 | f τ ≤ ε})
  have hint_rhs : IntervalIntegrable rhsFn volume 0 M := by
    refine IntervalIntegrable.const_mul ?_ T
    have hanti_vol : Antitone (fun ε : ℝ ↦ 1 - volume.real {τ ∈ Icc (0 : ℝ) 1 | f τ ≤ ε}) := by
      intro ε₁' ε₂' hε'
      refine sub_le_sub_left ?_ 1
      exact ENNReal.toReal_mono
        (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun τ hτ ↦ hτ.1))
        (measure_mono fun τ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hε'⟩)
    exact hanti_vol.intervalIntegrable
  have hint_lhs : IntervalIntegrable (subjBackwardCirLen P T) volume 0 M :=
    intervalIntegrable_subjBackwardCirLen P hT.le
  have hIoo_sub : Ioo (f b) ε₁ ⊆ Ioc (0 : ℝ) M := by
    intro ε hε
    have hfb_nn : 0 ≤ f b := hnn b hb
    have hfa_le : f a ≤ M := completeBackwardCirMetric_le_maxBackwardCir hbdd ha
    have hε₁_le : ε₁ ≤ M := (by dsimp only [f, ε₁]; linarith : ε₁ ≤ f a).trans hfa_le
    exact ⟨hfb_nn.trans_lt hε.1, hε.2.le.trans hε₁_le⟩
  have hdiff_nn : ∀ ε ∈ Ioc (0 : ℝ) M, 0 ≤ rhsFn ε - subjBackwardCirLen P T ε := fun ε hε ↦
    sub_nonneg.mpr (subjBackwardCirLen_le_mul_one_sub_meas hT.le hε.1.le)
  have hdiff_int : IntegrableOn (fun ε ↦ rhsFn ε - subjBackwardCirLen P T ε) (Ioc 0 M) :=
    (hint_rhs.sub hint_lhs).1
  have hconst_le : ∫ _ in Ioo (f b) ε₁, T * η ≤
      ∫ ε in Ioo (f b) ε₁, (rhsFn ε - subjBackwardCirLen P T ε) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hdiff_int.mono_set hIoo_sub) measurableSet_Ioo fun ε hε ↦ ?_
    linarith [hgap ε hε]
  have hmono_set : ∫ ε in Ioo (f b) ε₁, (rhsFn ε - subjBackwardCirLen P T ε) ≤
      ∫ ε in Ioc (0 : ℝ) M, (rhsFn ε - subjBackwardCirLen P T ε) :=
    setIntegral_mono_set hdiff_int (ae_restrict_of_forall_mem measurableSet_Ioc hdiff_nn)
      (Eventually.of_forall fun _ h ↦ hIoo_sub h)
  have hstrict : 0 < ∫ ε in (0 : ℝ)..M, (rhsFn ε - subjBackwardCirLen P T ε) := by
    rw [intervalIntegral.integral_of_le hM.le]
    have hpos_const : 0 < ∫ _ in Ioo (f b) ε₁, T * η := by
      rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul, max_eq_left (sub_pos.mpr hfb_lt).le]
      positivity
    exact hpos_const.trans_le (hconst_le.trans hmono_set)
  have hlt_int : ∫ ε in (0 : ℝ)..M, subjBackwardCirLen P T ε < ∫ ε in (0 : ℝ)..M, rhsFn ε := by
    have hsub : ∫ ε in (0 : ℝ)..M, (rhsFn ε - subjBackwardCirLen P T ε) =
        (∫ ε in (0 : ℝ)..M, rhsFn ε) - ∫ ε in (0 : ℝ)..M, subjBackwardCirLen P T ε :=
      intervalIntegral.integral_sub hint_rhs hint_lhs
    linarith
  have hlt_len : objBackwardCirLen P T < approxObjBackwardCirLen P T := by
    have heq_approx : approxObjBackwardCirLen P T = M⁻¹ * ∫ ε in (0 : ℝ)..M, rhsFn ε := by
      rw [hsurv]
      simp only [rhsFn, intervalIntegral.integral_const_mul, div_eq_mul_inv]
      ring
    rw [objBackwardCirLen_def, heq_approx]
    exact mul_lt_mul_of_pos_left hlt_int (inv_pos.mpr hM)
  exact hlt_len.ne heq.symm

/-- Strict upper-bound gap: when `completeBackwardCirMetric P T` is lower semicontinuous (for
example continuous) and fails `MonotoneOn`,
`objBackwardCirLen P T < approxObjBackwardCirLen P T`. -/
theorem objBackwardCirLen_lt_approxObjBackwardCirLen_of_not_monotoneOn
    {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ} (hT : 0 < T) (hM : 0 < maxBackwardCir P T)
    (hlsc : LowerSemicontinuousOn (completeBackwardCirMetric P T) (Icc 0 1))
    (hmeas : AEMeasurable (completeBackwardCirMetric P T) (volume.restrict (Icc (0 : ℝ) 1)))
    (hnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ completeBackwardCirMetric P T τ)
    (hnot : ¬ MonotoneOn (completeBackwardCirMetric P T) (Icc 0 1)) :
    objBackwardCirLen P T < approxObjBackwardCirLen P T :=
  lt_of_le_of_ne (objBackwardCirLen_le_approxObjBackwardCirLen hT.le hM hnn hmeas)
    (mt (fun h ↦ (approxObjBackwardCirLen_eq_objBackwardCirLen_iff_monotoneOn
      hT hM hlsc hmeas hnn).mp h.symm) hnot)

/-! ### 2. Forward–Backward Duality Under Time Reversal (Appendix D) -/

section Duality

/-- Equivalence between antitonicity on `[0, 1]` and monotonicity after time reversal
`τ ↦ 1 - τ`. -/
theorem antitoneOn_comp_one_sub_iff {f : ℝ → ℝ} :
    AntitoneOn f (Icc 0 1) ↔ MonotoneOn (fun τ ↦ f (1 - τ)) (Icc 0 1) := by
  constructor
  · intro h a ha b hb hab
    exact h ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩
      ⟨sub_nonneg.mpr ha.2, sub_le_self 1 ha.1⟩ (sub_le_sub_left hab 1)
  · intro h a ha b hb hab
    have h1 := h ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩
      ⟨sub_nonneg.mpr ha.2, sub_le_self 1 ha.1⟩ (sub_le_sub_left hab 1)
    simpa [sub_sub_cancel] using h1

/-- Under time reversal `completeBackwardCirMetric P' T τ = forwardCirMetric P T 0 (1 - τ)`,
the maximum backward and forward information deficits coincide. -/
theorem maxBackwardCir_eq_maxForwardCir_of_timeRev
    {P P' : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hrev : ∀ τ ∈ Icc (0 : ℝ) 1,
      completeBackwardCirMetric P' T τ = forwardCirMetric P T 0 (1 - τ)) :
    maxBackwardCir P' T = maxForwardCir P T 0 := by
  rw [maxBackwardCir_def, maxForwardCir_def]
  congr 1
  ext y
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨1 - τ, ⟨sub_nonneg.mpr hτ.2, sub_le_self 1 hτ.1⟩, (hrev τ hτ).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨1 - τ, ⟨sub_nonneg.mpr hτ.2, sub_le_self 1 hτ.1⟩, ?_⟩
    rw [hrev (1 - τ) ⟨sub_nonneg.mpr hτ.2, sub_le_self 1 hτ.1⟩, sub_sub_cancel]

/-- Under time reversal `completeBackwardCirMetric P' T τ = forwardCirMetric P T 0 (1 - τ)`,
the approximate objective backward CIR length equals the approximate objective forward CIR length at
`t = 0`. -/
theorem approxObjBackwardCirLen_eq_approxObjForwardCirLen_of_timeRev
    {P P' : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hrev : ∀ τ ∈ Icc (0 : ℝ) 1,
      completeBackwardCirMetric P' T τ = forwardCirMetric P T 0 (1 - τ)) :
    approxObjBackwardCirLen P' T = approxObjForwardCirLen P T 0 := by
  rw [approxObjBackwardCirLen_def, approxObjForwardCirLen_def,
    maxBackwardCir_eq_maxForwardCir_of_timeRev hrev, sub_zero]
  congr 1
  calc ∫ τ in (0 : ℝ)..1, completeBackwardCirMetric P' T τ
      = ∫ τ in (0 : ℝ)..1, forwardCirMetric P T 0 (1 - τ) := by
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [uIcc_of_le zero_le_one] at hτ
          exact hrev τ hτ
    _ = ∫ τ in (0 : ℝ)..1, forwardCirMetric P T 0 τ := by
          rw [intervalIntegral.integral_comp_sub_left]
          norm_num

/-- Under time reversal `completeBackwardCirMetric P' T τ = forwardCirMetric P T 0 (1 - τ)`,
the subjective backward CIR length at threshold $\varepsilon \in [0, M^{\mathrm{f}}(0))$ is bounded
above by the subjective forward CIR length at `t = 0`. -/
theorem subjBackwardCirLen_le_subjForwardCirLen_of_timeRev
    {P P' : ℝ → ℝ → ProbabilityMeasure E} {T ε : ℝ} (hT : 0 ≤ T)
    (hrev : ∀ τ ∈ Icc (0 : ℝ) 1,
      completeBackwardCirMetric P' T τ = forwardCirMetric P T 0 (1 - τ))
    (hε0 : 0 ≤ ε) (hεM : ε < maxForwardCir P T 0) :
    subjBackwardCirLen P' T ε ≤ subjForwardCirLen P T 0 ε := by
  set Sf : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | ε < forwardCirMetric P T 0 τ}
  set Sb : Set ℝ := {σ ∈ Icc (0 : ℝ) 1 | completeBackwardCirMetric P' T σ ≤ ε}
  have h1_mem : 1 - sSup Sf ≤ sSup Sb := by
    by_cases hsf1 : 1 - sSup Sf ≤ 0
    · exact hsf1.trans (Real.sSup_nonneg fun σ hσ ↦ hσ.1.1)
    · have hpos : 0 < 1 - sSup Sf := lt_of_not_ge hsf1
      have hsf_lt1 : sSup Sf < 1 := by linarith
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      set σ := max 0 (1 - sSup Sf - δ / 2)
      have hσ0 : 0 ≤ σ := le_max_left 0 _
      have hσ_lt : σ < 1 - sSup Sf := max_lt hpos (by linarith)
      have hσ1 : σ ≤ 1 := by linarith [Real.sSup_nonneg (s := Sf) fun τ hτ ↦ hτ.1.1]
      have h1σ_mem : 1 - σ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hσ1, sub_le_self 1 hσ0⟩
      have h1σ_gt : sSup Sf < 1 - σ := by linarith
      have hnot_sf : 1 - σ ∉ Sf := fun hmem ↦
        h1σ_gt.not_ge (le_csSup ⟨1, fun τ hτ ↦ hτ.1.2⟩ hmem)
      have hle_ε : forwardCirMetric P T 0 (1 - σ) ≤ ε := by
        by_contra hgt
        exact hnot_sf ⟨h1σ_mem, not_le.mp hgt⟩
      have hσ_sb : σ ∈ Sb := by
        refine ⟨⟨hσ0, hσ1⟩, ?_⟩
        rwa [hrev σ ⟨hσ0, hσ1⟩]
      have hσ_le : σ ≤ sSup Sb := le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ hσ_sb
      have hσ_ge : 1 - sSup Sf - δ / 2 ≤ σ := le_max_right 0 _
      linarith
  rw [subjBackwardCirLen_def, ite_eq_right (not_lt.mpr hε0), subjForwardCirLen_def,
    ite_eq_right (not_le.mpr hεM), sub_zero]
  change T * (1 - sSup Sb) ≤ T * sSup Sf
  exact mul_le_mul_of_nonneg_left (by linarith) hT

/-- Forward–backward duality chain: if a posterior family `P'` has reversed complete backward
metric matching `P`'s forward metric at `t = 0`
(`completeBackwardCirMetric P' T τ = forwardCirMetric P T 0 (1 - τ)`), then
$$\tau^{\mathrm{b}}(T) \le \tau^{\mathrm{b}}_{\mathrm{approx}}(T) =
\tau^{\mathrm{f}}_{\mathrm{approx}}(0) \le \tau^{\mathrm{f}}(0).$$ -/
theorem backward_approx_forward_chain_of_timeRev
    {P P' : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ} (hT : 0 ≤ T)
    (hM : 0 < maxForwardCir P T 0)
    (hmeas : AEMeasurable (forwardCirMetric P T 0) (volume.restrict (Icc (0 : ℝ) 1)))
    (hrev : ∀ τ ∈ Icc (0 : ℝ) 1,
      completeBackwardCirMetric P' T τ = forwardCirMetric P T 0 (1 - τ)) :
    objBackwardCirLen P' T ≤ approxObjBackwardCirLen P' T ∧
      approxObjBackwardCirLen P' T = approxObjForwardCirLen P T 0 ∧
      approxObjForwardCirLen P T 0 ≤ objForwardCirLen P T 0 := by
  have hM' : 0 < maxBackwardCir P' T := by
    rwa [maxBackwardCir_eq_maxForwardCir_of_timeRev hrev]
  have hnn' : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ completeBackwardCirMetric P' T τ := fun τ hτ ↦ by
    rw [hrev τ hτ]
    exact forwardCirMetric_nonneg P T 0 (1 - τ)
  have hmeas' :
      AEMeasurable (completeBackwardCirMetric P' T) (volume.restrict (Icc (0 : ℝ) 1)) := by
    let rev : ℝ → ℝ := fun τ ↦ 1 - τ
    have hrev_meas : Measurable rev := by fun_prop
    have hcomp : AEMeasurable (fun τ : ℝ ↦ forwardCirMetric P T 0 (rev τ))
        (volume.restrict (Icc (0 : ℝ) 1)) := by
      have hqmp : QuasiMeasurePreserving rev
          (volume.restrict (Icc (0 : ℝ) 1)) (volume.restrict (Icc (0 : ℝ) 1)) := by
        have hmp : MeasurePreserving rev volume volume := by
          have h1 : rev = (fun x : ℝ ↦ 1 + x) ∘ (fun τ : ℝ ↦ -τ) := by
            ext τ; simp [rev, sub_eq_add_neg]
          rw [h1]
          exact (measurePreserving_add_left volume (1 : ℝ)).comp
            (Measure.measurePreserving_neg volume)
        have hvol_map : Measure.map rev volume = volume := hmp.map_eq
        refine ⟨hrev_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
        rw [Measure.map_apply hrev_meas hs, Measure.restrict_apply' measurableSet_Icc]
        rw [Measure.restrict_apply' measurableSet_Icc] at hs0
        have hinv_sub : rev ⁻¹' s ∩ Icc (0 : ℝ) 1 = rev ⁻¹' (s ∩ Icc (0 : ℝ) 1) := by
          ext τ
          simp only [rev, mem_inter_iff, mem_preimage, mem_Icc]
          constructor
          · rintro ⟨hs_mem, h0, h1⟩
            exact ⟨hs_mem, by linarith, by linarith⟩
          · rintro ⟨hs_mem, h0, h1⟩
            exact ⟨hs_mem, by linarith, by linarith⟩
        rw [hinv_sub, ← Measure.map_apply hrev_meas (hs.inter measurableSet_Icc), hvol_map]
        exact hs0
      exact hmeas.comp_quasiMeasurePreserving hqmp
    refine hcomp.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact (hrev τ hτ).symm
  refine ⟨objBackwardCirLen_le_approxObjBackwardCirLen hT hM' hnn' hmeas',
    approxObjBackwardCirLen_eq_approxObjForwardCirLen_of_timeRev hrev,
    approxObjForwardCirLen_le_objForwardCirLen hT hM hmeas⟩

end Duality

end BackwardCIRApprox

/-! ### 3. Scale-Invariant Objective Length Under Arbitrarily Small Maximum Deficit -/

section SmallAciBackwardInflation

/-- Unit-variance Gaussian posterior family parameterized by amplitude `η > 0`, realizing
linearly growing complete backward relative entropy `completeBackwardCirMetric = η * τ` on
`[0, 1]`. -/
noncomputable def smallAciBackwardGaussianFamily (η T t T' : ℝ) : ProbabilityMeasure ℝ :=
  (gaussianReal (if T' < T then √(2 * η * max 0 (t / T)) else 0) 1).toProbabilityMeasure

/-- Even when the maximum complete backward information deficit $M^{\mathrm{b}}(T) = \eta$ lies
below any prescribed positive cutoff $\zeta > 0$, both `approxObjBackwardCirLen` and
`objBackwardCirLen` remain equal to $T / 2 > 0$, whereas `subjBackwardCirLen` vanishes for every
$\varepsilon \ge \zeta$. -/
theorem smallAciBackwardGaussianFamily_inflation {η ζ T : ℝ} (hη : 0 < η) (hηζ : η < ζ)
    (hT : 0 < T) :
    let P := smallAciBackwardGaussianFamily η T
    maxBackwardCir P T = η ∧
    maxBackwardCir P T < ζ ∧
    approxObjBackwardCirLen P T = T / 2 ∧
    objBackwardCirLen P T = T / 2 ∧
    (∀ ε ≥ ζ, subjBackwardCirLen P T ε = 0) := by
  intro P
  have hmetric : ∀ τ ∈ Icc (0 : ℝ) 1, completeBackwardCirMetric P T τ = η * τ := by
    intro τ hτ
    have hkl : ∀ t T', T' < T → 0 ≤ t → cirMetric P T t T' = η * (t / T) := by
      intro t T' hT' ht0
      have h1 : P t T = (gaussianReal 0 1).toProbabilityMeasure :=
        Subtype.ext (by simp [P, smallAciBackwardGaussianFamily])
      have hnn : 0 ≤ t / T := div_nonneg ht0 hT.le
      have h2 : P t T' = (gaussianReal (√(2 * η * (t / T))) 1).toProbabilityMeasure := by
        apply Subtype.ext
        simp [P, smallAciBackwardGaussianFamily, hT', max_eq_right hnn]
      rw [cirMetric_def, aciMetric_def, aciDivergence_def, h1, h2,
        Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
        toReal_klDiv_gaussianReal_same_var 0 _ (v := 1) one_ne_zero]
      have hsq : (√(2 * η * (t / T))) ^ 2 = 2 * η * (t / T) := Real.sq_sqrt (by positivity)
      simp only [zero_sub, neg_sq, NNReal.coe_one, hsq]; ring
    have hev : (fun T' ↦ backwardCirMetric P T T' τ) =ᶠ[𝓝[<] T]
        fun T' ↦ η * (τ * T' / T) := by
      filter_upwards [Ioo_mem_nhdsLT hT] with T' hT'
      rw [backwardCirMetric_def, hkl (τ * T') T' hT'.2 (mul_nonneg hτ.1 hT'.1.le),
        hkl 0 T' hT'.2 le_rfl, zero_div, mul_zero, sub_zero]
      exact abs_of_nonneg (mul_nonneg hη.le (div_nonneg (mul_nonneg hτ.1 hT'.1.le) hT.le))
    have hc : Continuous (fun T' : ℝ ↦ η * (τ * T' / T)) := by fun_prop
    have htend : Tendsto (fun T' : ℝ ↦ η * (τ * T' / T)) (𝓝[<] T) (𝓝 (η * τ)) := by
      have h0 := (hc.continuousAt (x := T)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T))
      rwa [mul_div_cancel_right₀ τ hT.ne'] at h0
    exact completeBackwardCirMetric_eq_of_tendsto (htend.congr' hev.symm)
  have hmono : MonotoneOn (completeBackwardCirMetric P T) (Icc 0 1) := fun a ha b hb hab ↦ by
    rw [hmetric a ha, hmetric b hb]; nlinarith
  have hmax : maxBackwardCir P T = η := by
    rw [maxBackwardCir_eq_one_of_monotoneOn hmono, hmetric 1 ⟨zero_le_one, le_rfl⟩, mul_one]
  have hint : ∫ τ in (0 : ℝ)..1, completeBackwardCirMetric P T τ = η / 2 := by
    have hcongr : ∫ τ in (0 : ℝ)..1, completeBackwardCirMetric P T τ =
        ∫ τ in (0 : ℝ)..1, (η * τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le zero_le_one] at hτ
      exact hmetric τ hτ
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]; ring
  have happrox : approxObjBackwardCirLen P T = T / 2 := by
    rw [approxObjBackwardCirLen_def, hmax, hint]; field_simp [hη.ne']
  have hobj : objBackwardCirLen P T = T / 2 := by
    rw [← approxObjBackwardCirLen_eq_objBackwardCirLen_of_monotoneOn (hmax ▸ hη) hmono, happrox]
  have hbdd := bddAbove_of_maxBackwardCir_pos (hmax ▸ hη)
  refine ⟨hmax, hmax ▸ hηζ, happrox, hobj, fun ε hε ↦ subjBackwardCirLen_zero_of_le hbdd ?_⟩
  linarith

end SmallAciBackwardInflation

end Papers.arxiv_2510_21889
