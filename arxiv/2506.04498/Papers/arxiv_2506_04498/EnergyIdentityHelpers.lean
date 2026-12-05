/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thanh Tung, Le Xuan Truong, Tan Duc
   Do, Nguyen Ngoc Trong, "Blow-up and blow-up-time estimates for a singular pseudo-parabolic
   equation with a space-time variable exponent", arXiv:2506.04498 (v3),
   https://arxiv.org/abs/2506.04498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04498.Embeddings

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Pseudo-Parabolic Equation: Energy and Nehari Identity Helpers (Section 2.2)

Formalization of the logarithmic bound, the exponent time-derivative bound `\eqref{eq:P-est}` on
$\mathfrak{P}(t)$ (`\eqref{eq:P-def}`), the Nehari identity `\eqref{eq:L-identity}` (Lemma
2.4(2)), and analytical helpers for the energy dissipation identity
`\eqref{eq:energy-identity}` (Lemma 2.4(1)) in `arXiv:2506.04498v3`.

## Main declarations

- `Papers.arxiv_2506_04498.mul_log_ge_neg_inv_exp`
- `Papers.arxiv_2506_04498.pTerm`, `Papers.arxiv_2506_04498.pTerm_def`
- `Papers.arxiv_2506_04498.integrable_pTerm`
- `Papers.arxiv_2506_04498.neg_coeff_mul_pTerm_le`
- `Papers.arxiv_2506_04498.normEnergyFunctional_hasDerivAt_inner`
- `Papers.arxiv_2506_04498.normEnergyFunctional_hasDerivAt`
- `Papers.arxiv_2506_04498.hasDerivAt_inv_mul_abs_rpow`
- `Papers.arxiv_2506_04498.tendsto_of_subseq_tendsto`
- `Papers.arxiv_2506_04498.exists_subseq_ae_tendsto_and_bound`
- `Papers.arxiv_2506_04498.tendsto_time_energy_quotient`

## Source correspondence

- `manuscript_v1.3.tex` (`arXiv:2506.04498v3`), Sections 2.2 & 3:
  - Equations `\eqref{eq:P-def}`, `\eqref{eq:P-est}`: `pTerm`, `neg_coeff_mul_pTerm_le`.
  - Lemma 2.4(2) (`\label{lem:energy}`, `\eqref{eq:L-identity}`):
    `normEnergyFunctional_hasDerivAt_inner`, `normEnergyFunctional_hasDerivAt`.
  - Helpers for Lemma 2.4(1) (`\label{lem:energy}`, `\eqref{eq:energy-identity}`):
    `hasDerivAt_inv_mul_abs_rpow`, `tendsto_of_subseq_tendsto`,
    `exists_subseq_ae_tendsto_and_bound`, `tendsto_time_energy_quotient`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_04498

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

private def gradOp {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p0 volume Ω 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  W1p.gradientL.comp (w1p0Submodule volume Ω 2).toSubmodule.subtypeL

private lemma gradOp_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : W1p0 volume Ω 2) :
    gradOp Ω v = W1p.gradient (v : W1p volume Ω 2) := by
  simp [gradOp, W1p.gradientL_apply]

/-! ### Logarithmic inequality and exponent remainder estimate -/

/-- Logarithmic bound $-e^{-1} \le s \ln s \le 0$ for all $s \in [0, 1]$. -/
lemma mul_log_ge_neg_inv_exp {s : ℝ} (hs : s ∈ Icc 0 1) :
    -1 / Real.exp 1 ≤ s * Real.log s ∧ s * Real.log s ≤ 0 := by
  rcases hs.1.eq_or_lt with rfl | hs0
  · exact ⟨by simp [div_nonpos_of_nonpos_of_nonneg, (Real.exp_pos 1).le], by simp⟩
  · refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hs.1 (Real.log_nonpos hs.1 hs.2)⟩
    have hexp := Real.add_one_le_exp (-Real.log s - 1)
    rw [show -Real.log s - 1 + 1 = -Real.log s by ring, sub_eq_add_neg, Real.exp_add,
      Real.exp_neg, Real.exp_log hs0, Real.exp_neg] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp hs0.le
    rw [← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul, ← one_div, mul_neg] at hmul
    rw [neg_div]; linarith

/-- Time-derivative exponent remainder term
$\mathfrak{P}(t) = \int_\Omega \frac{p_t(x,t)}{p(x,t)^2} [p(x,t)\ln|u(x,t)| - 1]
|u(x,t)|^{p(x,t)}\,dx$ (`\eqref{eq:P-def}`). -/
def pTerm {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u : ℝ → W1p0 volume Ω 2) (t : ℝ) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    (deriv (p x) t / (p x t) ^ 2) *
      (p x t * Real.log |W1p.value (u t : W1p volume Ω 2) x| - 1) *
      |W1p.value (u t : W1p volume Ω 2) x| ^ p x t

/-- Definitional unfolding of `pTerm`. -/
lemma pTerm_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u : ℝ → W1p0 volume Ω 2) (t : ℝ) :
    pTerm Ω p u t =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (deriv (p x) t / (p x t) ^ 2) *
          (p x t * Real.log |W1p.value (u t : W1p volume Ω 2) x| - 1) *
          |W1p.value (u t : W1p volume Ω 2) x| ^ p x t := rfl

private lemma neg_rpow_mul_log_sub_one_le_one {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    -((q * Real.log a - 1) * a ^ q) ≤ 1 := by
  rcases ha.eq_or_lt with rfl | ha0
  · simp [Real.zero_rpow hq.ne']
  · set s := a ^ q
    have hs0 : 0 < s := Real.rpow_pos_of_pos ha0 q
    have hexp := Real.add_one_le_exp (-Real.log s)
    rw [Real.exp_neg, Real.exp_log hs0] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp hs0.le
    rw [mul_inv_cancel₀ hs0.ne', Real.log_rpow ha0 q] at hmul
    linarith

/-- Pointwise domination $|(q \ln a - 1) a^q| \le 2 + (p^+/\varepsilon + 1) a^{p^+ + \varepsilon}$
for $a \ge 0$ and $2 \le q \le p^+$. -/
lemma abs_rpow_mul_log_sub_one_le {a q pMax ε : ℝ} (ha : 0 ≤ a)
    (hq2 : 2 ≤ q) (hqMax : q ≤ pMax) (hε : 0 < ε) :
    |(q * Real.log a - 1) * a ^ q| ≤ 2 + (pMax / ε + 1) * a ^ (pMax + ε) := by
  have hpMax0 : 0 ≤ pMax := by linarith
  rcases le_or_gt a 1 with ha1 | ha1
  · rcases ha.eq_or_lt with rfl | ha0
    · simp only [Real.zero_rpow (by linarith : q ≠ 0), mul_zero, abs_zero]
      exact add_nonneg zero_le_two (mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _))
    · set s := a ^ q
      have hs_Icc : s ∈ Icc 0 1 := ⟨Real.rpow_nonneg ha _, Real.rpow_le_one ha ha1 (by linarith)⟩
      have hlog := mul_log_ge_neg_inv_exp hs_Icc
      have h1 : -1 ≤ s * Real.log s := by
        have : -1 ≤ -1 / Real.exp 1 := by
          rw [neg_div, neg_le_neg_iff]
          exact div_le_one_of_le₀ (Real.one_le_exp zero_le_one) (by positivity)
        linarith [hlog.1]
      rw [show (q * Real.log a - 1) * a ^ q = s * Real.log s - s by
        rw [← Real.log_rpow ha0 q]; ring, abs_le]
      have hnonneg : 0 ≤ (pMax / ε + 1) * a ^ (pMax + ε) := by positivity
      exact ⟨by linarith [hs_Icc.2], by linarith [hlog.2, hs_Icc.1]⟩
  · have ha0 : 0 < a := by linarith
    have hlog_nonneg : 0 ≤ Real.log a := Real.log_nonneg ha1.le
    have hlog_le : Real.log a ≤ a ^ ε / ε := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha0 ε)
      rw [Real.log_rpow ha0 ε] at h1; rw [le_div_iff₀ hε]; linarith
    have habs : |(q * Real.log a - 1) * a ^ q| ≤ (q * Real.log a + 1) * a ^ q := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ha _)]
      gcongr; rw [abs_le]; constructor <;> nlinarith
    calc |(q * Real.log a - 1) * a ^ q|
        ≤ (q * Real.log a + 1) * a ^ q := habs
      _ ≤ (pMax * (a ^ ε / ε) + 1) * a ^ q :=
          mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_mul hqMax hlog_le hlog_nonneg hpMax0) le_rfl)
            (Real.rpow_nonneg ha _)
      _ = (pMax / ε) * (a ^ ε * a ^ q) + a ^ q := by ring
      _ = (pMax / ε) * a ^ (q + ε) + a ^ q := by
          rw [← Real.rpow_add ha0, add_comm ε q]
      _ ≤ (pMax / ε) * a ^ (pMax + ε) + 1 * a ^ (pMax + ε) := by
          rw [one_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha1.le (by linarith))
              (by positivity))
            (Real.rpow_le_rpow_of_exponent_le ha1.le (by linarith))
      _ ≤ 2 + (pMax / ε + 1) * a ^ (pMax + ε) := by linarith

private lemma continuousOn_deriv_p_div_sq_prod {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) :
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (p z.1) z.2 / (p z.1 z.2) ^ 2)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ici 0) := by
  obtain ⟨hpMin2, _, _, hp_bounds, _, hp_cont, _, hpt_cont, _⟩ := hp
  refine hpt_cont.div (hp_cont.pow 2) fun z hz ↦ ?_
  have : 2 < p z.1 z.2 := by linarith [(hp_bounds z.1 hz.1 z.2 hz.2).1]
  positivity

private lemma integrable_deriv_p_div_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦ deriv (p x) t / (p x t) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  (((continuousOn_deriv_p_div_sq_prod hp).comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx ↦ ⟨hx, ht⟩).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

/-- Integrability of the integrand of `pTerm Ω p u t` on bounded $\Omega$. -/
theorem integrable_pTerm {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    (u : ℝ → W1p0 volume Ω 2) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦
      (deriv (p x) t / (p x t) ^ 2) *
        (p x t * Real.log |W1p.value (u t : W1p volume Ω 2) x| - 1) *
        |W1p.value (u t : W1p volume Ω 2) x| ^ p x t)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have ⟨hpMin2, hpMinMax, hstar_lt, hp_bounds, hp_meas, _, _, _, _⟩ := hp
  set ε := (sobolevStar n - pMax) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hcont_r : ContinuousOn (fun x ↦ deriv (p x) t / (p x t) ^ 2)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (continuousOn_deriv_p_div_sq_prod hp).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hcont_r
  set M' := max M 0
  have hdom : IntegrableOn (fun x ↦
      M' * (2 + (pMax / ε + 1) * |W1p.value (u t : W1p volume Ω 2) x| ^ (pMax + ε)))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    ((integrableOn_const hΩ.measure_lt_top.ne).add
      ((integrable_abs_value_rpow_of_lt_sobolevStar hn (u t) (q := pMax + ε)
        (by dsimp [ε]; linarith) (by dsimp [ε]; linarith)).const_mul _)).const_mul M'
  have hmeas : AEStronglyMeasurable (fun x ↦
      (deriv (p x) t / (p x t) ^ 2) *
        (p x t * Real.log |W1p.value (u t : W1p volume Ω 2) x| - 1) *
        |W1p.value (u t : W1p volume Ω 2) x| ^ p x t)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hv := (Lp.aestronglyMeasurable (W1p.value (u t : W1p volume Ω 2))).norm
    have hp_ae : AEStronglyMeasurable (fun x ↦ p x t)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (hp_meas t ht).aestronglyMeasurable
    have hr_ae : AEStronglyMeasurable (fun x ↦ deriv (p x) t / (p x t) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (hcont_r.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet
    exact (hr_ae.mul ((hp_ae.mul
      (Real.measurable_log.comp_aemeasurable hv.aemeasurable).aestronglyMeasurable).sub
      aestronglyMeasurable_const)).mul
      (hv.aemeasurable.pow hp_ae.aemeasurable).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have hxb := hp_bounds x (subset_closure hx) t ht
  rw [mul_assoc, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hM x (subset_closure hx)).trans (le_max_left M 0))
    (abs_rpow_mul_log_sub_one_le (abs_nonneg (W1p.value (u t : W1p volume Ω 2) x))
      (by linarith) hxb.2 hε) (abs_nonneg _) (le_max_right M 0)

private lemma coeff_nonneg_and_le_lim {k : ℝ → ℝ} {kInf : ℝ}
    (hk : IsAdmissibleCoeff k kInf) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ k t ∧ k t ≤ kInf := by
  obtain ⟨hk_diff, _, hk0, hk_deriv, hk_tendsto⟩ := hk
  have hmono : MonotoneOn k (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s (hs : 0 ≤ s) ↦ (hk_diff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ by rw [interior_Ici] at hs; exact (hk_diff s hs.le).differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Ici] at hs; exact hk_deriv s hs.le)
  exact ⟨by linarith [hmono (by simp : (0 : ℝ) ∈ Ici 0) ht ht],
    ge_of_tendsto hk_tendsto ((eventually_ge_atTop t).mono fun s hs ↦ hmono ht (ht.trans hs) hs)⟩

/-- Upper bound $-k(t)\mathfrak{P}(t) \le k_\infty \int_\Omega \frac{p_t(x,t)}{p(x,t)^2}\,dx$
(`\eqref{eq:P-est}`). -/
theorem neg_coeff_mul_pTerm_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    (u : ℝ → W1p0 volume Ω 2) {t : ℝ} (ht : 0 ≤ t) :
    -k t * pTerm Ω p u t ≤
      kInf * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        deriv (p x) t / (p x t) ^ 2 := by
  have hint_p := integrable_pTerm hn hΩ hp u ht
  have ⟨hpMin2, _, _, hp_bounds, _, _, _, _, hpt_nonneg⟩ := hp
  have h_neg_pTerm : -pTerm Ω p u t ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), deriv (p x) t / (p x t) ^ 2 := by
    rw [pTerm_def, ← integral_neg]
    refine integral_mono_ae hint_p.neg (integrable_deriv_p_div_sq hΩ hp ht) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hxb := hp_bounds x (subset_closure hx) t ht
    have hr0 : 0 ≤ deriv (p x) t / (p x t) ^ 2 :=
      div_nonneg (hpt_nonneg x (subset_closure hx) t ht) (sq_nonneg _)
    have hpt := neg_rpow_mul_log_sub_one_le_one (q := p x t)
      (abs_nonneg (W1p.value (u t : W1p volume Ω 2) x)) (by linarith [hxb.1])
    calc -((deriv (p x) t / (p x t) ^ 2) *
            (p x t * Real.log |W1p.value (u t : W1p volume Ω 2) x| - 1) *
            |W1p.value (u t : W1p volume Ω 2) x| ^ p x t)
        = (deriv (p x) t / (p x t) ^ 2) *
            (-((p x t * Real.log |W1p.value (u t : W1p volume Ω 2) x| - 1) *
              |W1p.value (u t : W1p volume Ω 2) x| ^ p x t)) := by ring
      _ ≤ (deriv (p x) t / (p x t) ^ 2) * 1 := mul_le_mul_of_nonneg_left hpt hr0
      _ = deriv (p x) t / (p x t) ^ 2 := mul_one _
  have hr_int_nonneg : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      deriv (p x) t / (p x t) ^ 2 :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦
      div_nonneg (hpt_nonneg x (subset_closure hx) t ht) (sq_nonneg _)
  obtain ⟨hkt0, hkt_le⟩ := coeff_nonneg_and_le_lim hk ht
  calc -k t * pTerm Ω p u t
      = k t * (-pTerm Ω p u t) := by ring
    _ ≤ k t * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          deriv (p x) t / (p x t) ^ 2 := mul_le_mul_of_nonneg_left h_neg_pTerm hkt0
    _ ≤ kInf * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          deriv (p x) t / (p x t) ^ 2 := mul_le_mul_of_nonneg_right hkt_le hr_int_nonneg

/-! ### Nehari identity for `normEnergyFunctional` (Lemma 2.4(2), `\eqref{eq:L-identity}`) -/

/-- Inner-product derivative formula for $L(u(t))$:
$\frac{d}{dt} L(u(t)) = \int_\Omega \frac{u(t) u_t(t)}{|x|^2}\,dx +
\int_\Omega \langle \nabla u(t), \nabla u_t(t) \rangle\,dx$. -/
theorem normEnergyFunctional_hasDerivAt_inner {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u u_t : ℝ → W1p0 volume Ω 2)
    {t : ℝ} (hu : HasDerivAt u (u_t t) t) :
    HasDerivAt (fun s ↦ normEnergyFunctional hn (u s))
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (W1p.value (u t : W1p volume Ω 2) x *
            W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient (u t : W1p volume Ω 2) x,
            W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ)) t := by
  have dh : HasDerivAt (fun s ↦ ‖hardyL hn Ω (u s)‖ ^ 2)
      (2 * ⟪hardyL hn Ω (u t), hardyL hn Ω (u_t t)⟫_ℝ) t :=
    ((hardyL hn Ω).hasFDerivAt.comp_hasDerivAt t hu).norm_sq
  have dg : HasDerivAt (fun s ↦ ‖gradOp Ω (u s)‖ ^ 2)
      (2 * ⟪gradOp Ω (u t), gradOp Ω (u_t t)⟫_ℝ) t :=
    ((gradOp Ω).hasFDerivAt.comp_hasDerivAt t hu).norm_sq
  have hsum := (dh.add dg).const_mul (1 / 2 : ℝ)
  have h_inner1 : ⟪hardyL hn Ω (u t), hardyL hn Ω (u_t t)⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u t : W1p volume Ω 2) x *
          W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hardyL_apply_ae hn (u t), hardyL_apply_ae hn (u_t t)] with x h1 h2
    simp only [h1, h2, RCLike.inner_apply, conj_trivial]; ring
  have h_inner2 : ⟪gradOp Ω (u t), gradOp Ω (u_t t)⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u t : W1p volume Ω 2) x,
          W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ := by
    rw [L2.inner_def]
    simp only [gradOp_apply]
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp only [Pi.add_apply, normEnergyFunctional_def, gradOp_apply])).congr_deriv ?_
  rw [h_inner1, h_inner2]; ring

private lemma nehari_deriv_identity {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 2 < q x)
    {c : ℝ} (v w : W1p volume Ω 2)
    (hweak : ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (W1p.value w x * W1p.value v x) / ‖x‖ ^ 2) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient w x, W1p.gradient v x⟫_ℝ) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient v x, W1p.gradient v x⟫_ℝ =
        c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |W1p.value v x| ^ (q x - 2) * W1p.value v x * W1p.value v x) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value v x * W1p.value w x) / ‖x‖ ^ 2) +
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient v x, W1p.gradient w x⟫_ℝ =
      -((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient v x‖ ^ 2) -
        c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |W1p.value v x| ^ q x) := by
  have hcomm1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (W1p.value v x * W1p.value w x) / ‖x‖ ^ 2) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value w x * W1p.value v x) / ‖x‖ ^ 2 :=
    integral_congr_ae (.of_forall fun _ ↦ by ring)
  have hcomm2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient v x, W1p.gradient w x⟫_ℝ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient w x, W1p.gradient v x⟫_ℝ :=
    integral_congr_ae (.of_forall fun _ ↦ real_inner_comm _ _)
  have hgrad_sq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient v x, W1p.gradient v x⟫_ℝ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient v x‖ ^ 2 :=
    integral_congr_ae (.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)
  have hpow_eq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value v x| ^ (q x - 2) * W1p.value v x * W1p.value v x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value v x| ^ q x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    set a := W1p.value v x
    have hq2 : 2 < q x := hq x hx
    rcases eq_or_ne a 0 with ha0 | ha0
    · simp [ha0, Real.zero_rpow (by linarith : q x ≠ 0)]
    · have ha_abs : 0 < |a| := abs_pos.mpr ha0
      calc |a| ^ (q x - 2) * a * a = |a| ^ (q x - 2) * |a| ^ (2 : ℝ) := by
            rw [mul_assoc, ← sq, ← sq_abs, Real.rpow_two]
        _ = |a| ^ (q x - 2 + 2) := (Real.rpow_add ha_abs _ _).symm
        _ = |a| ^ q x := by ring_nf
  rw [hcomm1, hcomm2, ← hgrad_sq]
  rw [hpow_eq] at hweak
  calc
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value w x * W1p.value v x) / ‖x‖ ^ 2) +
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient w x, W1p.gradient v x⟫_ℝ
    _ = ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (W1p.value w x * W1p.value v x) / ‖x‖ ^ 2) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient w x, W1p.gradient v x⟫_ℝ) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient v x, W1p.gradient v x⟫_ℝ) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient v x, W1p.gradient v x⟫_ℝ) := by
      rw [add_sub_cancel_right]
    _ = -((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient v x, W1p.gradient v x⟫_ℝ) -
        c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |W1p.value v x| ^ q x) := by
      rw [hweak, neg_sub]

/-- Nehari identity $\frac{d}{dt} L(u(t)) = -I(u(t), t)$ for a weak solution on $[0, T^*)$
(Lemma 2.4(2), `\eqref{eq:L-identity}`). -/
theorem normEnergyFunctional_hasDerivAt {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) {t : ℝ} (ht : t ∈ Ico 0 Tstar) :
    HasDerivAt (fun s ↦ normEnergyFunctional hn (u s)) (-nehariFunctional p k (u t) t) t := by
  obtain ⟨hpMin2, _, _, hp_bounds, _, _, _, _, _⟩ := hp
  obtain ⟨_, _, hu_deriv, _, hu_weak⟩ := hu
  refine (normEnergyFunctional_hasDerivAt_inner hn u u_t (hu_deriv t ht)).congr_deriv ?_
  rw [nehariFunctional_def]
  exact nehari_deriv_identity
    (fun x hx ↦ by linarith [(hp_bounds x (subset_closure hx) t ht.1).1])
    (u t : W1p volume Ω 2) (u_t t : W1p volume Ω 2) (hu_weak t ht (u t))

/-! ### Differentiability of the energy functional and energy identity (Lemma 2.4(1)) -/

theorem hasDerivAt_inv_mul_abs_rpow {q : ℝ} (hq : 2 ≤ q) (y : ℝ) :
    HasDerivAt (fun z ↦ (1 / q) * |z| ^ q) (|y| ^ (q - 2) * y) y := by
  have hq0 : q ≠ 0 := by linarith
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · refine (HasDerivAt.congr_of_eventuallyEq
      (((Real.hasDerivAt_rpow_const (p := q) (Or.inl (neg_ne_zero.mpr hy.ne))).comp y
        (hasDerivAt_neg y)).const_mul (1 / q))
      (Filter.mem_of_superset (Iio_mem_nhds hy) fun z (hz : z < 0) ↦ by
        dsimp [Function.comp_def]; rw [abs_of_neg hz])).congr_deriv ?_
    rw [abs_of_neg hy, show q - 1 = (q - 2) + 1 by ring, Real.rpow_add (neg_pos.mpr hy),
      Real.rpow_one]
    field_simp
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, Real.zero_rpow hq0, mul_zero, sub_zero, zero_add, smul_eq_mul]
    refine squeeze_zero_norm (f := fun t ↦ t⁻¹ * ((1 / q) * |t| ^ q))
      (a := fun t ↦ (1 / q) * |t| ^ (q - 1)) (fun t ↦ ?_) ?_
    · simp only [Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_nonneg (one_div_nonneg.mpr (by linarith : 0 ≤ q))]
      rcases eq_or_ne t 0 with rfl | ht0
      · simp [Real.zero_rpow (by linarith : q - 1 ≠ 0)]
      · have ht_pos : 0 < |t| := abs_pos.mpr ht0
        have hpow : |t| ^ q = |t| * |t| ^ (q - 1) := by
          conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add ht_pos, Real.rpow_one]
        rw [hpow, abs_mul, abs_abs, ← mul_assoc (|t|⁻¹), mul_comm (|t|⁻¹) (1 / q),
          mul_assoc (1 / q), ← mul_assoc (|t|⁻¹), inv_mul_cancel₀ ht_pos.ne', one_mul,
          abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    · have hcont : ContinuousAt (fun t : ℝ ↦ (1 / q) * |t| ^ (q - 1)) 0 :=
        continuousAt_const.mul (continuous_abs.continuousAt.rpow_const (Or.inr (by linarith)))
      simpa [Real.zero_rpow (by linarith : q - 1 ≠ 0)] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
  · refine (HasDerivAt.congr_of_eventuallyEq
      ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hy.ne')).const_mul (1 / q))
      (Filter.mem_of_superset (Ioi_mem_nhds hy) fun z (hz : 0 < z) ↦ by
        dsimp; rw [abs_of_pos hz])).congr_deriv ?_
    rw [abs_of_pos hy, show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hy, Real.rpow_one]
    field_simp

theorem tendsto_of_subseq_tendsto {f : ℕ → ℝ} {L : ℝ}
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ f (ψ (φ k))) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose ψ hψ_ge hψ_dist using hfreq
  let σ : ℕ → ℕ := Nat.rec (ψ 0) fun _ prev ↦ ψ (prev + 1)
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hψ_ge (σ k + 1))
  obtain ⟨φ, _, hφ⟩ := h σ hσ_mono
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hφ ε hε
  have h1 := hK K le_rfl
  have h2 : ε ≤ dist (f (σ (φ K))) L := by
    cases hk : φ K with
    | zero => simpa [σ, hk] using hψ_dist 0
    | succ m => simpa [σ, hk] using hψ_dist (σ m + 1)
  linarith

theorem exists_subseq_ae_tendsto_and_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ} (hq : 1 ≤ q) {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ)
    (htend : Tendsto (fun n ↦ eLpNorm (f n - g) (ENNReal.ofReal q) μ) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (G : α → ℝ), StrictMono φ ∧
      MemLp G (ENNReal.ofReal q) μ ∧ (∀ x, 0 ≤ G x) ∧
      (∀ᵐ x ∂μ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x))) ∧
      (∀ k, ∀ᵐ x ∂μ, |f (φ k) x| ≤ G x) := by
  have hq0 : 0 < q := by linarith
  let qnn : ℝ≥0 := ⟨q, hq0.le⟩
  have hqnn_coe : (qnn : ℝ≥0∞) = ENNReal.ofReal q := (ENNReal.ofReal_eq_coe_nnreal hq0.le).symm
  have hqnn_ne : qnn ≠ 0 := Subtype.ext_iff.not.mpr hq0.ne'
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N,
      eLpNorm (f m - g) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k ↦
    Filter.eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))) |>.imp
      fun N hN m hm ↦ (hN m hm).le
  choose N_of hN_of using hex
  let φ : ℕ → ℕ := Nat.rec (N_of 0) fun k prev ↦ max (prev + 1) (N_of (k + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_bound : ∀ k : ℕ,
      eLpNorm (f (φ k) - g) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k ↦ by
    cases k with
    | zero => exact hN_of 0 (N_of 0) le_rfl
    | succ k => exact hN_of (k + 1) _ (le_max_right _ _)
  let d : ℕ → α → ℝ := fun k x ↦ f (φ k) x - g x
  have hd_mem : ∀ k, MemLp (d k) (ENNReal.ofReal q) μ := fun k ↦ (hf (φ k)).sub hg
  let S : ℕ → α → ℝ := fun N x ↦ ∑ k ∈ Finset.range N, |d k x|
  have hSN_le : ∀ N, ∫⁻ x, ‖S N x‖ₑ ^ q ∂μ ≤ (ENNReal.ofReal 2) ^ q := by
    intro N
    have h1 : eLpNorm (S N) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal 2 := by
      have hS_eq : S N = ∑ k ∈ Finset.range N, fun x ↦ |d k x| := by ext x; simp [S]
      calc eLpNorm (S N) (ENNReal.ofReal q) μ
          ≤ ∑ k ∈ Finset.range N, eLpNorm (fun x ↦ |d k x|) (ENNReal.ofReal q) μ := by
            rw [hS_eq]
            exact eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hq)
        _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
            Finset.sum_le_sum fun k _ ↦ by
              have hnorm : eLpNorm (fun x ↦ |d k x|) (ENNReal.ofReal q) μ =
                  eLpNorm (d k) (ENNReal.ofReal q) μ := by
                simp only [← Real.norm_eq_abs]
                exact eLpNorm_norm (d k) (hd_mem k).aestronglyMeasurable
              exact hnorm.le.trans (hφ_bound k)
        _ ≤ ENNReal.ofReal 2 := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hgs := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) N
            have hgeom_eq : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by
              ring
            have hnn : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
            rw [hgs, hgeom_eq]; linarith
    have hmeas_S : AEStronglyMeasurable (S N) μ :=
      (Finset.range N).aestronglyMeasurable_fun_sum fun k _ ↦ (hd_mem k).norm.aestronglyMeasurable
    rw [← hqnn_coe] at h1
    have h2 : eLpNorm (S N) qnn μ ^ (qnn : ℝ) ≤ ENNReal.ofReal 2 ^ q :=
      ENNReal.rpow_le_rpow h1 hq0.le
    rwa [eLpNorm_nnreal_pow_eq_lintegral hqnn_ne hmeas_S] at h2
  have hliminf_lt : ∫⁻ x, liminf (fun N ↦ ‖S N x‖ₑ ^ q) atTop ∂μ < ⊤ :=
    (lintegral_liminf_le' fun N ↦ ((Finset.range N).aemeasurable_fun_sum fun k _ ↦
      (hd_mem k).norm.aemeasurable).eNorm.pow_const q).trans_lt
      ((liminf_le_of_frequently_le' (.of_forall hSN_le)).trans_lt
        (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top))
  have hae_sum : ∀ᵐ x ∂μ, Summable (fun k ↦ |d k x|) := by
    filter_upwards [ae_lt_top'
      (AEMeasurable.liminf fun N ↦ ((Finset.range N).aemeasurable_fun_sum fun k _ ↦
        (hd_mem k).norm.aemeasurable).eNorm.pow_const q) hliminf_lt.ne] with x hx
    have hsum_top : (∑' k, ‖d k x‖ₑ) ≠ ⊤ := by
      intro htop
      have h_tend_top : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ‖d k x‖ₑ) atTop (𝓝 ⊤) := by
        simpa [htop] using ENNReal.tendsto_nat_tsum (fun k ↦ ‖d k x‖ₑ)
      have h_pow_top : Tendsto (fun N ↦ ‖∑ k ∈ Finset.range N, ‖d k x‖‖ₑ ^ q) atTop (𝓝 ⊤) := by
        have heq : (fun N ↦ ‖∑ k ∈ Finset.range N, ‖d k x‖‖ₑ ^ q) =
            fun N ↦ (∑ k ∈ Finset.range N, ‖d k x‖ₑ) ^ q := by
          ext N
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
          simp [Real.eNorm_eq_ofReal_abs]
        rw [heq]
        simpa [Function.comp_def, ENNReal.top_rpow_of_pos hq0] using
          ((ENNReal.continuous_rpow_const (y := q)).tendsto ⊤).comp h_tend_top
      rw [h_pow_top.liminf_eq] at hx
      exact lt_irrefl ⊤ hx
    simpa [Real.norm_eq_abs] using ENNReal.summable_toReal hsum_top
  refine ⟨φ, fun x ↦ |g x| + ∑' k, |d k x|, hφ_mono, ?_,
    fun x ↦ add_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _), ?_, ?_⟩
  · refine hg.norm.add ?_
    rw [memLp_iff, ← hqnn_coe]
    have hmeas_G : AEStronglyMeasurable (fun x ↦ ∑' k, |d k x|) μ :=
      (AEMeasurable.tsum fun k ↦
        (hd_mem k).aestronglyMeasurable.norm.aemeasurable).aestronglyMeasurable
    have hae_lim : ∀ᵐ x ∂μ, ‖∑' k, |d k x|‖ₑ ^ q =
        liminf (fun N ↦ ‖S N x‖ₑ ^ q) atTop := by
      filter_upwards [hae_sum] with x hx
      have ht := ((ENNReal.continuous_rpow_const (y := q)).tendsto
        (ENNReal.ofReal (∑' k, |d k x|))).comp
        ((ENNReal.continuous_ofReal.tendsto (∑' k, |d k x|)).comp hx.hasSum.tendsto_sum_nat)
      have heq : ((fun y : ℝ≥0∞ ↦ y ^ q) ∘ ENNReal.ofReal ∘
          fun N ↦ ∑ k ∈ Finset.range N, |d k x|) = fun N ↦ ‖S N x‖ₑ ^ q := by
        ext N
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, |d k x| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        simp [S, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hsum_nn]
      rw [heq] at ht
      have htsum_nn : 0 ≤ ∑' k, |d k x| := tsum_nonneg fun _ ↦ abs_nonneg _
      simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg htsum_nn] using ht.liminf_eq.symm
    have hlint : ∫⁻ x, ‖∑' k, |d k x|‖ₑ ^ q ∂μ ≤ (ENNReal.ofReal 2) ^ q := by
      rw [lintegral_congr_ae hae_lim]
      exact (lintegral_liminf_le' fun N ↦ ((Finset.range N).aemeasurable_fun_sum fun k _ ↦
        (hd_mem k).norm.aemeasurable).eNorm.pow_const q).trans
        (liminf_le_of_frequently_le' (.of_forall hSN_le))
    have hpow_lt : eLpNorm (fun x ↦ ∑' k, |d k x|) qnn μ ^ (qnn : ℝ) < ∞ := by
      rw [eLpNorm_nnreal_pow_eq_lintegral hqnn_ne hmeas_G]
      exact hlint.trans_lt (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hqnn_ne))] at hpow_lt
    exact lt_irrefl ⊤ hpow_lt
  · filter_upwards [hae_sum] with x hx
    have h0 : Tendsto (fun k ↦ f (φ k) x - g x) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (by simpa [Real.norm_eq_abs] using hx.tendsto_atTop_zero)
    simpa using h0.add_const (g x)
  · intro k
    filter_upwards [hae_sum] with x hx
    calc |f (φ k) x| = |g x + d k x| := by simp [d]
      _ ≤ |g x| + |d k x| := abs_add_le _ _
      _ ≤ |g x| + ∑' j, |d j x| := add_le_add le_rfl (hx.le_tsum k fun _ _ ↦ abs_nonneg _)

private lemma tendsto_integral_slope_of_hasDerivWithinAt {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {F F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {Tstar t : ℝ} (ht : t ∈ Ico 0 Tstar)
    (hdiff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ s ∈ Icc 0 ((t + Tstar) / 2),
      HasDerivWithinAt (fun τ ↦ F τ x) (F' s x) (Icc 0 ((t + Tstar) / 2)) s)
    (hbound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ s ∈ Icc 0 ((t + Tstar) / 2),
      |F' s x| ≤ g x)
    (hg_int : IntegrableOn g (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hF_int : ∀ s ∈ Icc 0 ((t + Tstar) / 2),
      IntegrableOn (F s) (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hF't_int : IntegrableOn (F' t) (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Tendsto (fun s ↦
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), F s x) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), F t x)) / (s - t))
      (nhdsWithin t (Ici 0 \ {t}))
      (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), F' t x)) := by
  set T₁ := (t + Tstar) / 2
  have hT₁_lt : t < T₁ := by dsimp [T₁]; linarith [ht.2]
  have hI_mem : Iio T₁ ∩ (Ici 0 \ {t}) ∈ nhdsWithin t (Ici 0 \ {t}) :=
    inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hT₁_lt)) self_mem_nhdsWithin
  have h_lim_zero : Tendsto (fun s ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |(F s x - F t x) / (s - t) - F' t x|)
      (nhdsWithin t (Ici 0 \ {t})) (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * g x) ?_ ?_
      (hg_int.const_mul 2) ?_
    · refine Filter.eventually_of_mem hI_mem fun s hs ↦ ?_
      exact ((((hF_int s ⟨hs.2.1, hs.1.le⟩).sub (hF_int t ⟨ht.1, hT₁_lt.le⟩)).div_const _).sub
        hF't_int).aestronglyMeasurable.norm
    · refine Filter.eventually_of_mem hI_mem fun s hs ↦ ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hmvt := (convex_Icc (0 : ℝ) T₁).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ hτ ↦ hdiff x hx τ hτ) (fun τ hτ ↦ by simpa [Real.norm_eq_abs] using hbound x hx τ hτ)
        ⟨ht.1, hT₁_lt.le⟩ ⟨hs.2.1, hs.1.le⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hdiv : |(F s x - F t x) / (s - t)| ≤ g x := by
        rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hs.2.2))]; exact hmvt
      have htb := hbound x hx t ⟨ht.1, hT₁_lt.le⟩
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (by linarith)
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hIcc_mem : Icc 0 T₁ ∈ nhdsWithin t (Ici 0) :=
        Filter.mem_of_superset (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hT₁_lt))
          self_mem_nhdsWithin) fun z hz ↦ ⟨hz.2, hz.1.le⟩
      have hd := (hdiff x hx t ⟨ht.1, hT₁_lt.le⟩).mono_of_mem_nhdsWithin hIcc_mem
      rw [hasDerivWithinAt_iff_tendsto_slope] at hd
      have hslope : Tendsto (fun s ↦ (F s x - F t x) / (s - t))
          (nhdsWithin t (Ici 0 \ {t})) (𝓝 (F' t x)) :=
        hd.congr' (by filter_upwards [self_mem_nhdsWithin] with s _; simp [slope_def_field])
      simpa [sub_self, abs_zero] using (hslope.sub_const (F' t x)).abs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_lim_zero
  filter_upwards [hI_mem] with s hs
  have hsub_int : IntegrableOn (fun x ↦ F s x - F t x) (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (hF_int s ⟨hs.2.1, hs.1.le⟩).sub (hF_int t ⟨ht.1, hT₁_lt.le⟩)
  rw [Real.norm_eq_abs, ← integral_sub (hF_int s ⟨hs.2.1, hs.1.le⟩) (hF_int t ⟨ht.1, hT₁_lt.le⟩),
    ← MeasureTheory.integral_div (s - t) (fun x ↦ F s x - F t x),
    ← integral_sub (hsub_int.div_const (s - t)) hF't_int]
  exact abs_integral_le_integral_abs

/-- Integrability of $\frac{1}{p(x, s)} |w(x)|^{p(x, s)}$ on $\Omega$ for $w \in W^{1,2}_0(\Omega)$
and $s \ge 0$. -/
lemma integrable_inv_p_mul_abs_rpow {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    (w : W1p0 volume Ω 2) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun x ↦ (1 / p x s) * |W1p.value (w : W1p volume Ω 2) x| ^ p x s)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨hpMin2, hpMinMax, hstar_lt, hp_bounds, hp_meas, _, _, _, _⟩ := hp
  have hdom : IntegrableOn (fun x ↦ (1 / pMin) *
      (|W1p.value (w : W1p volume Ω 2) x| ^ pMax + |W1p.value (w : W1p volume Ω 2) x| ^ pMin))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    ((integrable_abs_value_rpow_of_lt_sobolevStar hn w (by linarith) hstar_lt).add
      (integrable_abs_value_rpow_of_lt_sobolevStar hn w (by linarith)
        (hpMinMax.trans_lt hstar_lt))).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (1 / p x s) * |W1p.value (w : W1p volume Ω 2) x| ^ p x s)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (measurable_const.div (hp_meas s hs)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (W1p.value (w : W1p volume Ω 2))).norm.aemeasurable.pow
        (hp_meas s hs).aemeasurable).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have hxb := hp_bounds x (subset_closure hx) s hs
  have hpx : 0 < p x s := by linarith [hxb.1]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))]
  exact mul_le_mul (one_div_le_one_div_of_le (by linarith) hxb.1)
    (rpow_le_rpow_max_add_rpow_min (abs_nonneg _) (by linarith) hxb.1 hxb.2)
    (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)

theorem tendsto_time_energy_quotient {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    (u : ℝ → W1p0 volume Ω 2) {Tstar : ℝ} {t : ℝ} (ht : t ∈ Ico 0 Tstar) :
    Tendsto (fun s ↦
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (1 / p x s) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x s) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (1 / p x t) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x t)) / (s - t))
      (nhdsWithin t (Ici 0 \ {t})) (𝓝 (pTerm Ω p u t)) := by
  have ⟨hpMin2, hpMinMax, hstar_lt, hp_bounds, _, _, hp_diff, _, _⟩ := hp
  set T₁ := (t + Tstar) / 2
  have hT₁_pos : 0 < T₁ := by dsimp [T₁]; linarith [ht.1, ht.2]
  have hcont_r : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (p z.1) z.2 / (p z.1 z.2) ^ 2)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Icc 0 T₁) :=
    (continuousOn_deriv_p_div_sq_prod hp).mono (Set.prod_mono subset_rfl Icc_subset_Ici_self)
  obtain ⟨M, hM⟩ := (hΩ.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hcont_r
  set M' := max M 0
  set ε' := (sobolevStar n - pMax) / 2
  have hε' : 0 < ε' := by dsimp [ε']; linarith
  rw [pTerm_def]
  refine tendsto_integral_slope_of_hasDerivWithinAt
    (F' := fun s x ↦ (deriv (p x) s / (p x s) ^ 2) *
      (p x s * Real.log |W1p.value (u t : W1p volume Ω 2) x| - 1) *
      |W1p.value (u t : W1p volume Ω 2) x| ^ p x s)
    (g := fun x ↦ M' * (2 + (pMax / ε' + 1) *
      |W1p.value (u t : W1p volume Ω 2) x| ^ (pMax + ε')))
    ht (fun x hx s hs ↦ ?_) (fun x hx s hs ↦ ?_)
    (((integrableOn_const hΩ.measure_lt_top.ne).add
      ((integrable_abs_value_rpow_of_lt_sobolevStar hn (u t) (q := pMax + ε')
        (by dsimp [ε']; linarith) (by dsimp [ε']; linarith)).const_mul _)).const_mul M')
    (fun s hs ↦ integrable_inv_p_mul_abs_rpow hn hp (u t) hs.1)
    (integrable_pTerm hn hΩ hp u ht.1)
  · have hp_hd : HasDerivWithinAt (p x) (deriv (p x) s) (Icc 0 T₁) s :=
      (hp_diff x (subset_closure hx) s hs.1).hasDerivAt.hasDerivWithinAt
    have hps2 : 2 < p x s := by linarith [(hp_bounds x (subset_closure hx) s hs.1).1]
    have hinv : HasDerivWithinAt (fun τ ↦ 1 / p x τ)
        (-deriv (p x) s / (p x s) ^ 2) (Icc 0 T₁) s :=
      (hp_hd.inv (by linarith : p x s ≠ 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ one_div (p x τ)) (one_div (p x s))
    set a := |W1p.value (u t : W1p volume Ω 2) x|
    rcases (abs_nonneg (W1p.value (u t : W1p volume Ω 2) x)).eq_or_lt with ha0 | ha0
    · have ha_eq0 : a = 0 := ha0.symm
      rw [ha_eq0, Real.zero_rpow (by linarith : p x s ≠ 0), mul_zero]
      have hconst : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc 0 T₁) s :=
        hasDerivWithinAt_const s (Icc 0 T₁) 0
      refine hconst.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_) ?_
      · have hpτ : p x τ ≠ 0 := by linarith [(hp_bounds x (subset_closure hx) τ hτ.1).1]
        simp [Real.zero_rpow hpτ]
      · simp [Real.zero_rpow (by linarith : p x s ≠ 0)]
    · have hrpow : HasDerivWithinAt (fun τ ↦ a ^ p x τ)
          (a ^ p x s * Real.log a * deriv (p x) s) (Icc 0 T₁) s :=
        (Real.hasStrictDerivAt_const_rpow ha0 (p x s)).hasDerivAt.comp_hasDerivWithinAt s hp_hd
      exact (hinv.mul hrpow).congr_deriv (by field_simp; ring)
  · have hxb := hp_bounds x (subset_closure hx) s hs.1
    rw [mul_assoc, abs_mul]
    exact mul_le_mul ((hM (x, s) ⟨subset_closure hx, hs⟩).trans (le_max_left M 0))
      (abs_rpow_mul_log_sub_one_le (abs_nonneg (W1p.value (u t : W1p volume Ω 2) x))
        (by linarith) hxb.2 hε') (abs_nonneg _) (le_max_right M 0)


end Papers.arxiv_2506_04498
