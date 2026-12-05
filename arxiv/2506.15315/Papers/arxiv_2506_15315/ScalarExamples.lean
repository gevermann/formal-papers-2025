module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Gagneux, Mathurin Massias, and Emmanuel
   Soubies, "Proximal Operators of Sorted Nonconvex Penalties", arXiv:2506.15315 (v1),
   https://arxiv.org/abs/2506.15315v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2506_15315.ScalarNonconvex

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Concrete Scalar Nonconvex Penalty Examples ($\ell_q$ and Log-Sum)

Instantiations of the general scalar variation analysis in `Papers.arxiv-2506.15315.ScalarNonconvex`
for the $\ell_q$ ($0 < q < 1$) and log-sum ($\varepsilon > 0$) penalty kernels: verification of
`IsNonconvexScalarPenalty`, closed-form inflection points $m(\lambda)$, local thresholds
$\tau(\lambda)$, global threshold formulas/bounds $T(\lambda)$, and positive local minimizer
expressions $\rho^+(y; \lambda)$.

## Main declarations

- `Papers.arxiv_2506_15315.lqKernel`,
  `Papers.arxiv_2506_15315.isNonconvexScalarPenalty_lqKernel`,
  `Papers.arxiv_2506_15315.derivZeroLim_lqKernel_eq_top`,
  `Papers.arxiv_2506_15315.inflectionPoint_lqKernel`,
  `Papers.arxiv_2506_15315.localThreshold_lqKernel`,
  `Papers.arxiv_2506_15315.globalThreshold_lqKernel`,
  `Papers.arxiv_2506_15315.posLocalMin_lqKernel_at_globalThreshold`
- `Papers.arxiv_2506_15315.logSumKernel`,
  `Papers.arxiv_2506_15315.isNonconvexScalarPenalty_logSumKernel`,
  `Papers.arxiv_2506_15315.derivZeroLim_logSumKernel`,
  `Papers.arxiv_2506_15315.inflectionPoint_logSumKernel`,
  `Papers.arxiv_2506_15315.localThreshold_logSumKernel`,
  `Papers.arxiv_2506_15315.posLocalMin_logSumKernel`,
  `Papers.arxiv_2506_15315.globalThreshold_le_div_logSumKernel`

## Source correspondence

Section IV-A (Log-sum and $\ell_q$ examples) of arXiv:2506.15315v1.

## Formalization Notes

- In the Log-sum example, $\min(2\sqrt{\lambda} - \varepsilon, \lambda/\varepsilon) =
  2\sqrt{\lambda} - \varepsilon$ for all $\lambda, \varepsilon > 0$ since $(\sqrt{\lambda} -
  \varepsilon)^2 \ge 0$, whereas for $0 < \lambda < \varepsilon^2$ we have $m(\lambda) = 0$ and
  $\tau(\lambda) = \lambda / \varepsilon > 2\sqrt{\lambda} - \varepsilon$.
-/

@[expose] public section

namespace Papers.arxiv_2506_15315

open Filter Set
open scoped Topology

/-- The $\ell_q$ scalar penalty kernel $\psi_0(z) = z^q$ for $z \ge 0$ (and $0$ for $z < 0$). -/
noncomputable def lqKernel (q z : ℝ) : ℝ := if 0 ≤ z then z ^ q else 0

private lemma hasDerivAt_lqKernel {q z : ℝ} (hz : 0 < z) :
    HasDerivAt (lqKernel q) (q * z ^ (q - 1)) z :=
  (show HasDerivAt (fun x : ℝ ↦ x ^ q) (q * z ^ (q - 1)) z by
    simpa only [one_mul] using Real.hasDerivAt_rpow_const (Or.inl hz.ne')).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hz] with x hx; exact ite_eq_left hx.le)

private lemma deriv_lqKernel {q z : ℝ} (hz : 0 < z) : deriv (lqKernel q) z = q * z ^ (q - 1) :=
  (hasDerivAt_lqKernel hz).deriv

private lemma hasDerivAt_deriv_lqKernel {q z : ℝ} (hz : 0 < z) :
    HasDerivAt (deriv (lqKernel q)) (q * (q - 1) * z ^ (q - 2)) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ q * x ^ (q - 1)) (q * ((q - 1) * z ^ (q - 1 - 1))) z := by
    simpa only [one_mul] using (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hz.ne')).const_mul q
  have h2 := h1.congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hz] with x hx; exact deriv_lqKernel hx)
  rwa [show q * ((q - 1) * z ^ (q - 1 - 1)) = q * (q - 1) * z ^ (q - 2) by
    rw [show q - 1 - 1 = q - 2 by ring]; ring] at h2

private lemma secondDeriv_lqKernel {q z : ℝ} (hz : 0 < z) :
    deriv (deriv (lqKernel q)) z = q * (q - 1) * z ^ (q - 2) := (hasDerivAt_deriv_lqKernel hz).deriv

private lemma tendsto_deriv_lqKernel_top {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun z ↦ ((deriv (lqKernel q) z : ℝ) : EReal)) (𝓝[>] 0) (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]; intro M
  have ht := Tendsto.const_mul_atTop hq0
    (tendsto_rpow_neg_nhdsGT_zero (show q - 1 < 0 by linarith))
  filter_upwards [self_mem_nhdsWithin, ht.eventually_gt_atTop M] with z hz hM
  rwa [EReal.coe_lt_coe_iff, deriv_lqKernel hz]

/-- For $0 < q < 1$, `lqKernel q` satisfies `IsNonconvexScalarPenalty`. -/
theorem isNonconvexScalarPenalty_lqKernel {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsNonconvexScalarPenalty (lqKernel q) := by
  have hIci : EqOn (lqKernel q) (fun z : ℝ ↦ z ^ q) (Ici 0) := fun _ hz ↦ ite_eq_left hz
  have hIoi : EqOn (lqKernel q) (fun z : ℝ ↦ z ^ q) (Ioi 0) :=
    fun _ (hz : 0 < _) ↦ ite_eq_left hz.le
  refine ⟨(ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hq0.le).congr hIci,
    fun a ha b hb hab ↦ hIci ha ▸ hIci hb ▸ Real.rpow_le_rpow ha hab hq0.le,
    (Real.concaveOn_rpow hq0.le hq1.le).congr hIci.symm,
    by simp only [lqKernel, le_refl, ↓reduceIte, Real.zero_rpow hq0.ne'],
    (contDiffOn_id.rpow_const_of_ne fun _ (hz : 0 < _) ↦ hz.ne').congr hIoi,
    ⟨⊤, le_top, tendsto_deriv_lqKernel_top hq0 hq1⟩,
    ⟨∅, finite_empty, fun _ hz ↦ (hasDerivAt_deriv_lqKernel hz.1).differentiableAt, ?_, ?_⟩⟩
  · intro a ha b hb hab
    rw [secondDeriv_lqKernel ha.1, secondDeriv_lqKernel hb.1]
    exact mul_lt_mul_of_neg_left ((Real.rpow_lt_rpow_iff_of_neg hb.1 ha.1 (by linarith)).mpr hab)
      (mul_neg_of_pos_of_neg hq0 (by linarith))
  · have htend0 : Tendsto (fun z : ℝ ↦ q * (q - 1) * z ^ (-(2 - q))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (show 0 < 2 - q by linarith)).const_mul
        (q * (q - 1))
    refine (htend0.mono_left inf_le_left).congr' (Filter.eventuallyEq_inf_principal_iff.mpr ?_)
    filter_upwards [Filter.eventually_gt_atTop 0] with z hz _
    rw [secondDeriv_lqKernel hz, show -(2 - q) = q - 2 by ring]

/-- For $0 < q < 1$, `derivZeroLim (lqKernel q) = ⊤`. -/
theorem derivZeroLim_lqKernel_eq_top {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    derivZeroLim (lqKernel q) = ⊤ :=
  derivZeroLim_eq_of_tendsto (tendsto_deriv_lqKernel_top hq0 hq1)

/-- Closed-form inflection point for $\ell_q$ ($0 < q < 1$, $\lambda > 0$):
$m(\lambda) = (\lambda q (1 - q))^{1 / (2 - q)}$. -/
theorem inflectionPoint_lqKernel {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam) :
    inflectionPoint (lqKernel q) lam = (lam * q * (1 - q)) ^ (1 / (2 - q)) := by
  let m := (lam * q * (1 - q)) ^ (1 / (2 - q))
  have hbase : 0 < lam * q * (1 - q) := mul_pos (mul_pos hlam hq0) (by linarith)
  have h2q : 0 < 2 - q := by linarith
  have hm_pos : 0 < m := Real.rpow_pos_of_pos hbase _
  have hm_q2 : m ^ (q - 2) = (lam * q * (1 - q))⁻¹ := by
    rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg hm_pos.le,
      ← Real.rpow_mul hbase.le, one_div_mul_cancel h2q.ne', Real.rpow_one]
  have halg : q * (q - 1) * (lam * q * (1 - q))⁻¹ = -(1 / lam) := by
    rw [eq_neg_iff_add_eq_zero, inv_eq_one_div]; have hden := hbase.ne'
    calc q * (q - 1) * (1 / (lam * q * (1 - q))) + 1 / lam
        = (q * (q - 1) + q * (1 - q)) / (lam * q * (1 - q)) := by field_simp
      _ = 0 := by ring
  rw [inflectionPoint_eq_sInf hlam]
  refine le_antisymm (csInf_le (inflectionSet_bddBelow _ _)
    ⟨hm_pos, (hasDerivAt_deriv_lqKernel hm_pos).differentiableAt,
      by rw [secondDeriv_lqKernel hm_pos, hm_q2, halg]⟩)
    (le_csInf (inflectionSet_nonempty (isNonconvexScalarPenalty_lqKernel hq0 hq1) hlam) ?_)
  rintro z ⟨hz_pos, _, hz_ge⟩
  rw [secondDeriv_lqKernel hz_pos, ← halg, ← hm_q2] at hz_ge
  have hcoeff : q * (q - 1) < 0 := mul_neg_of_pos_of_neg hq0 (by linarith)
  have hle : z ^ (q - 2) ≤ m ^ (q - 2) := by nlinarith
  exact (Real.rpow_le_rpow_iff_of_neg hz_pos hm_pos (by linarith)).mp hle

/-- Closed-form local threshold for $\ell_q$ ($0 < q < 1$, $\lambda > 0$):
$\tau(\lambda) = \frac{2 - q}{1 - q} (\lambda q (1 - q))^{1 / (2 - q)}$. -/
theorem localThreshold_lqKernel {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam) :
    localThreshold (lqKernel q) lam =
      ((2 - q) / (1 - q)) * (lam * q * (1 - q)) ^ (1 / (2 - q)) := by
  let m := (lam * q * (1 - q)) ^ (1 / (2 - q))
  have hbase : 0 < lam * q * (1 - q) := mul_pos (mul_pos hlam hq0) (by linarith)
  have h2q : 0 < 2 - q := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hm_pos : 0 < m := Real.rpow_pos_of_pos hbase _
  have hm_eq := inflectionPoint_lqKernel hq0 hq1 hlam
  rw [localThreshold_eq_of_pos hlam (hm_eq ▸ hm_pos), hm_eq, deriv_lqKernel hm_pos]
  have hm_pow : m ^ (2 - q) = lam * q * (1 - q) := by
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel h2q.ne', Real.rpow_one]
  have hsplit : m ^ (2 - q) * m ^ (q - 1) = m := by
    rw [← Real.rpow_add hm_pos, show (2 - q) + (q - 1) = 1 by ring, Real.rpow_one]
  have hrel : (1 - q) * (lam * (q * m ^ (q - 1))) = m := by
    calc (1 - q) * (lam * (q * m ^ (q - 1))) = (lam * q * (1 - q)) * m ^ (q - 1) := by ring
      _ = m := by rw [← hm_pow, hsplit]
  change m + lam * (q * m ^ (q - 1)) = ((2 - q) / (1 - q)) * m
  apply mul_left_cancel₀ h1q.ne'
  calc (1 - q) * (m + lam * (q * m ^ (q - 1)))
      = (1 - q) * m + (1 - q) * (lam * (q * m ^ (q - 1))) := by ring
    _ = (2 - q) * m := by rw [hrel]; ring
    _ = (1 - q) * (((2 - q) / (1 - q)) * m) := by rw [← mul_assoc, mul_div_cancel₀ _ h1q.ne']

private lemma lqKernel_at_global_aux {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam) :
    inflectionPoint (lqKernel q) lam < (2 * lam * (1 - q)) ^ (1 / (2 - q)) ∧
      0 < (2 * lam * (1 - q)) ^ (1 / (2 - q)) ∧
      scalarProxDeriv (lqKernel q) lam
        (((2 - q) / (2 * (1 - q))) * (2 * lam * (1 - q)) ^ (1 / (2 - q)))
        ((2 * lam * (1 - q)) ^ (1 / (2 - q))) = 0 ∧
      scalarProxObj (lqKernel q) lam
        (((2 - q) / (2 * (1 - q))) * (2 * lam * (1 - q)) ^ (1 / (2 - q)))
        ((2 * lam * (1 - q)) ^ (1 / (2 - q))) =
        scalarProxObj (lqKernel q) lam
          (((2 - q) / (2 * (1 - q))) * (2 * lam * (1 - q)) ^ (1 / (2 - q))) 0 := by
  have h1q : 0 < 1 - q := by linarith
  have h2q : 0 < 2 - q := by linarith
  set r := (2 * lam * (1 - q)) ^ (1 / (2 - q))
  set T := ((2 - q) / (2 * (1 - q))) * r
  have hbase_r : 0 < 2 * lam * (1 - q) := by positivity
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hbase_r _
  have hr_pow : r ^ (2 - q) = 2 * lam * (1 - q) := by
    rw [← Real.rpow_mul hbase_r.le, one_div_mul_cancel h2q.ne', Real.rpow_one]
  have hr_gt_m : inflectionPoint (lqKernel q) lam < r := by
    rw [inflectionPoint_lqKernel hq0 hq1 hlam]
    exact Real.rpow_lt_rpow (by positivity) (by nlinarith) (div_pos one_pos h2q)
  have hr_q1 : lam * (q * r ^ (q - 1)) = (q / (2 * (1 - q))) * r := by
    have hsplit : r ^ (2 - q) * r ^ (q - 1) = r := by
      rw [← Real.rpow_add hr_pos, show (2 - q) + (q - 1) = 1 by ring, Real.rpow_one]
    calc lam * (q * r ^ (q - 1))
        = (q / (2 * (1 - q))) * ((2 * lam * (1 - q)) * r ^ (q - 1)) := by field_simp [h1q.ne']
      _ = (q / (2 * (1 - q))) * r := by rw [← hr_pow, hsplit]
  have hr_q : lam * r ^ q = (1 / (2 * (1 - q))) * r ^ 2 := by
    have hsplit : r ^ (2 - q) * r ^ q = r ^ 2 := by
      rw [← Real.rpow_add hr_pos, show (2 - q) + q = 2 by ring, Real.rpow_two]
    calc lam * r ^ q
        = (1 / (2 * (1 - q))) * ((2 * lam * (1 - q)) * r ^ q) := by field_simp [h1q.ne']
      _ = (1 / (2 * (1 - q))) * r ^ 2 := by rw [← hr_pow, hsplit]
  refine ⟨hr_gt_m, hr_pos, ?_, ?_⟩
  · rw [scalarProxDeriv_eq, deriv_lqKernel hr_pos, hr_q1]
    simp only [T]; field_simp [h1q.ne']; ring
  · rw [scalarProxObj_eq, scalarProxObj_eq]
    simp only [lqKernel, ite_eq_left hr_pos.le, ite_eq_left (le_refl (0 : ℝ)),
      Real.zero_rpow hq0.ne', mul_zero, add_zero, hr_q, T]
    field_simp [h1q.ne']; ring

/-- Closed-form global threshold for $\ell_q$ ($0 < q < 1$, $\lambda > 0$):
$T(\lambda) = \frac{2 - q}{2(1 - q)} (2 \lambda (1 - q))^{1 / (2 - q)}$. -/
theorem globalThreshold_lqKernel {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam) :
    globalThreshold (lqKernel q) lam =
      ((2 - q) / (2 * (1 - q))) * (2 * lam * (1 - q)) ^ (1 / (2 - q)) := by
  have hψ := isNonconvexScalarPenalty_lqKernel hq0 hq1
  obtain ⟨hr_gt_m, hr_pos, hderiv_r, hobj_r⟩ := lqKernel_at_global_aux hq0 hq1 hlam
  have hT_gt : localThreshold (lqKernel q) lam <
      ((2 - q) / (2 * (1 - q))) * (2 * lam * (1 - q)) ^ (1 / (2 - q)) := by
    have hgt := gt_localThreshold_of_gt_inflectionPoint hψ hlam hr_gt_m
    rw [scalarProxDeriv_eq] at hderiv_r; linarith
  have hr_eq := (eq_posLocalMin_of_scalarProxDeriv_eq_zero hψ hlam hr_gt_m.le hr_pos hderiv_r).symm
  exact (eq_globalThreshold_of_scalarProxObj_eq hψ hlam hT_gt.le (hr_eq.symm ▸ hobj_r)).symm

/-- Closed-form positive minimizer at $y = T(\lambda)$ for $\ell_q$ ($0 < q < 1$, $\lambda > 0$):
$\rho^+(T(\lambda); \lambda) = (2 \lambda (1 - q))^{1 / (2 - q)}$. -/
theorem posLocalMin_lqKernel_at_globalThreshold {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) :
    posLocalMin (lqKernel q) lam (globalThreshold (lqKernel q) lam) =
      (2 * lam * (1 - q)) ^ (1 / (2 - q)) := by
  obtain ⟨hr_gt_m, hr_pos, hderiv_r, _⟩ := lqKernel_at_global_aux hq0 hq1 hlam
  rw [globalThreshold_lqKernel hq0 hq1 hlam]
  exact (eq_posLocalMin_of_scalarProxDeriv_eq_zero (isNonconvexScalarPenalty_lqKernel hq0 hq1)
    hlam hr_gt_m.le hr_pos hderiv_r).symm

/-- The log-sum scalar penalty kernel $\psi_0(z) = \log(1 + z / \varepsilon)$. -/
noncomputable def logSumKernel (ε z : ℝ) : ℝ := Real.log (1 + z / ε)

private lemma hasDerivAt_logSumKernel {ε z : ℝ} (hε : 0 < ε) (hz : -ε < z) :
    HasDerivAt (logSumKernel ε) ((z + ε)⁻¹) z := by
  have hze : 0 < z + ε := by linarith
  have heq : 1 + z / ε = (z + ε) / ε := by field_simp [hε.ne']; ring
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x / ε) (1 / ε) z :=
    ((hasDerivAt_id z).div_const ε : HasDerivAt (fun x : ℝ ↦ x / ε) (1 / ε) z).const_add 1
  have h2 : HasDerivAt (logSumKernel ε) ((1 + z / ε)⁻¹ * (1 / ε)) z :=
    (Real.hasDerivAt_log (heq ▸ div_pos hze hε).ne').comp z h1
  have hval : (1 + z / ε)⁻¹ * (1 / ε) = (z + ε)⁻¹ := by
    rw [heq, inv_div, inv_eq_one_div]; field_simp [hε.ne', hze.ne']
  rwa [hval] at h2

private lemma deriv_logSumKernel {ε z : ℝ} (hε : 0 < ε) (hz : 0 < z) :
    deriv (logSumKernel ε) z = (z + ε)⁻¹ := (hasDerivAt_logSumKernel hε (by linarith)).deriv

private lemma hasDerivAt_deriv_logSumKernel {ε z : ℝ} (hε : 0 < ε) (hz : 0 < z) :
    HasDerivAt (deriv (logSumKernel ε)) (-((z + ε) ^ 2)⁻¹) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x + ε)⁻¹) (-((z + ε) ^ 2)⁻¹) z := by
    convert HasDerivAt.inv (c := fun x : ℝ ↦ x + ε) ((hasDerivAt_id z).add_const ε) (by linarith)
      using 1
    field_simp [(show z + ε ≠ 0 by linarith)]
  exact h1.congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hz] with x hx; exact deriv_logSumKernel hε hx)

private lemma secondDeriv_logSumKernel {ε z : ℝ} (hε : 0 < ε) (hz : 0 < z) :
    deriv (deriv (logSumKernel ε)) z = -((z + ε) ^ 2)⁻¹ :=
  (hasDerivAt_deriv_logSumKernel hε hz).deriv

private lemma tendsto_deriv_logSumKernel {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun z ↦ ((deriv (logSumKernel ε) z : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 ((1 / ε : ℝ) : EReal)) := by
  have hc : ContinuousAt (fun z : ℝ ↦ (z + ε)⁻¹) 0 :=
    (continuous_id.add continuous_const).continuousAt.inv₀ (by simp [hε.ne'])
  have htend : Tendsto (fun z : ℝ ↦ (z + ε)⁻¹) (𝓝[>] 0) (𝓝 (1 / ε)) := by
    simpa only [zero_add, one_div] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine (EReal.tendsto_coe.mpr htend).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz; rw [deriv_logSumKernel hε hz]

/-- For $\varepsilon > 0$, `logSumKernel ε` satisfies `IsNonconvexScalarPenalty`. -/
theorem isNonconvexScalarPenalty_logSumKernel {ε : ℝ} (hε : 0 < ε) :
    IsNonconvexScalarPenalty (logSumKernel ε) := by
  have hpos_on : ∀ z ∈ Ici (0 : ℝ), 0 < 1 + z / ε := fun z hz ↦
    add_pos_of_pos_of_nonneg one_pos (div_nonneg hz hε.le)
  have hcont : ContinuousOn (logSumKernel ε) (Ici 0) :=
    ContinuousOn.log (continuousOn_const.add (continuousOn_id.div_const ε))
      fun z hz ↦ (hpos_on z hz).ne'
  refine ⟨hcont, fun a ha _ _ hab ↦ Real.log_le_log (hpos_on a ha) (by gcongr), ?_,
    by simp only [logSumKernel, zero_div, add_zero, Real.log_one],
    ContDiffOn.log (contDiffOn_const.add (contDiffOn_id.div_const ε))
      fun z (hz : 0 < z) ↦ (hpos_on z hz.le).ne',
    ⟨((1 / ε : ℝ) : EReal), EReal.coe_nonneg.mpr (by positivity), tendsto_deriv_logSumKernel hε⟩,
    ⟨∅, finite_empty, fun z hz ↦ (hasDerivAt_deriv_logSumKernel hε hz.1).differentiableAt, ?_, ?_⟩⟩
  · refine (StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hcont ?_).concaveOn
    rw [interior_Ici]; intro a (ha : 0 < a) b (hb : 0 < b) hab
    rw [deriv_logSumKernel hε ha, deriv_logSumKernel hε hb]
    exact inv_strictAnti₀ (by linarith) (by linarith)
  · intro a ha b hb hab
    have ha0 : 0 < a := ha.1; have hb0 : 0 < b := hb.1
    rw [secondDeriv_logSumKernel hε ha0, secondDeriv_logSumKernel hε hb0, neg_lt_neg_iff]
    exact inv_strictAnti₀ (pow_pos (by linarith) 2)
      (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
  · have htend_sq : Tendsto (fun z : ℝ ↦ (z + ε) ^ 2) atTop atTop :=
      (Filter.tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_add tendsto_const_nhds)
    have htend_inv : Tendsto (fun z : ℝ ↦ ((z + ε) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp htend_sq
    have htend0 : Tendsto (fun z : ℝ ↦ -((z + ε) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa only [neg_zero] using htend_inv.neg
    refine (htend0.mono_left inf_le_left).congr' (Filter.eventuallyEq_inf_principal_iff.mpr ?_)
    filter_upwards [Filter.eventually_gt_atTop 0] with z hz _
    exact (secondDeriv_logSumKernel hε hz).symm

/-- For $\varepsilon > 0$, `derivZeroLim (logSumKernel ε) = (1 / ε : ℝ)`. -/
theorem derivZeroLim_logSumKernel {ε : ℝ} (hε : 0 < ε) :
    derivZeroLim (logSumKernel ε) = ((1 / ε : ℝ) : EReal) :=
  derivZeroLim_eq_of_tendsto (tendsto_deriv_logSumKernel hε)

/-- Closed-form inflection point for log-sum ($\varepsilon > 0$, $\lambda > 0$):
$m(\lambda) = \max(\sqrt{\lambda} - \varepsilon, 0)$. -/
theorem inflectionPoint_logSumKernel {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    inflectionPoint (logSumKernel ε) lam = max (Real.sqrt lam - ε) 0 := by
  have hψ := isNonconvexScalarPenalty_logSumKernel hε
  rw [inflectionPoint_eq_sInf hlam]
  by_cases hgt : ε < Real.sqrt lam
  · rw [max_eq_left (by linarith)]
    have hm_pos : 0 < Real.sqrt lam - ε := by linarith
    refine le_antisymm (csInf_le (inflectionSet_bddBelow _ _)
      ⟨hm_pos, (hasDerivAt_deriv_logSumKernel hε hm_pos).differentiableAt, ?_⟩)
      (le_csInf (inflectionSet_nonempty hψ hlam) ?_)
    · rw [secondDeriv_logSumKernel hε hm_pos, sub_add_cancel, Real.sq_sqrt hlam.le, one_div]
    · rintro z ⟨hz_pos, _, hz_ge⟩
      rw [secondDeriv_logSumKernel hε hz_pos, neg_le_neg_iff, one_div,
        inv_le_inv₀ (pow_pos (by linarith) 2) hlam] at hz_ge
      have hsqrt_le : Real.sqrt lam ≤ z + ε := by
        simpa only [Real.sqrt_sq (show 0 ≤ z + ε by linarith)] using Real.sqrt_le_sqrt hz_ge
      linarith
  · push Not at hgt; rw [max_eq_right (by linarith)]
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (Real.sInf_nonneg fun _ hz ↦ hz.1.le)
    rw [zero_add]
    refine csInf_le (inflectionSet_bddBelow _ _)
      ⟨hδ, (hasDerivAt_deriv_logSumKernel hε hδ).differentiableAt, ?_⟩
    rw [secondDeriv_logSumKernel hε hδ, neg_le_neg_iff, one_div,
      inv_le_inv₀ (pow_pos (by linarith) 2) hlam]
    have hlam_le : lam ≤ ε ^ 2 := by
      simpa only [Real.sq_sqrt hlam.le] using pow_le_pow_left₀ (Real.sqrt_nonneg lam) hgt 2
    nlinarith

/-- Closed-form local threshold for log-sum ($\varepsilon > 0$, $\lambda > 0$):
$\tau(\lambda) = 2\sqrt{\lambda} - \varepsilon$ when $\lambda > \varepsilon^2$, and
$\tau(\lambda) = \lambda / \varepsilon$ when $\lambda \le \varepsilon^2$. -/
theorem localThreshold_logSumKernel {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    localThreshold (logSumKernel ε) lam =
      if ε ^ 2 < lam then 2 * Real.sqrt lam - ε else lam / ε := by
  have hm_eq := inflectionPoint_logSumKernel hε hlam
  by_cases hgt : ε ^ 2 < lam
  · have hsqrt_gt : ε < Real.sqrt lam := by
      simpa only [Real.sqrt_sq hε.le] using Real.sqrt_lt_sqrt (by positivity) hgt
    have hm_pos : 0 < inflectionPoint (logSumKernel ε) lam := by
      rw [hm_eq, max_eq_left (by linarith)]; linarith
    rw [ite_eq_left hgt, localThreshold_eq_of_pos hlam hm_pos, hm_eq, max_eq_left (by linarith),
      deriv_logSumKernel hε (by linarith), sub_add_cancel]
    have hsqrt_pos := Real.sqrt_pos.mpr hlam
    have hdiv : lam * (Real.sqrt lam)⁻¹ = Real.sqrt lam := by
      nth_rw 1 [← Real.sq_sqrt hlam.le]; field_simp [hsqrt_pos.ne']
    linarith
  · push Not at hgt
    have hsqrt_le : Real.sqrt lam ≤ ε := by
      simpa only [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt hgt
    have hm0 : inflectionPoint (logSumKernel ε) lam = 0 := by rw [hm_eq, max_eq_right (by linarith)]
    rw [ite_eq_right (not_lt.mpr hgt), localThreshold_eq_of_inflectionPoint_eq_zero hlam hm0,
      derivZeroLim_logSumKernel hε, EReal.toReal_coe]
    ring

/-- Closed-form positive local minimizer for log-sum ($\varepsilon > 0$, $\lambda > 0$,
$y \ge \tau(\lambda)$):
$\rho^+(y; \lambda) = \frac{1}{2}(y - \varepsilon) +
\sqrt{\frac{1}{4}(y + \varepsilon)^2 - \lambda}$. -/
theorem posLocalMin_logSumKernel {ε lam y : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hy : localThreshold (logSumKernel ε) lam ≤ y) :
    posLocalMin (logSumKernel ε) lam y =
      (1 / 2 : ℝ) * (y - ε) + Real.sqrt ((1 / 4 : ℝ) * (y + ε) ^ 2 - lam) := by
  have hψ := isNonconvexScalarPenalty_logSumKernel hε
  have htau_ge : 2 * Real.sqrt lam - ε ≤ localThreshold (logSumKernel ε) lam := by
    rw [localThreshold_logSumKernel hε hlam]; split_ifs
    · exact le_rfl
    · rw [le_div_iff₀ hε]; nlinarith [sq_nonneg (Real.sqrt lam - ε), Real.sq_sqrt hlam.le]
  have hy_add : 2 * Real.sqrt lam ≤ y + ε := by linarith
  have hdisc_nn : 0 ≤ (1 / 4 : ℝ) * (y + ε) ^ 2 - lam := by
    have h1 := pow_le_pow_left₀ (by positivity) hy_add 2
    have h2 : (2 * Real.sqrt lam) ^ 2 = 4 * lam := by
      calc (2 * Real.sqrt lam) ^ 2 = 4 * Real.sqrt lam ^ 2 := by ring
        _ = 4 * lam := by rw [Real.sq_sqrt hlam.le]
    linarith
  let s := Real.sqrt ((1 / 4 : ℝ) * (y + ε) ^ 2 - lam)
  let r := (1 / 2 : ℝ) * (y - ε) + s
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (1 / 4 : ℝ) * (y + ε) ^ 2 - lam := Real.sq_sqrt hdisc_nn
  rcases hy.eq_or_lt with rfl | hy_gt
  · rw [posLocalMin_at_localThreshold hlam, inflectionPoint_logSumKernel hε hlam,
      localThreshold_logSumKernel hε hlam]
    by_cases hgt : ε ^ 2 < lam
    · have hsqrt_gt : ε < Real.sqrt lam := by
        simpa only [Real.sqrt_sq hε.le] using Real.sqrt_lt_sqrt (by positivity) hgt
      rw [max_eq_left (by linarith), ite_eq_left hgt,
        show (1 / 4 : ℝ) * (2 * Real.sqrt lam - ε + ε) ^ 2 - lam = 0 by
          nlinarith [Real.sq_sqrt hlam.le], Real.sqrt_zero, add_zero]; ring
    · have hsqrt_le : Real.sqrt lam ≤ ε := by
        simpa only [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt (not_lt.mp hgt)
      rw [max_eq_right (by linarith), ite_eq_right hgt,
        show (1 / 4 : ℝ) * (lam / ε + ε) ^ 2 - lam = ((ε - lam / ε) / 2) ^ 2 by
          field_simp [hε.ne']; ring,
        Real.sqrt_sq (by
          have : lam / ε ≤ ε := by rw [div_le_iff₀ hε]; nlinarith [not_lt.mp hgt]
          linarith)]; ring
  · have hr_add_eq : r + ε = (1 / 2 : ℝ) * (y + ε) + s := by change _ + s + ε = _; ring
    have hr_add_pos : 0 < r + ε := by linarith [Real.sqrt_pos.mpr hlam]
    have hprod : r * (r + ε) = y * (r + ε) - lam := by
      calc r * (r + ε)
          = ((1 / 2 : ℝ) * (y - ε) + s) * ((1 / 2 : ℝ) * (y + ε) + s) := by rw [hr_add_eq]
        _ = y * ((1 / 2 : ℝ) * (y + ε) + s) - lam := by linear_combination hs_sq
        _ = y * (r + ε) - lam := by rw [← hr_add_eq]
    have hr_pos : 0 < r := by
      change 0 < (1 / 2 : ℝ) * (y - ε) + s
      by_cases hye : ε < y
      · linarith
      · push Not at hye
        have hle_sq : lam ≤ ε ^ 2 := by
          by_contra hlt_sq; push Not at hlt_sq
          have hsqrt_gt : ε < Real.sqrt lam := by
            simpa only [Real.sqrt_sq hε.le] using Real.sqrt_lt_sqrt (by positivity) hlt_sq
          have htau_eq : localThreshold (logSumKernel ε) lam = 2 * Real.sqrt lam - ε := by
            rw [localThreshold_logSumKernel hε hlam, ite_eq_left hlt_sq]
          linarith
        have htau_lam : localThreshold (logSumKernel ε) lam = lam / ε := by
          rw [localThreshold_logSumKernel hε hlam, ite_eq_right (not_lt.mpr hle_sq)]
        have hlam_lt : lam < y * ε := (div_lt_iff₀ hε).mp (htau_lam ▸ hy_gt)
        have hsq_lt : ((1 / 2 : ℝ) * (ε - y)) ^ 2 < s ^ 2 := by rw [hs_sq]; linarith
        nlinarith
    have hr_ge_m : inflectionPoint (logSumKernel ε) lam ≤ r := by
      rw [inflectionPoint_logSumKernel hε hlam]; exact max_le (by linarith [hr_add_eq]) hr_pos.le
    refine (eq_posLocalMin_of_scalarProxDeriv_eq_zero hψ hlam hr_ge_m hr_pos ?_).symm
    rw [scalarProxDeriv_eq, deriv_logSumKernel hε hr_pos]; field_simp [hr_add_pos.ne']; linarith

/-- Global threshold bounds for log-sum ($\varepsilon > 0$, $\lambda > 0$):
$\tau(\lambda) \le T(\lambda) \le \lambda / \varepsilon$. -/
theorem globalThreshold_le_div_logSumKernel {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    localThreshold (logSumKernel ε) lam ≤ globalThreshold (logSumKernel ε) lam ∧
      globalThreshold (logSumKernel ε) lam ≤ lam / ε := by
  have hψ := isNonconvexScalarPenalty_logSumKernel hε
  refine ⟨localThreshold_le_globalThreshold hψ hlam, ?_⟩
  have hle := globalThreshold_le_mul_derivZeroLim hψ hlam
  rw [derivZeroLim_logSumKernel hε, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hle
  simpa only [mul_one_div] using hle

end Papers.arxiv_2506_15315
