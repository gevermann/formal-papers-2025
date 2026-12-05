module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxiang Wang, "Existence, uniqueness, and
   approximability of solutions to the classical Melan equation in suspension bridges",
   arXiv:2512.24915, https://arxiv.org/abs/2512.24915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24915.ContractionStability
public import Papers.arxiv_2512_24915.ExtremalSolutions
public import Papers.arxiv_2512_24915.SinusoidalUpperSol

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact

/-!
# Sinusoidal Monotone Iteration, Strict Positivity, Uniqueness, and Benchmark Convergence

This module establishes under standard Lean axioms the coincidence of the minimal and maximal
extremal solutions `melanMinSol` and `melanMaxSol` under the contraction threshold, strict interior
positivity and concavity of solutions in `[0, β]` for nontrivial nonnegative loads, the main
sinusoidal existence, monotone approximation, and uniqueness theorems on
`[0, λ sin(π x / L)]`, and the dynamical convergence and iterate analysis for the uniform-load
benchmark on `[0, 2]` in `arXiv:2512.24915v1`.

## Main declarations

* `Papers.arxiv_2512_24915.melanMinSol_eqOn_melanMaxSol_of_le`,
  `Papers.arxiv_2512_24915.theorem_4_2_extremal_eq`: coincidence of `melanMinSol` and
  `melanMaxSol` (and their second derivatives) on `[0, L]` and uniform `C²` convergence of
  arbitrary-initial-value iterates `{y_n}` to `melanMinSol`.
* `Papers.arxiv_2512_24915.not_isMelanNormalizedSol_zero`,
  `Papers.arxiv_2512_24915.strict_pos_of_isMelanNormalizedSol_inOrderSector_zero`: non-solution
  property of `0` and strict interior positivity `0 < w(x)` and concavity `w''(x) < 0` on `(0, L)`
  for every solution `w ∈ [0, β]` when `0 ≤ p` a.e. and `¬ (p =ᵐ 0)`.
* `Papers.arxiv_2512_24915.theorem_5_1_sinusoidal_monotone_iteration`,
  `Papers.arxiv_2512_24915.remark_5_1_strict_positivity`,
  `Papers.arxiv_2512_24915.sinusoidal_uniqueness_nonneg`,
  `Papers.arxiv_2512_24915.theorem_5_2_sinusoidal_uniqueness`: sinusoidal lower/upper solutions,
  extremal monotone convergence, strict interior positivity, and global sector uniqueness.
* `Papers.arxiv_2512_24915.example51LowerSeq`, `Papers.arxiv_2512_24915.example51UpperSeq`,
  `Papers.arxiv_2512_24915.example_5_1_monotone_convergence`,
  `Papers.arxiv_2512_24915.example_5_1_first_second_iterates`: unique positive solution,
  contraction error bounds, closed-form first iterates, midpoint maximum, and monotone bracketing
  `0 < α₁ ≤ α₂ ≤ w ≤ β₂ ≤ β₁` on `(0, 2)` for the Section 5 benchmark.

## Source correspondence

* Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan
  equation in suspension bridges*, `arXiv:2512.24915v1`, Section 4 (Theorem 4.2 extremal equality,
  lines 955–1025) and Section 5: Theorem 5.1, Remark 5.1, Theorem 5.2, and Example 5.1, equations
  `(5.1)`–`(5.11)` (lines 1082–1266).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_24915

/-! ### Coincidence of Extremal Solutions under Sector Contraction -/

section ExtremalCoincidence

/-- Under the non-strict contraction parameter bound, the minimal solution `melanMinSol` and
maximal solution `melanMaxSol` coincide on `[0, L]` together with their second derivatives, and
every strong solution in `[α, β]` agrees with `melanMinSol` on `[0, L]`. -/
theorem melanMinSol_eqOn_melanMaxSol_of_le {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x)
    (hα_np : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 α (Icc 0 L) x ≤ 0)
    (huniq : L ^ 3 * N / 4 + M - 4 / L ^ 2 ≤
      a + b * (∫ x in 0..L, α x) + L ^ 3 / 4 * c) :
    EqOn (melanMinSol a b c M N L p α) (melanMaxSol a b c M N L p β) (Icc 0 L) ∧
      EqOn (iteratedDerivWithin 2 (melanMinSol a b c M N L p α) (Icc 0 L))
        (iteratedDerivWithin 2 (melanMaxSol a b c M N L p β) (Icc 0 L)) (Icc 0 L) ∧
      (∀ v, IsMelanNormalizedSol a b c L p v → InOrderSector L α β v →
        EqOn v (melanMinSol a b c M N L p α) (Icc 0 L)) := by
  have hα_c2 := (inDomainDK_iff.mp (isLowerSol_iff.mp hα).1).1.contDiffOn_two
  have hβ_c2 := (inDomainDK_iff.mp (isUpperSol_iff.mp hβ).1).1.contDiffOn_two
  have hρ_lt := melanContractionRho_lt_one_of_le hb hL hM hα_c2 hβ_c2 hM_bd hN_bd hord hα_np huniq
  obtain ⟨hmin_sol, hmin_sec, -, -, -⟩ :=
    melanMinSol_properties hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hord
  obtain ⟨hmax_sol, hmax_sec, -, -, -⟩ :=
    melanMaxSol_properties hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hord
  have heq := eqOn_of_isMelanNormalizedSol_inOrderSector hb hL hM hN0.le hN_sigma hp hα hβ
    hM_bd hN_bd hρ_lt hmin_sol hmin_sec hmax_sol hmax_sec
  exact ⟨heq, fun x hx ↦ iteratedDerivWithin_congr heq hx, fun v hv_sol hv_sec ↦
    eqOn_of_isMelanNormalizedSol_inOrderSector hb hL hM hN0.le hN_sigma hp hα hβ
      hM_bd hN_bd hρ_lt hv_sol hv_sec hmin_sol hmin_sec⟩

/-- Under the hypotheses of Theorem 4.2, the minimal and maximal extremal solutions
`melanMinSol` and `melanMaxSol` coincide on `[0, L]` as the unique strong solution in `[α, β]`,
and for every `y₀ ∈ [α, β]` both `{y_n}` and `{y_n''}` converge uniformly on `[0, L]` to
`melanMinSol` and `(melanMinSol)''`. -/
theorem theorem_4_2_extremal_eq {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hord : ∀ x ∈ Icc 0 L, 0 ≤ α x ∧ α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x ∧
      iteratedDerivWithin 2 α (Icc 0 L) x ≤ 0)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (huniq : L ^ 3 * N / 4 + M - 4 / L ^ 2 <
      a + b * (∫ x in 0..L, α x) + L ^ 3 / 4 * c) :
    let yStar := melanMinSol a b c M N L p α
    IsMelanNormalizedSol a b c L p yStar ∧
      InOrderSector L α β yStar ∧
      EqOn yStar (melanMaxSol a b c M N L p β) (Icc 0 L) ∧
      (∀ v, IsMelanNormalizedSol a b c L p v → InOrderSector L α β v → EqOn v yStar (Icc 0 L)) ∧
      TendstoUniformlyOn (melanLowerSeq a b c M N L p α) yStar atTop (Icc 0 L) ∧
      TendstoUniformlyOn (melanUpperSeq a b c M N L p β) yStar atTop (Icc 0 L) ∧
      (∀ y₀, InOrderSector L α β y₀ →
        TendstoUniformlyOn (melanIterSeq a b c M N L p y₀) yStar atTop (Icc 0 L) ∧
          TendstoUniformlyOn
            (fun n ↦ iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L))
            (iteratedDerivWithin 2 yStar (Icc 0 L)) atTop (Icc 0 L)) := by
  intro yStar
  have hord' : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x :=
    fun x hx ↦ ⟨(hord x hx).2.1, (hord x hx).2.2.1⟩
  have hα_np : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 α (Icc 0 L) x ≤ 0 :=
    fun x hx ↦ (hord x hx).2.2.2
  obtain ⟨hmin_sol, hmin_sec, -, hmin_u, hmin_v⟩ :=
    melanMinSol_properties hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hord'
  obtain ⟨-, -, -, hmax_u, hmax_v⟩ :=
    melanMaxSol_properties hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hord'
  obtain ⟨heq_mm, heq_d2, huniq_min⟩ := melanMinSol_eqOn_melanMaxSol_of_le hb hL hM hN0 hN_sigma
    hp hα hβ hM_bd hN_bd hord' hα_np huniq.le
  obtain ⟨w, hw_sol, hw_sec, -, -, -, hw_any⟩ :=
    unique_monotone_iteration_of_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hord' hα_np huniq.le
  have hw_eq : EqOn w yStar (Icc 0 L) := huniq_min w hw_sol hw_sec
  refine ⟨hmin_sol, hmin_sec, heq_mm, huniq_min, hmin_u, hmax_u.congr_right heq_mm.symm,
    fun y₀ hy₀ ↦ ?_⟩
  obtain ⟨hsand, -, -, hy_conv⟩ := hw_any y₀ hy₀
  refine ⟨hy_conv.congr_right hw_eq, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  have hmax_v' : TendstoUniformlyOn
      (fun n ↦ iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L))
      (iteratedDerivWithin 2 yStar (Icc 0 L)) atTop (Icc 0 L) :=
    hmax_v.congr_right heq_d2.symm
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hmin_v ε hε,
    Metric.tendstoUniformlyOn_iff.mp hmax_v' ε hε] with n hn_lo hn_hi x hx
  have hbnd := hsand n x hx
  have hlo := abs_lt.mp (by simpa only [Real.dist_eq] using hn_lo x hx)
  have hhi := abs_lt.mp (by simpa only [Real.dist_eq] using hn_hi x hx)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [hbnd.2.2.2, hlo.1], by linarith [hbnd.2.2.1, hhi.2]⟩

end ExtremalCoincidence

/-! ### Strict Interior Positivity on `[0, β]` for Nontrivial Nonnegative Loads -/

section StrictPositivityInSector

/-- Whenever `p` is not almost everywhere zero on `(0, L)`, the zero function `0` is not a strong
solution of the normalized Melan boundary value problem. -/
theorem not_isMelanNormalizedSol_zero {a b c L : ℝ} {p : ℝ → ℝ}
    (hp_ne : ¬ (p =ᵐ[volume.restrict (Ioo 0 L)] 0)) :
    ¬ IsMelanNormalizedSol a b c L p 0 := by
  intro h0
  refine hp_ne ?_
  filter_upwards [(isMelanNormalizedSol_iff.mp h0).2] with x hx
  have hd4 : iteratedDerivWithin 4 (0 : ℝ → ℝ) (Icc 0 L) x = 0 := by simp
  have hd2 : iteratedDerivWithin 2 (0 : ℝ → ℝ) (Icc 0 L) x = 0 := by simp
  have hint : (∫ t in 0..L, (0 : ℝ → ℝ) t) = 0 := intervalIntegral.integral_zero
  rw [hd4, hd2, hint] at hx
  simpa using hx.symm

/-- For any nonnegative concave upper profile `β ∈ C²[0, L]` (`0 ≤ β`, `β'' ≤ 0` on `[0, L]`) and
any nonnegative load `p ∈ L¹[0, L]` that is not almost everywhere zero on `(0, L)`, every strong
solution `w` of the normalized Melan problem in `InOrderSector L 0 β` satisfies `0 < w(x)` and
`w''(x) < 0` at every interior point `x ∈ (0, L)`. -/
theorem strict_pos_of_isMelanNormalizedSol_inOrderSector_zero {a b c M N L : ℝ}
    (hb : 0 ≤ b) (hL : 0 < L) (hM : 0 < M) (hN0 : 0 ≤ N)
    (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p β w : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hp_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ p x)
    (hp_ne : ¬ (p =ᵐ[volume.restrict (Ioo 0 L)] 0))
    (hβ_c2 : ContDiffOn ℝ 2 β (Icc 0 L))
    (hβ_ord : ∀ x ∈ Icc 0 L, 0 ≤ β x ∧ iteratedDerivWithin 2 β (Icc 0 L) x ≤ 0)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hw_sol : IsMelanNormalizedSol a b c L p w)
    (hw_sec : InOrderSector L 0 β w) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    0 < w x ∧ iteratedDerivWithin 2 w (Icc 0 L) x < 0 := by
  obtain ⟨hw_c2, hw_ord⟩ := inOrderSector_iff.mp hw_sec
  have hfix : EqOn w (lessStiffAnalyticSol M N L (melanShiftedF a b c M N L p w)) (Icc 0 L) :=
    fun z hz ↦
      (((isMelanNormalizedSol_iff_fixedPt_melanIterOp hM hN0 hL hp).mp hw_sol).2 hz).symm.trans
        (melanIterOp_apply a b c M N L p w z)
  have hw_ii : IntervalIntegrable w volume 0 L :=
    hw_c2.continuousOn.intervalIntegrable_of_Icc hL.le
  have hβ_ii : IntervalIntegrable β volume 0 L :=
    hβ_c2.continuousOn.intervalIntegrable_of_Icc hL.le
  have hIw_nn : 0 ≤ ∫ t in 0..L, w t :=
    intervalIntegral.integral_nonneg hL.le fun t ht ↦ (hw_ord t ht).1
  have hIw_le : (∫ t in 0..L, w t) ≤ ∫ t in 0..L, β t :=
    intervalIntegral.integral_mono_on hL.le hw_ii hβ_ii fun t ht ↦ (hw_ord t ht).2.1
  have hM_sub : a + b * (∫ t in 0..L, w t) - M ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left hIw_le hb]
  have hsInf_np : sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ 0 := by
    have hd2β_cont := hβ_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
    have hbdd : BddBelow (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) :=
      (isCompact_Icc.image_of_continuousOn hd2β_cont).bddBelow
    have h0_mem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
    exact (csInf_le hbdd ⟨0, h0_mem, rfl⟩).trans (hβ_ord 0 h0_mem).2
  have hNc_nn : 0 ≤ N - c := by
    have hbs : b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hb hsInf_np
    linarith
  have hp_le_F : ∀ s ∈ Icc 0 L, p s ≤ melanShiftedF a b c M N L p w s := fun s hs ↦ by
    have hd2w_np : iteratedDerivWithin 2 w (Icc 0 L) s ≤ 0 := by
      have h0 := (hw_ord s hs).2.2.2
      simpa using h0
    have h1 : 0 ≤ (a + b * (∫ t in 0..L, w t) - M) * iteratedDerivWithin 2 w (Icc 0 L) s :=
      mul_nonneg_of_nonpos_of_nonpos hM_sub hd2w_np
    have h2 : 0 ≤ (N - c) * ∫ t in 0..L, w t := mul_nonneg hNc_nn hIw_nn
    rw [melanShiftedF_apply, melanRhsF_apply]
    linarith
  have hF_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 L), 0 ≤ melanShiftedF a b c M N L p w s := by
    filter_upwards [hp_nn, ae_restrict_mem measurableSet_Ioo] with s hs_nn hs_mem
    exact hs_nn.trans (hp_le_F s (Ioo_subset_Icc_self hs_mem))
  have hF_ne : ¬ (melanShiftedF a b c M N L p w =ᵐ[volume.restrict (Ioo 0 L)] 0) := by
    intro hF0
    refine hp_ne ?_
    filter_upwards [hp_nn, hF0, ae_restrict_mem measurableSet_Ioo] with s hs_nn hs_zero hs_mem
    have hle := hp_le_F s (Ioo_subset_Icc_self hs_mem)
    simp only [Pi.zero_apply] at hs_zero ⊢
    linarith
  have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hx
  rw [hfix hxIcc, iteratedDerivWithin_congr hfix hxIcc]
  exact lessStiffAnalyticSol_strict_pos_of_nonneg hM hL hN0 hN_sigma
    (integrableOn_melanShiftedF hL hp hw_c2) hF_nn hF_ne hx

end StrictPositivityInSector

/-! ### Sinusoidal Monotone Iteration, Strict Positivity, and Uniqueness -/

section SinusoidalTheorems

/-- **Sinusoidal monotone iterative existence and extremal convergence**: for positive constants
`a, b, c, L, lam` and a nonnegative load `p ∈ L¹[0, L]` bounded a.e. by the sinusoidal majorant
and satisfying the hyperbolic maximum-principle bound, `0` is a lower solution,
`sinUpperSol lam L` is an upper solution, and `{α_n}`, `{β_n}` converge uniformly in `C²[0, L]`
to the minimal and maximal solutions in `[0, λ sin(π x / L)]`. -/
theorem theorem_5_1_sinusoidal_monotone_iteration {a b c lam L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) (hlam : 0 < lam)
    {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hp_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ p x)
    (hp_ub : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      p x ≤ (lam * (Real.pi ^ 4 / L ^ 4) + a * lam * (Real.pi ^ 2 / L ^ 2) +
          2 * b * lam ^ 2 * (Real.pi / L)) * Real.sin (Real.pi / L * x) +
        2 * lam * c * (L / Real.pi))
    (hsigma : c + b * lam * (Real.pi ^ 2 / L ^ 2) ≤
      4 * (a + 2 * b * lam * (L / Real.pi)) / L ^ 3 *
        melanSigma (√(a + 2 * b * lam * (L / Real.pi)) * L)) :
    let M := a + 2 * b * lam * (L / Real.pi)
    let N := c + b * lam * (Real.pi ^ 2 / L ^ 2)
    let β := sinUpperSol lam L
    IsLowerSol a b c L p 0 ∧
      IsUpperSol a b c L p β ∧
      M = a + b * (∫ x in 0..L, β x) ∧
      N = c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ∧
      IsMelanNormalizedSol a b c L p (melanMinSol a b c M N L p 0) ∧
      InOrderSector L 0 β (melanMinSol a b c M N L p 0) ∧
      IsMelanNormalizedSol a b c L p (melanMaxSol a b c M N L p β) ∧
      InOrderSector L 0 β (melanMaxSol a b c M N L p β) ∧
      (∀ {m n}, m ≤ n → ∀ x ∈ Icc 0 L,
        melanLowerSeq a b c M N L p 0 m x ≤ melanLowerSeq a b c M N L p 0 n x ∧
        iteratedDerivWithin 2 (melanLowerSeq a b c M N L p 0 n) (Icc 0 L) x ≤
          iteratedDerivWithin 2 (melanLowerSeq a b c M N L p 0 m) (Icc 0 L) x) ∧
      (∀ {m n}, m ≤ n → ∀ x ∈ Icc 0 L,
        melanUpperSeq a b c M N L p β n x ≤ melanUpperSeq a b c M N L p β m x ∧
        iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β m) (Icc 0 L) x ≤
          iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x) ∧
      (∀ n, ∀ x ∈ Icc 0 L,
        melanLowerSeq a b c M N L p 0 n x ≤ melanUpperSeq a b c M N L p β n x ∧
        iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x ≤
          iteratedDerivWithin 2 (melanLowerSeq a b c M N L p 0 n) (Icc 0 L) x) ∧
      TendstoUniformlyOn (melanLowerSeq a b c M N L p 0)
        (melanMinSol a b c M N L p 0) atTop (Icc 0 L) ∧
      TendstoUniformlyOn
        (fun n ↦ iteratedDerivWithin 2 (melanLowerSeq a b c M N L p 0 n) (Icc 0 L))
        (iteratedDerivWithin 2 (melanMinSol a b c M N L p 0) (Icc 0 L)) atTop (Icc 0 L) ∧
      TendstoUniformlyOn (melanUpperSeq a b c M N L p β)
        (melanMaxSol a b c M N L p β) atTop (Icc 0 L) ∧
      TendstoUniformlyOn
        (fun n ↦ iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L))
        (iteratedDerivWithin 2 (melanMaxSol a b c M N L p β) (Icc 0 L)) atTop (Icc 0 L) ∧
      (∀ y, IsMelanNormalizedSol a b c L p y → InOrderSector L 0 β y → ∀ x ∈ Icc 0 L,
        melanMinSol a b c M N L p 0 x ≤ y x ∧
        y x ≤ melanMaxSol a b c M N L p β x ∧
        iteratedDerivWithin 2 (melanMaxSol a b c M N L p β) (Icc 0 L) x ≤
          iteratedDerivWithin 2 y (Icc 0 L) x ∧
        iteratedDerivWithin 2 y (Icc 0 L) x ≤
          iteratedDerivWithin 2 (melanMinSol a b c M N L p 0) (Icc 0 L) x) := by
  intro M N β
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  have hα : IsLowerSol a b c L p 0 := isLowerSol_zero hp_nn
  have hβ : IsUpperSol a b c L p β := isUpperSol_sinUpperSol hL hp_ub
  have hM_eq : M = a + b * (∫ x in 0..L, β x) := (sinusoidal_paramM_eq hL a b lam).symm
  have hN_eq : N = c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) :=
    (sinusoidal_paramN_eq hlam.le hL b c).symm
  exact ⟨hα, hβ, hM_eq, hN_eq,
    theorem_4_1_monotone_iteration hb.le hL hM_pos hN_pos hsigma hp hα hβ hM_eq.ge hN_eq.ge
      (sinUpperSol_order_zero hlam.le hL)⟩

/-- **Strict positivity of extremal solutions for nontrivial nonnegative loads**: under the
hypotheses of `theorem_5_1_sinusoidal_monotone_iteration`, if `p` is not almost everywhere zero on
`(0, L)`, then `0` is not a solution and both `melanMinSol` and `melanMaxSol` (and every solution
in `[0, λ sin(π x / L)]`) are strictly positive and strictly concave on `(0, L)`. -/
theorem remark_5_1_strict_positivity {a b c lam L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) (hlam : 0 < lam)
    {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hp_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ p x)
    (hp_ne : ¬ (p =ᵐ[volume.restrict (Ioo 0 L)] 0))
    (hp_ub : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      p x ≤ (lam * (Real.pi ^ 4 / L ^ 4) + a * lam * (Real.pi ^ 2 / L ^ 2) +
          2 * b * lam ^ 2 * (Real.pi / L)) * Real.sin (Real.pi / L * x) +
        2 * lam * c * (L / Real.pi))
    (hsigma : c + b * lam * (Real.pi ^ 2 / L ^ 2) ≤
      4 * (a + 2 * b * lam * (L / Real.pi)) / L ^ 3 *
        melanSigma (√(a + 2 * b * lam * (L / Real.pi)) * L)) :
    let M := a + 2 * b * lam * (L / Real.pi)
    let N := c + b * lam * (Real.pi ^ 2 / L ^ 2)
    let β := sinUpperSol lam L
    ¬ IsMelanNormalizedSol a b c L p 0 ∧
      (∀ w, IsMelanNormalizedSol a b c L p w → InOrderSector L 0 β w → ∀ x ∈ Ioo 0 L,
        0 < w x ∧ iteratedDerivWithin 2 w (Icc 0 L) x < 0) ∧
      (∀ x ∈ Ioo 0 L,
        0 < melanMinSol a b c M N L p 0 x ∧
          iteratedDerivWithin 2 (melanMinSol a b c M N L p 0) (Icc 0 L) x < 0) ∧
      (∀ x ∈ Ioo 0 L,
        0 < melanMaxSol a b c M N L p β x ∧
          iteratedDerivWithin 2 (melanMaxSol a b c M N L p β) (Icc 0 L) x < 0) := by
  intro M N β
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  have h51 := theorem_5_1_sinusoidal_monotone_iteration ha hb hc hL hlam hp hp_nn hp_ub hsigma
  dsimp only at h51
  obtain ⟨-, -, hM_eq, hN_eq, hmin_sol, hmin_sec, hmax_sol, hmax_sec, -⟩ := h51
  have hall : ∀ w, IsMelanNormalizedSol a b c L p w → InOrderSector L 0 β w → ∀ x ∈ Ioo 0 L,
      0 < w x ∧ iteratedDerivWithin 2 w (Icc 0 L) x < 0 := fun w hw_sol hw_sec _x hx ↦
    strict_pos_of_isMelanNormalizedSol_inOrderSector_zero hb.le hL hM_pos hN_pos.le hsigma hp
      hp_nn hp_ne (contDiff_sinUpperSol lam L).contDiffOn
      (fun z hz ↦ ⟨sinUpperSol_nonneg hlam.le hL hz, deriv2_sinUpperSol_nonpos hlam.le hL hz⟩)
      hM_eq.ge hN_eq.ge hw_sol hw_sec hx
  exact ⟨not_isMelanNormalizedSol_zero hp_ne, hall,
    hall _ hmin_sol hmin_sec, hall _ hmax_sol hmax_sec⟩

/-- **Sinusoidal uniqueness and uniform iterative convergence for general nonnegative loads**:
under `λ (L³ / 4) (2 b / π + b π² / 4) ≤ 1`, the strong solution in `[0, λ sin(π x / L)]` is
unique on `[0, L]`, `melanMinSol` and `melanMaxSol` coincide on `[0, L]`, and `{α_n}`, `{β_n}`,
and `{u_n}` for every `u₀ ∈ [0, λ sin(π x / L)]` converge uniformly to it with geometric bounds. -/
theorem sinusoidal_uniqueness_nonneg {a b c lam L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) (hlam : 0 < lam)
    {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hp_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ p x)
    (hp_ub : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      p x ≤ (lam * (Real.pi ^ 4 / L ^ 4) + a * lam * (Real.pi ^ 2 / L ^ 2) +
          2 * b * lam ^ 2 * (Real.pi / L)) * Real.sin (Real.pi / L * x) +
        2 * lam * c * (L / Real.pi))
    (hsigma : c + b * lam * (Real.pi ^ 2 / L ^ 2) ≤
      4 * (a + 2 * b * lam * (L / Real.pi)) / L ^ 3 *
        melanSigma (√(a + 2 * b * lam * (L / Real.pi)) * L))
    (huniq : lam * (L ^ 3 / 4) * (2 * b / Real.pi + b * Real.pi ^ 2 / 4) ≤ 1) :
    let M := a + 2 * b * lam * (L / Real.pi)
    let N := c + b * lam * (Real.pi ^ 2 / L ^ 2)
    let β := sinUpperSol lam L
    let w := melanMinSol a b c M N L p 0
    IsMelanNormalizedSol a b c L p w ∧
      InOrderSector L 0 β w ∧
      EqOn w (melanMaxSol a b c M N L p β) (Icc 0 L) ∧
      (∀ v, IsMelanNormalizedSol a b c L p v → InOrderSector L 0 β v → EqOn v w (Icc 0 L)) ∧
      melanContractionRho a b c M N L 0 < 1 ∧
      TendstoUniformlyOn (melanLowerSeq a b c M N L p 0) w atTop (Icc 0 L) ∧
      TendstoUniformlyOn (melanUpperSeq a b c M N L p β) w atTop (Icc 0 L) ∧
      (∀ u₀, InOrderSector L 0 β u₀ →
        (∀ n, supNormIcc L (fun x ↦ melanIterSeq a b c M N L p u₀ n x - w x) ≤
          (L ^ 2 / 4) * melanContractionRho a b c M N L 0 ^ n * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 u₀ (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x)) ∧
        TendstoUniformlyOn (melanIterSeq a b c M N L p u₀) w atTop (Icc 0 L)) := by
  intro M N β w
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  have hα : IsLowerSol a b c L p 0 := isLowerSol_zero hp_nn
  have hβ : IsUpperSol a b c L p β := isUpperSol_sinUpperSol hL hp_ub
  have hM_eq : M = a + b * (∫ x in 0..L, β x) := (sinusoidal_paramM_eq hL a b lam).symm
  have hN_eq : N = c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) :=
    (sinusoidal_paramN_eq hlam.le hL b c).symm
  have hord : ∀ x ∈ Icc 0 L, (0 : ℝ → ℝ) x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 (0 : ℝ → ℝ) (Icc 0 L) x :=
    fun x hx ↦ ⟨(sinUpperSol_order_zero hlam.le hL x hx).2.1,
      (sinUpperSol_order_zero hlam.le hL x hx).2.2.1⟩
  have hα_np : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 (0 : ℝ → ℝ) (Icc 0 L) x ≤ 0 :=
    fun x hx ↦ (sinUpperSol_order_zero hlam.le hL x hx).2.2.2
  have huniq' : L ^ 3 * N / 4 + M - 4 / L ^ 2 ≤
      a + b * (∫ x in 0..L, (0 : ℝ → ℝ) x) + L ^ 3 / 4 * c :=
    (sinusoidal_uniqueness_cond_iff hL rfl rfl).mp huniq
  have hρ_lt : melanContractionRho a b c M N L 0 < 1 :=
    melanContractionRho_lt_one_of_le hb.le hL hM_pos contDiffOn_const
      (contDiff_sinUpperSol lam L).contDiffOn hM_eq.ge hN_eq.ge hord hα_np huniq'
  obtain ⟨hmin_sol, hmin_sec, -, hmin_u, -⟩ :=
    melanMinSol_properties hb.le hL hM_pos hN_pos hsigma hp hα hβ hM_eq.ge hN_eq.ge hord
  obtain ⟨-, -, -, hmax_u, -⟩ :=
    melanMaxSol_properties hb.le hL hM_pos hN_pos hsigma hp hα hβ hM_eq.ge hN_eq.ge hord
  obtain ⟨heq_mm, -, huniq_min⟩ := melanMinSol_eqOn_melanMaxSol_of_le hb.le hL hM_pos hN_pos
    hsigma hp hα hβ hM_eq.ge hN_eq.ge hord hα_np huniq'
  obtain ⟨w₀, hw₀_sol, hw₀_sec, -, -, -, hw₀_any⟩ :=
    unique_monotone_iteration_of_le hb.le hL hM_pos hN_pos hsigma hp hα hβ hM_eq.ge hN_eq.ge
      hord hα_np huniq'
  have hw₀_eq : EqOn w₀ w (Icc 0 L) := huniq_min w₀ hw₀_sol hw₀_sec
  refine ⟨hmin_sol, hmin_sec, heq_mm, huniq_min, hρ_lt, hmin_u, hmax_u.congr_right heq_mm.symm,
    fun u₀ hu₀ ↦ ?_⟩
  obtain ⟨-, -, hub, hconv⟩ := hw₀_any u₀ hu₀
  refine ⟨fun n ↦ ?_, hconv.congr_right hw₀_eq⟩
  have hcongr_u : EqOn (fun x ↦ melanIterSeq a b c M N L p u₀ n x - w x)
      (fun x ↦ melanIterSeq a b c M N L p u₀ n x - w₀ x) (Icc 0 L) :=
    fun x hx ↦ by dsimp only; rw [hw₀_eq hx]
  have hcongr_d2 : EqOn (fun x ↦
      iteratedDerivWithin 2 u₀ (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x)
      (fun x ↦ iteratedDerivWithin 2 u₀ (Icc 0 L) x - iteratedDerivWithin 2 w₀ (Icc 0 L) x)
      (Icc 0 L) :=
    fun x hx ↦ by dsimp only; rw [iteratedDerivWithin_congr hw₀_eq hx]
  rw [supNormIcc_congr hcongr_u, supNormIcc_congr hcongr_d2]
  exact hub n

/-- **Sinusoidal uniqueness of the positive solution**: under the hypotheses of Theorem 5.1, if
`p` is not almost everywhere zero on `(0, L)` and `λ (L³ / 4) (2 b / π + b π² / 4) ≤ 1`, then
the positive strong solution in `[0, λ sin(π x / L)]` is unique on `[0, L]`, strictly positive and
strictly concave on `(0, L)`, and `{α_n}`, `{β_n}`, and `{u_n}` for every
`u₀ ∈ [0, λ sin(π x / L)]` converge uniformly on `[0, L]` to it. -/
theorem theorem_5_2_sinusoidal_uniqueness {a b c lam L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) (hlam : 0 < lam)
    {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hp_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ p x)
    (hp_ne : ¬ (p =ᵐ[volume.restrict (Ioo 0 L)] 0))
    (hp_ub : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      p x ≤ (lam * (Real.pi ^ 4 / L ^ 4) + a * lam * (Real.pi ^ 2 / L ^ 2) +
          2 * b * lam ^ 2 * (Real.pi / L)) * Real.sin (Real.pi / L * x) +
        2 * lam * c * (L / Real.pi))
    (hsigma : c + b * lam * (Real.pi ^ 2 / L ^ 2) ≤
      4 * (a + 2 * b * lam * (L / Real.pi)) / L ^ 3 *
        melanSigma (√(a + 2 * b * lam * (L / Real.pi)) * L))
    (huniq : lam * (L ^ 3 / 4) * (2 * b / Real.pi + b * Real.pi ^ 2 / 4) ≤ 1) :
    let M := a + 2 * b * lam * (L / Real.pi)
    let N := c + b * lam * (Real.pi ^ 2 / L ^ 2)
    let β := sinUpperSol lam L
    let w := melanMinSol a b c M N L p 0
    IsMelanNormalizedSol a b c L p w ∧
      InOrderSector L 0 β w ∧
      EqOn w (melanMaxSol a b c M N L p β) (Icc 0 L) ∧
      (∀ x ∈ Ioo 0 L, 0 < w x ∧ iteratedDerivWithin 2 w (Icc 0 L) x < 0) ∧
      (∀ v, IsMelanNormalizedSol a b c L p v → InOrderSector L 0 β v → EqOn v w (Icc 0 L)) ∧
      TendstoUniformlyOn (melanLowerSeq a b c M N L p 0) w atTop (Icc 0 L) ∧
      TendstoUniformlyOn (melanUpperSeq a b c M N L p β) w atTop (Icc 0 L) ∧
      (∀ u₀, InOrderSector L 0 β u₀ →
        (∀ n, supNormIcc L (fun x ↦ melanIterSeq a b c M N L p u₀ n x - w x) ≤
          (L ^ 2 / 4) * melanContractionRho a b c M N L 0 ^ n * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 u₀ (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x)) ∧
        TendstoUniformlyOn (melanIterSeq a b c M N L p u₀) w atTop (Icc 0 L)) := by
  intro M N β w
  have hu := sinusoidal_uniqueness_nonneg ha hb hc hL hlam hp hp_nn hp_ub hsigma huniq
  dsimp only at hu
  obtain ⟨hw_sol, hw_sec, heq_mm, hw_uniq, -, hlow_conv, hup_conv, hany_conv⟩ := hu
  have hpos := remark_5_1_strict_positivity ha hb hc hL hlam hp hp_nn hp_ne hp_ub hsigma
  dsimp only at hpos
  exact ⟨hw_sol, hw_sec, heq_mm, hpos.2.2.1, hw_uniq, hlow_conv, hup_conv, hany_conv⟩

end SinusoidalTheorems

/-! ### Dynamical Convergence and Iterate Ordering for the Section 5 Benchmark -/

section BenchmarkConvergence

/-- Lower monotone iterative sequence `{α_n}` for the Section 5 uniform-load benchmark
(`a = b = c = p₀ = 1 / 10`, `L = 2`, `λ = π / 4`, `M = 1 / 5`, `N = (16 + π³) / 160`). -/
def example51LowerSeq (n : ℕ) : ℝ → ℝ :=
  melanLowerSeq (1 / 10) (1 / 10) (1 / 10) (1 / 5) ((16 + Real.pi ^ 3) / 160) 2
    (fun _ ↦ 1 / 10) 0 n

/-- Definitional unfolding of `example51LowerSeq`. -/
theorem example51LowerSeq_def (n : ℕ) :
    example51LowerSeq n =
      melanLowerSeq (1 / 10) (1 / 10) (1 / 10) (1 / 5) ((16 + Real.pi ^ 3) / 160) 2
        (fun _ ↦ 1 / 10) 0 n := by rfl

/-- Upper monotone iterative sequence `{β_n}` for the Section 5 uniform-load benchmark. -/
def example51UpperSeq (n : ℕ) : ℝ → ℝ :=
  melanUpperSeq (1 / 10) (1 / 10) (1 / 10) (1 / 5) ((16 + Real.pi ^ 3) / 160) 2
    (fun _ ↦ 1 / 10) (sinUpperSol (Real.pi / 4) 2) n

/-- Definitional unfolding of `example51UpperSeq`. -/
theorem example51UpperSeq_def (n : ℕ) :
    example51UpperSeq n =
      melanUpperSeq (1 / 10) (1 / 10) (1 / 10) (1 / 5) ((16 + Real.pi ^ 3) / 160) 2
        (fun _ ↦ 1 / 10) (sinUpperSol (Real.pi / 4) 2) n := by rfl

private lemma example51_const_load_not_ae_zero :
    ¬ ((fun _ : ℝ ↦ (1 / 10 : ℝ)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] 0) := by
  rw [not_ae_eq_zero_iff_integral_pos (by norm_num : (0 : ℝ) < 2)
    continuousOn_const.integrableOn_Icc
    (Filter.Eventually.of_forall fun _ ↦ by norm_num)]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  norm_num

private lemma example51_load_cond_ae :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 2),
      (1 / 10 : ℝ) ≤ (Real.pi / 4 * (Real.pi ^ 4 / 2 ^ 4) +
          1 / 10 * (Real.pi / 4) * (Real.pi ^ 2 / 2 ^ 2) +
          2 * (1 / 10) * (Real.pi / 4) ^ 2 * (Real.pi / 2)) * Real.sin (Real.pi / 2 * x) +
        2 * (Real.pi / 4) * (1 / 10) * (2 / Real.pi) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact example51_load_cond (Ioo_subset_Icc_self hx)

/-- **Benchmark existence, uniqueness, positivity, and geometric convergence**: for
`a = b = c = 1 / 10`, `L = 2`, and `p ≡ 1 / 10`, the Melan boundary value problem admits a unique
strong solution `w` in `[0, (π / 4) sin(π x / 2)]`, strictly positive and strictly concave on
`(0, 2)`, and `{example51LowerSeq n}`, `{example51UpperSeq n}`, and `{u_n}` for any initial
profile `u₀` in the sector converge uniformly on `[0, 2]` to `w` with geometric contraction rate
`ρ < 1`. -/
theorem example_5_1_monotone_convergence :
    let w := melanMinSol (1 / 10) (1 / 10) (1 / 10) (1 / 5) ((16 + Real.pi ^ 3) / 160) 2
      (fun _ ↦ 1 / 10) 0
    let ρ := melanContractionRho (1 / 10) (1 / 10) (1 / 10) (1 / 5) ((16 + Real.pi ^ 3) / 160) 2 0
    IsMelanNormalizedSol (1 / 10) (1 / 10) (1 / 10) 2 (fun _ ↦ 1 / 10) w ∧
      InOrderSector 2 0 (sinUpperSol (Real.pi / 4) 2) w ∧
      (∀ x ∈ Ioo (0 : ℝ) 2, 0 < w x ∧ iteratedDerivWithin 2 w (Icc 0 2) x < 0) ∧
      (∀ v, IsMelanNormalizedSol (1 / 10) (1 / 10) (1 / 10) 2 (fun _ ↦ 1 / 10) v →
        InOrderSector 2 0 (sinUpperSol (Real.pi / 4) 2) v → EqOn v w (Icc 0 2)) ∧
      ρ < 1 ∧
      TendstoUniformlyOn example51LowerSeq w atTop (Icc 0 2) ∧
      TendstoUniformlyOn example51UpperSeq w atTop (Icc 0 2) ∧
      (∀ u₀, InOrderSector 2 0 (sinUpperSol (Real.pi / 4) 2) u₀ →
        TendstoUniformlyOn
          (melanIterSeq (1 / 10) (1 / 10) (1 / 10) (1 / 5) ((16 + Real.pi ^ 3) / 160) 2
            (fun _ ↦ 1 / 10) u₀) w atTop (Icc 0 2)) := by
  intro w ρ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu := sinusoidal_uniqueness_nonneg (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (div_pos hpi (by norm_num)) continuousOn_const.integrableOn_Icc
    (Filter.Eventually.of_forall fun _ ↦ by norm_num) example51_load_cond_ae example51_sigma_cond
    example51_uniqueness_cond
  dsimp only at hu
  rw [example51_paramM_eq, example51_paramN_eq] at hu
  have hpos := remark_5_1_strict_positivity (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (div_pos hpi (by norm_num)) continuousOn_const.integrableOn_Icc
    (Filter.Eventually.of_forall fun _ ↦ by norm_num) example51_const_load_not_ae_zero
    example51_load_cond_ae example51_sigma_cond
  dsimp only at hpos
  rw [example51_paramM_eq, example51_paramN_eq] at hpos
  obtain ⟨hw_sol, hw_sec, -, hw_uniq, hρ_lt, hlow_c, hup_c, hany_c⟩ := hu
  exact ⟨hw_sol, hw_sec, hpos.2.2.1, hw_uniq, hρ_lt,
    (funext example51LowerSeq_def).symm ▸ hlow_c,
    (funext example51UpperSeq_def).symm ▸ hup_c,
    fun u₀ hu₀ ↦ (hany_c u₀ hu₀).2⟩

/-- Closed-form first iterates, midpoint maximum at `x = 1`, exact ratio `β₁ = (1 + π³ / 16) α₁`,
and two-step monotone bracketing `0 < α₁(x) ≤ α₂(x) ≤ w(x) ≤ β₂(x) ≤ β₁(x)` on `(0, 2)` for the
Section 5 benchmark. -/
theorem example_5_1_first_second_iterates :
    let w := melanMinSol (1 / 10) (1 / 10) (1 / 10) (1 / 5) ((16 + Real.pi ^ 3) / 160) 2
      (fun _ ↦ 1 / 10) 0
    (∀ x ∈ Icc (0 : ℝ) 2,
      example51LowerSeq 1 x ≤ example51LowerSeq 1 1 ∧
        example51UpperSeq 1 x ≤ example51UpperSeq 1 1) ∧
    (∀ x, example51UpperSeq 1 x = (1 + Real.pi ^ 3 / 16) * example51LowerSeq 1 x) ∧
    (∀ x ∈ Ioo (0 : ℝ) 2,
      0 < example51LowerSeq 1 x ∧
        example51LowerSeq 1 x < example51UpperSeq 1 x ∧
        example51LowerSeq 1 x ≤ example51LowerSeq 2 x ∧
        example51LowerSeq 2 x ≤ w x ∧
        w x ≤ example51UpperSeq 2 x ∧
        example51UpperSeq 2 x ≤ example51UpperSeq 1 x) := by
  intro w
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM : (0 : ℝ) < 1 / 5 := by norm_num
  have hN : (0 : ℝ) < (16 + Real.pi ^ 3) / 160 := by positivity
  have hL : (0 : ℝ) < 2 := by norm_num
  have hM_eq : (1 / 5 : ℝ) = 1 / 10 + 2 * (1 / 10) * (Real.pi / 4) * (2 / Real.pi) :=
    example51_paramM_eq.symm
  have hN_eq : ((16 + Real.pi ^ 3) / 160 : ℝ) =
      1 / 10 + 1 / 10 * (Real.pi / 4) * (Real.pi ^ 2 / 2 ^ 2) := example51_paramN_eq.symm
  have h51 := theorem_5_1_sinusoidal_monotone_iteration (by norm_num) (by norm_num) (by norm_num)
    hL (div_pos hpi (by norm_num)) continuousOn_const.integrableOn_Icc
    (Filter.Eventually.of_forall fun _ ↦ by norm_num) example51_load_cond_ae example51_sigma_cond
  dsimp only at h51
  rw [example51_paramM_eq, example51_paramN_eq] at h51
  obtain ⟨hα, hβ, hM_int, hN_inf, hw_sol, hw_sec, -, -, hlow_mono, hup_anti, -⟩ := h51
  have hratio : ∀ x, example51UpperSeq 1 x = (1 + Real.pi ^ 3 / 16) * example51LowerSeq 1 x :=
    fun x ↦ by
      rw [example51UpperSeq_def, example51LowerSeq_def,
        melanUpperSeq_one_sinUpperSol_const_eq_mul hL (by norm_num : (1 / 10 : ℝ) ≠ 0) hM_eq hN_eq]
      congr 1; ring
  refine ⟨fun x hx ↦ ?_, hratio, fun x hx ↦ ?_⟩
  · constructor
    · simpa only [example51LowerSeq_def, show (2 : ℝ) / 2 = 1 by norm_num] using
        melanLowerSeq_one_const_le_mid (a := 1 / 10) (b := 1 / 10) (c := 1 / 10)
          hM hN.le hL (by norm_num : (0 : ℝ) ≤ 1 / 10) hx
    · simpa only [example51UpperSeq_def, show (2 : ℝ) / 2 = 1 by norm_num] using
        melanUpperSeq_one_sinUpperSol_const_le_mid (by norm_num : (0 : ℝ) ≤ 1 / 10)
          hM hN.le hL (by norm_num : (0 : ℝ) ≤ 1 / 10) hM_eq hN_eq hx
  · have hxIcc : x ∈ Icc (0 : ℝ) 2 := Ioo_subset_Icc_self hx
    have hsand2 := melanLowerUpperSeq_sandwich_of_sol (by norm_num : (0 : ℝ) ≤ 1 / 10)
      hL hM hN example51_sigma_threshold continuousOn_const.integrableOn_Icc hα hβ
      hM_int.ge hN_inf.ge (fun z hz ↦ ⟨(sinUpperSol_order_zero (by positivity) hL z hz).2.1,
        (sinUpperSol_order_zero (by positivity) hL z hz).2.2.1⟩) hw_sol hw_sec 2 hxIcc
    have hα1_eq : example51LowerSeq 1 x =
        lessStiffAnalyticSol (1 / 5) ((16 + Real.pi ^ 3) / 160) 2 (fun _ ↦ 1 / 10) x := by
      rw [example51LowerSeq_def, melanLowerSeq_succ, melanLowerSeq_zero, melanIterOp_apply]
      congr 1; ext t
      have hd0 : iteratedDerivWithin 2 (0 : ℝ → ℝ) (Icc 0 2) t = 0 := by simp
      have hi0 : (∫ s in (0 : ℝ)..2, (0 : ℝ → ℝ) s) = 0 := intervalIntegral.integral_zero
      rw [melanShiftedF_apply, melanRhsF_apply, hd0, hi0]; ring
    have hα1_pos : 0 < example51LowerSeq 1 x := by
      rw [hα1_eq]
      exact ((remark_3_2_const_load_pos_without_sigma_cond hM hL hN.le
        (by norm_num : (0 : ℝ) < 1 / 10)).2.2 x hx).1
    have hπ3_pos : 0 < Real.pi ^ 3 / 16 := by positivity
    refine ⟨hα1_pos, by rw [hratio x]; nlinarith, ?_, ?_, ?_, ?_⟩
    · simpa only [example51LowerSeq_def] using (hlow_mono (by decide : 1 ≤ 2) x hxIcc).1
    · simpa only [example51LowerSeq_def] using hsand2.1
    · simpa only [example51UpperSeq_def] using hsand2.2.1
    · simpa only [example51UpperSeq_def] using (hup_anti (by decide : 1 ≤ 2) x hxIcc).1

end BenchmarkConvergence

end Papers.arxiv_2512_24915

end
