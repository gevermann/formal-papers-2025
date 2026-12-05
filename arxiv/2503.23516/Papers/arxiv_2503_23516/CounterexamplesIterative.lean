module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23516.PolyInterval

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hypothesis-Necessity Sharpness Checks for the Iterative Algorithm (Section 3.3)

Explicit Sobolev and polynomial sharpness theorems showing that neither the Section 2 standing
domain connectedness assumption nor the Section 3.1 standing finite-dimensionality assumption can
be omitted from the formal Lean hypotheses of unique iterative solvability (Lemma 3.6 and
Remark 3 in `ME_GTCNSS.tex`). Counterexamples to Lemma 3.2,
Corollary 3.3, and Lemma 3.5 live in `Papers.«arxiv-2503.23516».Counterexamples` and
`Papers.«arxiv-2503.23516».CounterexamplesExistence`.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- **Connectedness sharpness check**: `not_unique_iterativeStep_twoIntervals`.
- **Finite-dimensionality sharpness check**: `not_exists_iterativeStep_polynomials`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516`):
- **Section 3.3, Lemma 3.6 (`\label{lem:iterativealgorithm}`, lines 935--1077) & Remark 3
  (lines 1079--1081)**:
  `not_unique_iterativeStep_twoIntervals`,
  `not_exists_iterativeStep_polynomials`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Sobolev.PoincareQuotient TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2503_23516

local instance instIsFiniteMeasureUnitIntervalCounterexamplesIterative :
    IsFiniteMeasure (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  unitIntervalOpens_coe.symm ▸ Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### Connectedness sharpness check: non-uniqueness on a disconnected domain -/

section DisconnectedDomain

private lemma exists_zeroMean_gradZero_memLpTop_twoIntervals :
    ∃ s : W1p volume twoIntervalsOpens 2,
      W1p.gradient s = 0 ∧
      (∫ x in (twoIntervalsOpens : Set ℝ), W1p.value s x ∂volume = 0) ∧
      s ≠ 0 ∧
      MemLp (W1p.value s) ∞ (volume.restrict (twoIntervalsOpens : Set ℝ)) := by
  let f : ℝ → ℝ := fun x ↦ if x < 3 / 2 then 1 else -1
  have hf_cd : ContDiffOn ℝ 1 f (twoIntervalsOpens : Set ℝ) := by
    intro x hx
    rcases hx with ⟨_, h1⟩ | ⟨h2, _⟩
    · exact ((contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds (by linarith : x < 3 / 2)] with y hy
        simp [f, mem_Iio.mp hy])).contDiffWithinAt
    · exact ((contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds (by linarith : 3 / 2 < x)] with y hy
        simp [f, not_lt.2 (mem_Ioi.mp hy).le])).contDiffWithinAt
  have hf_grad : ∀ x ∈ (twoIntervalsOpens : Set ℝ), ∇ f x = 0 := fun x hx ↦ by
    have h0 : HasFDerivAt f (0 : ℝ →L[ℝ] ℝ) x := by
      rcases hx with ⟨_, h1⟩ | ⟨h2, _⟩
      · exact (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (by
          filter_upwards [Iio_mem_nhds (by linarith : x < 3 / 2)] with y hy
          simp [f, mem_Iio.mp hy])
      · exact (hasFDerivAt_const (-1 : ℝ) x).congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds (by linarith : 3 / 2 < x)] with y hy
          simp [f, not_lt.2 (mem_Ioi.mp hy).le])
    rw [h0.hasGradientAt.gradient, map_zero]
  have hf_meas : AEStronglyMeasurable f (volume.restrict (twoIntervalsOpens : Set ℝ)) :=
    (measurable_const.ite measurableSet_Iio measurable_const).aestronglyMeasurable.restrict
  have hf_memLp : MemLp f 2 (volume.restrict (twoIntervalsOpens : Set ℝ)) :=
    MemLp.of_bound hf_meas 1 (ae_of_all _ fun x ↦ by dsimp only [f]; split_ifs <;> simp)
  have hf_top : MemLp f ∞ (volume.restrict (twoIntervalsOpens : Set ℝ)) :=
    memLp_top_of_bound hf_meas 1 (ae_of_all _ fun x ↦ by dsimp only [f]; split_ifs <;> simp)
  have hg_memLp : MemLp (∇ f) 2 (volume.restrict (twoIntervalsOpens : Set ℝ)) :=
    (MemLp.zero (p := 2)).ae_eq (by
      filter_upwards [ae_restrict_mem twoIntervalsOpens.isOpen.measurableSet] with x hx
      exact (hf_grad x hx).symm)
  obtain ⟨s, hs_val, hs_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn hf_cd hf_memLp hg_memLp
  have hgrad0 : W1p.gradient s = 0 := Lp.ext (by
    filter_upwards [hs_grad, ae_restrict_mem twoIntervalsOpens.isOpen.measurableSet,
      Lp.coeFn_zero ℝ 2 (volume.restrict (twoIntervalsOpens : Set ℝ))] with x hx1 hxΩ hx0
    rw [hx1, hf_grad x hxΩ, hx0, Pi.zero_apply])
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioo 2 3) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hI1 : ∫ x in Set.Ioo (0 : ℝ) 1, f x ∂volume = 1 := by
    have hae : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), f x = 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [f, hx.2.trans (by norm_num : (1 : ℝ) < 3 / 2)]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioo]; norm_num
  have hI2 : ∫ x in Set.Ioo (2 : ℝ) 3, f x ∂volume = -1 := by
    have hae : ∀ᵐ x ∂volume.restrict (Set.Ioo (2 : ℝ) 3), f x = -1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [f, not_lt.2 (by linarith [hx.1] : (3 / 2 : ℝ) ≤ x)]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_neg_one,
      measureReal_def, Real.volume_Ioo]; norm_num
  have hint : ∫ x in (twoIntervalsOpens : Set ℝ), W1p.value s x ∂volume = 0 := by
    rw [integral_congr_ae hs_val]
    change ∫ x in Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3, f x ∂volume = 0
    rw [setIntegral_union hdisj measurableSet_Ioo
      ((hf_memLp.integrable one_le_two).mono_measure
        (Measure.restrict_mono subset_union_left le_rfl))
      ((hf_memLp.integrable one_le_two).mono_measure
        (Measure.restrict_mono subset_union_right le_rfl)), hI1, hI2]
    norm_num
  have hne : s ≠ 0 := fun hs0 ↦ by
    have h1 : ∫ x in Set.Ioo (0 : ℝ) 1, W1p.value s x ∂volume = 1 := by
      rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset subset_union_left hs_val), hI1]
    have h0 : ∫ x in Set.Ioo (0 : ℝ) 1, W1p.value s x ∂volume = 0 := by
      rw [hs0, ← W1p.valueL_apply, map_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset subset_union_left
        (Lp.coeFn_zero ℝ 2 (volume.restrict (twoIntervalsOpens : Set ℝ)))] with x hx
      rw [hx, Pi.zero_apply]
    linarith
  exact ⟨s, hgrad0, hint, hne, hf_top.ae_eq hs_val.symm⟩

/-- **Connectedness sharpness check for iterative-step uniqueness**:
on the bounded open disconnected set `twoIntervalsOpens = (0, 1) ∪ (2, 3) ⊆ ℝ` with finite-
dimensional spaces `Phi_h = Sigma_h = constSubmodule` and `M_h = span{W1p.const 1, s}` (where
`s` is `+1` on `(0, 1)` and `-1` on `(2, 3)`), all three spaces are finite-dimensional, contain
`W1p.const 1`, satisfy `Phi_h ≤ M_h`, `Phi_h ≤ Sigma_h`, and lie in `L^∞`. Yet for ALL
`h0, β, g2, g0, lam, M, dt : ℝ` (including `g_0 = 0` and arbitrarily small `dt > 0`), BOTH
`(0, 0, 0)` AND `(0, s, 0)` satisfy `SolvesIterativeStep` from `(0, 0, 0, 0)`, with
`s ≠ 0` and `meanL s = 0`, illustrating why the standing domain connectedness hypothesis cannot be
omitted. -/
theorem not_unique_iterativeStep_twoIntervals :
    ∃ (Phi_h M_h Sigma_h : Submodule ℝ (W1p volume twoIntervalsOpens 2))
      (μ_alt : M_h),
      FiniteDimensional ℝ Phi_h ∧
      FiniteDimensional ℝ M_h ∧
      FiniteDimensional ℝ Sigma_h ∧
      (W1p.const 1 : W1p volume twoIntervalsOpens 2) ∈ Phi_h ∧
      Phi_h ≤ M_h ∧
      Phi_h ≤ Sigma_h ∧
      (∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (volume.restrict (twoIntervalsOpens : Set ℝ))) ∧
      (∀ u ∈ M_h, MemLp (W1p.value u) ∞ (volume.restrict (twoIntervalsOpens : Set ℝ))) ∧
      μ_alt ≠ 0 ∧
      meanL (μ_alt : W1p volume twoIntervalsOpens 2) = 0 ∧
      ∀ (h0 β g2 g0 lam M dt : ℝ),
        SolvesIterativeStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h 0 0 0 0 0 0 0 ∧
        SolvesIterativeStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h 0 0 0 0 0 μ_alt 0 := by
  obtain ⟨s, hs_grad, hs_int, hs_ne, hs_top⟩ := exists_zeroMean_gradZero_memLpTop_twoIntervals
  let Phi_h : Submodule ℝ (W1p volume twoIntervalsOpens 2) :=
    constSubmodule volume twoIntervalsOpens 2
  let M_h : Submodule ℝ (W1p volume twoIntervalsOpens 2) := Submodule.span ℝ {W1p.const 1, s}
  let μ_alt : M_h := ⟨s, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
  have hPhi_eq :
      Phi_h = Submodule.span ℝ {(W1p.const 1 : W1p volume twoIntervalsOpens 2)} := by
    ext u
    rw [mem_constSubmodule_iff, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rw [← hc, ← const_smul, mul_one]⟩,
      fun ⟨c, hc⟩ ↦ ⟨c, by rw [← hc, ← const_smul, mul_one]⟩⟩
  have hPhi_fd : FiniteDimensional ℝ Phi_h := by
    rw [hPhi_eq]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  have hM_fd : FiniteDimensional ℝ M_h :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_singleton _).insert _)
  have hPhi_le_M : Phi_h ≤ M_h := by
    rw [hPhi_eq]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span (Set.mem_insert _ _)))
  have hconst_top (c : ℝ) :
      MemLp (W1p.value (W1p.const (mu := volume) (Omega := twoIntervalsOpens) (p := 2) c)) ∞
        (volume.restrict (twoIntervalsOpens : Set ℝ)) := by
    rw [W1p.value_const]
    exact (memLp_top_const c).ae_eq
      (Lp.coeFn_const 2 (volume.restrict (twoIntervalsOpens : Set ℝ)) c).symm
  have hPhi_top : ∀ u ∈ Phi_h,
      MemLp (W1p.value u) ∞ (volume.restrict (twoIntervalsOpens : Set ℝ)) := by
    intro u hu; obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff u).mp hu; exact hconst_top c
  have hM_top : ∀ u ∈ M_h,
      MemLp (W1p.value u) ∞ (volume.restrict (twoIntervalsOpens : Set ℝ)) := by
    intro u hu
    rw [Submodule.mem_span_pair] at hu
    obtain ⟨a, b, rfl⟩ := hu
    have h1 : MemLp (W1p.value (a • (W1p.const 1 : W1p volume twoIntervalsOpens 2))) ∞
        (volume.restrict (twoIntervalsOpens : Set ℝ)) := by
      rw [← const_smul, mul_one]; exact hconst_top a
    have h2 : MemLp (W1p.value (b • s)) ∞ (volume.restrict (twoIntervalsOpens : Set ℝ)) := by
      refine (hs_top.const_smul b).ae_eq ?_
      filter_upwards [W1p.value_smul_ae b s] with x hx; rw [hx, Pi.smul_apply]
    refine (h1.add h2).ae_eq ?_
    filter_upwards [
      W1p.value_add_ae (a • (W1p.const 1 : W1p volume twoIntervalsOpens 2)) (b • s)]
      with x hx
    rw [hx, Pi.add_apply]
  have hμ_ne : μ_alt ≠ 0 := fun h ↦ hs_ne (congrArg Subtype.val h)
  have hμ_mean : meanL (μ_alt : W1p volume twoIntervalsOpens 2) = 0 := by
    change meanL s = 0
    rw [meanL_apply, setAverage_eq, hs_int, smul_zero]
  have hval0 : ∀ᵐ x ∂volume.restrict (twoIntervalsOpens : Set ℝ),
      W1p.value (0 : W1p volume twoIntervalsOpens 2) x = 0 := by
    rw [← W1p.valueL_apply, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (twoIntervalsOpens : Set ℝ))] with x hx
    rw [hx, Pi.zero_apply]
  have hgrad0 : ∀ᵐ x ∂volume.restrict (twoIntervalsOpens : Set ℝ),
      W1p.gradient (0 : W1p volume twoIntervalsOpens 2) x = 0 := by
    rw [← W1p.gradientL_apply, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (twoIntervalsOpens : Set ℝ))] with x hx
    rw [hx, Pi.zero_apply]
  have hzero_step (h0 β g2 g0 lam M dt : ℝ) (μ_next : M_h)
      (hμ_grad : W1p.gradient (μ_next : W1p volume twoIntervalsOpens 2) = 0)
      (hμ_int : ∫ x in (twoIntervalsOpens : Set ℝ),
        W1p.value (μ_next : W1p volume twoIntervalsOpens 2) x ∂volume = 0) :
      SolvesIterativeStep h0 β g2 g0 lam M dt Phi_h M_h Phi_h 0 0 0 0 0 μ_next 0 := by
    rw [solvesIterativeStep_def]
    have h0P : ((0 : Phi_h) : W1p volume twoIntervalsOpens 2) = 0 := rfl
    have h0M : ((0 : M_h) : W1p volume twoIntervalsOpens 2) = 0 := rfl
    refine ⟨fun μbar ↦ ?_, fun φbar ↦ ?_, fun σbar ↦ ?_⟩
    · rw [h0P, sub_self, l2Inner_zero_left, h0M, halfAvg_def, add_zero, l2GradInner_smul_left]
      have hg : l2GradInner (μ_next : W1p volume twoIntervalsOpens 2) μbar = 0 := by
        rw [l2GradInner_def, hμ_grad]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (twoIntervalsOpens : Set ℝ))]
          with x hx
        rw [hx, Pi.zero_apply, inner_zero_left]
      rw [hg]; ring
    · have hi1 : ∫ x in (twoIntervalsOpens : Set ℝ),
          f0Secant h0 (W1p.value (0 : W1p volume twoIntervalsOpens 2) x)
            (W1p.value (0 : W1p volume twoIntervalsOpens 2) x) *
            W1p.value (φbar : W1p volume twoIntervalsOpens 2) x ∂volume = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hval0] with x hx; rw [hx, f0Secant_self, f0Deriv_zero, zero_mul]; rfl
      have hi2 : ∫ x in (twoIntervalsOpens : Set ℝ),
          gCoeffDeriv g2 (W1p.value (0 : W1p volume twoIntervalsOpens 2) x) *
            ((‖W1p.gradient (0 : W1p volume twoIntervalsOpens 2) x‖ ^ 2 +
              ‖W1p.gradient (0 : W1p volume twoIntervalsOpens 2) x‖ ^ 2) / 2) *
            W1p.value (φbar : W1p volume twoIntervalsOpens 2) x ∂volume = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hgrad0] with x hx
        rw [hx, norm_zero, zero_pow two_ne_zero, add_zero, zero_div, mul_zero, zero_mul]
        rfl
      have hi3 : ∫ x in (twoIntervalsOpens : Set ℝ),
          ((gCoeff g2 g0 (W1p.value (0 : W1p volume twoIntervalsOpens 2) x) +
            gCoeff g2 g0 (W1p.value (0 : W1p volume twoIntervalsOpens 2) x)) / 2) *
            ⟪W1p.gradient (0 : W1p volume twoIntervalsOpens 2) x,
              W1p.gradient (φbar : W1p volume twoIntervalsOpens 2) x⟫_ℝ ∂volume = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hgrad0] with x hx; rw [hx, inner_zero_left, mul_zero]; rfl
      have hrhs : l2Inner (halfAvg (μ_next : W1p volume twoIntervalsOpens 2) 0) φbar = 0 := by
        obtain ⟨c, hc⟩ :=
          (mem_constSubmodule_iff (φbar : W1p volume twoIntervalsOpens 2)).mp φbar.2
        rw [halfAvg_def, add_zero, l2Inner_smul_left, ← hc, l2Inner_const_right, hμ_int,
          mul_zero, mul_zero]
      rw [h0P, h0M, halfAvg_self, hi1, hi2, hi3, l2GradInner_zero_left, hrhs]; ring
    · rw [h0P, l2Inner_zero_left, l2GradInner_zero_left]
  refine ⟨Phi_h, M_h, Phi_h, μ_alt, hPhi_fd, hM_fd, hPhi_fd,
    const_mem_constSubmodule 1, hPhi_le_M, le_rfl, hPhi_top, hM_top, hμ_ne, hμ_mean,
    fun h0 β g2 g0 lam M dt ↦ ⟨hzero_step h0 β g2 g0 lam M dt 0
      (by rw [show ((0 : M_h) : W1p volume twoIntervalsOpens 2) = 0 from rfl,
        ← W1p.gradientL_apply, map_zero])
      (by rw [show ((0 : M_h) : W1p volume twoIntervalsOpens 2) = 0 from rfl]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hval0] with x hx; exact hx),
      hzero_step h0 β g2 g0 lam M dt μ_alt hs_grad hs_int⟩⟩

end DisconnectedDomain

/-! ### Finite-dimensionality sharpness check: non-existence without finite dimensionality -/

section InfiniteDimIterative

private lemma poly_zero_of_eq_c4_deriv4_sub_c6_deriv6 {a b : ℝ} {p : Polynomial ℝ}
    (h : p + Polynomial.C a * p.derivative.derivative.derivative.derivative -
        Polynomial.C b *
          p.derivative.derivative.derivative.derivative.derivative.derivative = 0) :
    p = 0 := by
  by_contra hp
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (Polynomial.degree_eq_bot.not.mpr hp)
  have hder_lt (k : ℕ) (hk : 0 < k) (q : Polynomial ℝ) (hq : q.degree ≤ (d : WithBot ℕ)) :
      (Polynomial.derivative^[k] q).degree < (d : WithBot ℕ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have h1 : (Polynomial.derivative^[m] q).degree ≤ (d : WithBot ℕ) := by
      clear hk
      induction m with
      | zero => exact hq
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact Polynomial.degree_derivative_le.trans ih
    rw [Function.iterate_succ_apply']
    have hcoeff : ∀ n ≥ d, (Polynomial.derivative (Polynomial.derivative^[m] q)).coeff n = 0 := by
      intro n hn
      rw [Polynomial.coeff_derivative]
      have hlt : (Polynomial.derivative^[m] q).degree < ((n + 1 : ℕ) : WithBot ℕ) :=
        h1.trans_lt (WithBot.coe_lt_coe.2 (show d < n + 1 by omega))
      simp [Polynomial.coeff_eq_zero_of_degree_lt hlt]
    rw [Polynomial.degree_lt_iff_coeff_zero]
    exact fun n hn ↦ hcoeff n hn
  have h4 :
      (Polynomial.C a * p.derivative.derivative.derivative.derivative).degree < p.degree := by
    rw [← hd]
    have hle : (Polynomial.C a * p.derivative.derivative.derivative.derivative).degree ≤
        (Polynomial.derivative^[4] p).degree := by
      change (Polynomial.C a * (Polynomial.derivative^[4] p)).degree ≤ _
      by_cases ha : a = 0 <;> [simp [ha]; rw [Polynomial.degree_C_mul ha]]
    exact hle.trans_lt (hder_lt 4 (by decide) p hd.symm.le)
  have h6 : (Polynomial.C b *
      p.derivative.derivative.derivative.derivative.derivative.derivative).degree < p.degree := by
    rw [← hd]
    have hle : (Polynomial.C b *
        p.derivative.derivative.derivative.derivative.derivative.derivative).degree ≤
        (Polynomial.derivative^[6] p).degree := by
      change (Polynomial.C b * (Polynomial.derivative^[6] p)).degree ≤ _
      by_cases hb : b = 0 <;> [simp [hb]; rw [Polynomial.degree_C_mul hb]]
    exact hle.trans_lt (hder_lt 6 (by decide) p hd.symm.le)
  have hrest : (Polynomial.C a * p.derivative.derivative.derivative.derivative -
      Polynomial.C b *
        p.derivative.derivative.derivative.derivative.derivative.derivative).degree <
      p.degree :=
    (Polynomial.degree_sub_le _ _).trans_lt (max_lt h4 h6)
  have hdeg := Polynomial.degree_add_eq_left_of_degree_lt hrest
  rw [← add_sub_assoc, h, Polynomial.degree_zero] at hdeg
  exact hp (Polynomial.degree_eq_bot.mp hdeg.symm)

/-- **Finite-dimensionality sharpness check for iterative-step existence**:
on `(0, 1) ⊆ ℝ` with the infinite-dimensional polynomial space `Phi_h = M_h = Sigma_h =
polySubmodule` (containing `W1p.const 1` and satisfying `polySubmodule ⊆ L^∞`), starting from
`φ_n = 0`, `μ_n = 0`, `σ_n(x) = x - 1/2` (which has zero mean `meanL σ_n = 0`), and iterate
`φ_k = 0`, for ALL `h0, β, g2, g0, M : ℝ` and all `lam ≠ 0`, `dt ≠ 0`, there is NO
`(φ_next, μ_next, σ_next)` solving `SolvesIterativeStep`. This illustrates why the standing
conforming finite-element finite-dimensionality assumption cannot be dropped even when
injectivity holds. -/
theorem not_exists_iterativeStep_polynomials :
    let σ_n : polySubmodule :=
      ⟨w1pOfPoly (Polynomial.X - Polynomial.C (1 / 2 : ℝ)), w1pOfPoly_mem_polySubmodule _⟩
    (W1p.const 1 : W1p volume unitIntervalOpens 2) ∈ polySubmodule ∧
    (∀ u ∈ polySubmodule,
      MemLp (W1p.value u) ∞ (volume.restrict (unitIntervalOpens : Set ℝ))) ∧
    meanL (σ_n : W1p volume unitIntervalOpens 2) = 0 ∧
    ∀ {h0 β g2 g0 lam M dt : ℝ}, lam ≠ 0 → dt ≠ 0 →
      ¬ ∃ (φ_next μ_next σ_next : polySubmodule),
        SolvesIterativeStep h0 β g2 g0 lam M dt
          polySubmodule polySubmodule polySubmodule 0 0 σ_n 0 φ_next μ_next σ_next := by
  dsimp only
  let pσn : Polynomial ℝ := Polynomial.X - Polynomial.C (1 / 2 : ℝ)
  let σ_n : polySubmodule := ⟨w1pOfPoly pσn, w1pOfPoly_mem_polySubmodule _⟩
  have hmean_σ : meanL (σ_n : W1p volume unitIntervalOpens 2) = 0 := by
    change meanL (w1pOfPoly pσn) = 0
    rw [meanL_w1pOfPoly]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ (x - 1 / 2) ^ 2 / 2) (fun x _ ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 2 / 2) (x - 1 / 2) x := by
          simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
            (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).fun_pow 2).div_const 2
        simpa [pσn] using hd)
      (pσn.continuous.intervalIntegrable (μ := volume) 0 1)
    rw [hftc]; norm_num
  refine ⟨const_mem_polySubmodule 1, polySubmodule_memLp_top, hmean_σ, ?_⟩
  rintro h0 β g2 g0 lam M dt hlam hdt ⟨φ_next, μ_next, σ_next, hstep⟩
  obtain ⟨hEq1, hEq2, hEq3⟩ := (solvesIterativeStep_def h0 β g2 g0 lam M dt
    polySubmodule polySubmodule polySubmodule 0 0 σ_n 0 φ_next μ_next σ_next).mp hstep
  obtain ⟨pφ, hpφ⟩ := exists_poly_repr_of_mem_polySubmodule φ_next.2
  obtain ⟨pμ, hpμ⟩ := exists_poly_repr_of_mem_polySubmodule μ_next.2
  obtain ⟨pσ, hpσ⟩ := exists_poly_repr_of_mem_polySubmodule σ_next.2
  have h0P : ((0 : polySubmodule) : W1p volume unitIntervalOpens 2) = 0 := rfl
  have hval0 : ∀ᵐ x ∂volume.restrict (unitIntervalOpens : Set ℝ),
      W1p.value (0 : W1p volume unitIntervalOpens 2) x = 0 := by
    rw [← W1p.valueL_apply, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))] with x hx
    rw [hx, Pi.zero_apply]
  have hgrad0 : ∀ᵐ x ∂volume.restrict (unitIntervalOpens : Set ℝ),
      W1p.gradient (0 : W1p volume unitIntervalOpens 2) x = 0 := by
    rw [← W1p.gradientL_apply, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))] with x hx
    rw [hx, Pi.zero_apply]
  have hpσ_eq : pσ = -pφ.derivative.derivative := poly_eq3_forces_sigma fun σbar ↦ by
    simpa only [hpσ, hpφ] using hEq3 σbar
  have hpφ_eq : pφ = Polynomial.C ((M * dt) / 2 : ℝ) * pμ.derivative.derivative := by
    have h0w : (0 : W1p volume unitIntervalOpens 2) = w1pOfPoly 0 := by
      rw [← Polynomial.C_0, w1pOfPoly_const, const_zero]
    have hdiff := poly_eq1_forces_phi_diff (p0 := 0) hdt fun μbar ↦ by
      simpa only [hpφ, hpμ, h0P, ← h0w] using hEq1 μbar
    simpa only [sub_zero] using hdiff
  have hpσn_d : pσn.derivative = 1 := by simp [pσn]
  let pφHalf : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * pφ
  let pμHalf : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * pμ
  let pσHalf : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * (pσ + pσn)
  let W : Polynomial ℝ :=
    Polynomial.C g0 * pφHalf.derivative + Polynomial.C lam * pσHalf.derivative
  have hEq2_poly : ∀ q : Polynomial ℝ,
      (W * q).eval 1 - (W * q).eval 0 -
        ∫ x in (0 : ℝ)..1, ((W.derivative + pμHalf) * q).eval x = 0 := fun q ↦ by
    have h2 := hEq2 ⟨w1pOfPoly q, w1pOfPoly_mem_polySubmodule q⟩
    have hφHalf : halfAvg (φ_next : W1p volume unitIntervalOpens 2) 0 = w1pOfPoly pφHalf := by
      rw [halfAvg_def, add_zero, hpφ, ← w1pOfPoly_smul, Polynomial.smul_eq_C_mul]
    have hμHalf : halfAvg (μ_next : W1p volume unitIntervalOpens 2) 0 = w1pOfPoly pμHalf := by
      rw [halfAvg_def, add_zero, hpμ, ← w1pOfPoly_smul, Polynomial.smul_eq_C_mul]
    have hσHalf : halfAvg (σ_next : W1p volume unitIntervalOpens 2)
        (σ_n : W1p volume unitIntervalOpens 2) = w1pOfPoly pσHalf := by
      have hσncoe : (σ_n : W1p volume unitIntervalOpens 2) = w1pOfPoly pσn := rfl
      rw [halfAvg_def, hpσ, hσncoe, ← w1pOfPoly_add, ← w1pOfPoly_smul, Polynomial.smul_eq_C_mul]
    have hi1 : ∫ x in (unitIntervalOpens : Set ℝ),
        f0Secant h0 (W1p.value (0 : W1p volume unitIntervalOpens 2) x)
          (W1p.value (0 : W1p volume unitIntervalOpens 2) x) *
          W1p.value (w1pOfPoly q) x ∂volume = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hval0] with x hx; rw [hx, f0Secant_self, f0Deriv_zero, zero_mul]; rfl
    have hi2 : ∫ x in (unitIntervalOpens : Set ℝ),
        gCoeffDeriv g2 (W1p.value (halfAvg (φ_next : W1p volume unitIntervalOpens 2) 0) x) *
          ((‖W1p.gradient (0 : W1p volume unitIntervalOpens 2) x‖ ^ 2 +
            ‖W1p.gradient (0 : W1p volume unitIntervalOpens 2) x‖ ^ 2) / 2) *
          W1p.value (w1pOfPoly q) x ∂volume = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hgrad0] with x hx
      rw [hx, norm_zero, zero_pow two_ne_zero, add_zero, zero_div, mul_zero, zero_mul]; rfl
    have hi3 : ∫ x in (unitIntervalOpens : Set ℝ),
        ((gCoeff g2 g0 (W1p.value (0 : W1p volume unitIntervalOpens 2) x) +
          gCoeff g2 g0 (W1p.value (0 : W1p volume unitIntervalOpens 2) x)) / 2) *
          ⟪W1p.gradient (halfAvg (φ_next : W1p volume unitIntervalOpens 2) 0) x,
            W1p.gradient (w1pOfPoly q) x⟫_ℝ ∂volume =
        g0 * ∫ x in (0 : ℝ)..1, (pφHalf.derivative * q.derivative).eval x := by
      have hae : (fun x ↦
          ((gCoeff g2 g0 (W1p.value (0 : W1p volume unitIntervalOpens 2) x) +
            gCoeff g2 g0 (W1p.value (0 : W1p volume unitIntervalOpens 2) x)) / 2) *
            ⟪W1p.gradient (w1pOfPoly pφHalf) x, W1p.gradient (w1pOfPoly q) x⟫_ℝ) =ᵐ[
          volume.restrict (unitIntervalOpens : Set ℝ)]
          fun x ↦ g0 * (pφHalf.derivative * q.derivative).eval x := by
        filter_upwards [hval0, gradient_w1pOfPoly_ae pφHalf, gradient_w1pOfPoly_ae q] with
          x hx0 hgd1 hgd2
        rw [hx0, hgd1, hgd2, gCoeff_def]
        simp only [RCLike.inner_apply, conj_trivial, Polynomial.eval_mul]; ring
      rw [hφHalf, integral_congr_ae hae, integral_unitInterval_eq_intervalIntegral,
        intervalIntegral.integral_const_mul]
    have hi4 : lam * l2GradInner (halfAvg (σ_next : W1p volume unitIntervalOpens 2) σ_n)
          (w1pOfPoly q) =
        lam * ∫ x in (0 : ℝ)..1, (pσHalf.derivative * q.derivative).eval x := by
      rw [hσHalf, l2GradInner_w1pOfPoly]
    have hrhs : l2Inner (halfAvg (μ_next : W1p volume unitIntervalOpens 2) 0) (w1pOfPoly q) =
        ∫ x in (0 : ℝ)..1, (pμHalf * q).eval x := by rw [hμHalf, l2Inner_w1pOfPoly]
    change β * ∫ x in (unitIntervalOpens : Set ℝ), _ ∂volume +
        (1 / 2 : ℝ) * ∫ x in (unitIntervalOpens : Set ℝ), _ ∂volume +
        ∫ x in (unitIntervalOpens : Set ℝ), _ ∂volume +
        lam * l2GradInner _ (w1pOfPoly q) = l2Inner _ (w1pOfPoly q) at h2
    rw [h0P] at h2
    rw [hi1, hi2, hi3, hi4, hrhs, mul_zero, mul_zero, zero_add, zero_add,
      integral_poly_C_mul, integral_poly_C_mul, integral_poly_add] at h2
    have hW_int : ∫ x in (0 : ℝ)..1,
        (Polynomial.C g0 * (pφHalf.derivative * q.derivative) +
          Polynomial.C lam * (pσHalf.derivative * q.derivative)).eval x =
        ∫ x in (0 : ℝ)..1, (W * q.derivative).eval x := by
      congr 1; ext x; simp [W]; ring
    rw [hW_int, poly_integration_by_parts_general] at h2
    have hcomb : (∫ x in (0 : ℝ)..1, (W.derivative * q).eval x) +
        (∫ x in (0 : ℝ)..1, (pμHalf * q).eval x) =
        ∫ x in (0 : ℝ)..1, ((W.derivative + pμHalf) * q).eval x := by
      rw [integral_poly_add]; congr 1; ext x; simp; ring
    linarith
  have hODE : W.derivative + pμHalf = 0 := by
    let S : Polynomial ℝ := W.derivative + pμHalf
    have hq0 := hEq2_poly (Polynomial.X * (1 - Polynomial.X) * S)
    have hb1 : (W * (Polynomial.X * (1 - Polynomial.X) * S)).eval (1 : ℝ) = 0 := by simp
    have hb0 : (W * (Polynomial.X * (1 - Polynomial.X) * S)).eval (0 : ℝ) = 0 := by simp
    rw [hb1, hb0, sub_self, zero_sub, neg_eq_zero] at hq0
    exact poly_eq_zero_of_integral_mul_X_sub_sq_eq_zero hq0
  have hW_deriv : W.derivative =
      Polynomial.C ((g0 * M * dt) / 4 : ℝ) *
        pμ.derivative.derivative.derivative.derivative -
      Polynomial.C ((lam * M * dt) / 4 : ℝ) *
        pμ.derivative.derivative.derivative.derivative.derivative.derivative := by
    have hpσn_dd : pσn.derivative.derivative = 0 := by rw [hpσn_d, Polynomial.derivative_one]
    dsimp only [W, pφHalf, pσHalf]
    rw [hpσ_eq, hpφ_eq]
    simp only [Polynomial.derivative_add, Polynomial.derivative_neg, Polynomial.derivative_C_mul,
      hpσn_dd, add_zero]
    rw [show Polynomial.C g0 * (Polynomial.C (1 / 2 : ℝ) *
          (Polynomial.C (M * dt / 2 : ℝ) * pμ.derivative.derivative.derivative.derivative)) =
        Polynomial.C (g0 * M * dt / 4 : ℝ) * pμ.derivative.derivative.derivative.derivative by
          rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
          congr 2; ring,
      show Polynomial.C lam * (Polynomial.C (1 / 2 : ℝ) *
          -(Polynomial.C (M * dt / 2 : ℝ) *
            pμ.derivative.derivative.derivative.derivative.derivative.derivative)) =
        -(Polynomial.C (lam * M * dt / 4 : ℝ) *
          pμ.derivative.derivative.derivative.derivative.derivative.derivative) by
          rw [mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
          congr 3; ring]
    ring
  have hpμ_zero : pμ = 0 := by
    have hscaled : pμ +
        Polynomial.C ((g0 * M * dt) / 2 : ℝ) * pμ.derivative.derivative.derivative.derivative -
        Polynomial.C ((lam * M * dt) / 2 : ℝ) *
          pμ.derivative.derivative.derivative.derivative.derivative.derivative = 0 := by
      have h2 := congrArg (Polynomial.C (2 : ℝ) * ·) hODE
      rw [mul_zero, mul_add, hW_deriv] at h2
      dsimp only [pμHalf] at h2
      have h2' : Polynomial.C (2 : ℝ) *
            (Polynomial.C (g0 * M * dt / 4 : ℝ) *
              pμ.derivative.derivative.derivative.derivative -
            Polynomial.C (lam * M * dt / 4 : ℝ) *
              pμ.derivative.derivative.derivative.derivative.derivative.derivative) +
          Polynomial.C (2 : ℝ) * (Polynomial.C (1 / 2 : ℝ) * pμ) = 0 := h2
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul,
        ← Polynomial.C_mul] at h2'
      rw [show (2 : ℝ) * (g0 * M * dt / 4) = g0 * M * dt / 2 by ring,
        show (2 : ℝ) * (lam * M * dt / 4) = lam * M * dt / 2 by ring,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Polynomial.C_1, one_mul] at h2'
      rw [show pμ + Polynomial.C (g0 * M * dt / 2 : ℝ) *
            pμ.derivative.derivative.derivative.derivative -
          Polynomial.C (lam * M * dt / 2 : ℝ) *
            pμ.derivative.derivative.derivative.derivative.derivative.derivative =
          Polynomial.C (g0 * M * dt / 2 : ℝ) *
            pμ.derivative.derivative.derivative.derivative -
          Polynomial.C (lam * M * dt / 2 : ℝ) *
            pμ.derivative.derivative.derivative.derivative.derivative.derivative + pμ by ring]
      exact h2'
    exact poly_zero_of_eq_c4_deriv4_sub_c6_deriv6 hscaled
  have hpφ_zero : pφ = 0 := by
    rw [hpφ_eq, hpμ_zero, Polynomial.derivative_zero, Polynomial.derivative_zero, mul_zero]
  have hpσ_zero : pσ = 0 := by
    rw [hpσ_eq, hpφ_zero, Polynomial.derivative_zero, Polynomial.derivative_zero, neg_zero]
  have hW_const : W = Polynomial.C (lam / 2 : ℝ) := by
    dsimp only [W, pφHalf, pσHalf]
    rw [hpφ_zero, hpσ_zero, zero_add, mul_zero, Polynomial.derivative_zero, mul_zero, zero_add,
      Polynomial.derivative_C_mul, hpσn_d, mul_one, ← Polynomial.C_mul]
    congr 1; ring
  have hX := hEq2_poly Polynomial.X
  rw [hODE, zero_mul] at hX
  have hint0 : ∫ x in (0 : ℝ)..1, (0 : Polynomial ℝ).eval x = 0 := by simp
  rw [hint0, sub_zero, hW_const] at hX
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one, mul_zero,
    sub_zero] at hX
  exact hlam (by linarith)

end InfiniteDimIterative

end Papers.arxiv_2503_23516

end
