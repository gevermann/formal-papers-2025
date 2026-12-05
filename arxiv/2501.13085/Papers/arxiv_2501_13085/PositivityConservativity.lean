module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Cacace, Alessio Oliviero, Mario
   Pezzella, "Modified Patankar Semi-Lagrangian Scheme for the Optimal Control of
   Production-Destruction Systems", arXiv:2501.13085v1, https://arxiv.org/abs/2501.13085v1, DOI:
   https://doi.org/10.1007/s10915-025-03167-7. Original paper copyright (c) 2025-2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13085.ControlledPDS

import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Controlled Production–Destruction Systems: Positivity and Conservativity

Formalizes the positivity, mass-conservation, invariant-region, and intended-domain non-vacuity
results of Section 1 (lines 186–195) and Section 2 (lines 267–329) of S. Cacace, A. Oliviero, and
M. Pezzella, *"Modified Patankar Semi-Lagrangian Scheme for the Optimal Control of
Production-Destruction Systems"* (`arXiv:2501.13085v1`) in `namespace Papers.arxiv_2501_13085` under
standard Lean axioms.

## Main declarations

- Orthant invariance & strict positivity: `cpdsField_nonneg_of_coord_zero`,
  `cpds_mem_nonnegOrthant`, `exists_exp_lower_bound_cpds`, `isPositiveCPDS_of_nonneg_modulation`,
  `isCPDSSolutionOn_zero`, `cpds_eq_zero_of_initial_zero`, `erratum_thm2_positivity_counterexample`.
- Conservativity & invariant subsimplex: `isConservativeCPDS_of_trace_eq_zero_on_nonnegOrthant`,
  `isConservativeCPDS_of_trace_eq_zero`, `cpds_mem_omegaZeroBox_of_trace_eq_zero`,
  `cpds_pos_and_lt_totalMass_of_trace_eq_zero`, `cpds_mem_massSimplex_of_trace_eq_zero`,
  `cpds_mem_invariantSubsimplex_of_trace_eq_zero`, `isConservativeCPDS_of_transpose`,
  `pds_pos_and_totalMass_eq`, `erratum_thm3_omegaZeroBox_not_positivelyInvariant`.
- Joint intended-domain non-vacuity: `cpds_michaelisMenten_nonvacuity_witness`.

## Source correspondence

`Pezzella_Cacace_Oliviero.tex` (`arXiv:2501.13085v1`), lines 186–195, 267–329:
- Eq. (1.3): `pds_pos_and_totalMass_eq`.
- Theorem 2: `cpds_mem_nonnegOrthant`, `exists_exp_lower_bound_cpds`,
  `isPositiveCPDS_of_nonneg_modulation`, `cpds_eq_zero_of_initial_zero`,
  `erratum_thm2_positivity_counterexample`.
- Theorem 3, Eq. (2.10):
  `isConservativeCPDS_of_trace_eq_zero_on_nonnegOrthant`, `isConservativeCPDS_of_trace_eq_zero`,
  `cpds_mem_omegaZeroBox_of_trace_eq_zero`, `cpds_pos_and_lt_totalMass_of_trace_eq_zero`,
  `cpds_mem_massSimplex_of_trace_eq_zero`, `cpds_mem_invariantSubsimplex_of_trace_eq_zero`,
  `isConservativeCPDS_of_transpose`, `erratum_thm3_omegaZeroBox_not_positivelyInvariant`.

## Formalization notes

Documented in `README.md#formalization-notes`:
1. Theorem 2 (lines 270–292): negative off-diagonal modulation entries
   $\mathcal{P}_{ij}(\bm{a}) < 0$ ($i \ne j$) violate positivity even when
   $\mathcal{P}(\bm{a}) = \mathcal{D}^{\mathsf{T}}(\bm{a})$
   (`erratum_thm2_positivity_counterexample`); sharply repaired under
   `∀ a ∈ A, ∀ i j, i ≠ j → 0 ≤ Pc a i j` (`isPositiveCPDS_of_nonneg_modulation`).
2. Theorem 3 (line 309) and Eq. (1.2): for $N > 1$, the hypercube
   $\Omega_0 = [0, \bm{e}^{\mathsf{T}}\bm{y}^0]^N$ is exited by trajectories starting at points
   of mass $> \bm{e}^{\mathsf{T}}\bm{y}^0$ (`erratum_thm3_omegaZeroBox_not_positivelyInvariant`),
   whereas trajectories from $\bm{y}^0 \ge \bm{0}$ stay in $\Omega_0$ and `invariantSubsimplex y₀`
   is genuinely positively invariant (`cpds_mem_invariantSubsimplex_of_trace_eq_zero`).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Elementwise NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2501_13085

/-! ### 5. Positivity of CPDS, orthant invariance, and Erratum 1 disproof -/

section Positivity

private lemma ac_coord {N : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hy : AbsolutelyContinuousOnInterval y a b) (i : Fin N) :
    AbsolutelyContinuousOnInterval (fun s ↦ y s i) a b :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval hy

private lemma hasDerivAt_coord {N : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin N)}
    {v : EuclideanSpace ℝ (Fin N)} {s : ℝ} (hy : HasDerivAt y v s) (i : Fin N) :
    HasDerivAt (fun r ↦ y r i) (v i) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hy

private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0 <;> simp [h0, abs_nonneg]
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
        ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]; exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev

private lemma contDiff_sq_min_zero : ContDiff ℝ 1 (fun s : ℝ ↦ (min s 0) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_sq_min_zero r).differentiableAt, ?_⟩
  rw [show deriv (fun s : ℝ ↦ (min s 0) ^ 2) = fun r ↦ 2 * min r 0 from
    funext fun r ↦ (hasDerivAt_sq_min_zero r).deriv]
  exact continuous_const.mul (continuous_id.min continuous_const)

private lemma absolutelyContinuousOnInterval_finset_sum {ι : Type*} (s : Finset ι)
    {g : ι → ℝ → ℝ} {a b : ℝ} (hg : ∀ i ∈ s, AbsolutelyContinuousOnInterval (g i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, g i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Boundary inwardness of `cpdsField` under off-diagonal nonnegativity of `Pc a`. -/
theorem cpdsField_nonneg_of_coord_zero {N M : ℕ}
    {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ} (hPDS : IsPDSRateSystem P D)
    (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ) {a : EuclideanSpace ℝ (Fin M)}
    (hPc_nonneg : ∀ i j : Fin N, i ≠ j → 0 ≤ Pc a i j)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ODE.nonnegOrthant (Fin N))
    {i : Fin N} (hxi : x i = 0) : 0 ≤ cpdsField P D Pc Dc x a i := by
  rw [cpdsField_apply]; refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [hPDS.D_eq_zero_of_coord_zero hx hxi j, zero_mul, sub_zero]
  by_cases hij : i = j
  · subst hij; rw [hPDS.diag_zero_P hx i, zero_mul]
  · exact mul_nonneg (hPDS.apply_nonneg_P hx i j) (hPc_nonneg i j hij)

section PositivityTheorems

variable {N M : ℕ} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
  {A : Set (EuclideanSpace ℝ (Fin M))} {LP LD : ℝ≥0}

/-- Forward invariance of `ODE.nonnegOrthant (Fin N)` for CPDS trajectories under off-diagonal
nonnegativity of `Pc`. -/
theorem cpds_mem_nonnegOrthant (hPDS : IsPDSRateSystem P D)
    (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hPc_nonneg : ∀ a ∈ A, ∀ i j : Fin N, i ≠ j → 0 ≤ Pc a i j)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin N))
    {α : ℝ → EuclideanSpace ℝ (Fin M)} (hα : α ∈ Dynamics.admissibleControls A)
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y)
    {t : ℝ} (ht : t₀ ≤ t) : y t ∈ ODE.nonnegOrthant (Fin N) := by
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  let E : ℝ → ℝ := fun s ↦ ∑ i : Fin N, (min (y s i) 0) ^ 2
  have hE_ac : AbsolutelyContinuousOnInterval E t₀ t :=
    absolutelyContinuousOnInterval_finset_sum Finset.univ fun i _ ↦
      (ac_coord (hy.absolutelyContinuousOnInterval ht) i).comp_of_contDiffAt
        fun _ _ ↦ contDiff_sq_min_zero.contDiffAt
  have hE_cont : ContinuousOn E (Icc t₀ t) := uIcc_of_le ht ▸ hE_ac.continuousOn
  have hE_t₀ : E t₀ = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [hy.initial, min_eq_right (ODE.mem_nonnegOrthant_iff.mp hy₀ i), zero_pow two_ne_zero]
  have hd_le : ∀ᵐ s ∂volume.restrict (Icc t₀ t), deriv E s ≤ (2 * (K : ℝ)) * E s := by
    filter_upwards [hy.ae_hasDerivAt ht, ae_restrict_mem measurableSet_Icc] with s hys hs
    have hti (i : Fin N) : HasDerivAt (fun r ↦ (min (y r i) 0) ^ 2)
        (2 * min (y s i) 0 * cpdsField P D Pc Dc (y s) (α s) i) s := by
      simpa only [Function.comp_def, mul_assoc] using
        (hasDerivAt_sq_min_zero (y s i)).comp s (hasDerivAt_coord hys i)
    have hdE : HasDerivAt E
        (2 * ∑ i : Fin N, min (y s i) 0 * cpdsField P D Pc Dc (y s) (α s) i) s := by
      simpa only [Finset.mul_sum, mul_assoc] using HasDerivAt.fun_sum fun i _ ↦ hti i
    rw [hdE.deriv]
    let yPos : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ max (y s i) 0)
    have hyPos : yPos ∈ ODE.nonnegOrthant (Fin N) :=
      ODE.mem_nonnegOrthant_iff.mpr fun _ ↦ le_max_right _ _
    have hdiff (i : Fin N) : (y s - yPos) i = min (y s i) 0 := by
      change y s i - max (y s i) 0 = min (y s i) 0
      rcases le_total (y s i) 0 with h | h <;> simp [h]
    have hnorm_sq : ‖y s - yPos‖ ^ 2 = E s := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiff]
    have hαs : α s ∈ A := hα.2 s (ht₀.trans hs.1)
    have hsum_le : ∑ i : Fin N, min (y s i) 0 * cpdsField P D Pc Dc (y s) (α s) i ≤
        ⟪y s - yPos, cpdsField P D Pc Dc (y s) (α s) - cpdsField P D Pc Dc yPos (α s)⟫ := by
      calc ∑ i : Fin N, min (y s i) 0 * cpdsField P D Pc Dc (y s) (α s) i
          ≤ ∑ i : Fin N, min (y s i) 0 *
              (cpdsField P D Pc Dc (y s) (α s) i - cpdsField P D Pc Dc yPos (α s) i) :=
            Finset.sum_le_sum fun i _ ↦ by
              have hterm : min (y s i) 0 * cpdsField P D Pc Dc yPos (α s) i ≤ 0 := by
                rcases lt_or_ge (y s i) 0 with hlt | hge
                · exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _)
                    (cpdsField_nonneg_of_coord_zero hPDS Pc Dc (hPc_nonneg (α s) hαs)
                      hyPos (max_eq_right hlt.le))
                · rw [min_eq_right hge, zero_mul]
              linarith
        _ = ⟪y s - yPos, cpdsField P D Pc Dc (y s) (α s) - cpdsField P D Pc Dc yPos (α s)⟫ := by
            rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
              rw [RCLike.inner_apply, conj_trivial, hdiff i, PiLp.sub_apply, mul_comm]
    have hcs : ⟪y s - yPos, cpdsField P D Pc Dc (y s) (α s) - cpdsField P D Pc Dc yPos (α s)⟫ ≤
        (K : ℝ) * E s := by
      calc ⟪y s - yPos, cpdsField P D Pc Dc (y s) (α s) - cpdsField P D Pc Dc yPos (α s)⟫
          ≤ ‖y s - yPos‖ * ‖cpdsField P D Pc Dc (y s) (α s) - cpdsField P D Pc Dc yPos (α s)‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖y s - yPos‖ * ((K : ℝ) * ‖y s - yPos‖) :=
            mul_le_mul_of_nonneg_left
              (by simpa only [dist_eq_norm] using (hF_lip (α s) hαs).dist_le_mul (y s) yPos)
              (norm_nonneg _)
        _ = (K : ℝ) * E s := by rw [← hnorm_sq]; ring
    linarith
  have hgr : ∀ r ∈ Icc t₀ t, E r ≤ 0 + ∫ s in t₀..r, (2 * (K : ℝ)) * E s := fun r hr ↦ by
    have hsub : Icc t₀ r ⊆ Icc t₀ t := Icc_subset_Icc_right hr.2
    have hE_ac_r := hE_ac.mono (by rw [uIcc_of_le hr.1, uIcc_of_le ht]; exact hsub)
    rw [zero_add, ← sub_zero (E r), ← hE_t₀, ← hE_ac_r.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict hr.1 hE_ac_r.intervalIntegrable_deriv
      (((hE_cont.mono hsub).const_mul _).intervalIntegrable_of_Icc hr.1)
      (ae_restrict_of_ae_restrict_of_subset hsub hd_le)
  have hE_le := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hE_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ by positivity) hgr t ⟨ht, le_rfl⟩
  rw [zero_mul] at hE_le
  refine ODE.mem_nonnegOrthant_iff.mpr fun i ↦ min_eq_right_iff.mp (sq_eq_zero_iff.mp ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (le_antisymm hE_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) i (Finset.mem_univ i)

/-- Quantitative exponential lower bound `y₀ i * exp (-μ * (t - t₀)) ≤ y t i` on
`ODE.nonnegOrthant (Fin N)` under off-diagonal nonnegativity of `Pc`. -/
theorem exists_exp_lower_bound_cpds (hPDS : IsPDSRateSystem P D)
    (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hPc_nonneg : ∀ a ∈ A, ∀ i j : Fin N, i ≠ j → 0 ≤ Pc a i j) :
    ∃ μ ≥ 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ y₀ ∈ ODE.nonnegOrthant (Fin N),
      ∀ α ∈ Dynamics.admissibleControls A, ∀ y : ℝ → EuclideanSpace ℝ (Fin N),
        IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y →
          ∀ t : ℝ, t₀ ≤ t → ∀ i : Fin N, y₀ i * Real.exp (-μ * (t - t₀)) ≤ y t i := by
  obtain ⟨Md, hMd⟩ := hA.exists_bound_of_continuousOn hDc
  let dBar : ℝ := max Md 0
  have hd_le (a : _) (ha : a ∈ A) (i j : Fin N) : |Dc a i j| ≤ dBar := by
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_apply_le_norm (Dc a)).trans ((hMd a ha).trans (le_max_left Md 0))
  let μ : ℝ := (N : ℝ) * (LD : ℝ) * dBar
  refine ⟨μ, by positivity, fun t₀ ht₀ y₀ hy₀ α hα y hy t ht i ↦ ?_⟩
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (μ * (s - t₀)) * y s i
  have hexp_cd : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (μ * (s - t₀))) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ t₀ t :=
    (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.comp_of_contDiffAt
      fun _ _ ↦ hexp_cd.contDiffAt).mul (ac_coord (hy.absolutelyContinuousOnInterval ht) i)
  have hd_nonneg : ∀ᵐ s ∂volume.restrict (Icc t₀ t), 0 ≤ deriv Φ s := by
    filter_upwards [hy.ae_hasDerivAt ht, ae_restrict_mem measurableSet_Icc] with s hys hs
    have hys_nn := cpds_mem_nonnegOrthant hPDS hLP hLD hA hPc hDc hPc_nonneg ht₀ hy₀ hα hy hs.1
    have hαs : α s ∈ A := hα.2 s (ht₀.trans hs.1)
    have hflux_ge : -μ * y s i ≤ cpdsField P D Pc Dc (y s) (α s) i := by
      rw [cpdsField_apply]
      have hterm (j : Fin N) : -((LD : ℝ) * dBar * y s i) ≤
          P (y s) i j * Pc (α s) i j - D (y s) i j * Dc (α s) i j := by
        have hprod_nn : 0 ≤ P (y s) i j * Pc (α s) i j := by
          by_cases hij : i = j
          · subst hij; rw [hPDS.diag_zero_P hys_nn i, zero_mul]
          · exact mul_nonneg (hPDS.apply_nonneg_P hys_nn i j) (hPc_nonneg (α s) hαs i j hij)
        have hdest_le : D (y s) i j * Dc (α s) i j ≤ (LD : ℝ) * dBar * y s i := by
          calc D (y s) i j * Dc (α s) i j
              ≤ |D (y s) i j| * |Dc (α s) i j| := by rw [← abs_mul]; exact le_abs_self _
            _ ≤ ((LD : ℝ) * y s i) * dBar :=
                mul_le_mul (hPDS.abs_D_apply_le_mul_coord hLD hys_nn i j) (hd_le (α s) hαs i j)
                  (abs_nonneg _) (mul_nonneg LD.2 (ODE.mem_nonnegOrthant_iff.mp hys_nn i))
            _ = (LD : ℝ) * dBar * y s i := by ring
        linarith
      calc -μ * y s i = ∑ _j : Fin N, -((LD : ℝ) * dBar * y s i) := by
            simp [μ, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ j : Fin N, (P (y s) i j * Pc (α s) i j - D (y s) i j * Dc (α s) i j) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (μ * (r - t₀)))
        (Real.exp (μ * (s - t₀)) * μ) s :=
      (by simpa using ((hasDerivAt_id s).sub_const t₀).const_mul μ :
        HasDerivAt (fun r ↦ μ * (r - t₀)) μ s).exp
    have hΦ_d : HasDerivAt Φ
        (Real.exp (μ * (s - t₀)) * (μ * y s i + cpdsField P D Pc Dc (y s) (α s) i)) s :=
      (hexp_d.mul (hasDerivAt_coord hys i)).congr_deriv (by ring)
    rw [hΦ_d.deriv]; exact mul_nonneg (Real.exp_nonneg _) (by linarith)
  have hint_ge : 0 ≤ Φ t - Φ t₀ := by
    rw [← hΦ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := t₀) (b := t)]
    exact intervalIntegral.integral_mono_ae_restrict ht intervalIntegrable_const
      hΦ_ac.intervalIntegrable_deriv hd_nonneg
  have hle : y₀ i ≤ Real.exp (μ * (t - t₀)) * y t i := by
    have hΦ0 : Φ t₀ = y₀ i := by simp [Φ, hy.initial]
    linarith
  calc y₀ i * Real.exp (-μ * (t - t₀))
      ≤ (Real.exp (μ * (t - t₀)) * y t i) * Real.exp (-μ * (t - t₀)) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    _ = y t i * (Real.exp (μ * (t - t₀)) * Real.exp (-μ * (t - t₀))) := by ring
    _ = y t i := by
        rw [← Real.exp_add, show μ * (t - t₀) + -μ * (t - t₀) = 0 by ring,
          Real.exp_zero, mul_one]

/-- Positivity of CPDS under `IsPDSRateSystem P D`, Lipschitz `P, D`, compact `A`, continuous
`Pc, Dc`, and off-diagonal nonnegativity `i ≠ j → 0 ≤ Pc a i j` on `A`. -/
theorem isPositiveCPDS_of_nonneg_modulation (hPDS : IsPDSRateSystem P D)
    (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hPc_nonneg : ∀ a ∈ A, ∀ i j : Fin N, i ≠ j → 0 ≤ Pc a i j) :
    IsPositiveCPDS P D Pc Dc A := by
  obtain ⟨μ, _, hlow⟩ := exists_exp_lower_bound_cpds hPDS hLP hLD hA hPc hDc hPc_nonneg
  intro t₀ ht₀ y₀ hy₀ α hα y hy t ht i
  exact lt_of_lt_of_le (mul_pos (hy₀ i) (Real.exp_pos _))
    (hlow t₀ ht₀ y₀ (ODE.mem_nonnegOrthant_iff.mpr fun j ↦ (hy₀ j).le) α hα y hy t ht i)

/-- Under `IsPDSRateSystem P D`, the constant zero trajectory solves the CPDS from `y₀ = 0`. -/
theorem isCPDSSolutionOn_zero (hPDS : IsPDSRateSystem P D)
    (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin M)) (t₀ : ℝ) :
    IsCPDSSolutionOn P D Pc Dc α t₀ 0 (fun _ ↦ 0) :=
  ⟨rfl, fun _ _ ↦
    ⟨(LipschitzWith.const (0 : EuclideanSpace ℝ (Fin N)))
      |>.lipschitzOnWith.absolutelyContinuousOnInterval,
     Eventually.of_forall fun s ↦ by
       rw [cpdsField_zero_of_isPDSRateSystem hPDS Pc Dc (α s)]; exact hasDerivAt_const s 0⟩⟩

/-- Origin equilibrium property: `y₀ = 0 → y t = 0` for all `t ≥ t₀`. -/
theorem cpds_eq_zero_of_initial_zero (hPDS : IsPDSRateSystem P D)
    (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {α : ℝ → EuclideanSpace ℝ (Fin M)}
    (hα : α ∈ Dynamics.admissibleControls A)
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : IsCPDSSolutionOn P D Pc Dc α t₀ 0 y)
    {t : ℝ} (ht : t₀ ≤ t) : y t = 0 :=
  (eqOn_controlledSol_of_isCPDSSolutionOn hLP hLD hA hPc hDc ht₀ hα hy ht).trans
    (eqOn_controlledSol_of_isCPDSSolutionOn hLP hLD hA hPc hDc ht₀ hα
      (isCPDSSolutionOn_zero hPDS Pc Dc α t₀) ht).symm

end PositivityTheorems

private noncomputable def clampTwo (r : ℝ) : ℝ := (Set.projIcc (0 : ℝ) 2 (by norm_num) r : ℝ)
private lemma clampTwo_bounds (r : ℝ) : 0 ≤ clampTwo r ∧ clampTwo r ≤ 2 :=
  (Set.projIcc (0 : ℝ) 2 (by norm_num) r).2
private lemma clampTwo_zero : clampTwo 0 = 0 := by simp [clampTwo]
private lemma clampTwo_of_mem {r : ℝ} (hr : r ∈ Icc 0 2) : clampTwo r = r := by
  simp [clampTwo, Set.projIcc_of_mem _ hr]
private lemma clampTwo_of_two_le {r : ℝ} (hr : 2 ≤ r) : clampTwo r = 2 := by
  simp [clampTwo, Set.projIcc_of_right_le _ hr]
private lemma abs_clampTwo_sub_le (a b : ℝ) : |clampTwo a - clampTwo b| ≤ |a - b| := by
  simpa [clampTwo, Subtype.dist_eq, Real.dist_eq] using
    (LipschitzWith.projIcc (by norm_num : (0 : ℝ) ≤ 2)).dist_le_mul a b

private noncomputable def singleEdgeP (r c : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = r ∧ j = c then clampTwo (x c) else 0

private lemma isPDSRateSystem_and_lipschitz_singleEdge {r c : Fin 2} (hrc : r ≠ c) :
    IsPDSRateSystem (singleEdgeP r c) (fun x ↦ (singleEdgeP r c x)ᵀ) ∧
      LipschitzWith 1 (singleEdgeP r c) ∧ LipschitzWith 1 (fun x ↦ (singleEdgeP r c x)ᵀ) := by
  have hLP : LipschitzWith 1 (singleEdgeP r c) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Matrix.norm_le_iff (norm_nonneg _)]
    intro i j; simp only [singleEdgeP, Matrix.sub_apply, Matrix.of_apply]; split_ifs
    · rw [Real.norm_eq_abs]
      exact (abs_clampTwo_sub_le (x c) (y c)).trans
        (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) c)
    · simp [norm_nonneg]
  have hLD : LipschitzWith 1 (fun x ↦ (singleEdgeP r c x)ᵀ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, show (singleEdgeP r c x)ᵀ - (singleEdgeP r c y)ᵀ =
        (singleEdgeP r c x - singleEdgeP r c y)ᵀ by ext; simp,
        Matrix.norm_transpose, ← dist_eq_norm]
      exact hLP.dist_le_mul x y
  have hP_nn (x : EuclideanSpace ℝ (Fin 2)) : (singleEdgeP r c x).IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]; intro i j; simp only [singleEdgeP, Matrix.of_apply]
    split_ifs <;> [exact (clampTwo_bounds (x c)).1; exact le_rfl]
  refine ⟨⟨⟨fun x _ ↦ ⟨hP_nn x, (hP_nn x).transpose⟩,
      hLP.continuous.continuousOn, hLD.continuous.continuousOn⟩,
    fun _ _ ↦ by simp, fun _ _ i ↦ ?_, fun _ _ _ _ hxj ↦ ?_⟩, hLP, hLD⟩
  · have hne : ¬ (i = r ∧ i = c) := fun ⟨h1, h2⟩ ↦ hrc (h1.symm.trans h2)
    simp [singleEdgeP, hne]
  · simp only [singleEdgeP, Matrix.of_apply]; split_ifs with hij
    · rw [hij.2] at hxj; rw [hxj, clampTwo_zero]
    · rfl

/-- Counterexample showing that without off-diagonal nonnegativity of `Pc`, a conservative
Lipschitz CPDS on `N = 2`, `M = 1` satisfying `IsPDSRateSystem P D` and `Pc a = (Dc a)ᵀ` sends a
strictly positive initial state `y₀ = (1, 2)` to `y(1) = (-1, 4)`. -/
theorem erratum_thm2_positivity_counterexample :
    ∃ (P D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (Pc Dc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
      (A : Set (EuclideanSpace ℝ (Fin 1))) (LP LD : ℝ≥0),
      IsPDSRateSystem P D ∧ LipschitzWith LP P ∧ LipschitzWith LD D ∧
      IsCompact A ∧ A.Nonempty ∧ ContinuousOn Pc A ∧ ContinuousOn Dc A ∧
      (∀ a ∈ A, Pc a = (Dc a)ᵀ) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ∀ a ∈ A, (P x * ((Pc a)ᵀ - Dc a)).trace = 0) ∧
      ¬ IsPositiveCPDS P D Pc Dc A := by
  let P := singleEdgeP 0 1
  let D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ (P x)ᵀ
  let negOne : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ -1
  let Pc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ negOne
  let Dc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ negOne
  obtain ⟨hPDS, hLP, hLD⟩ := isPDSRateSystem_and_lipschitz_singleEdge (by decide : (0 : Fin 2) ≠ 1)
  refine ⟨P, D, Pc, Dc, {0}, 1, 1, hPDS, hLP, hLD, isCompact_singleton, ⟨0, mem_singleton 0⟩,
    continuousOn_const, continuousOn_const, fun _ _ ↦ by ext; simp [Pc, Dc, negOne],
    fun _ _ _ ↦ by
      rw [show (Pc 0)ᵀ = Dc 0 by ext; simp [Pc, Dc, negOne], sub_self,
        Matrix.mul_zero, Matrix.trace_zero], ?_⟩
  intro hpos
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 2]
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ y₀ + t • v
  have hy₀_pos : ∀ i : Fin 2, 0 < y₀ i := fun i ↦ by
    fin_cases i <;> (change (0 : ℝ) < _; simp [y₀])
  have hy_lip : LipschitzWith (‖v‖₊) y := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [dist_eq_norm, Real.dist_eq,
      show y t₁ - y t₂ = (t₁ - t₂) • v by simp only [y, sub_smul]; abel,
      norm_smul, Real.norm_eq_abs, coe_nnNorm, mul_comm]
  have hy_sol : IsCPDSSolutionOn P D Pc Dc (fun _ ↦ 0) 0 y₀ y := by
    refine ⟨by simp [y], fun T _ ↦ ⟨hy_lip.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hclamp : clampTwo (y t 1) = 2 :=
      clampTwo_of_two_le (by change 2 ≤ 2 + t * 2; linarith [ht.1])
    have hfield : cpdsField P D Pc Dc (y t) 0 = v := by
      ext i; fin_cases i <;> simp [P, singleEdgeP, D, Pc, Dc, negOne, hclamp, v, Function.swap]
    rw [hfield]; simpa [y, one_smul] using ((hasDerivAt_id t).smul_const v).const_add y₀
  have h1 := hpos 0 le_rfl y₀ hy₀_pos (fun _ ↦ 0)
    (Dynamics.const_mem_admissibleControls (mem_singleton 0)) y hy_sol 1 zero_le_one 0
  have hy10 : y 1 0 = -1 := by change (1 : ℝ) + 1 * (-2) = -1; norm_num
  linarith

end Positivity

/-! ### 6. Conservativity, trajectory confinement, subsimplex invariance, and Erratum 2 disproof -/

section Conservativity

section ConservativityTheorems

variable {N M : ℕ} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
  {A : Set (EuclideanSpace ℝ (Fin M))} {LP LD : ℝ≥0}

/-- Conservativity of CPDS under off-diagonal nonnegativity of `Pc` and trace balance
`(P x * ((Pc a)ᵀ - Dc a)).trace = 0` on `ODE.nonnegOrthant (Fin N)`. -/
theorem isConservativeCPDS_of_trace_eq_zero_on_nonnegOrthant
    (hPDS : IsPDSRateSystem P D) (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hPc_nonneg : ∀ a ∈ A, ∀ i j : Fin N, i ≠ j → 0 ≤ Pc a i j)
    (h_trace : ∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ a ∈ A, (P x * ((Pc a)ᵀ - Dc a)).trace = 0) :
    IsConservativeCPDS P D Pc Dc A := by
  intro t₀ ht₀ y₀ hy₀ α hα y hy t ht
  let m : ℝ → ℝ := fun s ↦ totalMass (y s)
  have hm_ac : AbsolutelyContinuousOnInterval m t₀ t :=
    absolutelyContinuousOnInterval_finset_sum Finset.univ fun i _ ↦
      ac_coord (hy.absolutelyContinuousOnInterval ht) i
  have hd_zero : ∀ᵐ s, s ∈ uIoc t₀ t → deriv m s = 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hy.ae_hasDerivAt ht)] with s hys hmem
    rw [uIoc_of_le ht] at hmem
    have hs : s ∈ Icc t₀ t := ⟨hmem.1.le, hmem.2⟩
    have hys_nn := cpds_mem_nonnegOrthant hPDS hLP hLD hA hPc hDc hPc_nonneg ht₀ hy₀ hα hy hs.1
    rw [(hasDerivAt_totalMass (hys hs)).deriv,
      totalMass_cpdsField_eq_trace Pc Dc (α s) (hPDS.transpose_eq hys_nn)]
    exact h_trace (y s) hys_nn (α s) (hα.2 s (ht₀.trans hs.1))
  calc totalMass (y t) - totalMass y₀ = m t - m t₀ := by simp [m, hy.initial]
    _ = ∫ s in t₀..t, deriv m s := hm_ac.integral_deriv_eq_sub.symm
    _ = ∫ _s in t₀..t, (0 : ℝ) := intervalIntegral.integral_congr_ae hd_zero
    _ = 0 := intervalIntegral.integral_zero

/-- Conservativity of CPDS under global trace balance `(P x * ((Pc a)ᵀ - Dc a)).trace = 0`. -/
theorem isConservativeCPDS_of_trace_eq_zero
    (hPDS : IsPDSRateSystem P D) (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hPc_nonneg : ∀ a ∈ A, ∀ i j : Fin N, i ≠ j → 0 ≤ Pc a i j)
    (h_trace : ∀ x : EuclideanSpace ℝ (Fin N), ∀ a ∈ A, (P x * ((Pc a)ᵀ - Dc a)).trace = 0) :
    IsConservativeCPDS P D Pc Dc A :=
  isConservativeCPDS_of_trace_eq_zero_on_nonnegOrthant hPDS hLP hLD hA hPc hDc hPc_nonneg
    fun x _ a ha ↦ h_trace x a ha

/-- Trajectory confinement to `omegaZeroBox y₀` for conservative CPDS starting at `y₀ ≥ 0`. -/
theorem cpds_mem_omegaZeroBox_of_trace_eq_zero
    (hPDS : IsPDSRateSystem P D) (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hPc_nonneg : ∀ a ∈ A, ∀ i j : Fin N, i ≠ j → 0 ≤ Pc a i j)
    (h_trace : ∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ a ∈ A, (P x * ((Pc a)ᵀ - Dc a)).trace = 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin N))
    {α : ℝ → EuclideanSpace ℝ (Fin M)} (hα : α ∈ Dynamics.admissibleControls A)
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y)
    {t : ℝ} (ht : t₀ ≤ t) : y t ∈ omegaZeroBox y₀ := by
  have hyt_nn := cpds_mem_nonnegOrthant hPDS hLP hLD hA hPc hDc hPc_nonneg ht₀ hy₀ hα hy ht
  have hmass := (isConservativeCPDS_of_trace_eq_zero_on_nonnegOrthant hPDS hLP hLD hA hPc hDc
    hPc_nonneg h_trace).totalMass_eq ht₀ hy₀ hα hy ht
  exact fun i ↦ ⟨ODE.mem_nonnegOrthant_iff.mp hyt_nn i, hmass ▸ apply_le_totalMass hyt_nn i⟩

/-- Strict interior box confinement `0 < y t i ∧ y t i < totalMass y₀` when `1 < N` and `y₀ > 0`. -/
theorem cpds_pos_and_lt_totalMass_of_trace_eq_zero (hN : 1 < N)
    (hPDS : IsPDSRateSystem P D) (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hPc_nonneg : ∀ a ∈ A, ∀ i j : Fin N, i ≠ j → 0 ≤ Pc a i j)
    (h_trace : ∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ a ∈ A, (P x * ((Pc a)ᵀ - Dc a)).trace = 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : ∀ i : Fin N, 0 < y₀ i)
    {α : ℝ → EuclideanSpace ℝ (Fin M)} (hα : α ∈ Dynamics.admissibleControls A)
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y)
    {t : ℝ} (ht : t₀ ≤ t) (i : Fin N) : 0 < y t i ∧ y t i < totalMass y₀ := by
  have hpos := isPositiveCPDS_of_nonneg_modulation hPDS hLP hLD hA hPc hDc hPc_nonneg
    t₀ ht₀ y₀ hy₀ α hα y hy t ht
  have hmass := (isConservativeCPDS_of_trace_eq_zero_on_nonnegOrthant hPDS hLP hLD hA hPc hDc
    hPc_nonneg h_trace).totalMass_eq ht₀ (ODE.mem_nonnegOrthant_iff.mpr fun j ↦ (hy₀ j).le) hα hy ht
  exact ⟨hpos i, hmass ▸ apply_lt_totalMass_of_pos hN hpos i⟩

/-- Forward invariance of `ODE.massSimplex (Fin N) C` for conservative CPDS. -/
theorem cpds_mem_massSimplex_of_trace_eq_zero
    (hPDS : IsPDSRateSystem P D) (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hPc_nonneg : ∀ a ∈ A, ∀ i j : Fin N, i ≠ j → 0 ≤ Pc a i j)
    (h_trace : ∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ a ∈ A, (P x * ((Pc a)ᵀ - Dc a)).trace = 0)
    {C t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin N) C)
    {α : ℝ → EuclideanSpace ℝ (Fin M)} (hα : α ∈ Dynamics.admissibleControls A)
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : IsCPDSSolutionOn P D Pc Dc α t₀ x₀ y)
    {t : ℝ} (ht : t₀ ≤ t) : y t ∈ ODE.massSimplex (Fin N) C := by
  have hx₀_nn := ODE.massSimplex_subset_nonnegOrthant (Fin N) C hx₀
  have hyt_nn := cpds_mem_nonnegOrthant hPDS hLP hLD hA hPc hDc hPc_nonneg ht₀ hx₀_nn hα hy ht
  have hmass := (isConservativeCPDS_of_trace_eq_zero_on_nonnegOrthant hPDS hLP hLD hA hPc hDc
    hPc_nonneg h_trace).totalMass_eq ht₀ hx₀_nn hα hy ht
  exact ODE.mem_massSimplex_iff.mpr
    ⟨ODE.mem_nonnegOrthant_iff.mp hyt_nn, hmass.trans (ODE.mem_massSimplex_iff.mp hx₀).2⟩

/-- Forward invariance of `invariantSubsimplex y₀` (and inclusion in `omegaZeroBox y₀`) for every
trajectory starting at `x₀ ∈ invariantSubsimplex y₀`. -/
theorem cpds_mem_invariantSubsimplex_of_trace_eq_zero
    (hPDS : IsPDSRateSystem P D) (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hPc_nonneg : ∀ a ∈ A, ∀ i j : Fin N, i ≠ j → 0 ≤ Pc a i j)
    (h_trace : ∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ a ∈ A, (P x * ((Pc a)ᵀ - Dc a)).trace = 0)
    {y₀ : EuclideanSpace ℝ (Fin N)} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ invariantSubsimplex y₀)
    {α : ℝ → EuclideanSpace ℝ (Fin M)} (hα : α ∈ Dynamics.admissibleControls A)
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : IsCPDSSolutionOn P D Pc Dc α t₀ x₀ y)
    {t : ℝ} (ht : t₀ ≤ t) : y t ∈ invariantSubsimplex y₀ ∧ y t ∈ omegaZeroBox y₀ := by
  have hx₀_nn := invariantSubsimplex_subset_nonnegOrthant y₀ hx₀
  have hyt_nn := cpds_mem_nonnegOrthant hPDS hLP hLD hA hPc hDc hPc_nonneg ht₀ hx₀_nn hα hy ht
  have hmass := (isConservativeCPDS_of_trace_eq_zero_on_nonnegOrthant hPDS hLP hLD hA hPc hDc
    hPc_nonneg h_trace).totalMass_eq ht₀ hx₀_nn hα hy ht
  have hsub : y t ∈ invariantSubsimplex y₀ :=
    ⟨ODE.mem_nonnegOrthant_iff.mp hyt_nn, hmass.le.trans hx₀.2⟩
  exact ⟨hsub, invariantSubsimplex_subset_omegaZeroBox y₀ hsub⟩

/-- Transposition conservativity criterion: `Pc a = (Dc a)ᵀ` on `A` implies `IsConservativeCPDS`. -/
theorem isConservativeCPDS_of_transpose
    (hPDS : IsPDSRateSystem P D) (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hPc_nonneg : ∀ a ∈ A, ∀ i j : Fin N, i ≠ j → 0 ≤ Pc a i j)
    (hPcDc : ∀ a ∈ A, Pc a = (Dc a)ᵀ) : IsConservativeCPDS P D Pc Dc A :=
  isConservativeCPDS_of_trace_eq_zero hPDS hLP hLD hA hPc hDc hPc_nonneg fun _ a ha ↦ by
    rw [hPcDc a ha, Matrix.transpose_transpose, sub_self, Matrix.mul_zero, Matrix.trace_zero]

end ConservativityTheorems

/-- Uncontrolled PDS positivity and mass conservation under `IsPDSRateSystem P D` and Lipschitz
`P, D`. -/
theorem pds_pos_and_totalMass_eq {N : ℕ}
    {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ} {LP LD : ℝ≥0}
    (hPDS : IsPDSRateSystem P D) (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    (∀ y₀ : EuclideanSpace ℝ (Fin N), (∀ i : Fin N, 0 < y₀ i) →
      ∀ y : ℝ → EuclideanSpace ℝ (Fin N), IsPDSSolutionOn P D t₀ y₀ y →
        ∀ t ≥ t₀, ∀ i : Fin N, 0 < y t i) ∧
    (∀ y₀ ∈ ODE.nonnegOrthant (Fin N),
      ∀ y : ℝ → EuclideanSpace ℝ (Fin N), IsPDSSolutionOn P D t₀ y₀ y →
        ∀ t ≥ t₀, totalMass (y t) = totalMass y₀ ∧ y t ∈ omegaZeroBox y₀) := by
  let oneMat : EuclideanSpace ℝ (Fin 1) → Matrix (Fin N) (Fin N) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  have hα : (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) ∈
      Dynamics.admissibleControls ({0} : Set (EuclideanSpace ℝ (Fin 1))) :=
    Dynamics.const_mem_admissibleControls (mem_singleton 0)
  have hPc_nn : ∀ a ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1))),
      ∀ i j : Fin N, i ≠ j → 0 ≤ oneMat a i j := fun _ _ _ _ _ ↦ zero_le_one
  have htr : ∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ a ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1))),
      (P x * ((oneMat a)ᵀ - oneMat a)).trace = 0 := fun _ _ a _ ↦ by
    rw [show (oneMat a)ᵀ = oneMat a by ext; simp [oneMat], sub_self,
      Matrix.mul_zero, Matrix.trace_zero]
  refine ⟨fun y₀ hy₀ y hy t ht i ↦ ?_, fun y₀ hy₀ y hy t ht ↦ ?_⟩
  · exact isPositiveCPDS_of_nonneg_modulation hPDS hLP hLD isCompact_singleton
      continuousOn_const continuousOn_const hPc_nn t₀ ht₀ y₀ hy₀ (fun _ ↦ 0) hα y
      ((isPDSSolutionOn_iff_isCPDSSolutionOn_const_one P D t₀ y₀ y).mp hy) t ht i
  · have hy_c := (isPDSSolutionOn_iff_isCPDSSolutionOn_const_one P D t₀ y₀ y).mp hy
    exact ⟨(isConservativeCPDS_of_trace_eq_zero_on_nonnegOrthant hPDS hLP hLD isCompact_singleton
        continuousOn_const continuousOn_const hPc_nn htr).totalMass_eq ht₀ hy₀ hα hy_c ht,
      cpds_mem_omegaZeroBox_of_trace_eq_zero hPDS hLP hLD isCompact_singleton
        continuousOn_const continuousOn_const hPc_nn htr ht₀ hy₀ hα hy_c ht⟩

/-- Counterexample showing that for `N = 2` (`1 < 2`), the literal hypercube `omegaZeroBox y₀` is
not positively invariant for a positive conservative CPDS: with `y₀ = (1, 0)` and
`x₀ = (1, 1) ∈ omegaZeroBox y₀`, `x(t) = (exp(-t), 2 - exp(-t))` exits `omegaZeroBox y₀` for all
`t > 0`. -/
theorem erratum_thm3_omegaZeroBox_not_positivelyInvariant :
    ∃ (P D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (Pc Dc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
      (A : Set (EuclideanSpace ℝ (Fin 1))) (LP LD : ℝ≥0)
      (y₀ x₀ : EuclideanSpace ℝ (Fin 2))
      (α : ℝ → EuclideanSpace ℝ (Fin 1)) (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsPDSRateSystem P D ∧ LipschitzWith LP P ∧ LipschitzWith LD D ∧
      IsCompact A ∧ A.Nonempty ∧ ContinuousOn Pc A ∧ ContinuousOn Dc A ∧
      (∀ a ∈ A, ∀ i j : Fin 2, i ≠ j → 0 ≤ Pc a i j) ∧ (∀ a ∈ A, Pc a = (Dc a)ᵀ) ∧
      IsPositiveCPDS P D Pc Dc A ∧ IsConservativeCPDS P D Pc Dc A ∧
      y₀ ∈ ODE.nonnegOrthant (Fin 2) ∧ x₀ ∈ omegaZeroBox y₀ ∧
      α ∈ Dynamics.admissibleControls A ∧ IsCPDSSolutionOn P D Pc Dc α 0 x₀ x ∧
      ∀ t > 0, x t ∉ omegaZeroBox y₀ := by
  let P := singleEdgeP 1 0
  let D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦ (P z)ᵀ
  let oneMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let Pc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ oneMat
  let Dc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ oneMat
  obtain ⟨hPDS, hLP, hLD⟩ := isPDSRateSystem_and_lipschitz_singleEdge (by decide : (1 : Fin 2) ≠ 0)
  have hPc_nn : ∀ a ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1))),
      ∀ i j : Fin 2, i ≠ j → 0 ≤ Pc a i j := fun _ _ _ _ _ ↦ zero_le_one
  have hPcDc : ∀ a ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1))), Pc a = (Dc a)ᵀ :=
    fun _ _ ↦ by ext; simp [Pc, Dc, oneMat]
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let base : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ base + Real.exp (-t) • e₀
  have hy₀_nn : y₀ ∈ ODE.nonnegOrthant (Fin 2) :=
    ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by fin_cases i <;> (change (0 : ℝ) ≤ _; simp [y₀])
  have hmass1 : totalMass y₀ = 1 := by simp [y₀, totalMass_toLp, Fin.sum_univ_two]
  have hx₀_box : x₀ ∈ omegaZeroBox y₀ := fun i ↦ by
    rw [hmass1]; fin_cases i <;> (change 0 ≤ _ ∧ _ ≤ (1 : ℝ); simp [x₀])
  have hx_sol : IsCPDSSolutionOn P D Pc Dc (fun _ ↦ 0) 0 x₀ x := by
    refine ⟨by ext i; fin_cases i <;> simp [x, x₀, base, e₀]; norm_num, fun T _ ↦ ?_⟩
    have hx_cd : ContDiff ℝ 1 x :=
      contDiff_const.add ((Real.contDiff_exp.comp contDiff_id.neg).smul contDiff_const)
    refine ⟨LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.comp_of_contDiffAt
      fun _ _ ↦ hx_cd.contDiffAt, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hexp_mem : Real.exp (-t) ∈ Icc (0 : ℝ) 2 :=
      ⟨(Real.exp_pos _).le, (Real.exp_le_one_iff.mpr (by linarith [ht.1])).trans (by norm_num)⟩
    have hclamp : clampTwo (x t 0) = Real.exp (-t) := by
      rw [show x t 0 = Real.exp (-t) by simp [x, base, e₀], clampTwo_of_mem hexp_mem]
    have hfield : cpdsField P D Pc Dc (x t) 0 = (-Real.exp (-t)) • e₀ := by
      ext i; fin_cases i <;> simp [P, singleEdgeP, D, Pc, Dc, oneMat, hclamp, e₀, Function.swap]
    rw [hfield]
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [mul_comm] using (hasDerivAt_id t).neg.exp
    simpa [x] using (hd_exp.smul_const e₀).const_add base
  refine ⟨P, D, Pc, Dc, {0}, 1, 1, y₀, x₀, fun _ ↦ 0, x, hPDS, hLP, hLD, isCompact_singleton,
    ⟨0, mem_singleton 0⟩, continuousOn_const, continuousOn_const, hPc_nn, hPcDc,
    isPositiveCPDS_of_nonneg_modulation hPDS hLP hLD isCompact_singleton
      continuousOn_const continuousOn_const hPc_nn,
    isConservativeCPDS_of_transpose hPDS hLP hLD isCompact_singleton
      continuousOn_const continuousOn_const hPc_nn hPcDc,
    hy₀_nn, hx₀_box, Dynamics.const_mem_admissibleControls (mem_singleton 0), hx_sol,
    fun t ht hmem ↦ ?_⟩
  have hxt1 : x t 1 = 2 - Real.exp (-t) := by change 2 + Real.exp (-t) * (-1) = _; ring
  linarith [(hmem 1).2, Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)]

end Conservativity

/-! ### 7. Joint intended-domain non-vacuity witness (`N = 3` Michaelis–Menten CPDS) -/

section NonVacuity

private noncomputable def mmEnz (r : ℝ) : ℝ := 1 - (Set.projIcc (0 : ℝ) 1 zero_le_one r : ℝ)
private lemma mmEnz_bounds (r : ℝ) : 0 ≤ mmEnz r ∧ mmEnz r ≤ 1 := by
  obtain ⟨hb0, hb1⟩ := (Set.projIcc (0 : ℝ) 1 zero_le_one r).2
  exact ⟨by dsimp [mmEnz]; linarith, by dsimp [mmEnz]; linarith⟩
private lemma abs_mmEnz_sub_le (a b : ℝ) : |mmEnz a - mmEnz b| ≤ |a - b| := by
  have h1 : |(Set.projIcc (0 : ℝ) 1 zero_le_one a : ℝ) -
      (Set.projIcc (0 : ℝ) 1 zero_le_one b : ℝ)| ≤ |a - b| := by
    simpa [Subtype.dist_eq, Real.dist_eq] using
      (LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1)).dist_le_mul a b
  simpa only [mmEnz, show (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one a : ℝ)) -
      (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one b : ℝ)) =
      -((Set.projIcc (0 : ℝ) 1 zero_le_one a : ℝ) -
        (Set.projIcc (0 : ℝ) 1 zero_le_one b : ℝ)) by ring, abs_neg] using h1

/-- Joint intended-domain non-vacuity witness: a three-species (`N = 3`) Michaelis–Menten
substrate–complex–product conservative CPDS with compact control interval `A = [1, 2] ⊆ ℝ¹`,
non-constant measurable control `α(t) = 1 + sin(t)²`, and positive initial state
`y₀ = (1/2, 1/4, 1/4)` satisfying all well-posedness, positivity, and conservativity hypotheses
with a non-constant strictly positive mass-conserving trajectory. -/
theorem cpds_michaelisMenten_nonvacuity_witness :
    ∃ (P D : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
      (Pc Dc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 3) (Fin 3) ℝ)
      (A : Set (EuclideanSpace ℝ (Fin 1))) (LP LD : ℝ≥0)
      (y₀ : EuclideanSpace ℝ (Fin 3))
      (α : ℝ → EuclideanSpace ℝ (Fin 1)) (y : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPDSRateSystem P D ∧ LipschitzWith LP P ∧ LipschitzWith LD D ∧
      IsCompact A ∧ A.Nonempty ∧ ContinuousOn Pc A ∧ ContinuousOn Dc A ∧
      (∀ a ∈ A, ∀ i j : Fin 3, i ≠ j → 0 ≤ Pc a i j) ∧ (∀ a ∈ A, Pc a = (Dc a)ᵀ) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), ∀ a ∈ A, (P x * ((Pc a)ᵀ - Dc a)).trace = 0) ∧
      IsPositiveCPDS P D Pc Dc A ∧ IsConservativeCPDS P D Pc Dc A ∧
      (∀ i : Fin 3, 0 < y₀ i) ∧ α ∈ Dynamics.admissibleControls A ∧ (¬ ∀ t ≥ 0, α t = α 0) ∧
      IsCPDSSolutionOn P D Pc Dc α 0 y₀ y ∧
      (∀ z, IsCPDSSolutionOn P D Pc Dc α 0 y₀ z → EqOn z y (Ici 0)) ∧
      (∀ t ≥ 0, (∀ i : Fin 3, 0 < y t i ∧ y t i < totalMass y₀) ∧ totalMass (y t) = totalMass y₀) ∧
      ¬ ∀ t ≥ 0, y t = y₀ := by
  let P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then clampTwo (x 1) else if i = 1 ∧ j = 0 then clampTwo (x 0) * mmEnz (x 1)
    else if i = 2 ∧ j = 1 then clampTwo (x 1) else 0
  let D : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ (P x)ᵀ
  let Pc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 3) (Fin 3) ℝ := fun a ↦ Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a 0 else if i = 2 ∧ j = 1 then 2 * a 0 else 0
  let Dc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 3) (Fin 3) ℝ := fun a ↦ (Pc a)ᵀ
  let A : Set (EuclideanSpace ℝ (Fin 1)) := ODE.boxCube (Fin 1) 1 2
  have hLP : LipschitzWith 3 P := LipschitzWith.of_dist_le_mul fun x z ↦ by
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm, Matrix.norm_le_iff (by positivity)]
    intro i j
    have hx0 : |x 0 - z 0| ≤ ‖x - z‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - z) 0
    have hx1 : |x 1 - z 1| ≤ ‖x - z‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - z) 1
    simp only [P, Matrix.sub_apply, Matrix.of_apply]; split_ifs
    · rw [Real.norm_eq_abs]; linarith [abs_clampTwo_sub_le (x 1) (z 1), norm_nonneg (x - z)]
    · rw [Real.norm_eq_abs]
      have hsplit : clampTwo (x 0) * mmEnz (x 1) - clampTwo (z 0) * mmEnz (z 1) =
          (clampTwo (x 0) - clampTwo (z 0)) * mmEnz (x 1) +
            clampTwo (z 0) * (mmEnz (x 1) - mmEnz (z 1)) := by ring
      have htri := hsplit ▸ abs_add_le ((clampTwo (x 0) - clampTwo (z 0)) * mmEnz (x 1))
        (clampTwo (z 0) * (mmEnz (x 1) - mmEnz (z 1)))
      rw [abs_mul, abs_mul, abs_of_nonneg (mmEnz_bounds (x 1)).1,
        abs_of_nonneg (clampTwo_bounds (z 0)).1] at htri
      have hb1 := mul_le_mul (abs_clampTwo_sub_le (x 0) (z 0)) (mmEnz_bounds (x 1)).2
        (mmEnz_bounds (x 1)).1 (abs_nonneg _)
      have hb2 := mul_le_mul (clampTwo_bounds (z 0)).2 (abs_mmEnz_sub_le (x 1) (z 1))
        (abs_nonneg _) (by norm_num)
      linarith
    · rw [Real.norm_eq_abs]; linarith [abs_clampTwo_sub_le (x 1) (z 1), norm_nonneg (x - z)]
    · simp [norm_nonneg]
  have hLD : LipschitzWith 3 D := LipschitzWith.of_dist_le_mul fun x z ↦ by
    rw [dist_eq_norm, show D x - D z = (P x - P z)ᵀ by ext; simp [D], Matrix.norm_transpose,
      ← dist_eq_norm]; exact hLP.dist_le_mul x z
  have hPDS : IsPDSRateSystem P D := by
    have hP_nn (x : EuclideanSpace ℝ (Fin 3)) : (P x).IsEntrywiseNonneg := by
      rw [Matrix.isEntrywiseNonneg_iff]; intro i j; simp only [P, Matrix.of_apply]; split_ifs
      · exact (clampTwo_bounds (x 1)).1
      · exact mul_nonneg (clampTwo_bounds (x 0)).1 (mmEnz_bounds (x 1)).1
      · exact (clampTwo_bounds (x 1)).1
      · exact le_rfl
    refine ⟨⟨fun x _ ↦ ⟨hP_nn x, (hP_nn x).transpose⟩,
        hLP.continuous.continuousOn, hLD.continuous.continuousOn⟩,
      fun _ _ ↦ by simp [D], fun _ _ i ↦ by fin_cases i <;> simp [P, D, Function.swap],
      fun _ _ _ _ hxj ↦ ?_⟩
    simp only [P, Matrix.of_apply]; split_ifs with h1 h2 h3
    · rw [h1.2] at hxj; rw [hxj, clampTwo_zero]
    · rw [h2.2] at hxj; rw [hxj, clampTwo_zero, zero_mul]
    · rw [h3.2] at hxj; rw [hxj, clampTwo_zero]
    · rfl
  have hA_comp : IsCompact A := by
    refine isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 1) 1 2)
      (isBounded_iff_forall_norm_le.mpr ⟨2, fun a ha ↦ ?_⟩)
    rw [← sq_le_sq₀ (norm_nonneg a) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have ha0 := ODE.mem_boxCube_iff.mp ha 0; nlinarith
  have hA_ne : A.Nonempty := ⟨WithLp.toLp 2 ![1], ODE.mem_boxCube_iff.mpr fun i ↦ by
    fin_cases i; exact ⟨le_rfl, by norm_num⟩⟩
  have hPc_cont : Continuous Pc := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    simp only [Pc, Matrix.of_apply]; split_ifs <;> fun_prop
  have hDc_cont : Continuous Dc := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).comp ((continuous_apply j).comp hPc_cont)
  have hPc_nn : ∀ a ∈ A, ∀ i j : Fin 3, i ≠ j → 0 ≤ Pc a i j := fun a ha i j _ ↦ by
    have ha0 := (ODE.mem_boxCube_iff.mp ha 0).1
    simp only [Pc, Matrix.of_apply]; split_ifs <;> linarith
  have hPcDc : ∀ a ∈ A, Pc a = (Dc a)ᵀ := fun _ _ ↦ by simp [Dc]
  have htr : ∀ x : EuclideanSpace ℝ (Fin 3), ∀ a ∈ A, (P x * ((Pc a)ᵀ - Dc a)).trace = 0 :=
    fun _ _ _ ↦ by simp [Dc]
  let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1 / 4, 1 / 4]
  have hy₀_pos : ∀ i : Fin 3, 0 < y₀ i := fun i ↦ by
    fin_cases i <;> (change (0 : ℝ) < _; norm_num [y₀])
  let α : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ ↦ 1 + Real.sin t ^ 2
  have hα_cont : Continuous α := (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ continuous_const.add (Real.continuous_sin.pow 2))
  have hα : α ∈ Dynamics.admissibleControls A := by
    refine ⟨hα_cont.measurable, fun t _ ↦ ODE.mem_boxCube_iff.mpr fun _ ↦ ?_⟩
    have hs1 : Real.sin t ^ 2 ≤ 1 := by
      nlinarith [Real.abs_sin_le_one t, sq_abs (Real.sin t), abs_nonneg (Real.sin t)]
    exact ⟨by change 1 ≤ 1 + Real.sin t ^ 2; linarith [sq_nonneg (Real.sin t)],
      by change 1 + Real.sin t ^ 2 ≤ 2; linarith⟩
  have hα_nonconst : ¬ ∀ t ≥ 0, α t = α 0 := fun hconst ↦ by
    have hpi := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (hconst (Real.pi / 2) (by positivity))
    simp [α, Real.sin_pi_div_two] at hpi
  obtain ⟨y, hy, huniq⟩ := cpds_existsUnique_solution hLP hLD hA_comp
    hPc_cont.continuousOn hDc_cont.continuousOn le_rfl hα y₀
  have hpos_sys := isPositiveCPDS_of_nonneg_modulation hPDS hLP hLD hA_comp
    hPc_cont.continuousOn hDc_cont.continuousOn hPc_nn
  have hcons_sys := isConservativeCPDS_of_transpose hPDS hLP hLD hA_comp
    hPc_cont.continuousOn hDc_cont.continuousOn hPc_nn hPcDc
  have hy_nonconst : ¬ ∀ t ≥ 0, y t = y₀ := fun hconst ↦ by
    have hae := (ae_restrict_iff' measurableSet_Icc).mp (hy.ae_hasDerivAt zero_le_one)
    have hex : ∃ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (cpdsField P D Pc Dc (y t) (α t)) t := by
      by_contra hno; push Not at hno
      have hpos_meas : volume (Ioo (0 : ℝ) 1) ≠ 0 := by simp
      have hnull : Ioo (0 : ℝ) 1 ⊆
          {t : ℝ | ¬ (t ∈ Icc 0 1 → HasDerivAt y (cpdsField P D Pc Dc (y t) (α t)) t)} :=
        fun t ht himp ↦ hno t ht (himp (Ioo_subset_Icc_self ht))
      exact hpos_meas (measure_mono_null hnull (ae_iff.mp hae))
    obtain ⟨t, ht, hdt⟩ := hex
    have hd0 : HasDerivAt y 0 t := (hasDerivAt_const t y₀).congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hconst s hs.1.le
    have hz2 : cpdsField P D Pc Dc y₀ (α t) 2 = 0 := by
      rw [← hconst t ht.1.le, hdt.unique hd0]; rfl
    have hclamp_y0 : clampTwo (y₀ 1) = 1 / 4 :=
      clampTwo_of_mem (by change (1 / 4 : ℝ) ∈ Icc 0 2; norm_num)
    have hval2 : cpdsField P D Pc Dc y₀ (α t) 2 = (1 / 2 : ℝ) * (1 + Real.sin t ^ 2) := by
      simp [P, D, Pc, Dc, hclamp_y0, α, Function.swap]; ring
    linarith [show 0 < (1 / 2 : ℝ) * (1 + Real.sin t ^ 2) by positivity]
  exact ⟨P, D, Pc, Dc, A, 3, 3, y₀, α, y, hPDS, hLP, hLD, hA_comp, hA_ne,
    hPc_cont.continuousOn, hDc_cont.continuousOn, hPc_nn, hPcDc, htr, hpos_sys, hcons_sys,
    hy₀_pos, hα, hα_nonconst, hy, huniq,
    fun t ht ↦ ⟨cpds_pos_and_lt_totalMass_of_trace_eq_zero (by decide) hPDS hLP hLD hA_comp
        hPc_cont.continuousOn hDc_cont.continuousOn hPc_nn (fun x _ a ha ↦ htr x a ha)
        le_rfl hy₀_pos hα hy ht,
      hcons_sys.totalMass_eq le_rfl (ODE.mem_nonnegOrthant_iff.mpr fun i ↦ (hy₀_pos i).le)
        hα hy ht⟩,
    hy_nonconst⟩

end NonVacuity


end Papers.arxiv_2501_13085
