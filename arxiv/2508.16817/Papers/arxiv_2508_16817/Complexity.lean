module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xavier Gonzalez, Leo Kozachkov, David M. Zoltowski, Kenneth L. Clarkson, and Scott W. Linderman,
"Predictability Enables Parallelization of Nonlinear State Space Models", arXiv:2508.16817
(2026-02-07 source snapshot), https://arxiv.org/abs/2508.16817. Original paper copyright (c)
2025-2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2508_16817.QuadraticBasin

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Horizon Step Complexity, Sublevel Gradient Descent, and Non-Vacuity

This module establishes the uniform horizon-independent Polyak--Łojasiewicz lower bound,
the $O(T)$ general-regularity DEER step complexity (Appendix E Remark 4), the
$\mathcal{O}(\log T)$ step complexity bounds under uniform overshoot or strong contraction
(Section 4 and Appendix J), sublevel-set gradient-descent smoothness and unconditional
$\mathcal{O}(\log T)$ strongly contractive gradient-descent convergence (Appendix G), together
with a concrete multi-step, multi-dimensional nonlinear intended-domain witness satisfying the
joint hypotheses of the paper's main theorems.

## Main declarations

- **Uniform PL conditioning under contraction (`Papers.arxiv_2508_16817`)**:
  `meritPLConst_ge_one_sub_sq_of_contraction`, `meritPLConst_le_one_of_nonempty`.
- **DEER horizon complexity bounds (`Papers.arxiv_2508_16817`)**:
  `deer_steps_lin_horizon_of_lleRegularity`, `deer_steps_log_horizon_of_uniform_overshoot`,
  `deer_steps_log_horizon_of_contraction`.
- **Gradient-descent smoothness & horizon complexity (`Papers.arxiv_2508_16817`)**:
  `merit_sublevel_smooth`, `merit_gd_steps_to_quadratic_basin`,
  `merit_gd_steps_log_horizon_of_contraction`.
- **Joint intended-domain non-vacuity (`Papers.arxiv_2508_16817`)**:
  `contractiveNonlinStep`, `nonvacuous_contractive_nonlinear_ssm`.

## Source correspondence

- `04_rates.tex`, `\label{sec:rates_of_DEER_convergence}` ($\mathcal{O}(\log T)$ DEER steps
  under $T$-independent $\chi_w$ and $\mathcal{O}((\log T)^2)$ parallel time):
  `deer_steps_log_horizon_of_uniform_overshoot`, `deer_steps_log_horizon_of_contraction`.
- `07_appendix.tex`, Appendix E Remark 4 ($O(T)$ DEER steps under general LLE regularity):
  `deer_steps_lin_horizon_of_lleRegularity`.
- `07_appendix.tex`, Appendix G (`\label{section:worst_case_complexity}`, `\label{eq:worst_case_GN}`
  PL gradient descent via sublevel smoothness and $\mathcal{O}(\log T)$ strong-contraction rate):
  `merit_sublevel_smooth`, `merit_gd_steps_to_quadratic_basin`,
  `merit_gd_steps_log_horizon_of_contraction`.
- `07_appendix.tex`, Appendix J (`\label{sec:stack}` $\mathcal{O}(\log T)$ LDS layers for
  contractive nSSMs): `deer_steps_log_horizon_of_contraction`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2508_16817

noncomputable section HorizonComplexity

variable {T D : ℕ}

/-- Under global strict contraction `‖stepJacobian f t (prevState 0 s t)‖ ≤ r` with `0 ≤ r < 1`
and `0 < T`, `0 < D`, `meritPLConst f Set.univ` admits the `T`-independent lower bound
`(1 - r) ^ 2 ≤ meritPLConst f Set.univ`. -/
theorem meritPLConst_ge_one_sub_sq_of_contraction (hT : 0 < T) (hD : 0 < D)
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ r) :
    (1 - r) ^ 2 ≤ meritPLConst f Set.univ := by
  have hlow := (sqrt_meritPLConst_lower_of_bounded_spectral_norm f Set.univ hT hD
    Set.univ_nonempty hr₀ fun t s ht _ ↦ hstep t s ht).1 hr₁.ne
  have hrT_lt : r ^ T < 1 := pow_lt_one₀ hr₀ hr₁ hT.ne'
  have hrT_nn : 0 ≤ r ^ T := pow_nonneg hr₀ T
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr₁
  have h1rT_pos : 0 < 1 - r ^ T := sub_pos.mpr hrT_lt
  have hratio_eq : (r - 1) / (r ^ T - 1) = (1 - r) / (1 - r ^ T) := by
    rw [show r - 1 = -(1 - r) by ring, show r ^ T - 1 = -(1 - r ^ T) by ring, neg_div_neg_eq]
  have h1r_le : 1 - r ≤ (r - 1) / (r ^ T - 1) := by
    rw [hratio_eq, le_div_iff₀ h1rT_pos]
    exact mul_le_of_le_one_right h1r_pos.le (sub_le_self 1 hrT_nn)
  have hsqrt_le : 1 - r ≤ Real.sqrt (meritPLConst f Set.univ) := h1r_le.trans hlow
  simpa only [Real.sq_sqrt (meritPLConst_nonneg f Set.univ)] using
    pow_le_pow_left₀ h1r_pos.le hsqrt_le 2

/-- For every nonempty set `S`, `meritPLConst f S ≤ 1`. -/
theorem meritPLConst_le_one_of_nonempty
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D))) (hS : S.Nonempty) :
    meritPLConst f S ≤ 1 := by
  obtain ⟨s₀, hs₀⟩ := hS
  have hbdd : BddBelow { (residualJacobian f s).minSingularValue ^ 2 | s ∈ S } :=
    ⟨0, by rintro _ ⟨s, -, rfl⟩; positivity⟩
  have hmin : (residualJacobian f s₀).minSingularValue ^ 2 ≤ 1 := by
    rw [residualJacobian_def]
    simpa only [one_pow] using pow_le_pow_left₀ (Matrix.minSingularValue_nonneg _)
      (minSingularValue_jacMatrix_le_one _) 2
  rw [meritPLConst_def]
  exact (csInf_le hbdd ⟨s₀, hs₀, rfl⟩).trans hmin

private lemma phase1_half_basin_steps {T D : ℕ} (hT : 0 < T)
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {lam β L μ₀ C p : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hL : 0 < L) (hμ₀ : 0 < μ₀)
    (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ Real.exp lam)
    (hlam : Real.exp lam ≤ β / (2 + β))
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D))
    (hinit : ‖sInit - trueTrajectory f s₀‖ ≤ C * (T : ℝ) ^ p) :
    let B : ℝ := (1 + Real.exp lam) * C * L / μ₀
    ∃ k₁ : ℕ,
      (k₁ : ℝ) ≤ (p / Real.log (1 / β)) * Real.log T +
        (1 + if C = 0 then 0 else max 0 (Real.log B / Real.log (1 / β))) ∧
      ‖residual f s₀ (deerIter f s₀ sInit k₁)‖ ≤ μ₀ / L := by
  intro B
  have hlam_log : lam ≤ Real.log (β / (2 + β)) := by
    have hlog := Real.log_le_log (Real.exp_pos lam) hlam
    rwa [Real.log_exp] at hlog
  have hno_os := deer_converges_no_overshoot_of_le_log f hf hβ₀ hβ₁ hstep hlam_log
  have hres_bound : ∀ k : ℕ,
      ‖residual f s₀ (deerIter f s₀ sInit k)‖ ≤
        ((1 + Real.exp lam) * C * (T : ℝ) ^ p) * β ^ k := fun k ↦ by
    let s_k := deerIter f s₀ sInit k
    let sStar := trueTrajectory f s₀
    have hr_eq : residual f s₀ s_k = (avgJacobian f sStar s_k).toEuclideanLin (s_k - sStar) := by
      have hsub := residual_sub_eq_avgJacobian_mulVec f hf s₀ s_k sStar
      dsimp only [sStar] at hsub ⊢
      rwa [residual_trueTrajectory, sub_zero] at hsub
    have havg : ‖avgJacobian f sStar s_k‖ ≤ 1 + Real.exp lam := by
      let G : Fin T → Matrix (Fin D) (Fin D) ℝ := fun t ↦
        ∫ τ in (0 : ℝ)..1, stepJacobian f t (prevState 0 (sStar + τ • (s_k - sStar)) t)
      have havg_sub := residualJacobian_sub_avgJacobian_eq_subdiagMatrix f hf sStar s_k
      have havg_eq : avgJacobian f sStar s_k = jacMatrix G := by
        have hcont : ∀ t : Fin T,
            Continuous (fun τ : ℝ ↦
              stepJacobian f t (prevState 0 (sStar + τ • (s_k - sStar)) t)) := fun t ↦ by
          by_cases ht : t.val = 0
          · have hconst : (fun τ : ℝ ↦
                stepJacobian f t (prevState 0 (sStar + τ • (s_k - sStar)) t)) =
                fun _ ↦ stepJacobian f t 0 := funext fun τ ↦ by
              rw [prevState_of_val_eq_zero 0 _ ht]
            rw [hconst]; exact continuous_const
          · have ht_pos : 0 < t.val := Nat.pos_of_ne_zero ht
            let M_clm : (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) →L[ℝ]
                Matrix (Fin D) (Fin D) ℝ :=
              LinearMap.toContinuousLinearMap
                { toFun := fun L ↦ Matrix.toEuclideanLin.symm (L : _ →ₗ[ℝ] _)
                  map_add' := fun L₁ L₂ ↦ by simp [map_add]
                  map_smul' := fun c L ↦ by simp [map_smul] }
            have hprev_cont : Continuous (fun τ : ℝ ↦
                prevState 0 (sStar + τ • (s_k - sStar)) t) := by
              rw [show (fun τ : ℝ ↦ prevState 0 (sStar + τ • (s_k - sStar)) t) =
                  fun τ ↦ prevStateCLM t ht_pos (sStar + τ • (s_k - sStar)) from
                funext fun τ ↦ (prevStateCLM_eq_prevState 0 _ ht_pos).symm]
              exact (prevStateCLM t ht_pos).continuous.comp
                (continuous_const.add (continuous_id.smul continuous_const))
            rw [show (fun τ : ℝ ↦
                stepJacobian f t (prevState 0 (sStar + τ • (s_k - sStar)) t)) =
                fun τ ↦ M_clm (fderiv ℝ (f t) (prevState 0 (sStar + τ • (s_k - sStar)) t)) from
              rfl]
            exact M_clm.continuous.comp (((hf t).continuous_fderiv one_ne_zero).comp hprev_cont)
        have hsub_J : ∀ t : Fin T,
            (∫ τ in (0 : ℝ)..1, stepJacobian f t (prevState 0 (sStar + τ • (s_k - sStar)) t) -
              stepJacobian f t (prevState 0 s_k t)) =
            G t - stepJacobian f t (prevState 0 s_k t) := fun t ↦ by
          rw [intervalIntegral.integral_sub ((hcont t).intervalIntegrable 0 1)
            (continuous_const.intervalIntegrable 0 1)]
          simp [G, intervalIntegral.integral_const]
        have hjac_diff : residualJacobian f s_k - jacMatrix G =
            subdiagMatrix (fun t ↦ G t - stepJacobian f t (prevState 0 s_k t)) := by
          rw [residualJacobian_def, jacMatrix_sub]
        simp_rw [hsub_J] at havg_sub
        rw [← hjac_diff] at havg_sub
        exact sub_right_inj.mp havg_sub
      have hG_bd : ∀ t : Fin T, 0 < t.val → ‖G t‖ ≤ Real.exp lam := fun t ht ↦ by
        have hnorm : ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
            ‖stepJacobian f t (prevState 0 (sStar + τ • (s_k - sStar)) t)‖ ≤ Real.exp lam :=
          fun τ _ ↦ hstep t (sStar + τ • (s_k - sStar)) ht
        simpa only [G, sub_zero, abs_one, mul_one] using
          intervalIntegral.norm_integral_le_of_norm_le_const hnorm
      rw [havg_eq, jacMatrix_def]
      refine (norm_sub_le _ _).trans (add_le_add Matrix.l2_opNorm_one_le ?_)
      rw [← pow_one (subdiagMatrix G)]
      refine l2_opNorm_subdiagMatrix_pow_le G 1 (Real.exp_pos lam).le fun t ht1 htT ↦ ?_
      rw [chainProd_one, dite_eq_left_of_eq_true (eq_true htT)]; exact hG_bd ⟨t, htT⟩ ht1
    calc ‖residual f s₀ s_k‖
        = ‖(avgJacobian f sStar s_k).toEuclideanLin (s_k - sStar)‖ := by rw [hr_eq]
      _ ≤ ‖avgJacobian f sStar s_k‖ * ‖s_k - sStar‖ := Matrix.norm_toEuclideanLin_le _ _
      _ ≤ (1 + Real.exp lam) * (β ^ k * ‖sInit - sStar‖) :=
          mul_le_mul havg (hno_os.2.2.2 s₀ sInit k) (norm_nonneg _) (by positivity)
      _ ≤ (1 + Real.exp lam) * (β ^ k * (C * (T : ℝ) ^ p)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinit (pow_nonneg hβ₀.le k)) (by positivity)
      _ = ((1 + Real.exp lam) * C * (T : ℝ) ^ p) * β ^ k := by ring
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
  have h1β_gt : 1 < 1 / β := one_lt_one_div hβ₀ hβ₁
  have hlogβ_pos : 0 < Real.log (1 / β) := Real.log_pos h1β_gt
  let R₀ : ℝ := (1 + Real.exp lam) * C * (T : ℝ) ^ p
  by_cases hC0 : C = 0
  · refine ⟨0, ?_, ?_⟩
    · simp only [Nat.cast_zero, hC0, ↓reduceIte, add_zero]
      positivity
    · have h0 := hres_bound 0
      have h0_eq : (1 + Real.exp lam) * C * (T : ℝ) ^ p * β ^ 0 = 0 := by simp [hC0]
      rw [h0_eq] at h0
      exact h0.trans (div_nonneg hμ₀.le hL.le)
  · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
    let x : ℝ := max 0 (Real.log (R₀ * L / μ₀) / Real.log (1 / β))
    let k₁ : ℕ := if R₀ * L / μ₀ ≤ 1 then 0 else Nat.floor x + 1
    have hlog_split : Real.log (R₀ * L / μ₀) / Real.log (1 / β) =
        (p / Real.log (1 / β)) * Real.log T + Real.log B / Real.log (1 / β) := by
      have heq : R₀ * L / μ₀ = B * (T : ℝ) ^ p := by dsimp [R₀, B]; ring
      have hB_pos : 0 < B := by dsimp [B]; positivity
      rw [heq, Real.log_mul hB_pos.ne' (Real.rpow_pos_of_pos hT_pos p).ne',
        Real.log_rpow hT_pos]
      ring
    have hk₁_le : (k₁ : ℝ) ≤ (p / Real.log (1 / β)) * Real.log T +
        (1 + if C = 0 then 0 else max 0 (Real.log B / Real.log (1 / β))) := by
      simp only [hC0, ↓reduceIte]
      by_cases hle1 : R₀ * L / μ₀ ≤ 1
      · simp only [k₁, hle1, ↓reduceIte, Nat.cast_zero]
        positivity
      · simp only [k₁, hle1, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        have hx_nn : 0 ≤ x := le_max_left 0 _
        have hfl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx_nn
        have hx_le : x ≤ (p / Real.log (1 / β)) * Real.log T +
            max 0 (Real.log B / Real.log (1 / β)) := by
          dsimp [x]; rw [hlog_split]
          refine max_le (by positivity) ?_
          exact add_le_add le_rfl (le_max_right 0 _)
        linarith
    refine ⟨k₁, hk₁_le, ?_⟩
    by_cases hle1 : R₀ * L / μ₀ ≤ 1
    · have hk0 : k₁ = 0 := by simp [k₁, hle1]
      have h0 := hres_bound 0
      rw [hk0]
      rw [pow_zero, mul_one] at h0
      have hR₀_le : R₀ ≤ μ₀ / L := (le_div_iff₀ hL).mpr ((div_le_one hμ₀).mp hle1)
      exact h0.trans hR₀_le
    · have hk_eq : k₁ = Nat.floor x + 1 := by simp [k₁, hle1]
      have hlt : Real.log (R₀ * L / μ₀) / Real.log (1 / β) < (k₁ : ℝ) := by
        rw [hk_eq]; push_cast
        exact (le_max_right 0 _).trans_lt (Nat.lt_floor_add_one x)
      have hmul : Real.log (R₀ * L / μ₀) < (k₁ : ℝ) * Real.log (1 / β) :=
        (div_lt_iff₀ hlogβ_pos).mp hlt
      have hexp := Real.exp_lt_exp.mpr hmul
      have h1β_pos : 0 < 1 / β := div_pos one_pos hβ₀
      rw [Real.exp_log (by positivity), ← Real.log_rpow h1β_pos,
        Real.exp_log (Real.rpow_pos_of_pos h1β_pos _), Real.rpow_natCast, one_div, inv_pow,
        lt_inv_comm₀ (by positivity) (pow_pos hβ₀ k₁)] at hexp
      have hstep_res := hres_bound k₁
      have hRβ : R₀ * β ^ k₁ < μ₀ / L := by
        calc R₀ * β ^ k₁ < R₀ * (R₀ * L / μ₀)⁻¹ := mul_lt_mul_of_pos_left hexp hR₀_pos
          _ = μ₀ / L := by field_simp
      exact hstep_res.trans hRβ.le

/-- **Horizon-linear step complexity of DEER under general LLE regularity**:
for fixed dimension `D > 0`, LLE regularity parameters `a, b, lam` (`1 ≤ a`, `0 < b ≤ 1`),
polynomial initial-error coefficients `C ≥ 0, p ≥ 0`, and tolerance `ε > 0`, there exists a
`T`-independent constant `A ≥ 0` such that for every horizon `T > 0`, every `C¹` nonlinear SSM `f`
satisfying `HasLLERegularity f a b lam`, and every `(s₀, sInit)` with
`‖sInit - trueTrajectory f s₀‖ ≤ C * T ^ p`, DEER reaches
`‖deerIter f s₀ sInit k - trueTrajectory f s₀‖ ≤ ε` within `(k : ℝ) ≤ A * T` steps (`O(T)` steps).
-/
theorem deer_steps_lin_horizon_of_lleRegularity
    {D : ℕ} (hD : 0 < D) {a b lam C p ε : ℝ}
    (ha : 1 ≤ a) (hC : 0 ≤ C) (hp : 0 ≤ p) (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {T : ℕ}, 0 < T →
        ∀ (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)),
          (∀ t : Fin T, ContDiff ℝ 1 (f t)) →
          HasLLERegularity f a b lam →
          ∀ (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)),
            ‖sInit - trueTrajectory f s₀‖ ≤ C * (T : ℝ) ^ p →
            ∃ k : ℕ, (k : ℝ) ≤ A * (T : ℝ) ∧
              ‖deerIter f s₀ sInit k - trueTrajectory f s₀‖ ≤ ε := by
  let ρ : ℝ := a * Real.exp lam
  let w : ℝ := (1 / 2) / (2 * ρ * a + (1 / 2) * Real.exp lam)
  have hexp_pos : 0 < Real.exp lam := Real.exp_pos lam
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hρ_pos : 0 < ρ := mul_pos ha_pos hexp_pos
  have hden_pos : 0 < 2 * ρ * a + (1 / 2) * Real.exp lam := by positivity
  have hw_pos : 0 < w := div_pos (by norm_num) hden_pos
  let ω : ℝ := max w w⁻¹
  have hω_ge1 : 1 ≤ ω := by
    by_cases hw1 : w ≤ 1
    · exact ((one_le_inv₀ hw_pos).mpr hw1).trans (le_max_right w w⁻¹)
    · exact (le_of_not_ge hw1).trans (le_max_left w w⁻¹)
  have hlogω_nn : 0 ≤ Real.log ω := Real.log_nonneg hω_ge1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let A : ℝ := if C = 0 then 0
    else (Real.log ω + p + max 0 (Real.log (C / ε))) / Real.log 2 + 1
  refine ⟨A, ?_, ?_⟩
  · dsimp only [A]
    split_ifs <;> positivity
  · intro T hT f hf hlle s₀ sInit hinit
    have hconv := (deer_converges_globally_of_beta hT hD f hf hlle
      (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 from ⟨by norm_num, by norm_num⟩)).2.2.2.2.1 s₀ sInit
    change ∀ i : ℕ, ‖deerIter f s₀ sInit i - trueTrajectory f s₀‖ ≤
      ω ^ (T - 1) * (1 / 2 : ℝ) ^ i * ‖sInit - trueTrajectory f s₀‖ at hconv
    by_cases hC0 : C = 0
    · refine ⟨0, ?_, ?_⟩
      · simp [A, hC0]
      · have h0 := hconv 0
        have he0 : ‖sInit - trueTrajectory f s₀‖ = 0 :=
          le_antisymm (hinit.trans_eq (by simp [hC0])) (norm_nonneg _)
        rw [he0, mul_zero] at h0
        exact h0.trans hε.le
    · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
      have hlogT_le : Real.log T ≤ (T : ℝ) :=
        (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
      let R : ℝ := ω ^ (T - 1) * C * (T : ℝ) ^ p
      have hR_pos : 0 < R := by
        dsimp [R]; exact mul_pos (mul_pos (pow_pos (zero_lt_one.trans_le hω_ge1) _) hC_pos)
          (Real.rpow_pos_of_pos hT_pos p)
      let x : ℝ := max 0 (Real.log (R / ε) / Real.log 2)
      let k : ℕ := if R ≤ ε then 0 else Nat.floor x + 1
      have hlogR_le : Real.log (R / ε) ≤
          (Real.log ω + p + max 0 (Real.log (C / ε))) * (T : ℝ) := by
        have hsplit : R / ε = ω ^ (T - 1) * (T : ℝ) ^ p * (C / ε) := by dsimp [R]; ring
        rw [hsplit, Real.log_mul (mul_pos (pow_pos (zero_lt_one.trans_le hω_ge1) _)
            (Real.rpow_pos_of_pos hT_pos p)).ne' (div_pos hC_pos hε).ne',
          Real.log_mul (pow_pos (zero_lt_one.trans_le hω_ge1) _).ne'
            (Real.rpow_pos_of_pos hT_pos p).ne',
          Real.log_pow, Real.log_rpow hT_pos]
        have hpred : (((T - 1 : ℕ) : ℝ)) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
        have h1 : ((T - 1 : ℕ) : ℝ) * Real.log ω ≤ Real.log ω * (T : ℝ) := by
          nlinarith
        have h2 : p * Real.log T ≤ p * (T : ℝ) := mul_le_mul_of_nonneg_left hlogT_le hp
        have h3 : Real.log (C / ε) ≤ max 0 (Real.log (C / ε)) * (T : ℝ) := by
          calc Real.log (C / ε) ≤ max 0 (Real.log (C / ε)) * 1 := by
                rw [mul_one]; exact le_max_right 0 _
            _ ≤ max 0 (Real.log (C / ε)) * (T : ℝ) :=
                mul_le_mul_of_nonneg_left hT1 (le_max_left 0 _)
        linarith
      have hk_le : (k : ℝ) ≤ A * (T : ℝ) := by
        have hA_eq : A = (Real.log ω + p + max 0 (Real.log (C / ε))) / Real.log 2 + 1 := by
          simp [A, hC0]
        rw [hA_eq]
        by_cases hRε : R ≤ ε
        · simp only [k, hRε, ↓reduceIte, Nat.cast_zero]
          positivity
        · simp only [k, hRε, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          have hx_le : x ≤
              ((Real.log ω + p + max 0 (Real.log (C / ε))) / Real.log 2) * (T : ℝ) := by
            dsimp [x]
            refine max_le (by positivity) ?_
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right hlogR_le hlog2_pos.le
          have hfl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (le_max_left 0 _)
          nlinarith
      refine ⟨k, hk_le, ?_⟩
      have herr_k : ‖deerIter f s₀ sInit k - trueTrajectory f s₀‖ ≤ R * (1 / 2 : ℝ) ^ k := by
        calc ‖deerIter f s₀ sInit k - trueTrajectory f s₀‖
            ≤ ω ^ (T - 1) * (1 / 2 : ℝ) ^ k * ‖sInit - trueTrajectory f s₀‖ := hconv k
          _ ≤ ω ^ (T - 1) * (1 / 2 : ℝ) ^ k * (C * (T : ℝ) ^ p) :=
              mul_le_mul_of_nonneg_left hinit (by positivity)
          _ = R * (1 / 2 : ℝ) ^ k := by dsimp [R]; ring
      by_cases hRε : R ≤ ε
      · have hk0 : k = 0 := by simp [k, hRε]
        rw [hk0, pow_zero, mul_one] at herr_k
        rw [hk0]
        exact herr_k.trans hRε
      · have hk_eq : k = Nat.floor x + 1 := by simp [k, hRε]
        have hlt : Real.log (R / ε) / Real.log 2 < (k : ℝ) := by
          rw [hk_eq]; push_cast
          exact (le_max_right 0 _).trans_lt (Nat.lt_floor_add_one x)
        have hmul : Real.log (R / ε) < (k : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hlt
        have hexp := Real.exp_lt_exp.mpr hmul
        rw [Real.exp_log (div_pos hR_pos hε), ← Real.log_rpow zero_lt_two,
          Real.exp_log (Real.rpow_pos_of_pos zero_lt_two _), Real.rpow_natCast] at hexp
        have hpow_lt : R * (1 / 2 : ℝ) ^ k < ε := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos zero_lt_two k)]
          exact (div_lt_iff₀ hε).mp hexp |>.trans_eq (mul_comm _ _)
        exact herr_k.trans hpow_lt.le

/-- **Horizon-logarithmic step complexity of DEER under a `T`-independent overshoot factor**:
when DEER converges linearly with a `T`-independent overshoot `1 ≤ χ` and rate `0 < β < 1`,
and the initial trajectory error grows at most polynomially (`‖sInit - s*‖ ≤ C * T ^ p`), there
exist `T`-independent constants `A, B ≥ 0` such that `k ≤ A * Real.log T + B` DEER steps achieve
`‖deerIter f s₀ sInit k - trueTrajectory f s₀‖ ≤ ε` for every horizon `T > 0`. -/
theorem deer_steps_log_horizon_of_uniform_overshoot
    {χ β C p ε : ℝ}
    (hχ : 1 ≤ χ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hC : 0 ≤ C) (hp : 0 ≤ p) (hε : 0 < ε) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ {T D : ℕ}, 0 < T →
        ∀ (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
          (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)),
          (∀ i : ℕ, ‖deerIter f s₀ sInit i - trueTrajectory f s₀‖ ≤
            χ * β ^ i * ‖sInit - trueTrajectory f s₀‖) →
          ‖sInit - trueTrajectory f s₀‖ ≤ C * (T : ℝ) ^ p →
          ∃ k : ℕ, (k : ℝ) ≤ A * Real.log T + B ∧
            ‖deerIter f s₀ sInit k - trueTrajectory f s₀‖ ≤ ε := by
  have h1β_gt : 1 < 1 / β := one_lt_one_div hβ₀ hβ₁
  have hlogβ_pos : 0 < Real.log (1 / β) := Real.log_pos h1β_gt
  let B₀ : ℝ := χ * C / ε
  let A : ℝ := p / Real.log (1 / β)
  let B : ℝ := 1 + if C = 0 then 0 else max 0 (Real.log B₀ / Real.log (1 / β))
  refine ⟨A, B, div_nonneg hp hlogβ_pos.le, by positivity, ?_⟩
  intro T D hT f s₀ sInit hconv hinit
  by_cases hC0 : C = 0
  · refine ⟨0, ?_, ?_⟩
    · dsimp only [A, B]; simp only [Nat.cast_zero, hC0, ↓reduceIte]
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
      positivity
    · have h0 := hconv 0
      have he0 : ‖sInit - trueTrajectory f s₀‖ = 0 :=
        le_antisymm (hinit.trans_eq (by simp [hC0])) (norm_nonneg _)
      rw [he0, mul_zero] at h0
      exact h0.trans hε.le
  · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hχ_pos : 0 < χ := zero_lt_one.trans_le hχ
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
    let R : ℝ := χ * C * (T : ℝ) ^ p
    have hR_pos : 0 < R := by dsimp [R]; positivity
    let x : ℝ := max 0 (Real.log (R / ε) / Real.log (1 / β))
    let k : ℕ := if R ≤ ε then 0 else Nat.floor x + 1
    have hlog_split : Real.log (R / ε) / Real.log (1 / β) =
        (p / Real.log (1 / β)) * Real.log T + Real.log B₀ / Real.log (1 / β) := by
      have heq : R / ε = B₀ * (T : ℝ) ^ p := by dsimp [R, B₀]; ring
      have hB₀_pos : 0 < B₀ := by dsimp [B₀]; positivity
      rw [heq, Real.log_mul hB₀_pos.ne' (Real.rpow_pos_of_pos hT_pos p).ne', Real.log_rpow hT_pos]
      ring
    have hk_le : (k : ℝ) ≤ A * Real.log T + B := by
      dsimp only [A, B]; simp only [hC0, ↓reduceIte]
      by_cases hRε : R ≤ ε
      · simp only [k, hRε, ↓reduceIte, Nat.cast_zero]; positivity
      · simp only [k, hRε, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        have hx_le : x ≤ (p / Real.log (1 / β)) * Real.log T +
            max 0 (Real.log B₀ / Real.log (1 / β)) := by
          dsimp [x]; rw [hlog_split]
          exact max_le (by positivity) (add_le_add le_rfl (le_max_right 0 _))
        linarith [Nat.floor_le (le_max_left 0 (Real.log (R / ε) / Real.log (1 / β)))]
    refine ⟨k, hk_le, ?_⟩
    have herr_k : ‖deerIter f s₀ sInit k - trueTrajectory f s₀‖ ≤ R * β ^ k := by
      calc ‖deerIter f s₀ sInit k - trueTrajectory f s₀‖
          ≤ χ * β ^ k * ‖sInit - trueTrajectory f s₀‖ := hconv k
        _ ≤ χ * β ^ k * (C * (T : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_left hinit (by positivity)
        _ = R * β ^ k := by dsimp [R]; ring
    by_cases hRε : R ≤ ε
    · have hk0 : k = 0 := by simp [k, hRε]
      rw [hk0, pow_zero, mul_one] at herr_k
      rw [hk0]
      exact herr_k.trans hRε
    · have hk_eq : k = Nat.floor x + 1 := by simp [k, hRε]
      have hlt : Real.log (R / ε) / Real.log (1 / β) < (k : ℝ) := by
        rw [hk_eq]; push_cast
        exact (le_max_right 0 _).trans_lt (Nat.lt_floor_add_one x)
      have hmul : Real.log (R / ε) < (k : ℝ) * Real.log (1 / β) :=
        (div_lt_iff₀ hlogβ_pos).mp hlt
      have hexp := Real.exp_lt_exp.mpr hmul
      have h1β_pos : 0 < 1 / β := div_pos one_pos hβ₀
      rw [Real.exp_log (div_pos hR_pos hε), ← Real.log_rpow h1β_pos,
        Real.exp_log (Real.rpow_pos_of_pos h1β_pos _), Real.rpow_natCast, one_div, inv_pow,
        lt_inv_comm₀ (div_pos hR_pos hε) (pow_pos hβ₀ k)] at hexp
      have hRβ : R * β ^ k < ε := by
        calc R * β ^ k < R * (R / ε)⁻¹ := mul_lt_mul_of_pos_left hexp hR_pos
          _ = ε := by field_simp
      exact herr_k.trans hRβ.le

/-- **Horizon-logarithmic step complexity of DEER for contractive nSSMs**:
for fixed dimension `D > 0`, contraction exponent `lam` with
`exp lam ≤ β / (2 + β)` (`0 < β < 1`), step-Jacobian Lipschitz constant `L > 0`, polynomial error
coefficients `C ≥ 0, p ≥ 0`, and tolerance `ε > 0`, there exist `T`-independent constants `A, B ≥ 0`
such that for every horizon `T > 0`, every `C¹` `L`-Lipschitz contractive SSM `f`, and every
`(s₀, sInit)` with `‖sInit - trueTrajectory f s₀‖ ≤ C * T ^ p`, DEER reaches both residual and
trajectory error `≤ ε` within `A * Real.log T + B` steps (`O(log T)` total DEER iterations). -/
theorem deer_steps_log_horizon_of_contraction
    {D : ℕ} (hD : 0 < D) {lam β L C p ε : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hL : 0 < L) (hC : 0 ≤ C) (hp : 0 ≤ p) (hε : 0 < ε)
    (hlam : Real.exp lam ≤ β / (2 + β)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ {T : ℕ}, 0 < T →
        ∀ (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)),
          (∀ t : Fin T, ContDiff ℝ 1 (f t)) →
          (∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
            0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ Real.exp lam) →
          (∀ t : Fin T, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin D),
            ‖stepJacobian f t u - stepJacobian f t v‖ ≤ L * ‖u - v‖) →
          ∀ (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)),
            ‖sInit - trueTrajectory f s₀‖ ≤ C * (T : ℝ) ^ p →
            ∃ k : ℕ, (k : ℝ) ≤ A * Real.log T + B ∧
              ‖residual f s₀ (deerIter f s₀ sInit k)‖ ≤ ε ∧
              ‖deerIter f s₀ sInit k - trueTrajectory f s₀‖ ≤ ε := by
  have hexp_pos : 0 < Real.exp lam := Real.exp_pos lam
  have h2β_pos : 0 < 2 + β := by linarith
  have hfrac_lt : β / (2 + β) < 1 / 3 := by rw [div_lt_div_iff₀ h2β_pos (by norm_num)]; linarith
  have hexp_lt1 : Real.exp lam < 1 := hlam.trans_lt (hfrac_lt.trans (by norm_num))
  let μ₀ : ℝ := (1 - Real.exp lam) ^ 2
  have hμ₀_pos : 0 < μ₀ := sq_pos_of_pos (sub_pos.mpr hexp_lt1)
  let B₀ : ℝ := (1 + Real.exp lam) * C * L / μ₀
  let m : ℕ := if ε < 4 / L then
    Nat.floor (max 0 (Real.log (Real.log ((4 / L) / ε) / Real.log 2) / Real.log 2)) + 1 else 0
  let A : ℝ := p / Real.log (1 / β)
  let B : ℝ := 1 + (if C = 0 then 0 else max 0 (Real.log B₀ / Real.log (1 / β))) + m
  have h1β_gt : 1 < 1 / β := one_lt_one_div hβ₀ hβ₁
  have hlogβ_pos : 0 < Real.log (1 / β) := Real.log_pos h1β_gt
  refine ⟨A, B, div_nonneg hp hlogβ_pos.le, by positivity, ?_⟩
  intro T hT f hf hstep hlip s₀ sInit hinit
  have hμ_lb : μ₀ ≤ meritPLConst f Set.univ :=
    meritPLConst_ge_one_sub_sq_of_contraction hT hD f hexp_pos.le hexp_lt1 hstep
  have hμ_pos : 0 < meritPLConst f Set.univ := lt_of_lt_of_le hμ₀_pos hμ_lb
  have hμ_ub : meritPLConst f Set.univ ≤ 1 :=
    meritPLConst_le_one_of_nonempty f Set.univ Set.univ_nonempty
  obtain ⟨k₁, hk₁_le, hk₁_res⟩ :=
    phase1_half_basin_steps hT f hf hβ₀ hβ₁ hL hμ₀_pos hC hp hstep hlam s₀ sInit hinit
  have hbasin : ‖residual f s₀ (deerIter f s₀ sInit k₁)‖ <
      2 * meritPLConst f Set.univ / L := by
    have h1 : μ₀ / L ≤ meritPLConst f Set.univ / L := div_le_div_of_nonneg_right hμ_lb hL.le
    have h2 : meritPLConst f Set.univ / L < 2 * meritPLConst f Set.univ / L := by
      rw [mul_div_assoc]; exact lt_two_mul_self (div_pos hμ_pos hL)
    exact hk₁_res.trans_lt (h1.trans_lt h2)
  have hquad := deer_quadratic_basin_of_meritPLConst f hf Set.univ hL hlip hμ_pos s₀ sInit k₁
    (fun _ ↦ Set.mem_univ _) hbasin
  rw [isQuadraticallyConvergentFrom_iff] at hquad
  rcases hquad with ⟨hq_nn, -, -, -, hres_dec, -, herr_dec⟩
  set q : ℝ := (L / (2 * meritPLConst f Set.univ)) * ‖residual f s₀ (deerIter f s₀ sInit k₁)‖
  have hq_le_half : q ≤ 1 / 2 := by
    dsimp [q]
    calc (L / (2 * meritPLConst f Set.univ)) * ‖residual f s₀ (deerIter f s₀ sInit k₁)‖
        ≤ (L / (2 * meritPLConst f Set.univ)) * (μ₀ / L) :=
          mul_le_mul_of_nonneg_left hk₁_res (by positivity)
      _ ≤ (L / (2 * meritPLConst f Set.univ)) * (meritPLConst f Set.univ / L) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hμ_lb hL.le) (by positivity)
      _ = 1 / 2 := by field_simp [hL.ne', hμ_pos.ne']
  have hpow_half : (1 / 2 : ℝ) ^ (2 ^ m) ≤ (L * ε) / 4 := by
    by_cases hm : ε < 4 / L
    · have hm_eq : m =
          Nat.floor (max 0 (Real.log (Real.log ((4 / L) / ε) / Real.log 2) / Real.log 2)) + 1 :=
        by simp [m, hm]
      have hm_le : Real.log (Real.log ((4 / L) / ε) / Real.log 2) / Real.log 2 ≤ (m : ℝ) := by
        rw [hm_eq]; push_cast
        have hlt := Nat.lt_floor_add_one
          (max 0 (Real.log (Real.log ((4 / L) / ε) / Real.log 2) / Real.log 2))
        exact ((le_max_right 0 _).trans_lt hlt).le
      have hstep_tol := quadratic_steps_to_tol (R := 4 / L) (q := 1 / 2) (ε := ε)
        (by positivity) (by norm_num) (by norm_num) hε hm m (by
          simpa only [one_div, inv_inv] using hm_le)
      have hdiv : (4 / L) * (1 / 2 : ℝ) ^ (2 ^ m) ≤ ε := hstep_tol
      rw [div_mul_eq_mul_div, div_le_iff₀ hL] at hdiv
      linarith
    · have h4L : 4 / L ≤ ε := le_of_not_gt hm
      have hm0 : m = 0 := by simp [m, hm]
      rw [hm0, pow_zero, pow_one]
      have h4L' : 4 ≤ L * ε := by
        have := mul_le_mul_of_nonneg_right h4L hL.le
        rwa [div_mul_cancel₀ _ hL.ne', mul_comm] at this
      linarith
  have hq_pow : q ^ (2 ^ m) ≤ (1 / 2 : ℝ) ^ (2 ^ m) :=
    pow_le_pow_left₀ hq_nn hq_le_half (2 ^ m)
  have hsqrt_le_one : Real.sqrt (meritPLConst f Set.univ) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hμ_ub
  have h1q_ge : 1 / 2 ≤ 1 - q := by linarith
  have hres_m : ‖residual f s₀ (deerIter f s₀ sInit (k₁ + m))‖ ≤ ε := by
    calc ‖residual f s₀ (deerIter f s₀ sInit (k₁ + m))‖
        ≤ (2 * meritPLConst f Set.univ / L) * q ^ (2 ^ m) := hres_dec m
      _ ≤ (2 * 1 / L) * (1 / 2 : ℝ) ^ (2 ^ m) := by
          refine mul_le_mul (div_le_div_of_nonneg_right (by linarith) hL.le) hq_pow
            (pow_nonneg hq_nn _) (by positivity)
      _ ≤ (2 / L) * ((L * ε) / 4) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hpow_half (by positivity : (0 : ℝ) ≤ 2 / L)
      _ = ε / 2 := by field_simp; ring
      _ ≤ ε := by linarith
  have herr_m : ‖deerIter f s₀ sInit (k₁ + m) - trueTrajectory f s₀‖ ≤ ε := by
    have hcoef_le : 2 * Real.sqrt (meritPLConst f Set.univ) / (L * (1 - q)) ≤ 4 / L := by
      have hnum : 2 * Real.sqrt (meritPLConst f Set.univ) ≤ 2 := by linarith
      have hden : L * (1 / 2) ≤ L * (1 - q) := mul_le_mul_of_nonneg_left h1q_ge hL.le
      calc 2 * Real.sqrt (meritPLConst f Set.univ) / (L * (1 - q))
          ≤ 2 / (L * (1 / 2)) := div_le_div₀ zero_le_two hnum (by positivity) hden
        _ = 4 / L := by field_simp; ring
    calc ‖deerIter f s₀ sInit (k₁ + m) - trueTrajectory f s₀‖
        ≤ (2 * Real.sqrt (meritPLConst f Set.univ) / (L * (1 - q))) * q ^ (2 ^ m) := herr_dec m
      _ ≤ (4 / L) * (1 / 2 : ℝ) ^ (2 ^ m) :=
          mul_le_mul hcoef_le hq_pow (pow_nonneg hq_nn _) (by positivity)
      _ ≤ (4 / L) * ((L * ε) / 4) := mul_le_mul_of_nonneg_left hpow_half (by positivity)
      _ = ε := by field_simp
  refine ⟨k₁ + m, ?_, hres_m, herr_m⟩
  push_cast
  dsimp only [A, B]
  linarith [hk₁_le]

private lemma intervalIntegral_id_zero_one : (∫ τ in (0 : ℝ)..1, τ) = 1 / 2 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ : ℝ ↦ τ ^ 2 / 2) (f' := id)
    (fun τ _ ↦ by
      have hd := ((hasDerivAt_pow 2 τ).div_const (2 : ℝ)).congr_deriv (by ring)
      simpa only [id_eq] using hd)
    (continuous_id.intervalIntegrable 0 1)
  simpa using hftc

/-- **Sublevel-set quadratic smoothness of the merit function**:
for any `C¹` nonlinear SSM with step-Jacobian norm at most `ρ ≥ 0` and step-Jacobian Lipschitz
constant `L ≥ 0`, at every trajectory `x` satisfying `‖residual f s₀ x‖ ≤ R` (`R ≥ 0`) and for
every target trajectory `y`, `merit f s₀` obeys the quadratic upper bound with smoothness constant
`(1 + ρ) ^ 2 + L * R`. -/
theorem merit_sublevel_smooth
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {ρ L R : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ)
    (hlip : ∀ t : Fin T, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin D),
      ‖stepJacobian f t u - stepJacobian f t v‖ ≤ L * ‖u - v‖)
    (s₀ : EuclideanSpace ℝ (Fin D)) (x y : EuclideanSpace ℝ (Fin T × Fin D))
    (hx : ‖residual f s₀ x‖ ≤ R) :
    merit f s₀ y ≤ merit f s₀ x +
      ⟪(residualJacobian f x)ᵀ.toEuclideanLin (residual f s₀ x), y - x⟫_ℝ +
      (((1 + ρ) ^ 2 + L * R) / 2) * ‖y - x‖ ^ 2 := by
  let d : EuclideanSpace ℝ (Fin T × Fin D) := y - x
  let rx : EuclideanSpace ℝ (Fin T × Fin D) := residual f s₀ x
  let ry : EuclideanSpace ℝ (Fin T × Fin D) := residual f s₀ y
  have hdiff_eq : ry - rx = (avgJacobian f x y).toEuclideanLin d :=
    residual_sub_eq_avgJacobian_mulVec f hf s₀ y x
  have hry_eq : ry = rx + (ry - rx) := (add_sub_cancel rx ry).symm
  have hmerit_expand : merit f s₀ y =
      merit f s₀ x + ⟪rx, ry - rx⟫_ℝ + (1 / 2 : ℝ) * ‖ry - rx‖ ^ 2 := by
    rw [merit_def, merit_def]
    change (1 / 2 : ℝ) * ‖ry‖ ^ 2 =
      (1 / 2 : ℝ) * ‖rx‖ ^ 2 + ⟪rx, ry - rx⟫_ℝ + (1 / 2 : ℝ) * ‖ry - rx‖ ^ 2
    conv_lhs => rw [hry_eq, norm_add_sq_real]
    ring
  have hdiff_norm : ‖ry - rx‖ ≤ (1 + ρ) * ‖d‖ := by
    rw [hdiff_eq]
    calc ‖(avgJacobian f x y).toEuclideanLin d‖
        ≤ ‖avgJacobian f x y‖ * ‖d‖ := Matrix.norm_toEuclideanLin_le _ _
      _ ≤ (1 + ρ) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (norm_avgJacobian_le_one_add f hf hρ hstep x y)
            (norm_nonneg d)
  have hdiff_sq : (1 / 2 : ℝ) * ‖ry - rx‖ ^ 2 ≤ ((1 + ρ) ^ 2 / 2) * ‖d‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2
    rw [mul_pow] at hsq
    linarith
  have hlipJ : ∀ s₁ s₂ : EuclideanSpace ℝ (Fin T × Fin D),
      ‖residualJacobian f s₁ - residualJacobian f s₂‖ ≤ L * ‖s₁ - s₂‖ :=
    lipschitz_residualJacobian_of_lipschitz_stepJacobian f hL hlip
  have havg_sub_eq : avgJacobian f x y - residualJacobian f x =
      ∫ τ in (0 : ℝ)..1, residualJacobian f (x + τ • d) - residualJacobian f x := by
    have hJ_cont : Continuous (fun τ : ℝ ↦ residualJacobian f (x + τ • d)) :=
      (continuous_residualJacobian f hf).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    rw [avgJacobian_def]
    conv_lhs =>
      arg 2
      rw [show residualJacobian f x = ∫ _ in (0 : ℝ)..1, residualJacobian f x by
        simp [intervalIntegral.integral_const]]
    exact (intervalIntegral.integral_sub (hJ_cont.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)).symm
  have havg_sub_norm : ‖avgJacobian f x y - residualJacobian f x‖ ≤ (L / 2) * ‖d‖ := by
    rw [havg_sub_eq]
    have hcont : Continuous (fun τ : ℝ ↦ residualJacobian f (x + τ • d) - residualJacobian f x) :=
      ((continuous_residualJacobian f hf).comp
        (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const
    have hint1 : IntervalIntegrable
        (fun τ : ℝ ↦ ‖residualJacobian f (x + τ • d) - residualJacobian f x‖)
        MeasureTheory.volume 0 1 := hcont.norm.intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun τ : ℝ ↦ (L * ‖d‖) * τ) MeasureTheory.volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hle_int := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 1)
      (f := fun τ ↦ residualJacobian f (x + τ • d) - residualJacobian f x) zero_le_one
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun τ hτ ↦ by
      have h1 := hlipJ (x + τ • d) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1] at h1
      exact h1.trans_eq (by ring)
    have hτ_int : (∫ τ in (0 : ℝ)..1, (L * ‖d‖) * τ) = (L / 2) * ‖d‖ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_id_zero_one]; ring
    exact hle_int.trans (hmono.trans_eq hτ_int)
  have hlin_sub : (avgJacobian f x y).toEuclideanLin d - (residualJacobian f x).toEuclideanLin d =
      (avgJacobian f x y - residualJacobian f x).toEuclideanLin d := by
    apply WithLp.ofLp_injective 2
    change (avgJacobian f x y *ᵥ d.ofLp) - (residualJacobian f x *ᵥ d.ofLp) =
      (avgJacobian f x y - residualJacobian f x) *ᵥ d.ofLp
    exact (Matrix.sub_mulVec _ _ _).symm
  have hinner_eq : ⟪rx, ry - rx⟫_ℝ =
      ⟪(residualJacobian f x)ᵀ.toEuclideanLin rx, d⟫_ℝ +
        ⟪rx, (avgJacobian f x y - residualJacobian f x).toEuclideanLin d⟫_ℝ := by
    rw [hdiff_eq, ← sub_add_cancel ((avgJacobian f x y).toEuclideanLin d)
        ((residualJacobian f x).toEuclideanLin d),
      hlin_sub, add_comm _ ((residualJacobian f x).toEuclideanLin d), inner_add_right,
      Matrix.inner_toEuclideanLin_eq_inner_transpose (residualJacobian f x) rx d]
  have hrem_le : ⟪rx, (avgJacobian f x y - residualJacobian f x).toEuclideanLin d⟫_ℝ ≤
      (L * R / 2) * ‖d‖ ^ 2 := by
    calc ⟪rx, (avgJacobian f x y - residualJacobian f x).toEuclideanLin d⟫_ℝ
        ≤ ‖rx‖ * ‖(avgJacobian f x y - residualJacobian f x).toEuclideanLin d‖ :=
          real_inner_le_norm _ _
      _ ≤ R * (‖avgJacobian f x y - residualJacobian f x‖ * ‖d‖) :=
          mul_le_mul hx (Matrix.norm_toEuclideanLin_le _ _) (norm_nonneg _) hR
      _ ≤ R * (((L / 2) * ‖d‖) * ‖d‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right havg_sub_norm (norm_nonneg d)) hR
      _ = (L * R / 2) * ‖d‖ ^ 2 := by ring
  rw [hmerit_expand, hinner_eq]
  change merit f s₀ x +
      (⟪(residualJacobian f x)ᵀ.toEuclideanLin rx, d⟫_ℝ +
        ⟪rx, (avgJacobian f x y - residualJacobian f x).toEuclideanLin d⟫_ℝ) +
      (1 / 2 : ℝ) * ‖ry - rx‖ ^ 2 ≤
    merit f s₀ x + ⟪(residualJacobian f x)ᵀ.toEuclideanLin rx, d⟫_ℝ +
      (((1 + ρ) ^ 2 + L * R) / 2) * ‖d‖ ^ 2
  linarith

/-- **Polyak--Łojasiewicz gradient descent to the quadratic basin via sublevel smoothness**:
for any `C¹` nonlinear SSM with `0 ≤ ρ`, `0 < L`, `0 < μ := meritPLConst f Set.univ`,
step-Jacobian norm bound `ρ`, and `L`-Lipschitz step Jacobians, gradient descent with step size
`1 / L_g` for any `L_g ≥ (1 + ρ) ^ 2 + L * ‖residual f s₀ sInit‖` remains inside the initial
sublevel set and satisfies `‖residual f s₀ u_k‖ ^ 2 ≤ (1 - μ / L_g) ^ k * ‖residual f s₀ sInit‖ ^ 2`
(without any global smoothness callback on `ℝ^{TD}`), entering `< 2 * μ / L` once the right-hand
side drops below `(2 * μ / L) ^ 2`. -/
theorem merit_gd_steps_to_quadratic_basin
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    (s₀ : EuclideanSpace ℝ (Fin D)) {ρ L L_g : ℝ} (hρ : 0 ≤ ρ) (hL : 0 < L)
    (hμ : 0 < meritPLConst f Set.univ)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ)
    (hlip : ∀ t : Fin T, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin D),
      ‖stepJacobian f t u - stepJacobian f t v‖ ≤ L * ‖u - v‖)
    (sInit : EuclideanSpace ℝ (Fin T × Fin D))
    (hLg : (1 + ρ) ^ 2 + L * ‖residual f s₀ sInit‖ ≤ L_g) (k : ℕ) :
    let μ := meritPLConst f Set.univ
    let u_k :=
      (fun u ↦ u - (1 / L_g) • ((residualJacobian f u)ᵀ.toEuclideanLin (residual f s₀ u)))^[k]
        sInit
    0 < L_g ∧ 0 ≤ 1 - μ / L_g ∧
      ‖residual f s₀ u_k‖ ≤ ‖residual f s₀ sInit‖ ∧
      ‖residual f s₀ u_k‖ ^ 2 ≤ (1 - μ / L_g) ^ k * ‖residual f s₀ sInit‖ ^ 2 ∧
      ((1 - μ / L_g) ^ k * ‖residual f s₀ sInit‖ ^ 2 < (2 * μ / L) ^ 2 →
        ‖residual f s₀ u_k‖ < 2 * μ / L) := by
  intro μ u_k
  let R₀ : ℝ := ‖residual f s₀ sInit‖
  have hR₀_nn : 0 ≤ R₀ := norm_nonneg _
  have h1ρ_ge1 : 1 ≤ (1 + ρ) ^ 2 := by nlinarith
  have hLg_ge1 : 1 ≤ L_g := by nlinarith
  have hLg_pos : 0 < L_g := zero_lt_one.trans_le hLg_ge1
  have hμ_le1 : μ ≤ 1 := meritPLConst_le_one_of_nonempty f Set.univ Set.univ_nonempty
  have h1μLg_nn : 0 ≤ 1 - μ / L_g :=
    sub_nonneg.mpr ((div_le_one hLg_pos).mpr (hμ_le1.trans hLg_ge1))
  have h1μLg_le1 : 1 - μ / L_g ≤ 1 := sub_le_self 1 (div_nonneg hμ.le hLg_pos.le)
  have hpl := merit_isPolyakLojasiewicz_univ f s₀ hμ
    (fun s t ↦ (hf t).differentiable one_ne_zero _)
  let step : EuclideanSpace ℝ (Fin T × Fin D) → EuclideanSpace ℝ (Fin T × Fin D) :=
    fun u ↦ u - (1 / L_g) • ((residualJacobian f u)ᵀ.toEuclideanLin (residual f s₀ u))
  have hone_step : ∀ u : EuclideanSpace ℝ (Fin T × Fin D), ‖residual f s₀ u‖ ≤ R₀ →
      merit f s₀ (step u) ≤ (1 - μ / L_g) * merit f s₀ u := fun u hu ↦ by
    let g : EuclideanSpace ℝ (Fin T × Fin D) :=
      (residualJacobian f u)ᵀ.toEuclideanLin (residual f s₀ u)
    have hsm0 := merit_sublevel_smooth f hf hρ hL.le hR₀_nn hstep hlip s₀ u (step u) hu
    have hsm : merit f s₀ (step u) ≤ merit f s₀ u + ⟪g, step u - u⟫_ℝ +
        (L_g / 2) * ‖step u - u‖ ^ 2 := by
      dsimp only [g]
      refine hsm0.trans ?_
      gcongr
    have hsub_u : step u - u = -((1 / L_g) • g) := by simp [step, g]
    rw [hsub_u, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hLg_pos.le), mul_pow] at hsm
    have hcoef : -(1 / L_g * ‖g‖ ^ 2) + L_g / 2 * ((1 / L_g) ^ 2 * ‖g‖ ^ 2) =
        -(1 / (2 * L_g)) * ‖g‖ ^ 2 := by
      field_simp [hLg_pos.ne']
      ring
    have hgd : merit f s₀ (step u) ≤ merit f s₀ u - (1 / (2 * L_g)) * ‖g‖ ^ 2 := by linarith
    have hpl_u := hpl.two_mul_sub_le_norm_sq u
    rw [merit_trueTrajectory, sub_zero] at hpl_u
    have hmul := mul_le_mul_of_nonneg_left hpl_u (by positivity : (0 : ℝ) ≤ 1 / (2 * L_g))
    have hmul' : (μ / L_g) * merit f s₀ u ≤ (1 / (2 * L_g)) * ‖g‖ ^ 2 := by
      refine (le_trans ?_ hmul)
      apply le_of_eq; ring
    linarith
  have hind : ∀ n : ℕ, ‖residual f s₀ (step^[n] sInit)‖ ≤ R₀ ∧
      ‖residual f s₀ (step^[n] sInit)‖ ^ 2 ≤ (1 - μ / L_g) ^ n * R₀ ^ 2 := fun n ↦ by
    induction n with
    | zero => simp [R₀]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hdesc := hone_step (step^[n] sInit) ih.1
      rw [merit_def, merit_def] at hdesc
      have hsq_next : ‖residual f s₀ (step (step^[n] sInit))‖ ^ 2 ≤
          (1 - μ / L_g) * ‖residual f s₀ (step^[n] sInit)‖ ^ 2 := by linarith
      have hsq_pow : ‖residual f s₀ (step (step^[n] sInit))‖ ^ 2 ≤
          (1 - μ / L_g) ^ (n + 1) * R₀ ^ 2 := by
        rw [pow_succ' (1 - μ / L_g) n]
        exact hsq_next.trans ((mul_le_mul_of_nonneg_left ih.2 h1μLg_nn).trans_eq
          (mul_assoc _ _ _).symm)
      have hsq_R₀ : ‖residual f s₀ (step (step^[n] sInit))‖ ^ 2 ≤ R₀ ^ 2 :=
        hsq_pow.trans (mul_le_of_le_one_left (sq_nonneg R₀)
          (pow_le_one₀ h1μLg_nn h1μLg_le1))
      have hnorm_R₀ : ‖residual f s₀ (step (step^[n] sInit))‖ ≤ R₀ := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hR₀_nn]
        exact Real.sqrt_le_sqrt hsq_R₀
      exact ⟨hnorm_R₀, hsq_pow⟩
  obtain ⟨hsub_k, hsq_k⟩ := hind k
  refine ⟨hLg_pos, h1μLg_nn, hsub_k, hsq_k, fun hlt ↦ ?_⟩
  have h2μL_pos : 0 < 2 * μ / L := by positivity
  have hlt' : ‖residual f s₀ u_k‖ ^ 2 < (2 * μ / L) ^ 2 := hsq_k.trans_lt hlt
  rw [← Real.sqrt_sq (norm_nonneg (residual f s₀ u_k)), ← Real.sqrt_sq h2μL_pos.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt'

private lemma merit_gd_one_step_strong_contraction
    {T D : ℕ} (hT : 0 < T) (hD : 0 < D)
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1 / 3)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ r)
    (s₀ : EuclideanSpace ℝ (Fin D)) (u : EuclideanSpace ℝ (Fin T × Fin D)) :
    let α : ℝ := (1 - 3 * r) / ((1 - r) * (1 + r) ^ 2)
    let q : ℝ := 1 - (1 / 2 : ℝ) * ((1 - 3 * r) / (1 + r)) ^ 2
    merit f s₀ (u - α • ((residualJacobian f u)ᵀ.toEuclideanLin (residual f s₀ u))) ≤
      q * merit f s₀ u := by
  intro α q
  have h13_pos : 0 < 1 - 3 * r := by linarith
  have hr_lt1 : r < 1 := by linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have h1pr_pos : 0 < 1 + r := by linarith
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let rx : EuclideanSpace ℝ (Fin T × Fin D) := residual f s₀ u
  let Jx : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ := residualJacobian f u
  let g : EuclideanSpace ℝ (Fin T × Fin D) := Jxᵀ.toEuclideanLin rx
  let u' : EuclideanSpace ℝ (Fin T × Fin D) := u - α • g
  let ry : EuclideanSpace ℝ (Fin T × Fin D) := residual f s₀ u'
  have hdiff_eq : ry - rx = (avgJacobian f u u').toEuclideanLin (u' - u) :=
    residual_sub_eq_avgJacobian_mulVec f hf s₀ u' u
  have hu'_sub : u' - u = -(α • g) := by simp [u']
  have hry_eq : ry = rx + (ry - rx) := (add_sub_cancel rx ry).symm
  have hmerit_expand : merit f s₀ u' =
      merit f s₀ u + ⟪rx, ry - rx⟫_ℝ + (1 / 2 : ℝ) * ‖ry - rx‖ ^ 2 := by
    rw [merit_def, merit_def]
    change (1 / 2 : ℝ) * ‖ry‖ ^ 2 =
      (1 / 2 : ℝ) * ‖rx‖ ^ 2 + ⟪rx, ry - rx⟫_ℝ + (1 / 2 : ℝ) * ‖ry - rx‖ ^ 2
    conv_lhs => rw [hry_eq, norm_add_sq_real]
    ring
  have hdiff_norm : ‖ry - rx‖ ≤ α * (1 + r) * ‖g‖ := by
    rw [hdiff_eq, hu'_sub, map_neg, map_smul, norm_neg, norm_smul,
      Real.norm_of_nonneg hα_pos.le]
    calc α * ‖(avgJacobian f u u').toEuclideanLin g‖
        ≤ α * (‖avgJacobian f u u'‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le _ _) hα_pos.le
      _ ≤ α * ((1 + r) * ‖g‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_avgJacobian_le_one_add f hf hr₀ hstep u u')
              (norm_nonneg g)) hα_pos.le
      _ = α * (1 + r) * ‖g‖ := by ring
  have hdiff_sq : (1 / 2 : ℝ) * ‖ry - rx‖ ^ 2 ≤ (α ^ 2 * (1 + r) ^ 2 / 2) * ‖g‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2
    nlinarith
  have hJ_sub_avg : ‖Jx - avgJacobian f u u'‖ ≤ 2 * r := by
    have hw1 := weightedMatOpNorm_residualJacobian_sub_avgJacobian_le f hf hr₀ zero_lt_one hstep
      u' u
    rw [weightedMatOpNorm_one_weight, mul_one] at hw1
    have hcomm : avgJacobian f u' u = avgJacobian f u u' := by
      rw [avgJacobian_def, avgJacobian_def]
      have hsymm := intervalIntegral.integral_comp_sub_left
        (a := (0 : ℝ)) (b := 1) (fun τ : ℝ ↦ residualJacobian f (u + τ • (u' - u))) 1
      rw [sub_self, sub_zero] at hsymm
      rw [← hsymm]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      congr 1
      ext p; simp; ring
    rwa [hcomm] at hw1
  have hlin_sub : (avgJacobian f u u').toEuclideanLin (-(α • g)) =
      -(α • Jx.toEuclideanLin g) + α • (Jx - avgJacobian f u u').toEuclideanLin g := by
    apply WithLp.ofLp_injective 2
    change (avgJacobian f u u' *ᵥ (-(α • g)).ofLp) =
      (-(α • Jx.toEuclideanLin g) + α • (Jx - avgJacobian f u u').toEuclideanLin g).ofLp
    simp only [WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, Matrix.toLpLin_apply,
      Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.sub_mulVec]
    module
  have hinner_eq : ⟪rx, ry - rx⟫_ℝ =
      -α * ‖g‖ ^ 2 + α * ⟪rx, (Jx - avgJacobian f u u').toEuclideanLin g⟫_ℝ := by
    rw [hdiff_eq, hu'_sub, hlin_sub, inner_add_right, inner_neg_right, real_inner_smul_right,
      real_inner_smul_right, Matrix.inner_toEuclideanLin_eq_inner_transpose Jx rx g]
    change -(α * ⟪g, g⟫_ℝ) + α * ⟪rx, (Jx - avgJacobian f u u').toEuclideanLin g⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq]; ring
  have hμ_lb : (1 - r) ^ 2 ≤ meritPLConst f Set.univ :=
    meritPLConst_ge_one_sub_sq_of_contraction hT hD f hr₀ hr_lt1 hstep
  have hμ_pos : 0 < meritPLConst f Set.univ := lt_of_lt_of_le (sq_pos_of_pos h1r_pos) hμ_lb
  have hpl_u := (merit_isPolyakLojasiewicz_univ f s₀ hμ_pos
    (fun s t ↦ (hf t).differentiable one_ne_zero _)).two_mul_sub_le_norm_sq u
  rw [merit_trueTrajectory, sub_zero, merit_def] at hpl_u
  have hg_ge_rx_sq : (1 - r) ^ 2 * ‖rx‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    have h1 : (1 - r) ^ 2 * ‖rx‖ ^ 2 ≤ meritPLConst f Set.univ * ‖rx‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hμ_lb (sq_nonneg _)
    have h2 : meritPLConst f Set.univ * ‖rx‖ ^ 2 =
        2 * meritPLConst f Set.univ * ((1 / 2 : ℝ) * ‖rx‖ ^ 2) := by ring
    exact h1.trans (h2.trans_le hpl_u)
  have hrx_le_g : ‖rx‖ ≤ (1 - r)⁻¹ * ‖g‖ := by
    have h1 : (1 - r) * ‖rx‖ ≤ ‖g‖ := by
      rw [← Real.sqrt_sq (mul_nonneg h1r_pos.le (norm_nonneg rx)), ← Real.sqrt_sq (norm_nonneg g),
        mul_pow]
      exact Real.sqrt_le_sqrt hg_ge_rx_sq
    exact (le_inv_mul_iff₀ h1r_pos).mpr h1
  have hcross_le : α * ⟪rx, (Jx - avgJacobian f u u').toEuclideanLin g⟫_ℝ ≤
      α * ((2 * r) / (1 - r)) * ‖g‖ ^ 2 := by
    calc α * ⟪rx, (Jx - avgJacobian f u u').toEuclideanLin g⟫_ℝ
        ≤ α * (‖rx‖ * ‖(Jx - avgJacobian f u u').toEuclideanLin g‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hα_pos.le
      _ ≤ α * (((1 - r)⁻¹ * ‖g‖) * ((2 * r) * ‖g‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hrx_le_g
              ((Matrix.norm_toEuclideanLin_le _ _).trans
                (mul_le_mul_of_nonneg_right hJ_sub_avg (norm_nonneg g)))
              (norm_nonneg _) (by positivity)) hα_pos.le
      _ = α * ((2 * r) / (1 - r)) * ‖g‖ ^ 2 := by ring
  have hnet_g : -α * ‖g‖ ^ 2 + α * ⟪rx, (Jx - avgJacobian f u u').toEuclideanLin g⟫_ℝ +
      (1 / 2 : ℝ) * ‖ry - rx‖ ^ 2 ≤
      -(1 / 2 : ℝ) * ((1 - 3 * r) ^ 2 / ((1 - r) ^ 2 * (1 + r) ^ 2)) * ‖g‖ ^ 2 := by
    have hsum : -α + α * ((2 * r) / (1 - r)) + α ^ 2 * (1 + r) ^ 2 / 2 =
        -(1 / 2 : ℝ) * ((1 - 3 * r) ^ 2 / ((1 - r) ^ 2 * (1 + r) ^ 2)) := by
      dsimp [α]
      field_simp [h1r_pos.ne', h1pr_pos.ne']
      ring
    calc -α * ‖g‖ ^ 2 + α * ⟪rx, (Jx - avgJacobian f u u').toEuclideanLin g⟫_ℝ +
            (1 / 2 : ℝ) * ‖ry - rx‖ ^ 2
        ≤ -α * ‖g‖ ^ 2 + α * ((2 * r) / (1 - r)) * ‖g‖ ^ 2 +
            (α ^ 2 * (1 + r) ^ 2 / 2) * ‖g‖ ^ 2 := by linarith
      _ = (-α + α * ((2 * r) / (1 - r)) + α ^ 2 * (1 + r) ^ 2 / 2) * ‖g‖ ^ 2 := by ring
      _ = -(1 / 2 : ℝ) * ((1 - 3 * r) ^ 2 / ((1 - r) ^ 2 * (1 + r) ^ 2)) * ‖g‖ ^ 2 := by
          rw [hsum]
  have hg_to_merit :
      ((1 - 3 * r) / (1 + r)) ^ 2 * merit f s₀ u ≤
        (1 / 2 : ℝ) * ((1 - 3 * r) ^ 2 / ((1 - r) ^ 2 * (1 + r) ^ 2)) * ‖g‖ ^ 2 := by
    rw [merit_def]
    have hcoef_nn : 0 ≤ (1 / 2 : ℝ) * ((1 - 3 * r) ^ 2 / ((1 - r) ^ 2 * (1 + r) ^ 2)) := by
      positivity
    calc ((1 - 3 * r) / (1 + r)) ^ 2 * ((1 / 2 : ℝ) * ‖rx‖ ^ 2)
        = (1 / 2 : ℝ) * ((1 - 3 * r) ^ 2 / ((1 - r) ^ 2 * (1 + r) ^ 2)) *
            ((1 - r) ^ 2 * ‖rx‖ ^ 2) := by
          field_simp [h1r_pos.ne', h1pr_pos.ne']
      _ ≤ (1 / 2 : ℝ) * ((1 - 3 * r) ^ 2 / ((1 - r) ^ 2 * (1 + r) ^ 2)) * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hg_ge_rx_sq hcoef_nn
  have hterm_nn : 0 ≤ ((1 - 3 * r) / (1 + r)) ^ 2 * merit f s₀ u := by
    rw [merit_def]; positivity
  rw [hmerit_expand, hinner_eq]
  dsimp [q]
  rw [sub_mul, one_mul, mul_assoc]
  linarith

/-- **Unconditional horizon-logarithmic gradient-descent step complexity for strongly contractive
nSSMs**: for fixed dimension `D > 0`, strong contraction bound `0 ≤ r < 1 / 3` (matching the
`exp lam < 1 / 3` contraction regime), `L > 0`, and polynomial initial-residual coefficients
`C ≥ 0, p ≥ 0`, with fixed `T`-independent step size
`α := (1 - 3 * r) / ((1 - r) * (1 + r) ^ 2) > 0`, there exist `T`-independent constants `A, B ≥ 0`
such that for every horizon `T > 0`, every `C¹` `r`-contractive SSM `f`, and every `(s₀, sInit)`
with `‖residual f s₀ sInit‖ ≤ C * T ^ p`, gradient descent reaches the `< 2 * μ / L` quadratic
convergence basin within `A * Real.log T + B` steps (`O(log T)` gradient steps, with zero global
smoothness assumptions). -/
theorem merit_gd_steps_log_horizon_of_contraction
    {D : ℕ} (hD : 0 < D) {r L C p : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1 / 3) (hL : 0 < L) (hC : 0 ≤ C) (hp : 0 ≤ p) :
    let α : ℝ := (1 - 3 * r) / ((1 - r) * (1 + r) ^ 2)
    0 < α ∧
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
        ∀ {T : ℕ}, 0 < T →
          ∀ (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)),
            (∀ t : Fin T, ContDiff ℝ 1 (f t)) →
            (∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
              0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ r) →
            ∀ (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)),
              ‖residual f s₀ sInit‖ ≤ C * (T : ℝ) ^ p →
              ∃ k : ℕ, (k : ℝ) ≤ A * Real.log T + B ∧
                ‖residual f s₀
                  ((fun u ↦ u - α •
                    ((residualJacobian f u)ᵀ.toEuclideanLin (residual f s₀ u)))^[k] sInit)‖ <
                  2 * meritPLConst f Set.univ / L := by
  intro α
  have h13_pos : 0 < 1 - 3 * r := by linarith
  have hr_lt1 : r < 1 := by linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have h1pr_pos : 0 < 1 + r := by linarith
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let μ₀ : ℝ := (1 - r) ^ 2
  have hμ₀_pos : 0 < μ₀ := sq_pos_of_pos h1r_pos
  let q : ℝ := 1 - (1 / 2 : ℝ) * ((1 - 3 * r) / (1 + r)) ^ 2
  have hratio_le1 : (1 - 3 * r) / (1 + r) ≤ 1 :=
    (div_le_one h1pr_pos).mpr (by linarith)
  have hratio_pos : 0 < (1 - 3 * r) / (1 + r) := div_pos h13_pos h1pr_pos
  have hratio_sq_le1 : ((1 - 3 * r) / (1 + r)) ^ 2 ≤ 1 :=
    pow_le_one₀ hratio_pos.le hratio_le1
  have hq_pos : 0 < q := by dsimp [q]; nlinarith
  have hq_lt1 : q < 1 := by
    dsimp [q]
    have hsq_pos : 0 < ((1 - 3 * r) / (1 + r)) ^ 2 := sq_pos_of_pos hratio_pos
    linarith
  have h1q_gt : 1 < 1 / q := one_lt_one_div hq_pos hq_lt1
  have hlogq_pos : 0 < Real.log (1 / q) := Real.log_pos h1q_gt
  let B₀ : ℝ := (C * L / (2 * μ₀)) ^ 2
  let A : ℝ := (2 * p) / Real.log (1 / q)
  let B : ℝ := 1 + if C = 0 then 0 else max 0 (Real.log B₀ / Real.log (1 / q))
  refine ⟨hα_pos, A, B, by positivity, by positivity, ?_⟩
  intro T hT f hf hstep s₀ sInit hinit
  have hμ_lb : μ₀ ≤ meritPLConst f Set.univ :=
    meritPLConst_ge_one_sub_sq_of_contraction hT hD f hr₀ hr_lt1 hstep
  have hμ_pos : 0 < meritPLConst f Set.univ := lt_of_lt_of_le hμ₀_pos hμ_lb
  let μ := meritPLConst f Set.univ
  let gdStep : EuclideanSpace ℝ (Fin T × Fin D) → EuclideanSpace ℝ (Fin T × Fin D) :=
    fun u ↦ u - α • ((residualJacobian f u)ᵀ.toEuclideanLin (residual f s₀ u))
  have hgd_pow : ∀ k : ℕ, ‖residual f s₀ (gdStep^[k] sInit)‖ ^ 2 ≤
      q ^ k * ‖residual f s₀ sInit‖ ^ 2 := fun k ↦ by
    have hm : merit f s₀ (gdStep^[k] sInit) ≤ q ^ k * merit f s₀ sInit := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        have hstep1 := merit_gd_one_step_strong_contraction hT hD f hf hr₀ hr₁ hstep s₀
          (gdStep^[k] sInit)
        exact hstep1.trans
          ((mul_le_mul_of_nonneg_left ih hq_pos.le).trans_eq (mul_assoc _ _ _).symm)
    rw [merit_def, merit_def] at hm
    linarith
  by_cases hC0 : C = 0
  · refine ⟨0, ?_, ?_⟩
    · dsimp only [A, B]; simp only [Nat.cast_zero, hC0, ↓reduceIte]
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
      positivity
    · rw [Function.iterate_zero_apply]
      have hr0 : ‖residual f s₀ sInit‖ = 0 :=
        le_antisymm (hinit.trans_eq (by simp [hC0])) (norm_nonneg _)
      rw [hr0]; positivity
  · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
    let R := (C * (T : ℝ) ^ p * L / (2 * μ₀)) ^ 2
    have hR_pos : 0 < R := by dsimp [R]; positivity
    let x : ℝ := max 0 (Real.log R / Real.log (1 / q))
    let k : ℕ := if R < 1 then 0 else Nat.floor x + 1
    have hR_eq : R = B₀ * (T : ℝ) ^ (2 * p) := by
      dsimp [R, B₀]
      calc (C * (T : ℝ) ^ p * L / (2 * μ₀)) ^ 2
          = ((C * L / (2 * μ₀)) * (T : ℝ) ^ p) ^ 2 := by ring
        _ = (C * L / (2 * μ₀)) ^ 2 * ((T : ℝ) ^ p) ^ 2 := mul_pow _ _ 2
        _ = (C * L / (2 * μ₀)) ^ 2 * (T : ℝ) ^ (2 * p) := by
            rw [← Real.rpow_natCast ((T : ℝ) ^ p) 2, ← Real.rpow_mul hT_pos.le,
              Nat.cast_ofNat, mul_comm p 2]
    have hlog_split : Real.log R / Real.log (1 / q) =
        ((2 * p) / Real.log (1 / q)) * Real.log T + Real.log B₀ / Real.log (1 / q) := by
      have hB₀_pos : 0 < B₀ := by dsimp [B₀]; positivity
      rw [hR_eq, Real.log_mul hB₀_pos.ne' (Real.rpow_pos_of_pos hT_pos (2 * p)).ne',
        Real.log_rpow hT_pos]
      ring
    have hk_le : (k : ℝ) ≤ A * Real.log T + B := by
      dsimp only [A, B]; simp only [hC0, ↓reduceIte]
      by_cases hR1 : R < 1
      · simp only [k, hR1, ↓reduceIte, Nat.cast_zero]
        positivity
      · simp only [k, hR1, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        have hx_le : x ≤ ((2 * p) / Real.log (1 / q)) * Real.log T +
            max 0 (Real.log B₀ / Real.log (1 / q)) := by
          dsimp [x]; rw [hlog_split]
          refine max_le (by positivity) ?_
          exact add_le_add le_rfl (le_max_right 0 _)
        linarith [Nat.floor_le (le_max_left 0 (Real.log R / Real.log (1 / q)))]
    have hk_bound : q ^ k * ‖residual f s₀ sInit‖ ^ 2 < (2 * μ₀ / L) ^ 2 := by
      by_cases hR1 : R < 1
      · have hk0 : k = 0 := by simp [k, hR1]
        rw [hk0, pow_zero, one_mul]
        have hsq : ‖residual f s₀ sInit‖ ^ 2 ≤ (C * (T : ℝ) ^ p) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hinit 2
        have hlt' : (C * (T : ℝ) ^ p) ^ 2 < (2 * μ₀ / L) ^ 2 := by
          dsimp [R] at hR1
          rw [show C * (T : ℝ) ^ p * L / (2 * μ₀) = (C * (T : ℝ) ^ p) / (2 * μ₀ / L) by
            field_simp, div_pow, div_lt_one (by positivity)] at hR1
          exact hR1
        exact hsq.trans_lt hlt'
      · have hk_eq : k = Nat.floor x + 1 := by simp [k, hR1]
        have hlt : Real.log R / Real.log (1 / q) < (k : ℝ) := by
          rw [hk_eq]; push_cast
          exact (le_max_right 0 _).trans_lt (Nat.lt_floor_add_one x)
        have hmul : Real.log R < (k : ℝ) * Real.log (1 / q) := (div_lt_iff₀ hlogq_pos).mp hlt
        have hexp := Real.exp_lt_exp.mpr hmul
        have h1q_pos : 0 < 1 / q := div_pos one_pos hq_pos
        rw [Real.exp_log hR_pos, ← Real.log_rpow h1q_pos,
          Real.exp_log (Real.rpow_pos_of_pos h1q_pos _), Real.rpow_natCast, one_div, inv_pow,
          lt_inv_comm₀ hR_pos (pow_pos hq_pos k)] at hexp
        have hsq : ‖residual f s₀ sInit‖ ^ 2 ≤ (C * (T : ℝ) ^ p) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hinit 2
        have hqR : q ^ k * (C * (T : ℝ) ^ p) ^ 2 < (2 * μ₀ / L) ^ 2 := by
          calc q ^ k * (C * (T : ℝ) ^ p) ^ 2
              < R⁻¹ * (C * (T : ℝ) ^ p) ^ 2 :=
                mul_lt_mul_of_pos_right hexp (sq_pos_of_pos (by positivity))
            _ = (2 * μ₀ / L) ^ 2 := by dsimp [R]; field_simp
        exact (mul_le_mul_of_nonneg_left hsq (pow_nonneg hq_pos.le k)).trans_lt hqR
    have h2 : (2 * μ₀ / L) ^ 2 ≤ (2 * μ / L) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_lb zero_le_two) hL.le
    have hlt_sq : ‖residual f s₀ (gdStep^[k] sInit)‖ ^ 2 < (2 * μ / L) ^ 2 :=
      (hgd_pow k).trans_lt (hk_bound.trans_le h2)
    have h2μL_pos : 0 < 2 * μ / L := by positivity
    refine ⟨k, hk_le, ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq h2μL_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq

end HorizonComplexity

noncomputable section IntendedDomainWitness

/-- Concrete 2D nonlinear contractive step map `x ↦ (1 / 8) x + (1 / 16) sin(x)`. -/
def contractiveNonlinStep (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ (1 / 8 : ℝ) * x i + (1 / 16 : ℝ) * Real.sin (x i)

/-- `contractiveNonlinStep` is `C¹` everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_contractiveNonlinStep : ContDiff ℝ 1 contractiveNonlinStep := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  have hpi : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
      fun i : Fin 2 ↦ (1 / 8 : ℝ) * x i + (1 / 16 : ℝ) * Real.sin (x i)) := by
    rw [contDiff_pi]
    intro i
    let coord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp e.toContinuousLinearMap
    exact (contDiff_const.mul coord.contDiff).add
      (contDiff_const.mul (Real.contDiff_sin.comp coord.contDiff))
  exact e.symm.contDiff.comp hpi

/-- Exact Fréchet derivative of `contractiveNonlinStep` as a diagonal matrix. -/
theorem hasFDerivAt_contractiveNonlinStep (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt contractiveNonlinStep
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun i : Fin 2 ↦ (1 / 8 : ℝ) + (1 / 16 : ℝ) * Real.cos (x i))) x := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  have hcoord : ∀ i : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 8 : ℝ) * y i + (1 / 16 : ℝ) * Real.sin (y i))
      (((1 / 8 : ℝ) + (1 / 16 : ℝ) * Real.cos (x i)) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
          e.toContinuousLinearMap)) x := fun i ↦ by
    let coord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp e.toContinuousLinearMap
    have hlin : HasFDerivAt (fun y ↦ (1 / 8 : ℝ) * coord y) ((1 / 8 : ℝ) • coord) x :=
      coord.hasFDerivAt.const_mul (1 / 8 : ℝ)
    have hsin := ((Real.hasDerivAt_sin (x i)).comp_hasFDerivAt x coord.hasFDerivAt).const_mul
      (1 / 16 : ℝ)
    exact (hlin.add hsin).congr_fderiv (by rw [smul_smul, add_smul])
  have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp x (hasFDerivAt_pi.mpr hcoord)
  have hderiv_eq :
      e.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i ↦
            ((1 / 8 : ℝ) + (1 / 16 : ℝ) * Real.cos (x i)) •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
                e.toContinuousLinearMap)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.diagonal fun i : Fin 2 ↦ (1 / 8 : ℝ) + (1 / 16 : ℝ) * Real.cos (x i)) := by
    ext y i
    simp [e, Matrix.mulVec_diagonal]
  rwa [hderiv_eq] at hcomp

private lemma stepJacobian_contractiveNonlinStep (t : Fin 3) (u : EuclideanSpace ℝ (Fin 2)) :
    stepJacobian (fun _ : Fin 3 ↦ contractiveNonlinStep) t u =
      Matrix.diagonal fun i : Fin 2 ↦ (1 / 8 : ℝ) + (1 / 16 : ℝ) * Real.cos (u i) := by
  rw [stepJacobian_def, (hasFDerivAt_contractiveNonlinStep u).fderiv]
  exact Matrix.toEuclideanLin.symm_apply_apply _

private lemma chainProd_diagonal_bounds {T D : ℕ} (hD : 0 < D)
    (d : Fin T → Fin D → ℝ) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hd : ∀ t i, lo ≤ d t i ∧ d t i ≤ hi) (t k : ℕ) (hkt : k ≤ t) (ht : t < T) :
    lo ^ k ≤ ‖chainProd (fun j ↦ Matrix.diagonal (d j)) t k‖ ∧
      ‖chainProd (fun j ↦ Matrix.diagonal (d j)) t k‖ ≤ hi ^ k := by
  have hdiag : ∀ (k' t' : ℕ), k' ≤ t' → t' < T →
      ∃ v : Fin D → ℝ, chainProd (fun j ↦ Matrix.diagonal (d j)) t' k' = Matrix.diagonal v ∧
        ∀ i, lo ^ k' ≤ v i ∧ v i ≤ hi ^ k' := by
    intro k'; induction k' with
    | zero =>
      intro t' _ _
      exact ⟨fun _ ↦ 1, by simp [Matrix.diagonal_one], fun _ ↦ by simp⟩
    | succ k' ih =>
      intro t' hk' ht'
      obtain ⟨v, hv_eq, hv_bd⟩ := ih (t' - 1) (by omega) (by omega)
      refine ⟨fun i ↦ d ⟨t', ht'⟩ i * v i, ?_, fun i ↦ ?_⟩
      · rw [chainProd_succ, dite_eq_left_of_eq_true (eq_true ht'), hv_eq,
          Matrix.diagonal_mul_diagonal]
      · have hhi : 0 ≤ hi := hlo.trans ((hd ⟨t', ht'⟩ i).1.trans (hd ⟨t', ht'⟩ i).2)
        have hd_nn : 0 ≤ d ⟨t', ht'⟩ i := hlo.trans (hd ⟨t', ht'⟩ i).1
        rw [pow_succ', pow_succ']
        exact ⟨mul_le_mul (hd ⟨t', ht'⟩ i).1 (hv_bd i).1 (pow_nonneg hlo k') hd_nn,
          mul_le_mul (hd ⟨t', ht'⟩ i).2 (hv_bd i).2 ((pow_nonneg hlo k').trans (hv_bd i).1) hhi⟩
  obtain ⟨v, hv_eq, hv_bd⟩ := hdiag k t hkt ht
  rw [hv_eq, Matrix.l2_opNorm_diagonal]
  let i₀ : Fin D := ⟨0, hD⟩
  have hhi : 0 ≤ hi := hlo.trans ((hd ⟨t, ht⟩ i₀).1.trans (hd ⟨t, ht⟩ i₀).2)
  refine ⟨?_, ?_⟩
  · have hv0 : |v i₀| = v i₀ := abs_of_nonneg ((pow_nonneg hlo k).trans (hv_bd i₀).1)
    have hnorm0 := norm_le_pi_norm v i₀
    rw [Real.norm_eq_abs, hv0] at hnorm0
    exact (hv_bd i₀).1.trans hnorm0
  · refine (pi_norm_le_iff_of_nonneg (pow_nonneg hhi k)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ((pow_nonneg hlo k).trans (hv_bd i).1)]
    exact (hv_bd i).2

private lemma abs_cos_sub_cos_le_abs (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have hdiff : ∀ z ∈ Set.univ, DifferentiableAt ℝ Real.cos z := fun z _ ↦
    Real.hasDerivAt_cos z |>.differentiableAt
  have hbd : ∀ z ∈ Set.univ, ‖deriv Real.cos z‖ ≤ (1 : ℝ) := fun z _ ↦ by
    rw [(Real.hasDerivAt_cos z).deriv, Real.norm_eq_abs, abs_neg]
    exact Real.abs_sin_le_one z
  simpa only [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff hbd (Set.mem_univ y) (Set.mem_univ x)

/-- **Joint intended-domain non-vacuity witness**: the coupled 3-step, 2-dimensional nonlinear
contractive SSM `f_t(x) = (1 / 8) x + (1 / 16) sin(x)` simultaneously satisfies `0 < T`, `0 < D`,
`ContDiff ℝ 1`, non-constant `(1 / 16)`-Lipschitz step Jacobians, global LLE regularity
`HasLLERegularity f (9 / 4) (1 / 4) (Real.log (1 / 8))` (`a > 1`, `0 < b < 1`, `lam < 0`),
global spectral contraction `‖stepJacobian f t ...‖ ≤ 3 / 16 < 1 / 3` (`β = 1 / 2`), positive PL
conditioning `0 < meritPLConst f Set.univ`, global DEER linear convergence, DEER quadratic basin
entry, sublevel PL gradient-descent linear residual decay, and unconditional strong-contraction
gradient-descent entry into the quadratic basin. -/
theorem nonvacuous_contractive_nonlinear_ssm :
    let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ contractiveNonlinStep
    let s₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
    let sInit : EuclideanSpace ℝ (Fin 3 × Fin 2) := 0
    let L_g : ℝ := (1 + 3 / 16) ^ 2 + (1 / 16) * ‖residual f s₀ sInit‖
    let α_gd : ℝ := (1 - 3 * (3 / 16 : ℝ)) / ((1 - (3 / 16 : ℝ)) * (1 + (3 / 16 : ℝ)) ^ 2)
    (∀ t : Fin 3, ContDiff ℝ 1 (f t)) ∧
      stepJacobian f 1 0 ≠ stepJacobian f 1 (WithLp.toLp 2 ![Real.pi, 0]) ∧
      HasLLERegularity f (9 / 4) (1 / 4) (Real.log (1 / 8)) ∧
      (∀ t : Fin 3, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin 2),
        ‖stepJacobian f t u - stepJacobian f t v‖ ≤ (1 / 16 : ℝ) * ‖u - v‖) ∧
      (∀ (t : Fin 3) (s : EuclideanSpace ℝ (Fin 3 × Fin 2)),
        0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ Real.exp (Real.log (3 / 16))) ∧
      0 < meritPLConst f Set.univ ∧
      (∀ i : ℕ, ‖deerIter f s₀ sInit i - trueTrajectory f s₀‖ ≤
        (1 / 2 : ℝ) ^ i * ‖sInit - trueTrajectory f s₀‖) ∧
      (∃ k : ℕ, IsQuadraticallyConvergentFrom f s₀ sInit k (1 / 16) (meritPLConst f Set.univ)) ∧
      (∀ k : ℕ,
        ‖residual f s₀
          ((fun u ↦ u - (1 / L_g) •
            ((residualJacobian f u)ᵀ.toEuclideanLin (residual f s₀ u)))^[k] sInit)‖ ^ 2 ≤
          (1 - meritPLConst f Set.univ / L_g) ^ k * ‖residual f s₀ sInit‖ ^ 2) ∧
      (∃ k : ℕ,
        ‖residual f s₀
          ((fun u ↦ u - α_gd •
            ((residualJacobian f u)ᵀ.toEuclideanLin (residual f s₀ u)))^[k] sInit)‖ <
          2 * meritPLConst f Set.univ / (1 / 16)) := by
  dsimp only
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ contractiveNonlinStep
  let s₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
  let sInit : EuclideanSpace ℝ (Fin 3 × Fin 2) := 0
  let L_g : ℝ := (1 + 3 / 16) ^ 2 + (1 / 16) * ‖residual f s₀ sInit‖
  let α_gd : ℝ := (1 - 3 * (3 / 16 : ℝ)) / ((1 - (3 / 16 : ℝ)) * (1 + (3 / 16 : ℝ)) ^ 2)
  have hcont : ∀ t : Fin 3, ContDiff ℝ 1 (f t) := fun _ ↦ contDiff_contractiveNonlinStep
  have hne : stepJacobian f 1 0 ≠ stepJacobian f 1 (WithLp.toLp 2 ![Real.pi, 0]) := by
    rw [stepJacobian_contractiveNonlinStep, stepJacobian_contractiveNonlinStep]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.diagonal_apply_eq, PiLp.zero_apply, Real.cos_zero, mul_one,
      Matrix.cons_val_zero, Real.cos_pi, mul_neg] at h00
    linarith
  have hd_bd : ∀ (s : EuclideanSpace ℝ (Fin 3 × Fin 2)) (j : Fin 3) (i : Fin 2),
      (1 / 16 : ℝ) ≤ (1 / 8 : ℝ) + (1 / 16 : ℝ) * Real.cos (prevState 0 s j i) ∧
        (1 / 8 : ℝ) + (1 / 16 : ℝ) * Real.cos (prevState 0 s j i) ≤ 3 / 16 := fun s j i ↦ by
    have hcos := Real.cos_le_one (prevState 0 s j i)
    have hcos' := Real.neg_one_le_cos (prevState 0 s j i)
    constructor <;> linarith
  have hlle : HasLLERegularity f (9 / 4) (1 / 4) (Real.log (1 / 8)) := by
    rw [hasLLERegularity_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun t k hkt ht s ↦ ?_⟩
    have hstep_eq : (fun j : Fin 3 ↦ stepJacobian f j (prevState 0 s j)) =
        fun j : Fin 3 ↦
          Matrix.diagonal (fun i : Fin 2 ↦
            (1 / 8 : ℝ) + (1 / 16 : ℝ) * Real.cos (prevState 0 s j i)) :=
      funext fun j ↦ stepJacobian_contractiveNonlinStep j (prevState 0 s j)
    rw [hstep_eq]
    obtain ⟨hlo, hhi⟩ := chainProd_diagonal_bounds (by norm_num : 0 < 2)
      (fun j i ↦ (1 / 8 : ℝ) + (1 / 16 : ℝ) * Real.cos (prevState 0 s j i))
      (by norm_num : (0 : ℝ) ≤ 1 / 16) (hd_bd s) t k hkt ht
    have hexp : Real.exp (Real.log (1 / 8 : ℝ) * (k : ℝ)) = (1 / 8 : ℝ) ^ k := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hexp]
    have hk2 : k ≤ 2 := by omega
    have hlo_cmp : (1 / 4 : ℝ) * (1 / 8 : ℝ) ^ k ≤ (1 / 16 : ℝ) ^ k := by
      interval_cases k <;> norm_num
    have hhi_cmp : (3 / 16 : ℝ) ^ k ≤ (9 / 4 : ℝ) * (1 / 8 : ℝ) ^ k := by
      interval_cases k <;> norm_num
    exact ⟨hlo_cmp.trans hlo, hhi.trans hhi_cmp⟩
  have hlip : ∀ t : Fin 3, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin 2),
      ‖stepJacobian f t u - stepJacobian f t v‖ ≤ (1 / 16 : ℝ) * ‖u - v‖ := fun t _ u v ↦ by
    rw [stepJacobian_contractiveNonlinStep, stepJacobian_contractiveNonlinStep]
    have hsub :
        (Matrix.diagonal fun i : Fin 2 ↦ (1 / 8 : ℝ) + (1 / 16 : ℝ) * Real.cos (u i)) -
          (Matrix.diagonal fun i : Fin 2 ↦ (1 / 8 : ℝ) + (1 / 16 : ℝ) * Real.cos (v i)) =
          Matrix.diagonal fun i : Fin 2 ↦
            (1 / 16 : ℝ) * (Real.cos (u i) - Real.cos (v i)) := by
      ext i j; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*, mul_sub]
    rw [hsub, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hcos_lip := abs_cos_sub_cos_le_abs (u i) (v i)
    have hi_le : |u i - v i| ≤ ‖u - v‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    exact mul_le_mul_of_nonneg_left (hcos_lip.trans hi_le) (by norm_num)
  have hstep_r : ∀ (t : Fin 3) (s : EuclideanSpace ℝ (Fin 3 × Fin 2)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ (3 / 16 : ℝ) := fun t s _ ↦ by
    rw [stepJacobian_contractiveNonlinStep, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans (hd_bd s t i).1)]
    exact (hd_bd s t i).2
  have hstep_bd : ∀ (t : Fin 3) (s : EuclideanSpace ℝ (Fin 3 × Fin 2)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ Real.exp (Real.log (3 / 16)) :=
    fun t s ht ↦ by rw [Real.exp_log (by norm_num)]; exact hstep_r t s ht
  have hlog_ne : Real.log (1 / 8 : ℝ) ≠ 0 :=
    (Real.log_neg (by norm_num) (by norm_num)).ne
  have hμ : 0 < meritPLConst f Set.univ :=
    (sqrt_meritPLConst_bounds_of_lleRegularity f Set.univ (by norm_num) (by norm_num)
      Set.univ_nonempty hlog_ne hlle).1
  have hlam_le : Real.log (3 / 16 : ℝ) ≤ Real.log ((1 / 2 : ℝ) / (2 + 1 / 2)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hconv := (deer_converges_no_overshoot_of_le_log f hcont (by norm_num) (by norm_num)
    hstep_bd hlam_le).2.2.2 s₀ sInit
  have hsteps := deer_steps_to_quadratic_basin_of_contraction f hcont (β := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 16) hμ hstep_bd
    (by rw [Real.exp_log (by norm_num)]; norm_num) s₀ sInit
  obtain ⟨k, -, hk_basin⟩ := hsteps.2
  have hquad := deer_quadratic_basin_of_meritPLConst f hcont Set.univ
    (by norm_num : (0 : ℝ) < 1 / 16) hlip hμ s₀ sInit k (fun _ ↦ Set.mem_univ _) hk_basin
  have hgd_sub : ∀ m : ℕ,
      ‖residual f s₀
        ((fun u ↦ u - (1 / L_g) •
          ((residualJacobian f u)ᵀ.toEuclideanLin (residual f s₀ u)))^[m] sInit)‖ ^ 2 ≤
        (1 - meritPLConst f Set.univ / L_g) ^ m * ‖residual f s₀ sInit‖ ^ 2 := fun m ↦
    (merit_gd_steps_to_quadratic_basin f hcont s₀ (by norm_num : (0 : ℝ) ≤ 3 / 16)
      (by norm_num : (0 : ℝ) < 1 / 16) hμ hstep_r hlip sInit le_rfl m).2.2.2.1
  have hgd_log_ex := merit_gd_steps_log_horizon_of_contraction (D := 2) (by norm_num)
    (r := 3 / 16) (L := 1 / 16) (C := ‖residual f s₀ sInit‖) (p := 0)
    (by norm_num) (by norm_num) (by norm_num) (norm_nonneg _) le_rfl
  obtain ⟨-, A_gd, B_gd, -, -, hgd_log⟩ := hgd_log_ex
  obtain ⟨k_gd, -, hk_gd⟩ := hgd_log (T := 3) (by norm_num) f hcont hstep_r s₀ sInit
    (by simp)
  exact ⟨hcont, hne, hlle, hlip, hstep_bd, hμ, hconv, ⟨k, hquad⟩, hgd_sub, ⟨k_gd, hk_gd⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2508_16817
