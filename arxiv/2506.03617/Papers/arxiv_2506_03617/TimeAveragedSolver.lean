module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, Qing Huo Liu, Qiwei Zhan,
   Eric T. Chung, Changqing Ye, "MatExPre: A matrix exponential preconditioner for the
   high-frequency Helmholtz equation", arXiv:2506.03617,
   https://arxiv.org/abs/2506.03617. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See
   Papers/arxiv_2506_03617/README.md.
-/

public import Papers.arxiv_2506_03617.TimeDomainSolvers

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Averaged Schrödinger Solver and Resolvent Bound (Section 2.2)

Formalization of Section 2.2 of Shubin Fu, Qing Huo Liu, Qiwei Zhan, Eric T. Chung, and
Changqing Ye, *MatExPre: A matrix exponential preconditioner for the high-frequency Helmholtz
equation* (`arXiv:2506.03617`), developing the time-averaged Schrödinger fixed-point solver
$\mathcal{G}_{T,g} v = T^{-1} \int_0^T e^{\mathrm{i}\omega^2 t}\tilde{v}(t)\,\mathrm{d}t$
(`thm:fixed-point-ver-2`), concrete counterexamples refuting the printed
$\max_k |\lambda_k + \omega^2| T > 2$ condition and modewise denominator inequality, the
repaired convergence theorems under $\min_k |\lambda_k + \omega^2| T > 2$ in both modal spectral
and Banach-space operator forms, the resolvent eigenvalue lower bound
$\|(\omega^2\mathcal{I} + \mathcal{H})^{-1}\|^{-1} \le |\omega^2 + \lambda|$ and direct
resolvent-bound convergence corollaries for $T > 2\|(\omega^2\mathcal{I} + \mathcal{H})^{-1}\|$,
and a concrete joint witness on `EuclideanSpace ℂ (Fin 2)`.

All declarations are proved from standard Lean axioms without additional assumptions.

## Main declarations

- **Modal & coordinatewise time-averaged solver $\mathcal{G}_{T,g}$**:
  - `Papers.arxiv_2506_03617.avgSchrodingerStepMode`,
    `Papers.arxiv_2506_03617.avgSchrodingerStepMode_def`,
    `Papers.arxiv_2506_03617.avgSchrodingerStep`,
    `Papers.arxiv_2506_03617.avgSchrodingerStep_def`.
  - `Papers.arxiv_2506_03617.avgSchrodingerStepMode_sub`,
    `Papers.arxiv_2506_03617.norm_avgSchrodingerStepMode_sub_le_exp_add_one`,
    `Papers.arxiv_2506_03617.norm_avgSchrodingerStepMode_sub_le_two_div`,
    `Papers.arxiv_2506_03617.avgSchrodingerStepMode_eq_self_iff`.
- **Banach-space operator time-averaged solver $\mathcal{G}_{T,g}$**:
  - `Papers.arxiv_2506_03617.avgSchrodingerOpStep`,
    `Papers.arxiv_2506_03617.avgSchrodingerOpStep_def`,
    `Papers.arxiv_2506_03617.avgSchrodingerOpStep_eq_spectral`,
    `Papers.arxiv_2506_03617.avgSchrodingerOpStep_iterate_eq_spectral`.
- **Counterexamples to the printed `thm:fixed-point-ver-2` hypothesis & inequality**:
  - `Papers.arxiv_2506_03617.avgSchrodingerStep_max_bound_counterexample`,
    `Papers.arxiv_2506_03617.avgSchrodingerOpStep_max_bound_counterexample`,
    `Papers.arxiv_2506_03617.avgSchrodingerStep_max_step_ineq_counterexample`.
- **Repaired convergence theorems (`thm:fixed-point-ver-2`)**:
  - `Papers.arxiv_2506_03617.avgSchrodingerStep_fixedPoint_convergence`,
    `Papers.arxiv_2506_03617.avgSchrodingerStep_fixedPoint_convergence_of_inf_gt`,
    `Papers.arxiv_2506_03617.avgSchrodingerOpStep_fixedPoint_convergence`,
    `Papers.arxiv_2506_03617.avgSchrodingerOpStep_fixedPoint_convergence_of_inf_gt`.
- **Resolvent eigenvalue lower bound, direct convergence corollaries & witness**:
  - `Papers.arxiv_2506_03617.norm_eigenvec_le_mul_resolvent_norm`,
    `Papers.arxiv_2506_03617.one_le_norm_shift_mul_resolvent_norm`,
    `Papers.arxiv_2506_03617.inv_resolvent_norm_le_norm_shift`,
    `Papers.arxiv_2506_03617.avgSchrodingerStep_fixedPoint_convergence_of_resolvent_bound`,
    `Papers.arxiv_2506_03617.avgSchrodingerOpStep_fixedPoint_convergence_of_resolvent_bound`,
    `Papers.arxiv_2506_03617.joint_solvers_euclidean_witness`.

## Source correspondence

- Time-averaged solver $\mathcal{G}_{T,g}$ and fixed-point convergence
  (`\label{thm:fixed-point-ver-2}`, `main-text.tex`, Section 2.2, lines 211–232).
- Resolvent eigenvalue lower bound and direct resolvent-bound convergence corollaries
  (`main-text.tex`, Section 2.2, lines 233–240).
-/

public section

namespace Papers.arxiv_2506_03617

open Filter Topology MeasureTheory

/-! ### Private analytic and spectral helpers -/

private lemma hasDerivAt_ofReal_local (t : ℝ) : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

private lemma hasDerivAt_cexp_const_mul_local (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * τ)) (c * Complex.exp (c * t)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ c * (τ : ℂ)) c t := by
    simpa [mul_one] using (hasDerivAt_ofReal_local t).const_mul c
  simpa [mul_comm] using hlin.cexp

private lemma integral_cexp_const_mul_local {c : ℂ} (hc : c ≠ 0) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, Complex.exp (c * τ)) = (Complex.exp (c * t) - 1) / c := by
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (c * s) / c) (Complex.exp (c * τ)) τ := by
    intro τ _
    have h := (hasDerivAt_cexp_const_mul_local c τ).div_const c
    rwa [mul_div_cancel_left₀ _ hc] at h
  have hcont : Continuous fun τ : ℝ ↦ Complex.exp (c * τ) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  simp [sub_div]

private lemma norm_cexp_I_mul_shift_local (ω t : ℝ) (lam : ℂ) :
    ‖Complex.exp (Complex.I * t * (lam + (ω : ℂ) ^ 2))‖ = Real.exp (-lam.im * t) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, sq]
  ring

private lemma continuous_schrodingerModeSol_local (ω : ℝ) (lam g₀ v₀ : ℂ) :
    Continuous (schrodingerModeSol ω lam g₀ v₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_schrodingerModeSol ω lam g₀ v₀ t).continuousAt

private lemma intervalIntegrable_exp_mul_schrodingerModeSol (ω T : ℝ) (lam g₀ v : ℂ) :
    IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) * schrodingerModeSol ω lam g₀ v t)
      MeasureTheory.volume 0 T :=
  ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul
    (continuous_schrodingerModeSol_local ω lam g₀ v)).intervalIntegrable 0 T

private lemma exp_mul_schrodingerModeSol_sub_local (ω t : ℝ) (lam g₀ v' v'' : ℂ) :
    Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) * schrodingerModeSol ω lam g₀ v' t -
        Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) * schrodingerModeSol ω lam g₀ v'' t =
      Complex.exp (Complex.I * t * (lam + (ω : ℂ) ^ 2)) * (v' - v'') := by
  rw [schrodingerModeSol_def, schrodingerModeSol_def]
  have hprod :
      Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) * Complex.exp (Complex.I * t * lam) =
        Complex.exp (Complex.I * t * (lam + (ω : ℂ) ^ 2)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [← hprod]
  ring

private lemma exp_mul_schrodingerModeSol_fixedPoint_local (ω t : ℝ) {lam : ℂ} (g₀ : ℂ)
    (hlam : lam + (ω : ℂ) ^ 2 ≠ 0) :
    Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) *
        schrodingerModeSol ω lam g₀ (-g₀ / (lam + (ω : ℂ) ^ 2)) t =
      -g₀ / (lam + (ω : ℂ) ^ 2) := by
  rw [schrodingerModeSol_eq_exp ω g₀ _ t hlam, ← mul_assoc, ← Complex.exp_add]
  have hz :
      Complex.I * (ω : ℂ) ^ 2 * (t : ℂ) + -Complex.I * (ω : ℂ) ^ 2 * (t : ℂ) = 0 := by
    ring
  rw [hz, Complex.exp_zero, one_mul]
  field_simp [hlam]
  ring

private lemma tendsto_finset_sum_nhds_local {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} {s : Finset ι} {f : ι → α → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_local {ι X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (s : Finset ι) (f : ι → ℝ → X) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ τ in a..b, ∑ i ∈ s, f i τ) = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun τ : ℝ ↦ ∑ i ∈ t, f i τ) volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact (continuous_const : Continuous (fun _ : ℝ ↦ (0 : X))).intervalIntegrable a b
    | insert i t hi ih =>
      intro ht
      simp_rw [Finset.sum_insert hi]
      exact (ht i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hs_hf : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add hi_int (hint s hs_hf), ih hs_hf]

private lemma tendsto_iterate_of_contraction_local {F : ℂ → ℂ} {zStar : ℂ} {r : ℝ}
    (hFix : F zStar = zStar) (hr_lt : r < 1)
    (hContract : ∀ v' v'', ‖F v' - F v''‖ ≤ r * ‖v' - v''‖) (z₀ : ℂ) :
    Tendsto (fun n : ℕ ↦ F^[n] z₀) atTop (nhds zStar) := by
  have hr_nonneg : 0 ≤ max r 0 := le_max_right r 0
  have hr'_lt : max r 0 < 1 := max_lt hr_lt zero_lt_one
  have hBound : ∀ n : ℕ, ‖F^[n] z₀ - zStar‖ ≤ (max r 0) ^ n * ‖z₀ - zStar‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      calc
        ‖F^[n + 1] z₀ - zStar‖ = ‖F (F^[n] z₀) - F zStar‖ := by
          rw [Function.iterate_succ_apply', hFix]
        _ ≤ r * ‖F^[n] z₀ - zStar‖ := hContract _ _
        _ ≤ max r 0 * ‖F^[n] z₀ - zStar‖ :=
          mul_le_mul_of_nonneg_right (le_max_left r 0) (norm_nonneg _)
        _ ≤ max r 0 * ((max r 0) ^ n * ‖z₀ - zStar‖) :=
          mul_le_mul_of_nonneg_left ih hr_nonneg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hBound ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr'_lt).mul_const ‖z₀ - zStar‖

private lemma diagonal_toEuclideanLin_basisFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (k : ι) :
    (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.basisFun ι ℂ k) =
      d k • EuclideanSpace.basisFun ι ℂ k := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  change (Matrix.diagonal d).toLin (EuclideanSpace.basisFun ι ℂ).toBasis
      (EuclideanSpace.basisFun ι ℂ).toBasis ((EuclideanSpace.basisFun ι ℂ).toBasis k) =
    d k • (EuclideanSpace.basisFun ι ℂ).toBasis k
  rw [Matrix.toLin_self]
  simp [Matrix.diagonal]

/-! ### 1. Modal and coordinatewise time-averaged solver $\mathcal{G}_{T,g}$ -/

/-- Single-mode time-averaged propagation step
$(\mathcal{G}_{T,g} v)_k =
  T^{-1} \int_0^T \exp(\mathrm{i}\omega^2 t)\,\tilde{v}_k(t)\,\mathrm{d}t$. -/
@[expose]
noncomputable def avgSchrodingerStepMode (ω T : ℝ) (lam g₀ v : ℂ) : ℂ :=
  (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T,
    Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) * schrodingerModeSol ω lam g₀ v t

/-- Unfolding formula for `avgSchrodingerStepMode`. -/
theorem avgSchrodingerStepMode_def (ω T : ℝ) (lam g₀ v : ℂ) :
    avgSchrodingerStepMode ω T lam g₀ v =
      (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T,
        Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) * schrodingerModeSol ω lam g₀ v t := by
  rfl

/-- Coordinatewise time-averaged spectral operator $\mathcal{G}_{T,g}$ acting on modal
coefficient vectors. -/
@[expose]
noncomputable def avgSchrodingerStep {ι : Type*} (ω T : ℝ) (lam gCoeff vCoeff : ι → ℂ)
    (k : ι) : ℂ :=
  avgSchrodingerStepMode ω T (lam k) (gCoeff k) (vCoeff k)

/-- Unfolding formula for `avgSchrodingerStep`. -/
theorem avgSchrodingerStep_def {ι : Type*} (ω T : ℝ) (lam gCoeff vCoeff : ι → ℂ) (k : ι) :
    avgSchrodingerStep ω T lam gCoeff vCoeff k =
      avgSchrodingerStepMode ω T (lam k) (gCoeff k) (vCoeff k) := by
  rfl

/-- Exact modal difference identity for `avgSchrodingerStepMode` when $T \ne 0$ and
$\lambda + \omega^2 \ne 0$. -/
theorem avgSchrodingerStepMode_sub {ω T : ℝ} {lam : ℂ} (g₀ v' v'' : ℂ)
    (hT : T ≠ 0) (hlam : lam + (ω : ℂ) ^ 2 ≠ 0) :
    avgSchrodingerStepMode ω T lam g₀ v' - avgSchrodingerStepMode ω T lam g₀ v'' =
      ((Complex.exp (Complex.I * T * (lam + (ω : ℂ) ^ 2)) - 1) /
        (Complex.I * T * (lam + (ω : ℂ) ^ 2))) * (v' - v'') := by
  rw [avgSchrodingerStepMode_def, avgSchrodingerStepMode_def, ← mul_sub,
    ← intervalIntegral.integral_sub
      (intervalIntegrable_exp_mul_schrodingerModeSol ω T lam g₀ v')
      (intervalIntegrable_exp_mul_schrodingerModeSol ω T lam g₀ v'')]
  have hcongr :
      (fun t : ℝ ↦
          Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) * schrodingerModeSol ω lam g₀ v' t -
            Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) * schrodingerModeSol ω lam g₀ v'' t) =
        fun t : ℝ ↦ Complex.exp ((Complex.I * (lam + (ω : ℂ) ^ 2)) * t) * (v' - v'') := by
    ext t
    rw [exp_mul_schrodingerModeSol_sub_local]
    congr 2
    ring
  have hc : Complex.I * (lam + (ω : ℂ) ^ 2) ≠ 0 := mul_ne_zero Complex.I_ne_zero hlam
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  rw [hcongr, intervalIntegral.integral_mul_const, integral_cexp_const_mul_local hc T]
  have hexp : (Complex.I * (lam + (ω : ℂ) ^ 2)) * (T : ℂ) =
      Complex.I * T * (lam + (ω : ℂ) ^ 2) := by ring
  rw [hexp]
  field_simp [Complex.I_ne_zero, hTc, hlam]

/-- Modal difference norm bound for `avgSchrodingerStepMode` in terms of
$(\exp(-\mathrm{Im}(\lambda) T) + 1) / (\|\lambda + \omega^2\| T)$. -/
theorem norm_avgSchrodingerStepMode_sub_le_exp_add_one {ω T : ℝ} {lam : ℂ} (g₀ v' v'' : ℂ)
    (hT : 0 < T) (hlam : lam + (ω : ℂ) ^ 2 ≠ 0) :
    ‖avgSchrodingerStepMode ω T lam g₀ v' - avgSchrodingerStepMode ω T lam g₀ v''‖ ≤
      ((Real.exp (-lam.im * T) + 1) / (‖lam + (ω : ℂ) ^ 2‖ * T)) * ‖v' - v''‖ := by
  rw [avgSchrodingerStepMode_sub g₀ v' v'' hT.ne' hlam, norm_mul, norm_div]
  have hden : ‖Complex.I * (T : ℂ) * (lam + (ω : ℂ) ^ 2)‖ = ‖lam + (ω : ℂ) ^ 2‖ * T := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hT.le, mul_comm]
  rw [hden]
  have hnum : ‖Complex.exp (Complex.I * T * (lam + (ω : ℂ) ^ 2)) - 1‖ ≤
      Real.exp (-lam.im * T) + 1 := by
    calc
      ‖Complex.exp (Complex.I * T * (lam + (ω : ℂ) ^ 2)) - 1‖
        ≤ ‖Complex.exp (Complex.I * T * (lam + (ω : ℂ) ^ 2))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = Real.exp (-lam.im * T) + 1 := by rw [norm_cexp_I_mul_shift_local, norm_one]
  have hpos : 0 ≤ ‖lam + (ω : ℂ) ^ 2‖ * T := mul_nonneg (norm_nonneg _) hT.le
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum hpos) (norm_nonneg _)

/-- Modal contraction bound $2 / (\|\lambda + \omega^2\| T)$ for `avgSchrodingerStepMode` when
$T > 0$, $\mathrm{Im}(\lambda) \ge 0$, and $\lambda + \omega^2 \ne 0$. -/
theorem norm_avgSchrodingerStepMode_sub_le_two_div {ω T : ℝ} {lam : ℂ} (g₀ v' v'' : ℂ)
    (hT : 0 < T) (hIm : 0 ≤ lam.im) (hlam : lam + (ω : ℂ) ^ 2 ≠ 0) :
    ‖avgSchrodingerStepMode ω T lam g₀ v' - avgSchrodingerStepMode ω T lam g₀ v''‖ ≤
      (2 / (‖lam + (ω : ℂ) ^ 2‖ * T)) * ‖v' - v''‖ := by
  refine (norm_avgSchrodingerStepMode_sub_le_exp_add_one g₀ v' v'' hT hlam).trans ?_
  have hexp : Real.exp (-lam.im * T) + 1 ≤ 2 := by
    have hle : -lam.im * T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hIm) hT.le
    linarith [Real.exp_le_one_iff.mpr hle]
  have hpos : 0 ≤ ‖lam + (ω : ℂ) ^ 2‖ * T := mul_nonneg (norm_nonneg _) hT.le
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp hpos) (norm_nonneg _)

private lemma avgSchrodingerStepMode_fixedPoint {ω T : ℝ} {lam : ℂ} (g₀ : ℂ)
    (hT : T ≠ 0) (hlam : lam + (ω : ℂ) ^ 2 ≠ 0) :
    avgSchrodingerStepMode ω T lam g₀ (-g₀ / (lam + (ω : ℂ) ^ 2)) =
      -g₀ / (lam + (ω : ℂ) ^ 2) := by
  rw [avgSchrodingerStepMode_def]
  have hcongr :
      (fun t : ℝ ↦
          Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) *
            schrodingerModeSol ω lam g₀ (-g₀ / (lam + (ω : ℂ) ^ 2)) t) =
        fun _ : ℝ ↦ -g₀ / (lam + (ω : ℂ) ^ 2) := by
    ext t
    exact exp_mul_schrodingerModeSol_fixedPoint_local ω t g₀ hlam
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  rw [hcongr, intervalIntegral.integral_const, sub_zero, Complex.real_smul, ← mul_assoc,
    inv_mul_cancel₀ hTc, one_mul]

/-- Fixed-point characterization for `avgSchrodingerStepMode`: when $T > 0$,
$\mathrm{Im}(\lambda) \ge 0$, and $\|\lambda + \omega^2\| T > 2$, $v$ is a fixed point if and only
if $v = -g_0 / (\lambda + \omega^2)$. -/
theorem avgSchrodingerStepMode_eq_self_iff {ω T : ℝ} {lam : ℂ} (g₀ v : ℂ)
    (hT : 0 < T) (hIm : 0 ≤ lam.im) (hMin : 2 < ‖lam + (ω : ℂ) ^ 2‖ * T) :
    avgSchrodingerStepMode ω T lam g₀ v = v ↔ v = -g₀ / (lam + (ω : ℂ) ^ 2) := by
  have hlam : lam + (ω : ℂ) ^ 2 ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_mul] at hMin
    linarith
  have hFix := avgSchrodingerStepMode_fixedPoint g₀ hT.ne' hlam
  constructor
  · intro hv
    have hsub :
        ‖v - (-g₀ / (lam + (ω : ℂ) ^ 2))‖ ≤
          (2 / (‖lam + (ω : ℂ) ^ 2‖ * T)) * ‖v - (-g₀ / (lam + (ω : ℂ) ^ 2))‖ := by
      have hle := norm_avgSchrodingerStepMode_sub_le_two_div g₀ v (-g₀ / (lam + (ω : ℂ) ^ 2))
        hT hIm hlam
      rwa [hv, hFix] at hle
    have hr_lt : 2 / (‖lam + (ω : ℂ) ^ 2‖ * T) < 1 :=
      (div_lt_one (by linarith)).mpr hMin
    have hzero : ‖v - (-g₀ / (lam + (ω : ℂ) ^ 2))‖ = 0 := by
      nlinarith [norm_nonneg (v - (-g₀ / (lam + (ω : ℂ) ^ 2)))]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · rintro rfl
    exact hFix

private lemma avgSchrodingerStep_iterate_apply {ι : Type*} (ω T : ℝ) (lam gCoeff v₀ : ι → ℂ)
    (n : ℕ) (k : ι) :
    ((avgSchrodingerStep ω T lam gCoeff)^[n] v₀) k =
      (avgSchrodingerStepMode ω T (lam k) (gCoeff k))^[n] (v₀ k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', avgSchrodingerStep_def, ih]

/-! ### 2. Banach-space operator time-averaged solver $\mathcal{G}_{T,g}$ -/

/-- Banach-space time-averaged solver operator
$\mathcal{G}_{T,g} v = T^{-1} \int_0^T \exp(\mathrm{i}\omega^2 t)\,\tilde{v}(t)\,\mathrm{d}t$
defined directly via `schrodingerOpSol`. -/
@[expose]
noncomputable def avgSchrodingerOpStep {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (H : X →L[ℂ] X) (ω T : ℝ) (g v : X) : X :=
  (T : ℂ)⁻¹ • ∫ t in (0 : ℝ)..T,
    Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) • schrodingerOpSol H ω g v t

/-- Unfolding formula for `avgSchrodingerOpStep`. -/
theorem avgSchrodingerOpStep_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (H : X →L[ℂ] X) (ω T : ℝ) (g v : X) :
    avgSchrodingerOpStep H ω T g v =
      (T : ℂ)⁻¹ • ∫ t in (0 : ℝ)..T,
        Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) • schrodingerOpSol H ω g v t := by
  rfl

/-- Spectral action of `avgSchrodingerOpStep` on finite eigenvector expansions. -/
theorem avgSchrodingerOpStep_eq_spectral {ι : Type*} [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (H : X →L[ℂ] X)
    (ω T : ℝ) (Φ : ι → X) (lam gCoeff vCoeff : ι → ℂ) {g v : X}
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hg : g = ∑ k, gCoeff k • Φ k)
    (hv : v = ∑ k, vCoeff k • Φ k) :
    avgSchrodingerOpStep H ω T g v =
      ∑ k, avgSchrodingerStep ω T lam gCoeff vCoeff k • Φ k := by
  rw [avgSchrodingerOpStep_def]
  have hcongr :
      (fun t : ℝ ↦
          Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) • schrodingerOpSol H ω g v t) =
        fun t : ℝ ↦
          ∑ k,
            (Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) *
              schrodingerModeSol ω (lam k) (gCoeff k) (vCoeff k) t) • Φ k := by
    ext t
    rw [schrodingerOpSol_eq_schrodingerSpectralSol H ω Φ lam gCoeff vCoeff hΦ hg hv,
      schrodingerSpectralSol_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
  have hint : ∀ k : ι,
      IntervalIntegrable
        (fun t : ℝ ↦
          (Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) *
            schrodingerModeSol ω (lam k) (gCoeff k) (vCoeff k) t) • Φ k)
        MeasureTheory.volume 0 T := fun k ↦
    (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (continuous_schrodingerModeSol_local ω (lam k) (gCoeff k) (vCoeff k))).smul
        continuous_const).intervalIntegrable 0 T
  rw [hcongr, intervalIntegral_finset_sum_local Finset.univ _ 0 T (fun k _ ↦ hint k),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_smul_const, smul_smul, avgSchrodingerStep_def,
    avgSchrodingerStepMode_def]

/-- Iterated spectral action of `(avgSchrodingerOpStep H ω T g)^[n]` on finite eigenvector
expansions. -/
theorem avgSchrodingerOpStep_iterate_eq_spectral {ι : Type*} [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (H : X →L[ℂ] X)
    (ω T : ℝ) (Φ : ι → X) (lam gCoeff vCoeff : ι → ℂ) {g v₀ : X}
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hg : g = ∑ k, gCoeff k • Φ k)
    (hv₀ : v₀ = ∑ k, vCoeff k • Φ k) (n : ℕ) :
    (avgSchrodingerOpStep H ω T g)^[n] v₀ =
      ∑ k, ((avgSchrodingerStep ω T lam gCoeff)^[n] vCoeff k) • Φ k := by
  induction n with
  | zero => simpa using hv₀
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact avgSchrodingerOpStep_eq_spectral H ω T Φ lam gCoeff _ hΦ hg rfl

/-! ### 3. Counterexamples to the printed `thm:fixed-point-ver-2` bound -/

private lemma avgSchrodingerStepMode_resonant_unit (v : ℂ) :
    avgSchrodingerStepMode 1 1 (-1) 1 v = v + Complex.I / 2 := by
  rw [avgSchrodingerStepMode_def]
  have hcongr :
      (fun t : ℝ ↦
          Complex.exp (Complex.I * ((1 : ℝ) : ℂ) ^ 2 * t) *
            schrodingerModeSol 1 (-1) 1 v t) =
        fun t : ℝ ↦ v + Complex.I * (t : ℂ) := by
    ext t
    rw [schrodingerModeSol_eq_resonant 1 1 v t (by norm_num), ← mul_assoc, ← Complex.exp_add]
    have hz :
        Complex.I * ((1 : ℝ) : ℂ) ^ 2 * (t : ℂ) +
          -Complex.I * ((1 : ℝ) : ℂ) ^ 2 * (t : ℂ) = 0 := by ring
    rw [hz, Complex.exp_zero, one_mul, mul_one]
  rw [hcongr]
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ v * (s : ℂ) + Complex.I * ((s : ℂ) * (s : ℂ) / 2))
        (v + Complex.I * (τ : ℂ)) τ := by
    intro τ _
    have h1 : HasDerivAt (fun s : ℝ ↦ v * (s : ℂ)) v τ := by
      simpa [mul_one] using (hasDerivAt_ofReal_local τ).const_mul v
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((s : ℂ) * (s : ℂ) / 2))
        (Complex.I * (τ : ℂ)) τ := by
      have hsq := (hasDerivAt_ofReal_local τ).mul (hasDerivAt_ofReal_local τ)
      convert (hsq.div_const 2).const_mul Complex.I using 1
      ring
    exact h1.add h2
  have hint : IntervalIntegrable (fun t : ℝ ↦ v + Complex.I * (t : ℂ))
      MeasureTheory.volume 0 1 :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num
  ring

private lemma avgSchrodingerStep_counterexample_iterates :
    let lam : Fin 2 → ℂ := ![(-1 : ℂ), 3]
    let gCoeff : Fin 2 → ℂ := ![(1 : ℂ), 0]
    (∀ n : ℕ, ((avgSchrodingerStep 1 1 lam gCoeff)^[n] 0) 0 = (n : ℂ) * (Complex.I / 2)) ∧
      (∀ n : ℕ, ((avgSchrodingerStep 1 1 lam gCoeff)^[n] 0) 1 = 0) := by
  intro lam gCoeff
  refine ⟨?_, ?_⟩
  · intro n
    rw [avgSchrodingerStep_iterate_apply]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [lam, gCoeff, Matrix.cons_val_zero]
      rw [avgSchrodingerStepMode_resonant_unit]
      push_cast
      ring
  · intro n
    have hMode1 : avgSchrodingerStepMode 1 1 3 0 0 = 0 := by
      simpa using avgSchrodingerStepMode_fixedPoint (ω := 1) (T := 1) (lam := 3) 0 one_ne_zero
        (by norm_num)
    rw [avgSchrodingerStep_iterate_apply]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simpa [lam, gCoeff] using hMode1

private lemma tendsto_div_two_not_convergent {X : Type*} [NormedAddCommGroup X]
    (uSeq : ℕ → X) (hNorm : ∀ n : ℕ, ‖uSeq n‖ = (n : ℝ) / 2) :
    ¬ ∃ u : X, Tendsto uSeq atTop (nhds u) := by
  rintro ⟨u, hu⟩
  have hnorm_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2) atTop (nhds ‖u‖) := by
    simpa only [hNorm] using hu.norm
  rw [Metric.tendsto_atTop] at hnorm_lim
  obtain ⟨N, hN⟩ := hnorm_lim 1 zero_lt_one
  let m : ℕ := max N (Nat.ceil (2 * (‖u‖ + 2)))
  have hmN : N ≤ m := le_max_left _ _
  have hmB : 2 * (‖u‖ + 2) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hdist := hN m hmN
  rw [Real.dist_eq] at hdist
  linarith [abs_lt.mp hdist]

/-- Counterexample refuting fixed-point convergence of `avgSchrodingerStep` under the
$\max_k \|\lambda_k + \omega^2\| T > 2$ hypothesis: on $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`)
with $\omega = 1$, $T = 1$, diagonal operator $H = \mathrm{diag}(-1, 3)$, orthonormal eigenbasis
$\Phi$, and $g = \Phi_0$, every eigenvalue satisfies $\mathrm{Im}(\lambda_k) \ge 0$ and
$\max_k \|\lambda_k + \omega^2\| T = 4 > 2$, yet the zero-initialized iterates satisfy
$(v_n)_0 = n (\mathrm{i} / 2)$ and $\|v_n\| = n / 2$, hence diverge. -/
theorem avgSchrodingerStep_max_bound_counterexample :
    let H : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.diagonal ![(-1 : ℂ), 3]).toEuclideanLin
    let Φ : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦ EuclideanSpace.basisFun (Fin 2) ℂ k
    let lam : Fin 2 → ℂ := ![(-1 : ℂ), 3]
    let gCoeff : Fin 2 → ℂ := ![(1 : ℂ), 0]
    (∀ k, H (Φ k) = lam k • Φ k) ∧
      (∀ k, 0 ≤ (lam k).im) ∧
      Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ ‖lam k + ((1 : ℝ) : ℂ) ^ 2‖) * (1 : ℝ) = 4 ∧
      2 < Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ ‖lam k + ((1 : ℝ) : ℂ) ^ 2‖) * (1 : ℝ) ∧
      (∀ n : ℕ, ((avgSchrodingerStep 1 1 lam gCoeff)^[n] 0) 0 = (n : ℂ) * (Complex.I / 2)) ∧
      (∀ n : ℕ,
        ‖∑ k : Fin 2, ((avgSchrodingerStep 1 1 lam gCoeff)^[n] 0 k) • Φ k‖ = (n : ℝ) / 2) ∧
      ¬ ∃ u : EuclideanSpace ℂ (Fin 2),
          Tendsto (fun n : ℕ ↦ ∑ k : Fin 2, ((avgSchrodingerStep 1 1 lam gCoeff)^[n] 0 k) • Φ k)
            atTop (nhds u) := by
  intro H Φ lam gCoeff
  have hEigen : ∀ k, H (Φ k) = lam k • Φ k := diagonal_toEuclideanLin_basisFun lam
  have hIm : ∀ k : Fin 2, 0 ≤ (lam k).im := by
    intro k
    fin_cases k <;> simp [lam]
  have hSup :
      Finset.univ.sup' Finset.univ_nonempty
          (fun k : Fin 2 ↦ ‖lam k + ((1 : ℝ) : ℂ) ^ 2‖) * (1 : ℝ) = 4 := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp only [huniv, Finset.sup'_insert, Finset.singleton_nonempty, Finset.sup'_singleton,
      lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  obtain ⟨hIter0, hIter1⟩ := avgSchrodingerStep_counterexample_iterates
  have hNorm : ∀ n : ℕ,
      ‖∑ k : Fin 2, ((avgSchrodingerStep 1 1 lam gCoeff)^[n] 0 k) • Φ k‖ = (n : ℝ) / 2 := by
    intro n
    rw [Fin.sum_univ_two, hIter0 n, hIter1 n, zero_smul, add_zero, norm_smul]
    have hΦ0 : ‖Φ 0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).norm_eq_one 0
    rw [hΦ0, mul_one, norm_mul, Complex.norm_natCast, norm_div, Complex.norm_I, Complex.norm_ofNat]
    ring
  exact ⟨hEigen, hIm, hSup, by linarith, hIter0, hNorm,
    tendsto_div_two_not_convergent _ hNorm⟩

/-- Operator-iterate counterexample refuting `thm:fixed-point-ver-2` under the printed
$\max_k \|\lambda_k + \omega^2\| T > 2$ condition: on `EuclideanSpace ℂ (Fin 2)` with
$H = \mathrm{diag}(-1, 3)$, $\omega = 1$, $T = 1$, and $g = \Phi_0$, the operator iterates
`(avgSchrodingerOpStep H 1 1 g)^[n] 0` have norm $n / 2$ and fail to converge. -/
theorem avgSchrodingerOpStep_max_bound_counterexample :
    let H : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.diagonal ![(-1 : ℂ), 3]).toEuclideanLin.toContinuousLinearMap
    let Φ : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦ EuclideanSpace.basisFun (Fin 2) ℂ k
    let lam : Fin 2 → ℂ := ![(-1 : ℂ), 3]
    let g : EuclideanSpace ℂ (Fin 2) := Φ 0
    (∀ k, H (Φ k) = lam k • Φ k) ∧
      (∀ k, 0 ≤ (lam k).im) ∧
      Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ ‖lam k + ((1 : ℝ) : ℂ) ^ 2‖) * (1 : ℝ) = 4 ∧
      2 < Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ ‖lam k + ((1 : ℝ) : ℂ) ^ 2‖) * (1 : ℝ) ∧
      (∀ n : ℕ, ‖(avgSchrodingerOpStep H 1 1 g)^[n] 0‖ = (n : ℝ) / 2) ∧
      ¬ ∃ u : EuclideanSpace ℂ (Fin 2),
          Tendsto (fun n : ℕ ↦ (avgSchrodingerOpStep H 1 1 g)^[n] 0) atTop (nhds u) := by
  intro H Φ lam g
  let gCoeff : Fin 2 → ℂ := ![(1 : ℂ), 0]
  have hEigen : ∀ k, H (Φ k) = lam k • Φ k := diagonal_toEuclideanLin_basisFun lam
  have hIm : ∀ k : Fin 2, 0 ≤ (lam k).im := by
    intro k
    fin_cases k <;> simp [lam]
  have hSup :
      Finset.univ.sup' Finset.univ_nonempty
          (fun k : Fin 2 ↦ ‖lam k + ((1 : ℝ) : ℂ) ^ 2‖) * (1 : ℝ) = 4 := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp only [huniv, Finset.sup'_insert, Finset.singleton_nonempty, Finset.sup'_singleton,
      lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hg : g = ∑ k : Fin 2, gCoeff k • Φ k := by
    rw [Fin.sum_univ_two]
    simp [g, gCoeff]
  have h0 : (0 : EuclideanSpace ℂ (Fin 2)) = ∑ k : Fin 2, (0 : ℂ) • Φ k := by simp
  obtain ⟨hIter0, hIter1⟩ := avgSchrodingerStep_counterexample_iterates
  have hNorm : ∀ n : ℕ, ‖(avgSchrodingerOpStep H 1 1 g)^[n] 0‖ = (n : ℝ) / 2 := by
    intro n
    rw [avgSchrodingerOpStep_iterate_eq_spectral H 1 1 Φ lam gCoeff 0 hEigen hg h0 n,
      Fin.sum_univ_two, hIter0 n, hIter1 n, zero_smul, add_zero, norm_smul]
    have hΦ0 : ‖Φ 0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).norm_eq_one 0
    rw [hΦ0, mul_one, norm_mul, Complex.norm_natCast, norm_div, Complex.norm_I, Complex.norm_ofNat]
    ring
  exact ⟨hEigen, hIm, hSup, by linarith, hNorm, tendsto_div_two_not_convergent _ hNorm⟩

/-- Counterexample refuting the modewise proof inequality
$\|(\mathcal{G}_{T,g} v')_k - (\mathcal{G}_{T,g} v'')_k\| \le
  \frac{\|\exp(\mathrm{i} T (\lambda_k + \omega^2))\| + 1}{\max_j \|\lambda_j + \omega^2\| T}
  \|v'_k - v''_k\|$
even when every mode is non-resonant ($\lambda_k + \omega^2 \ne 0$): for $\omega = 0$, $T = 1$,
$\lambda = (1/10, 10)$, $v' = (1, 0)$, and $v'' = (0, 0)$, the claimed upper bound at $k = 0$
equals $1/5$ whereas the actual step difference has norm at least $9/10$. -/
theorem avgSchrodingerStep_max_step_ineq_counterexample :
    let lam : Fin 2 → ℂ := ![(1 / 10 : ℂ), 10]
    let v' : Fin 2 → ℂ := ![(1 : ℂ), 0]
    let v'' : Fin 2 → ℂ := ![(0 : ℂ), 0]
    (∀ k, lam k + ((0 : ℝ) : ℂ) ^ 2 ≠ 0) ∧
      (∀ k, 0 ≤ (lam k).im) ∧
      2 < Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ ‖lam k + ((0 : ℝ) : ℂ) ^ 2‖) * (1 : ℝ) ∧
      ((‖Complex.exp (Complex.I * (1 : ℝ) * (lam 0 + ((0 : ℝ) : ℂ) ^ 2))‖ + 1) /
          (Finset.univ.sup' Finset.univ_nonempty
              (fun k ↦ ‖lam k + ((0 : ℝ) : ℂ) ^ 2‖) * (1 : ℝ))) *
          ‖v' 0 - v'' 0‖ <
        ‖avgSchrodingerStep 0 1 lam 0 v' 0 - avgSchrodingerStep 0 1 lam 0 v'' 0‖ := by
  intro lam v' v''
  have hNonRes : ∀ k : Fin 2, lam k + ((0 : ℝ) : ℂ) ^ 2 ≠ 0 := by
    intro k
    fin_cases k <;> norm_num [lam]
  have hIm : ∀ k : Fin 2, 0 ≤ (lam k).im := by
    intro k
    fin_cases k <;> simp [lam]
  have hSup :
      Finset.univ.sup' Finset.univ_nonempty
          (fun k : Fin 2 ↦ ‖lam k + ((0 : ℝ) : ℂ) ^ 2‖) * (1 : ℝ) = 10 := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp only [huniv, Finset.sup'_insert, Finset.singleton_nonempty, Finset.sup'_singleton,
      lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hRhs :
      ((‖Complex.exp (Complex.I * (1 : ℝ) * (lam 0 + ((0 : ℝ) : ℂ) ^ 2))‖ + 1) /
          (Finset.univ.sup' Finset.univ_nonempty
              (fun k ↦ ‖lam k + ((0 : ℝ) : ℂ) ^ 2‖) * (1 : ℝ))) *
          ‖v' 0 - v'' 0‖ = 1 / 5 := by
    rw [hSup, norm_cexp_I_mul_shift_local]
    simp only [lam, v', v'', Matrix.cons_val_zero]
    norm_num
  have hLhs :
      9 / 10 ≤ ‖avgSchrodingerStep 0 1 lam 0 v' 0 - avgSchrodingerStep 0 1 lam 0 v'' 0‖ := by
    rw [avgSchrodingerStep_def, avgSchrodingerStep_def, Pi.zero_apply,
      avgSchrodingerStepMode_sub 0 (v' 0) (v'' 0) one_ne_zero (hNonRes 0)]
    let z : ℂ := Complex.I * (1 / 10 : ℂ)
    have hz_norm : ‖z‖ = 1 / 10 := by
      simp [z]
    have hEq :
        ((Complex.exp (Complex.I * (1 : ℝ) * (lam 0 + ((0 : ℝ) : ℂ) ^ 2)) - 1) /
            (Complex.I * (1 : ℝ) * (lam 0 + ((0 : ℝ) : ℂ) ^ 2))) *
          (v' 0 - v'' 0) = (Complex.exp z - 1) / z := by
      simp only [lam, v', v'', z, Matrix.cons_val_zero]
      norm_num
    rw [hEq, norm_div, hz_norm]
    have hrem : ‖Complex.exp z - 1 - z‖ ≤ (1 / 10 : ℝ) ^ 2 := by
      have h1 := Complex.norm_exp_sub_one_sub_id_le (x := z) (by linarith [hz_norm])
      rwa [hz_norm] at h1
    have htri : ‖z‖ ≤ ‖Complex.exp z - 1‖ + ‖Complex.exp z - 1 - z‖ := by
      calc
        ‖z‖ = ‖(Complex.exp z - 1) - (Complex.exp z - 1 - z)‖ := by ring_nf
        _ ≤ ‖Complex.exp z - 1‖ + ‖Complex.exp z - 1 - z‖ := norm_sub_le _ _
    linarith
  exact ⟨hNonRes, hIm, by linarith [hSup], by linarith [hRhs, hLhs]⟩

/-! ### 4. Repaired convergence theorems (`thm:fixed-point-ver-2`) -/

/-- Repaired convergence theorem for the time-averaged solver $\mathcal{G}_{T,g}$: when $T > 0$,
$\mathrm{Im}(\lambda_k) \ge 0$, and $\|\lambda_k + \omega^2\| T > 2$ for every mode $k$,
starting from $0$ the fixed-point iteration `avgSchrodingerStep` converges to
$u = \sum_k (-g_k / (\lambda_k + \omega^2)) \Phi_k$, whose modal coefficient vector is a fixed
point of `avgSchrodingerStep` and which solves the Helmholtz equation $\omega^2 u + H u = -g$. -/
theorem avgSchrodingerStep_fixedPoint_convergence {ι : Type*} [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {H : X →ₗ[ℂ] X} {Φ : ι → X}
    {lam gCoeff : ι → ℂ} {g : X} {ω T : ℝ} (hT : 0 < T) (hIm : ∀ k, 0 ≤ (lam k).im)
    (hMin : ∀ k, 2 < ‖lam k + (ω : ℂ) ^ 2‖ * T) (hΦ : ∀ k, H (Φ k) = lam k • Φ k)
    (hg : g = ∑ k, gCoeff k • Φ k) :
    Tendsto (fun n : ℕ ↦ ∑ k, ((avgSchrodingerStep ω T lam gCoeff)^[n] 0 k) • Φ k)
        atTop (nhds (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k)) ∧
      avgSchrodingerStep ω T lam gCoeff (fun k ↦ -gCoeff k / (lam k + (ω : ℂ) ^ 2)) =
        (fun k ↦ -gCoeff k / (lam k + (ω : ℂ) ^ 2)) ∧
      (ω : ℂ) ^ 2 • (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) +
        H (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) = -g := by
  have hNonRes : ∀ k, lam k + (ω : ℂ) ^ 2 ≠ 0 := by
    intro k hk
    have h := hMin k
    rw [hk, norm_zero, zero_mul] at h
    linarith
  have hFixMode : ∀ k,
      avgSchrodingerStepMode ω T (lam k) (gCoeff k) (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) =
        -gCoeff k / (lam k + (ω : ℂ) ^ 2) := fun k ↦
    (avgSchrodingerStepMode_eq_self_iff (gCoeff k) _ hT (hIm k) (hMin k)).mpr rfl
  refine ⟨?_, ?_, helmholtz_spectral_solution hNonRes hΦ hg⟩
  · refine tendsto_finset_sum_nhds_local fun k _ ↦ ?_
    simp_rw [avgSchrodingerStep_iterate_apply]
    have hr_lt : 2 / (‖lam k + (ω : ℂ) ^ 2‖ * T) < 1 :=
      (div_lt_one (by linarith [hMin k])).mpr (hMin k)
    exact (tendsto_iterate_of_contraction_local (hFixMode k) hr_lt
      (fun v' v'' ↦
        norm_avgSchrodingerStepMode_sub_le_two_div (gCoeff k) v' v'' hT (hIm k) (hNonRes k))
      0).smul_const (Φ k)
  · ext k
    exact hFixMode k

/-- Nonempty-index `Finset.inf'` formulation of the repaired convergence theorem for
$\mathcal{G}_{T,g}$: when $\min_k \|\lambda_k + \omega^2\| T > 2$, `avgSchrodingerStep` contracts
every mode uniformly by $2 / (\min_k \|\lambda_k + \omega^2\| T) < 1$ and its zero-initialized
iterates converge to the Helmholtz solution. -/
theorem avgSchrodingerStep_fixedPoint_convergence_of_inf_gt {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {H : X →ₗ[ℂ] X} {Φ : ι → X}
    {lam gCoeff : ι → ℂ} {g : X} {ω T : ℝ} (hT : 0 < T) (hIm : ∀ k, 0 ≤ (lam k).im)
    (hInf : 2 < Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ‖lam k + (ω : ℂ) ^ 2‖) * T)
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hg : g = ∑ k, gCoeff k • Φ k) :
    let r : ℝ :=
      2 / (Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ‖lam k + (ω : ℂ) ^ 2‖) * T)
    r < 1 ∧
      (∀ k v' v'',
        ‖avgSchrodingerStep ω T lam gCoeff v' k - avgSchrodingerStep ω T lam gCoeff v'' k‖ ≤
          r * ‖v' k - v'' k‖) ∧
      Tendsto (fun n : ℕ ↦ ∑ k, ((avgSchrodingerStep ω T lam gCoeff)^[n] 0 k) • Φ k)
        atTop (nhds (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k)) ∧
      avgSchrodingerStep ω T lam gCoeff (fun k ↦ -gCoeff k / (lam k + (ω : ℂ) ^ 2)) =
        (fun k ↦ -gCoeff k / (lam k + (ω : ℂ) ^ 2)) ∧
      (ω : ℂ) ^ 2 • (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) +
        H (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) = -g := by
  intro r
  have hLe : ∀ k,
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖lam j + (ω : ℂ) ^ 2‖) * T ≤
        ‖lam k + (ω : ℂ) ^ 2‖ * T := fun k ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ k)) hT.le
  have hMin : ∀ k, 2 < ‖lam k + (ω : ℂ) ^ 2‖ * T := fun k ↦ hInf.trans_le (hLe k)
  have hr_lt : r < 1 := (div_lt_one (by linarith)).mpr hInf
  have hContract : ∀ k v' v'',
      ‖avgSchrodingerStep ω T lam gCoeff v' k - avgSchrodingerStep ω T lam gCoeff v'' k‖ ≤
        r * ‖v' k - v'' k‖ := by
    intro k v' v''
    have hNonRes : lam k + (ω : ℂ) ^ 2 ≠ 0 := by
      intro hk
      have h := hMin k
      rw [hk, norm_zero, zero_mul] at h
      linarith
    rw [avgSchrodingerStep_def, avgSchrodingerStep_def]
    refine (norm_avgSchrodingerStepMode_sub_le_two_div (gCoeff k) (v' k) (v'' k)
      hT (hIm k) hNonRes).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (hLe k)
  obtain ⟨hTend, hFix, hHelm⟩ :=
    avgSchrodingerStep_fixedPoint_convergence hT hIm hMin hΦ hg
  exact ⟨hr_lt, hContract, hTend, hFix, hHelm⟩

/-- Banach-space operator convergence theorem for $\mathcal{G}_{T,g}$ (`thm:fixed-point-ver-2`):
when $T > 0$, $\mathrm{Im}(\lambda_k) \ge 0$, and $\|\lambda_k + \omega^2\| T > 2$ for every
mode $k$, the operator iterates `(avgSchrodingerOpStep H ω T g)^[n] 0` converge to
$u = \sum_k (-g_k / (\lambda_k + \omega^2)) \Phi_k$, which is a fixed point of
`avgSchrodingerOpStep H ω T g` and solves $\omega^2 u + H u = -g$. -/
theorem avgSchrodingerOpStep_fixedPoint_convergence {ι : Type*} [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {H : X →L[ℂ] X}
    {Φ : ι → X} {lam gCoeff : ι → ℂ} {g : X} {ω T : ℝ} (hT : 0 < T)
    (hIm : ∀ k, 0 ≤ (lam k).im) (hMin : ∀ k, 2 < ‖lam k + (ω : ℂ) ^ 2‖ * T)
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hg : g = ∑ k, gCoeff k • Φ k) :
    Tendsto (fun n : ℕ ↦ (avgSchrodingerOpStep H ω T g)^[n] 0)
        atTop (nhds (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k)) ∧
      avgSchrodingerOpStep H ω T g (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) =
        ∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k ∧
      (ω : ℂ) ^ 2 • (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) +
        H (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) = -g := by
  have h0 : (0 : X) = ∑ k, (0 : ℂ) • Φ k := by simp
  have hspec :=
    @avgSchrodingerStep_fixedPoint_convergence _ _ _ _ _ H.toLinearMap Φ lam gCoeff g ω T
      hT hIm hMin hΦ hg
  refine ⟨?_, ?_, hspec.2.2⟩
  · have hiter :
        (fun n : ℕ ↦ (avgSchrodingerOpStep H ω T g)^[n] 0) =
          fun n : ℕ ↦ ∑ k, ((avgSchrodingerStep ω T lam gCoeff)^[n] 0 k) • Φ k := by
      ext n
      exact avgSchrodingerOpStep_iterate_eq_spectral H ω T Φ lam gCoeff 0 hΦ hg h0 n
    rw [hiter]
    exact hspec.1
  · rw [avgSchrodingerOpStep_eq_spectral H ω T Φ lam gCoeff
      (fun k ↦ -gCoeff k / (lam k + (ω : ℂ) ^ 2)) hΦ hg rfl]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [congr_fun hspec.2.1 k]

/-- Nonempty-index `Finset.inf'` Banach-space operator convergence theorem for
$\mathcal{G}_{T,g}$ when $\min_k \|\lambda_k + \omega^2\| T > 2$. -/
theorem avgSchrodingerOpStep_fixedPoint_convergence_of_inf_gt {ι : Type*} [Fintype ι]
    [Nonempty ι] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {H : X →L[ℂ] X} {Φ : ι → X} {lam gCoeff : ι → ℂ} {g : X} {ω T : ℝ} (hT : 0 < T)
    (hIm : ∀ k, 0 ≤ (lam k).im)
    (hInf : 2 < Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ‖lam k + (ω : ℂ) ^ 2‖) * T)
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hg : g = ∑ k, gCoeff k • Φ k) :
    Tendsto (fun n : ℕ ↦ (avgSchrodingerOpStep H ω T g)^[n] 0)
        atTop (nhds (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k)) ∧
      avgSchrodingerOpStep H ω T g (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) =
        ∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k ∧
      (ω : ℂ) ^ 2 • (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) +
        H (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) = -g :=
  avgSchrodingerOpStep_fixedPoint_convergence hT hIm
    (fun k ↦ hInf.trans_le
      (mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ k)) hT.le))
    hΦ hg

/-! ### 5. Well-posedness resolvent eigenvalue lower bound -/

/-- If a bounded linear operator $R : X \to_L X$ is a left inverse of the Helmholtz operator
$v \mapsto \omega^2 v + H v$ and $H \Phi = \lambda \Phi$, then
$\|\Phi\| \le \|\Phi\| \|\omega^2 + \lambda\| \|R\|$. -/
theorem norm_eigenvec_le_mul_resolvent_norm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {H : X →ₗ[ℂ] X} {R : X →L[ℂ] X} {Φ : X} {ω : ℝ} {lam : ℂ}
    (hR : ∀ v, R ((ω : ℂ) ^ 2 • v + H v) = v) (hΦ : H Φ = lam • Φ) :
    ‖Φ‖ ≤ ‖Φ‖ * ‖(ω : ℂ) ^ 2 + lam‖ * ‖R‖ := by
  have hEig : R (((ω : ℂ) ^ 2 + lam) • Φ) = Φ := by
    rw [add_smul, ← hΦ]
    exact hR Φ
  calc
    ‖Φ‖ = ‖R (((ω : ℂ) ^ 2 + lam) • Φ)‖ := by rw [hEig]
    _ = ‖((ω : ℂ) ^ 2 + lam) • R Φ‖ := by rw [R.map_smul]
    _ = ‖(ω : ℂ) ^ 2 + lam‖ * ‖R Φ‖ := norm_smul _ _
    _ ≤ ‖(ω : ℂ) ^ 2 + lam‖ * (‖R‖ * ‖Φ‖) :=
      mul_le_mul_of_nonneg_left (R.le_opNorm Φ) (norm_nonneg _)
    _ = ‖Φ‖ * ‖(ω : ℂ) ^ 2 + lam‖ * ‖R‖ := by ring

/-- For a nonzero eigenvector $\Phi \ne 0$ of $H$ with eigenvalue $\lambda$, any bounded left
inverse $R$ of $v \mapsto \omega^2 v + H v$ satisfies $1 \le \|\omega^2 + \lambda\| \|R\|$. -/
theorem one_le_norm_shift_mul_resolvent_norm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {H : X →ₗ[ℂ] X} {R : X →L[ℂ] X} {Φ : X} {ω : ℝ} {lam : ℂ}
    (hR : ∀ v, R ((ω : ℂ) ^ 2 • v + H v) = v) (hΦ : H Φ = lam • Φ) (hΦ_ne : Φ ≠ 0) :
    1 ≤ ‖(ω : ℂ) ^ 2 + lam‖ * ‖R‖ := by
  have hpos : 0 < ‖Φ‖ := norm_pos_iff.mpr hΦ_ne
  have hle := norm_eigenvec_le_mul_resolvent_norm hR hΦ
  nlinarith

/-- For a nonzero eigenvector $\Phi \ne 0$ of $H$ with eigenvalue $\lambda$, any bounded left
inverse $R$ of $v \mapsto \omega^2 v + H v$ has strictly positive operator norm $\|R\| > 0$ and
satisfies the shifted eigenvalue lower bound $\|R\|^{-1} \le \|\omega^2 + \lambda\|$. -/
theorem inv_resolvent_norm_le_norm_shift {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {H : X →ₗ[ℂ] X} {R : X →L[ℂ] X} {Φ : X} {ω : ℝ} {lam : ℂ}
    (hR : ∀ v, R ((ω : ℂ) ^ 2 • v + H v) = v) (hΦ : H Φ = lam • Φ) (hΦ_ne : Φ ≠ 0) :
    0 < ‖R‖ ∧ ‖R‖⁻¹ ≤ ‖(ω : ℂ) ^ 2 + lam‖ := by
  have hone := one_le_norm_shift_mul_resolvent_norm hR hΦ hΦ_ne
  have hR_pos : 0 < ‖R‖ := by
    by_contra hle
    push Not at hle
    have hzero : ‖R‖ = 0 := le_antisymm hle (norm_nonneg R)
    rw [hzero, mul_zero] at hone
    linarith
  exact ⟨hR_pos, (inv_le_iff_one_le_mul₀ hR_pos).mpr hone⟩

private lemma two_lt_inf_norm_shift_mul_of_resolvent_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {H : X →ₗ[ℂ] X} {R : X →L[ℂ] X}
    {Φ : ι → X} {lam : ι → ℂ} {ω T : ℝ} (hT : 0 < T)
    (hR : ∀ v, R ((ω : ℂ) ^ 2 • v + H v) = v) (hΦ : ∀ k, H (Φ k) = lam k • Φ k)
    (hΦ_ne : ∀ k, Φ k ≠ 0) (hTR : 2 * ‖R‖ < T) :
    2 < Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ‖lam k + (ω : ℂ) ^ 2‖) * T := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  have hR_pos : 0 < ‖R‖ := (inv_resolvent_norm_le_norm_shift hR (hΦ k₀) (hΦ_ne k₀)).1
  have hinv_le : ∀ k, ‖R‖⁻¹ ≤ ‖lam k + (ω : ℂ) ^ 2‖ := fun k ↦ by
    rw [add_comm]
    exact (inv_resolvent_norm_le_norm_shift hR (hΦ k) (hΦ_ne k)).2
  have hinv_inf :
      ‖R‖⁻¹ ≤ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ‖lam k + (ω : ℂ) ^ 2‖) := by
    rw [Finset.le_inf'_iff]
    exact fun k _ ↦ hinv_le k
  have htwo_lt : 2 < ‖R‖⁻¹ * T := by
    rw [inv_mul_eq_div, lt_div_iff₀ hR_pos]
    exact hTR
  exact htwo_lt.trans_le (mul_le_mul_of_nonneg_right hinv_inf hT.le)

/-- Direct resolvent-bound convergence corollary for the modal time-averaged solver
$\mathcal{G}_{T,g}$: when $R : X \to_L X$ is a bounded left inverse of
$v \mapsto \omega^2 v + H v$, every $\Phi_k \ne 0$ is an eigenvector of $H$ with
$\mathrm{Im}(\lambda_k) \ge 0$, and $2 \|R\| < T$, we obtain
$\min_k \|\lambda_k + \omega^2\| T > 2$, so `avgSchrodingerStep` contracts uniformly and its
zero-initialized iterates converge to the Helmholtz solution. -/
theorem avgSchrodingerStep_fixedPoint_convergence_of_resolvent_bound {ι : Type*} [Fintype ι]
    [Nonempty ι] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {H : X →ₗ[ℂ] X}
    {R : X →L[ℂ] X} {Φ : ι → X} {lam gCoeff : ι → ℂ} {g : X} {ω T : ℝ} (hT : 0 < T)
    (hIm : ∀ k, 0 ≤ (lam k).im) (hR : ∀ v, R ((ω : ℂ) ^ 2 • v + H v) = v)
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hΦ_ne : ∀ k, Φ k ≠ 0)
    (hg : g = ∑ k, gCoeff k • Φ k) (hTR : 2 * ‖R‖ < T) :
    let r : ℝ :=
      2 / (Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ‖lam k + (ω : ℂ) ^ 2‖) * T)
    r < 1 ∧
      (∀ k v' v'',
        ‖avgSchrodingerStep ω T lam gCoeff v' k - avgSchrodingerStep ω T lam gCoeff v'' k‖ ≤
          r * ‖v' k - v'' k‖) ∧
      Tendsto (fun n : ℕ ↦ ∑ k, ((avgSchrodingerStep ω T lam gCoeff)^[n] 0 k) • Φ k)
        atTop (nhds (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k)) ∧
      avgSchrodingerStep ω T lam gCoeff (fun k ↦ -gCoeff k / (lam k + (ω : ℂ) ^ 2)) =
        (fun k ↦ -gCoeff k / (lam k + (ω : ℂ) ^ 2)) ∧
      (ω : ℂ) ^ 2 • (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) +
        H (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) = -g :=
  avgSchrodingerStep_fixedPoint_convergence_of_inf_gt hT hIm
    (two_lt_inf_norm_shift_mul_of_resolvent_bound hT hR hΦ hΦ_ne hTR) hΦ hg

/-- Direct resolvent-bound convergence corollary for the Banach-space time-averaged operator
$\mathcal{G}_{T,g}$: when $R : X \to_L X$ is a bounded left inverse of
$v \mapsto \omega^2 v + H v$, every $\Phi_k \ne 0$ is an eigenvector of $H$ with
$\mathrm{Im}(\lambda_k) \ge 0$, and $2 \|R\| < T$, the iterates
`(avgSchrodingerOpStep H ω T g)^[n] 0` converge to the fixed-point Helmholtz solution
$u = \sum_k (-g_k / (\lambda_k + \omega^2)) \Phi_k$. -/
theorem avgSchrodingerOpStep_fixedPoint_convergence_of_resolvent_bound {ι : Type*} [Fintype ι]
    [Nonempty ι] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {H : X →L[ℂ] X} {R : X →L[ℂ] X} {Φ : ι → X} {lam gCoeff : ι → ℂ} {g : X} {ω T : ℝ}
    (hT : 0 < T) (hIm : ∀ k, 0 ≤ (lam k).im) (hR : ∀ v, R ((ω : ℂ) ^ 2 • v + H v) = v)
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hΦ_ne : ∀ k, Φ k ≠ 0)
    (hg : g = ∑ k, gCoeff k • Φ k) (hTR : 2 * ‖R‖ < T) :
    Tendsto (fun n : ℕ ↦ (avgSchrodingerOpStep H ω T g)^[n] 0)
        atTop (nhds (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k)) ∧
      avgSchrodingerOpStep H ω T g (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) =
        ∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k ∧
      (ω : ℂ) ^ 2 • (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) +
        H (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) = -g :=
  avgSchrodingerOpStep_fixedPoint_convergence_of_inf_gt hT hIm
    (two_lt_inf_norm_shift_mul_of_resolvent_bound (H := H.toLinearMap) hT hR hΦ hΦ_ne hTR) hΦ hg

/-! ### 6. Concrete intended-domain joint witness -/

/-- Concrete non-degenerate two-mode Helmholtz operator on `EuclideanSpace ℂ (Fin 2)` with
$\omega = 2$, $T = 1$, $\lambda^* = 1$, $\lambda = (1 + \mathrm{i}, 3 + 2\mathrm{i})$, and
$g = \Phi_0 + \mathrm{i}\Phi_1$, simultaneously inhabiting `schrodingerStep`,
`schrodingerOpStep`, `avgSchrodingerStep`, `avgSchrodingerOpStep`, and
`inv_resolvent_norm_le_norm_shift` with a nonzero common Helmholtz limit $u$. -/
theorem joint_solvers_euclidean_witness :
    let H : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.diagonal ![(1 : ℂ) + Complex.I, 3 +
        2 * Complex.I]).toEuclideanLin.toContinuousLinearMap
    let R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.diagonal ![(((2 : ℝ) : ℂ) ^ 2 + (1 + Complex.I))⁻¹,
        (((2 : ℝ) : ℂ) ^ 2 + (3 + 2 * Complex.I))⁻¹]).toEuclideanLin.toContinuousLinearMap
    let Φ : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦ EuclideanSpace.basisFun (Fin 2) ℂ k
    let lam : Fin 2 → ℂ := ![(1 : ℂ) + Complex.I, 3 + 2 * Complex.I]
    let gCoeff : Fin 2 → ℂ := ![(1 : ℂ), Complex.I]
    let g : EuclideanSpace ℂ (Fin 2) := ∑ k, gCoeff k • Φ k
    let u : EuclideanSpace ℂ (Fin 2) := ∑ k, (-gCoeff k / (lam k + ((2 : ℝ) : ℂ) ^ 2)) • Φ k
    (∀ k, 1 ≤ (lam k).im) ∧
      2 < Finset.univ.inf' Finset.univ_nonempty
          (fun k ↦ ‖lam k + ((2 : ℝ) : ℂ) ^ 2‖) * (1 : ℝ) ∧
      u ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ ∑ k, ((schrodingerStep 2 1 lam gCoeff)^[n] 0 k) • Φ k)
        atTop (nhds u) ∧
      Tendsto (fun n : ℕ ↦ (schrodingerOpStep H 2 1 g)^[n] 0) atTop (nhds u) ∧
      Tendsto (fun n : ℕ ↦ ∑ k, ((avgSchrodingerStep 2 1 lam gCoeff)^[n] 0 k) • Φ k)
        atTop (nhds u) ∧
      Tendsto (fun n : ℕ ↦ (avgSchrodingerOpStep H 2 1 g)^[n] 0) atTop (nhds u) ∧
      (∀ v, R (((2 : ℝ) : ℂ) ^ 2 • v + H v) = v) ∧
      0 < ‖R‖ ∧
      ‖R‖⁻¹ ≤ ‖((2 : ℝ) : ℂ) ^ 2 + lam 0‖ ∧
      ((2 : ℝ) : ℂ) ^ 2 • u + H u = -g := by
  intro H R Φ lam gCoeff g u
  have hEigen : ∀ k, H (Φ k) = lam k • Φ k := diagonal_toEuclideanLin_basisFun lam
  have hREigen : ∀ k, R (Φ k) = (((2 : ℝ) : ℂ) ^ 2 + lam k)⁻¹ • Φ k := by
    intro k
    have hdiag := diagonal_toEuclideanLin_basisFun
      ![(((2 : ℝ) : ℂ) ^ 2 + (1 + Complex.I))⁻¹,
        (((2 : ℝ) : ℂ) ^ 2 + (3 + 2 * Complex.I))⁻¹] k
    fin_cases k <;> simpa [R, Φ, lam] using hdiag
  have hIm1 : ∀ k : Fin 2, (1 : ℝ) ≤ (lam k).im := by
    intro k
    fin_cases k <;> norm_num [lam]
  have hIm0 : ∀ k : Fin 2, (0 : ℝ) ≤ (lam k).im := fun k ↦ by linarith [hIm1 k]
  have hNormGt : ∀ k : Fin 2, 2 < ‖lam k + ((2 : ℝ) : ℂ) ^ 2‖ := by
    intro k
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · have hre : (5 : ℝ) ≤ ‖lam 0 + ((2 : ℝ) : ℂ) ^ 2‖ := by
        calc
          (5 : ℝ) = (lam 0 + ((2 : ℝ) : ℂ) ^ 2).re := by norm_num [lam]
          _ ≤ ‖lam 0 + ((2 : ℝ) : ℂ) ^ 2‖ := Complex.re_le_norm _
      linarith
    · have hre : (7 : ℝ) ≤ ‖lam 1 + ((2 : ℝ) : ℂ) ^ 2‖ := by
        calc
          (7 : ℝ) = (lam 1 + ((2 : ℝ) : ℂ) ^ 2).re := by norm_num [lam]
          _ ≤ ‖lam 1 + ((2 : ℝ) : ℂ) ^ 2‖ := Complex.re_le_norm _
      linarith
  have hInf :
      2 < Finset.univ.inf' Finset.univ_nonempty
          (fun k : Fin 2 ↦ ‖lam k + ((2 : ℝ) : ℂ) ^ 2‖) * (1 : ℝ) := by
    rw [mul_one, Finset.lt_inf'_iff]
    intro k _
    exact hNormGt k
  obtain ⟨hTendS, _, hHelm⟩ :=
    schrodingerStep_fixedPoint_convergence (X := EuclideanSpace ℂ (Fin 2)) (H := H.toLinearMap)
      (Φ := Φ) (lam := lam) (gCoeff := gCoeff) (g := g) (ω := 2) (T := 1) (lamStar := 1)
      zero_lt_one zero_lt_one hIm1 hEigen rfl
  obtain ⟨hTendSOp, _, _⟩ :=
    schrodingerOpStep_fixedPoint_convergence (X := EuclideanSpace ℂ (Fin 2)) (H := H)
      (Φ := Φ) (lam := lam) (gCoeff := gCoeff) (g := g) (ω := 2) (T := 1) (lamStar := 1)
      zero_lt_one zero_lt_one hIm1 hEigen rfl
  obtain ⟨_, _, hTendG, _, _⟩ :=
    avgSchrodingerStep_fixedPoint_convergence_of_inf_gt (X := EuclideanSpace ℂ (Fin 2))
      (H := H.toLinearMap) (Φ := Φ) (lam := lam) (gCoeff := gCoeff) (g := g) (ω := 2) (T := 1)
      zero_lt_one hIm0 hInf hEigen rfl
  obtain ⟨hTendGOp, _, _⟩ :=
    avgSchrodingerOpStep_fixedPoint_convergence_of_inf_gt (X := EuclideanSpace ℂ (Fin 2)) (H := H)
      (Φ := Φ) (lam := lam) (gCoeff := gCoeff) (g := g) (ω := 2) (T := 1)
      zero_lt_one hIm0 hInf hEigen rfl
  have hR : ∀ v : EuclideanSpace ℂ (Fin 2), R (((2 : ℝ) : ℂ) ^ 2 • v + H v) = v := by
    intro v
    have hv : v = ∑ k : Fin 2, v k • Φ k := by
      ext i
      fin_cases i <;> simp [Fin.sum_univ_two, Φ, EuclideanSpace.basisFun_apply]
    have hShiftNe : ∀ k : Fin 2, ((2 : ℝ) : ℂ) ^ 2 + lam k ≠ 0 := by
      intro k
      fin_cases k <;> norm_num [lam, Complex.ext_iff]
    conv_lhs => rw [hv]
    rw [Finset.smul_sum, map_sum, ← Finset.sum_add_distrib, map_sum]
    conv_rhs => rw [hv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hEigen k, smul_smul, smul_smul, ← add_smul, map_smul, hREigen k, smul_smul]
    congr 1
    calc (((2 : ℝ) : ℂ) ^ 2 * v k + v k * lam k) * (((2 : ℝ) : ℂ) ^ 2 + lam k)⁻¹
        = v k * ((((2 : ℝ) : ℂ) ^ 2 + lam k) * (((2 : ℝ) : ℂ) ^ 2 + lam k)⁻¹) := by ring
      _ = v k := by rw [mul_inv_cancel₀ (hShiftNe k), mul_one]
  obtain ⟨hRPos, hRBound⟩ :=
    inv_resolvent_norm_le_norm_shift (H := H.toLinearMap) hR (hEigen 0)
      ((EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 0)
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hneg_g : -g = 0 := by
      change ((2 : ℝ) : ℂ) ^ 2 • u + H u = -g at hHelm
      rw [← hHelm, hu0, smul_zero, map_zero, add_zero]
    have hg0 : g = 0 := neg_eq_zero.mp hneg_g
    have hinner : inner ℂ (Φ 0) g = 0 := by rw [hg0, inner_zero_right]
    have h00 : inner ℂ (Φ 0) (Φ 0) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, (EuclideanSpace.basisFun (Fin 2) ℂ).norm_eq_one 0]
      norm_num
    have h01 : inner ℂ (Φ 0) (Φ 1) = 0 :=
      (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
    have hcalc : inner ℂ (Φ 0) g = 1 := by
      change inner ℂ (Φ 0) (∑ k : Fin 2, gCoeff k • Φ k) = 1
      rw [Fin.sum_univ_two, inner_add_right, inner_smul_right, inner_smul_right, h00, h01]
      norm_num [gCoeff]
    rw [hcalc] at hinner
    exact one_ne_zero hinner
  exact ⟨hIm1, hInf, hu_ne, hTendS, hTendSOp, hTendG, hTendGOp, hR, hRPos, hRBound, hHelm⟩

end Papers.arxiv_2506_03617

end
