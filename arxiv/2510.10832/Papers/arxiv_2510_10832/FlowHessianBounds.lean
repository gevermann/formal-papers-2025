module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Rabecq, Thomas Lee, Andy Sun,
   "Dynamic Line Ratings in AC Optimal Power Flow: Transient Temperature, Decomposition, and
   Large-scale Evaluation", arXiv:2510.10832, https://arxiv.org/abs/2510.10832. Original paper
   copyright (c) 2025 Baptiste Rabecq, Thomas Lee, Andy Sun, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2510_10832.Decomposition
public import PaperLib.Analysis.ODE.QuarticDissipative.FlowHessian
public import PaperLib.Analysis.ODE.QuarticDissipative.FlowMultiStep
public import PaperLib.Optimization.AugmentedLagrangian.TwoLevelAdmm.LicqDescent

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Step Flow Curvature Bounds and LICQ (`arXiv:2510.10832`, Section V & Appendix B)

Formalization of the first half of Section V (`IEEE_convergence_proof.tex`) and Appendix B
(`IEEE_Appendix_convergence_proof.tex`) of Rabecq, Lee, and Sun (`arXiv:2510.10832`):

1. **Multi-step flow maps `\Phi^t` and curvature constants**: `multiStepFlow`, equivalence
   `multiStepTempEvol_iff_eq_multiStepFlow` for constant convective slope `k_c`, and the
   literature vs. sharp Hessian bounds `paperMDelta`, `sharpMDelta`, `paperCDelta`, `sharpCDelta`.
2. **Errata and repairs for Lemma 14 (`lem:single-period`) and Lemma 10 (`thm:Hessian`)**:
   - `lem10_singlePeriod_counterexample` and `lem10_singlePeriod_sharp`;
   - `lem5_uniformHessian_counterexample` on `(1, 4, 1, 4, 1, 1, 1, 200)` and
     `lem5_uniformHessian_sharp` (`‖∇² Φ^t(ι)‖ ≤ sharpCDelta` and `‖∇ Φ^t(ι)‖ ≤ r / K₁`).
3. **Temperature block LICQ and KKT necessity**: `tmpNonlinearProgram`, `tmpBlock_hasLICQ` via
   causal lower-triangular structure, and `tmpBlock_exists_isKKTPoint_of_isLocalMinOn`.
-/

public section

noncomputable section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2510_10832

/-! ### 1. Multi-Step Flow `\Phi^t` and Curvature Constants -/

section MultiStepFlowAndBounds

/-- Multi-step conductor temperature map `\Phi^t(T_0, \iota_1, \dots, \iota_t)` returning the
end-of-period temperature at period `t : Fin M` (`IEEE_convergence_proof.tex:21-26`). Note that
the prose at `IEEE_convergence_proof.tex:24` omits `\iota_t` in favor of `\iota_{t-1}`, whereas
Eq. `(5)` and Appendix B's unit vector `e_t` use `\iota_1, \dots, \iota_t`. -/
def multiStepFlow (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) {M : ℕ} (t : Fin M)
    (ι : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ODE.quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t ι

theorem multiStepFlow_def (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) {M : ℕ} (t : Fin M) :
    multiStepFlow K₄ K₁ r Δ K₀' T₀ t = ODE.quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t := by
  rfl

theorem multiStepFlow_apply (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ : ℝ) {M : ℕ} (t : Fin M)
    (ι : EuclideanSpace ℝ (Fin M)) :
    multiStepFlow K₄ K₁ r Δ K₀' T₀ t ι = ODE.quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t ι := by
  rfl

/-- Normalized radiative quartic coefficient `K₄` extracted from `MultiPeriodLineThermalParams`. -/
def lineK₄ {M : ℕ} (L : MultiPeriodLineThermalParams M) : ℝ :=
  (Real.pi * L.D₀ * L.eps * L.sigma) / (L.m * L.c_p)

theorem lineK₄_def {M : ℕ} (L : MultiPeriodLineThermalParams M) :
    lineK₄ L = (Real.pi * L.D₀ * L.eps * L.sigma) / (L.m * L.c_p) := by rfl

theorem lineK₄_pos {M : ℕ} (L : MultiPeriodLineThermalParams M) : 0 < lineK₄ L := by
  rw [lineK₄_def]
  exact div_pos (mul_pos (mul_pos (mul_pos Real.pi_pos L.hD₀) L.heps) L.hsigma)
    (mul_pos L.hm L.hc_p)

theorem lineK₄_eq_periodParams {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).K₄ = lineK₄ L := by
  rw [MultiPeriodLineThermalParams.periodParams_K₄, lineK₄_def]

/-- Normalized resistance `r' = r / (m * c_p)` extracted from `MultiPeriodLineThermalParams`. -/
def lineR' {M : ℕ} (L : MultiPeriodLineThermalParams M) : ℝ :=
  L.r / (L.m * L.c_p)

theorem lineR'_def {M : ℕ} (L : MultiPeriodLineThermalParams M) :
    lineR' L = L.r / (L.m * L.c_p) := by rfl

theorem lineR'_pos {M : ℕ} (L : MultiPeriodLineThermalParams M) : 0 < lineR' L := by
  rw [lineR'_def]
  exact div_pos L.hr (mul_pos L.hm L.hc_p)

theorem lineR'_eq_periodParams {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).r' = lineR' L := by
  rw [MultiPeriodLineThermalParams.periodParams_r', lineR'_def]

/-- Padded sequence of baseline weather forcings `K₀'(t)` for `t < M`. -/
def lineK₀Seq {M : ℕ} (L : MultiPeriodLineThermalParams M) : ℕ → ℝ :=
  fun k ↦ if h : k < M then (L.periodParams ⟨k, h⟩).K₀' else 0

theorem lineK₀Seq_def {M : ℕ} (L : MultiPeriodLineThermalParams M) :
    lineK₀Seq L = fun k ↦ if h : k < M then (L.periodParams ⟨k, h⟩).K₀' else 0 := by rfl

theorem lineK₀Seq_apply_fin {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    lineK₀Seq L t.1 = (L.periodParams t).K₀' := by
  simp [lineK₀Seq, t.isLt]

/-- Equivalence between recursive evolution `multiStepTempEvol` and `multiStepFlow` when the
convective slope `L.k_c` is constant `k_c0` across periods. -/
theorem multiStepTempEvol_iff_eq_multiStepFlow {M : ℕ}
    (L : MultiPeriodLineThermalParams M) (k_c0 Δ T₀ : ℝ)
    (hkc : ∀ t : Fin M, L.k_c t = k_c0)
    (ι : EuclideanSpace ℝ (Fin M)) (T : Fin (M + 1) → ℝ) :
    multiStepTempEvol L Δ T₀ ι T ↔
      T 0 = T₀ ∧
        ∀ t : Fin M,
          T t.succ = multiStepFlow (lineK₄ L) (k_c0 / (L.m * L.c_p)) (lineR' L) Δ
            (lineK₀Seq L) T₀ t ι := by
  let K₁ : ℝ := k_c0 / (L.m * L.c_p)
  have hK₁_eq : ∀ t : Fin M, (L.periodParams t).K₁ = K₁ := fun t ↦ by
    rw [MultiPeriodLineThermalParams.periodParams_K₁, hkc t]
  rw [multiStepTempEvol_iff]
  refine and_congr_right fun hT0 ↦ ?_
  have hind : ∀ (n : ℕ) (t : Fin M), t.1 = n →
      (∀ s : Fin M, s.1 < n → T s.succ =
        multiStepFlow (lineK₄ L) K₁ (lineR' L) Δ (lineK₀Seq L) T₀ s ι) →
      multiStepFlow (lineK₄ L) K₁ (lineR' L) Δ (lineK₀Seq L) T₀ t ι =
        ODE.quarticDissipativeFlow (L.periodParams t).K₄ (L.periodParams t).K₁
          (L.periodParams t).K₀' (L.periodParams t).r' Δ (T t.castSucc) (ι t) := by
    intro n t ht hprev
    cases n with
    | zero =>
      have htc : t.castSucc = 0 := Fin.ext ht
      have hz : t = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩ := Fin.ext ht
      have hk0 : lineK₀Seq L 0 = (L.periodParams t).K₀' := by
        rw [hz, ← lineK₀Seq_apply_fin L ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩]
      rw [htc, hT0, multiStepFlow_apply, ODE.quarticTrajectoryAt_of_eq_zero _ _ _ _ _ _ ht,
        lineK₄_eq_periodParams, hK₁_eq, lineR'_eq_periodParams, hk0]
    | succ n =>
      have hnM : n < M := by omega
      let t_prev : Fin M := ⟨n, hnM⟩
      have htc : t.castSucc = t_prev.succ := Fin.ext (by simp [t_prev, ht])
      have hpos : 0 < t.1 := by omega
      have hsub : (⟨t.1 - 1, (Nat.sub_lt hpos zero_lt_one).trans t.isLt⟩ : Fin M) = t_prev :=
        Fin.ext (by simp [t_prev, ht])
      rw [htc, hprev t_prev (Nat.lt_succ_self n), multiStepFlow_apply, multiStepFlow_apply,
        ODE.quarticTrajectoryAt_of_pos _ _ _ _ _ _ hpos, hsub, lineK₄_eq_periodParams, hK₁_eq,
        lineR'_eq_periodParams, lineK₀Seq_apply_fin L t]
  constructor
  · intro hstep
    have hall : ∀ n (t : Fin M), t.1 ≤ n →
        T t.succ = multiStepFlow (lineK₄ L) K₁ (lineR' L) Δ (lineK₀Seq L) T₀ t ι := by
      intro n
      induction n with
      | zero =>
        intro t ht
        have h0 : t.1 = 0 := Nat.le_zero.mp ht
        exact (hstep t).trans (hind 0 t h0 fun _ hs ↦ absurd hs (Nat.not_lt_zero _)).symm
      | succ n ih =>
        intro t ht
        rcases eq_or_lt_of_le ht with ht_eq | ht_lt
        · exact (hstep t).trans (hind (n + 1) t ht_eq fun s hs ↦
            ih s (Nat.lt_succ_iff.mp hs)).symm
        · exact ih t (Nat.lt_succ_iff.mp ht_lt)
    exact fun t ↦ hall t.1 t le_rfl
  · intro hflow t
    exact (hflow t).trans (hind t.1 t rfl fun s _ ↦ hflow s)

/-- Literature single-period Hessian formula `M_Δ` (`IEEE_convergence_proof.tex:44-46`),
using `κ_under = K₁ + 4 K₄ (T^max)^3` in the denominator and exponent (unsharp; see
`lem10_singlePeriod_counterexample`). -/
def paperMDelta (K₄ K₁ r Δ Tmax : ℝ) : ℝ :=
  ODE.quarticPaperHessianBound K₄ K₁ r Δ Tmax

theorem paperMDelta_def (K₄ K₁ r Δ Tmax : ℝ) :
    paperMDelta K₄ K₁ r Δ Tmax = ODE.quarticPaperHessianBound K₄ K₁ r Δ Tmax := by
  rfl

/-- Sharp single-period Hessian bound `M_Δ^sharp` replacing `κ_under` with `K₁`. -/
def sharpMDelta (K₄ K₁ r Δ Tmax : ℝ) : ℝ :=
  ODE.quarticSharpHessianBound K₄ K₁ r Δ Tmax

theorem sharpMDelta_def (K₄ K₁ r Δ Tmax : ℝ) :
    sharpMDelta K₄ K₁ r Δ Tmax = ODE.quarticSharpHessianBound K₄ K₁ r Δ Tmax := by
  rfl

/-- Literature uniform multi-step Hessian formula `C_Δ` (`IEEE_convergence_proof.tex:50-54`),
built from `paperMDelta` (unsharp; see `lem5_uniformHessian_counterexample`). -/
def paperCDelta (K₄ K₁ r Δ Tmax : ℝ) : ℝ :=
  ODE.quarticPaperUniformHessianBound K₄ K₁ r Δ Tmax

theorem paperCDelta_def (K₄ K₁ r Δ Tmax : ℝ) :
    paperCDelta K₄ K₁ r Δ Tmax = ODE.quarticPaperUniformHessianBound K₄ K₁ r Δ Tmax := by
  rfl

/-- Sharp uniform multi-step Hessian bound `C_Δ^sharp` built from `sharpMDelta`. -/
def sharpCDelta (K₄ K₁ r Δ Tmax : ℝ) : ℝ :=
  ODE.quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax

theorem sharpCDelta_def (K₄ K₁ r Δ Tmax : ℝ) :
    sharpCDelta K₄ K₁ r Δ Tmax = ODE.quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax := by
  rfl

end MultiStepFlowAndBounds

/-! ### 2. Errata and Repairs for Lemma 14 (`lem:single-period`) and Lemma 10 (`thm:Hessian`) -/

section Lemma10AndLemma5

open scoped ContDiff

/-- **Erratum for Lemma 14 (`lem:single-period`)**: the literal `M_τ` bound
(`paperMDelta`) fails even along a constant steady-state trajectory `T(s) ≡ 1 ∈ [0, 200]`. -/
theorem lem10_singlePeriod_counterexample :
    ∃ (K₄ K₁ K₀' r Δ Tmax : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      0 < K₄ ∧ 0 < K₁ ∧ 0 < r ∧ 0 < Δ ∧ 0 < K₀' + r * x₀ 1 ∧
      ODE.quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0 ∧
      (∀ u ∈ Icc 0 Δ,
        0 ≤ ODE.quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1) ∧
          ODE.quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1) ≤ Tmax) ∧
      paperMDelta K₄ K₁ r Δ Tmax <
        |fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
            ODE.quarticDissipativeFlow K₄ K₁ K₀' r Δ (z 0) (z 1)) y) x₀
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)| := by
  obtain ⟨K₄, K₁, K₀', r, Δ, Tmax, x₀, hK₄, hK₁, hr, hΔ, hK₀, hT₀, hbd, hM, -⟩ :=
    ODE.exists_quarticPaperHessianBound_counterexample
  exact ⟨K₄, K₁, K₀', r, Δ, Tmax, x₀, hK₄, hK₁, hr, hΔ, hK₀, hT₀, hbd, hM⟩

/-- **Repaired Lemma 10 (`lem:single-period`)**: sharp single-period Hessian operator-norm bound
`‖∇² f_{W, τ}(T₀, ι₁)‖ ≤ sharpMDelta K₄ K₁ r τ Tmax`. -/
theorem lem10_singlePeriod_sharp {K₄ K₁ K₀' r τ Tmax : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : ODE.quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0)
    (hr : 0 ≤ r) (hτ : 0 ≤ τ)
    (hbounds : ∀ u ∈ Icc 0 τ,
      0 ≤ ODE.quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1) ∧
        ODE.quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1) ≤ Tmax) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ODE.quarticDissipativeFlow K₄ K₁ K₀' r τ (z 0) (z 1)) y) x₀‖ ≤
      sharpMDelta K₄ K₁ r τ Tmax :=
  ODE.norm_fderiv_fderiv_quarticDissipativeFlow_le hK₄ hK₁ hK₀ hT₀ hr hτ hbounds

private lemma exp_neg_four_lt : Real.exp (-4 : ℝ) < (1 / 50 : ℝ) := by
  have hp : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
    pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by decide)
  rw [← Real.exp_nat_mul] at hp
  have he4 : (50 : ℝ) < Real.exp 4 := by
    have : (4 : ℕ) * (1 : ℝ) = 4 := by norm_num
    rw [this] at hp
    linarith [show (50 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
  rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 4)]
  linarith

private lemma exp_neg_eight_lt : Real.exp (-8 : ℝ) < (1 / 100 : ℝ) := by
  have he4 := exp_neg_four_lt
  have hpow : Real.exp (-8 : ℝ) = Real.exp (-4 : ℝ) * Real.exp (-4 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (-4 : ℝ) := Real.exp_pos _
  nlinarith

private lemma flow_hess_single_one_one_at_1_4_1_4 :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    (1 / 4 : ℝ) < |fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (fun z :
      EuclideanSpace ℝ (Fin 2) ↦ ODE.quarticDissipativeFlow 1 4 1 4 1 (z 0) (z 1)) y)
      x₀ e₂ e₂| := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hx0 : x₀ 0 = 1 := rfl
  have hx1 : x₀ 1 = 1 := rfl
  have hK₀ : (0 : ℝ) < (1 : ℝ) + 4 * x₀ 1 := by rw [hx1]; norm_num
  have hK₀_eq : (1 : ℝ) + 4 * x₀ 1 = 5 := by rw [hx1]; norm_num
  have hs₁ : ODE.quarticDissipativePosRoot 1 4 ((1 : ℝ) + 4 * x₀ 1) = 1 := by
    rw [hK₀_eq]; exact ((ODE.quarticDissipativePosRoot_iff_steadyState (K₄ := 1) (K₀ := 5)
      (Tss := 1) zero_lt_one (by norm_num) zero_lt_one 4).mpr (by norm_num)).symm
  have hT₀_neg : ODE.quarticDissipativeNegRoot 1 4 ((1 : ℝ) + 4 * x₀ 1) < x₀ 0 := by
    rw [hx0, hK₀_eq]
    exact (ODE.quarticDissipativeNegRoot_neg zero_lt_one (by norm_num : (0 : ℝ) < 5) 4).trans
      zero_lt_one
  have hsol_const : ∀ u : ℝ, ODE.quarticDissipativeFlow 1 4 1 4 u (x₀ 0) (x₀ 1) = 1 := fun u ↦ by
    rw [ODE.quarticDissipativeFlow_def, hx0, hx1]
    have hs₁' : (1 : ℝ) = ODE.quarticDissipativePosRoot 1 4 (1 + 4 * 1) := by
      simpa [hx1] using hs₁.symm
    conv_lhs => arg 4; rw [hs₁']
    rw [ODE.quarticDissipativeSol_posRoot zero_lt_one (by norm_num)]; exact hs₁'.symm
  let J₂ : ℝ → ℝ := fun t ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
    ODE.quarticDissipativeFlow 1 4 1 4 t (z 0) (z 1)) x₀ e₂
  have hJ₂_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt J₂ (-8 * J₂ t + 4) t := fun t ht ↦ by
    refine (ODE.hasDerivAt_fderiv_quarticDissipativeFlow_single_one
      zero_lt_one hK₀ hT₀_neg ht).congr_deriv ?_
    rw [hsol_const t]; dsimp [J₂, e₂]; ring
  have hJ₂_eq : ∀ t : ℝ, 0 ≤ t → J₂ t = (1 - Real.exp (-8 * t)) / 2 := fun t ht ↦ by
    let φ₁ : ℝ → ℝ := fun u ↦ Real.exp (8 * u) * J₂ u
    have hφ₁_cont : ContinuousOn φ₁ (Icc 0 t) :=
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (8 * u)).continuousOn.mul
        (fun u hu ↦ (hJ₂_deriv u hu.1).continuousAt.continuousWithinAt)
    have hφ₁_deriv : ∀ u ∈ Ioo 0 t, HasDerivAt φ₁ (4 * Real.exp (8 * u)) u := fun u hu ↦ by
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (8 * x)) (8 * Real.exp (8 * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (8 : ℝ)).exp
      refine (hexp.mul (hJ₂_deriv u hu.1.le)).congr_deriv ?_; ring
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hφ₁_cont hφ₁_deriv
      ((by fun_prop : Continuous fun u : ℝ ↦ 4 * Real.exp (8 * u)).intervalIntegrable 0 t)
    have hφ₁0 : φ₁ 0 = 0 := by
      dsimp [φ₁, J₂, e₂]
      rw [ODE.fderiv_quarticDissipativeFlow_zero_single_one zero_lt_one hK₀ hT₀_neg, mul_zero]
    let G : ℝ → ℝ := fun u ↦ Real.exp (8 * u) / 2
    have hG_deriv : ∀ u ∈ Ioo 0 t, HasDerivAt G (4 * Real.exp (8 * u)) u := fun u _ ↦ by
      have hin : HasDerivAt (fun x : ℝ ↦ 8 * x) 8 u := by
        simpa using (hasDerivAt_id u).const_mul (8 : ℝ)
      refine ((hin.exp).div_const 2).congr_deriv ?_; ring
    have hftcG := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (by fun_prop : Continuous G).continuousOn hG_deriv
      ((by fun_prop : Continuous fun u : ℝ ↦ 4 * Real.exp (8 * u)).intervalIntegrable 0 t)
    have hφ₁t : φ₁ t = Real.exp (8 * t) / 2 - 1 / 2 := by
      have heq := hftc1.symm.trans hftcG
      dsimp [G] at heq; rw [hφ₁0, sub_zero, mul_zero, Real.exp_zero] at heq; exact heq
    have hmul := congrArg (Real.exp (-8 * t) * ·) hφ₁t
    have hlhs : Real.exp (-8 * t) * φ₁ t = J₂ t := by
      dsimp [φ₁]; rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    have h1 : Real.exp (-8 * t) * Real.exp (8 * t) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hrhs : Real.exp (-8 * t) * (Real.exp (8 * t) / 2 - 1 / 2) =
        (1 - Real.exp (-8 * t)) / 2 := by
      calc Real.exp (-8 * t) * (Real.exp (8 * t) / 2 - 1 / 2)
          = (Real.exp (-8 * t) * Real.exp (8 * t) - Real.exp (-8 * t)) / 2 := by ring
        _ = (1 - Real.exp (-8 * t)) / 2 := by rw [h1]
    exact hlhs.symm.trans (hmul.trans hrhs)
  let h₂₂ : ℝ → ℝ := fun t ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ ODE.quarticDissipativeFlow 1 4 1 4 t (z 0) (z 1)) y)
    x₀ e₂ e₂
  let φ : ℝ → ℝ := fun t ↦ Real.exp (8 * t) * h₂₂ t
  let ψ : ℝ → ℝ := fun t ↦ -3 * Real.exp (8 * t) * (1 - Real.exp (-8 * t)) ^ 2
  have hH_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt h₂₂ (-8 * h₂₂ t - 12 * J₂ t ^ 2) t := fun t ht ↦ by
    have hHd := ODE.hasDerivAt_fderiv_fderiv_quarticDissipativeFlow zero_lt_one hK₀ hT₀_neg ht
    have heval := ((ContinuousLinearMap.apply ℝ ℝ e₂).hasFDerivAt.comp_hasDerivAt _
      ((ContinuousLinearMap.apply ℝ _ e₂).hasFDerivAt.comp_hasDerivAt _ hHd))
    refine heval.congr_deriv ?_
    rw [hsol_const t]; dsimp [h₂₂, J₂]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]; ring
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (8 * t)).continuousOn.mul
      (fun t ht ↦ (hH_deriv t ht.1).continuousAt.continuousWithinAt)
  have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (ψ t) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (8 * x)) (8 * Real.exp (8 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (8 : ℝ)).exp
    refine (hexp.mul (hH_deriv t ht.1.le)).congr_deriv ?_; rw [hJ₂_eq t ht.1.le]; dsimp [ψ]; ring
  have hψ_cont : Continuous ψ := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφ_cont hφ_deriv
    (hψ_cont.intervalIntegrable 0 1)
  have hφ0 : φ 0 = 0 := by
    dsimp [φ, h₂₂]; rw [ODE.fderiv_fderiv_quarticDissipativeFlow_zero zero_lt_one hK₀ hT₀_neg]; simp
  rw [hφ0, sub_zero] at hftc
  let Ψ : ℝ → ℝ := fun t ↦
    -(3 / 8 : ℝ) * Real.exp (8 * t) + 6 * t + (3 / 8 : ℝ) * Real.exp (-8 * t)
  have hΨ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Ψ (ψ t) t := fun t _ ↦ by
    have hin8 : HasDerivAt (fun x : ℝ ↦ 8 * x) 8 t := by
      simpa using (hasDerivAt_id t).const_mul (8 : ℝ)
    have hin_neg8 : HasDerivAt (fun x : ℝ ↦ -8 * x) (-8) t := by
      simpa using (hasDerivAt_id t).const_mul (-8 : ℝ)
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(3 / 8 : ℝ) * Real.exp (8 * x))
        (-3 * Real.exp (8 * t)) t := by
      refine ((hin8.exp).const_mul (-(3 / 8 : ℝ))).congr_deriv ?_; ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ (6 : ℝ) * x) 6 t := by
      simpa using (hasDerivAt_id t).const_mul (6 : ℝ)
    have hd3 : HasDerivAt (fun x : ℝ ↦ (3 / 8 : ℝ) * Real.exp (-8 * x))
        (-3 * Real.exp (-8 * t)) t := by
      refine ((hin_neg8.exp).const_mul (3 / 8 : ℝ)).congr_deriv ?_; ring
    refine ((hd1.add hd2).add hd3).congr_deriv ?_; dsimp [ψ]
    have hadd : Real.exp (8 * t) * Real.exp (-8 * t) = 1 := by rw [← Real.exp_add]; simp
    have hneg2 : Real.exp (8 * t) * Real.exp (-8 * t) ^ 2 = Real.exp (-8 * t) := by
      calc Real.exp (8 * t) * Real.exp (-8 * t) ^ 2
          = (Real.exp (8 * t) * Real.exp (-8 * t)) * Real.exp (-8 * t) := by ring
        _ = Real.exp (-8 * t) := by rw [hadd, one_mul]
    calc (-3 * Real.exp (8 * t) + 6) + -3 * Real.exp (-8 * t)
        = -3 * Real.exp (8 * t) + 6 * (Real.exp (8 * t) * Real.exp (-8 * t)) -
            3 * (Real.exp (8 * t) * Real.exp (-8 * t) ^ 2) := by rw [hadd, hneg2]; ring
      _ = -3 * Real.exp (8 * t) * (1 - Real.exp (-8 * t)) ^ 2 := by ring
  have hftcΨ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (by fun_prop : Continuous Ψ).continuousOn hΨ_deriv (hψ_cont.intervalIntegrable 0 1)
  have hφ1_eq : φ 1 = Ψ 1 := by
    have hΨ0 : Ψ 0 = 0 := by dsimp [Ψ]; norm_num
    linarith [hftc.symm.trans hftcΨ]
  have hh22_eq : h₂₂ 1 = -(3 / 8 : ℝ) * (1 - 16 * Real.exp (-8) - Real.exp (-16)) := by
    have hmul := congrArg (Real.exp (-8) * ·) hφ1_eq
    have hlhs : Real.exp (-8) * φ 1 = h₂₂ 1 := by
      dsimp [φ]; rw [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have h1 : Real.exp (-8) * Real.exp 8 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (-8) * Real.exp (-8) = Real.exp (-16) := by rw [← Real.exp_add]; norm_num
    have hrhs : Real.exp (-8) * Ψ 1 =
        -(3 / 8 : ℝ) * (1 - 16 * Real.exp (-8) - Real.exp (-16)) := by
      dsimp [Ψ]; simp only [mul_one]
      calc Real.exp (-8) * (-(3 / 8 : ℝ) * Real.exp 8 + 6 + (3 / 8 : ℝ) * Real.exp (-8))
          = -(3 / 8 : ℝ) * (Real.exp (-8) * Real.exp 8) + 6 * Real.exp (-8) +
              (3 / 8 : ℝ) * (Real.exp (-8) * Real.exp (-8)) := by ring
        _ = -(3 / 8 : ℝ) * (1 - 16 * Real.exp (-8) - Real.exp (-16)) := by rw [h1, h2]; ring
    exact hlhs.symm.trans (hmul.trans hrhs)
  have hexp8_inv := exp_neg_eight_lt
  have hexp16_inv : Real.exp (-16) < (1 / 100 : ℝ) := by
    have hpow : Real.exp (-16) = Real.exp (-8) * Real.exp (-8) := by rw [← Real.exp_add]; norm_num
    have hpos8 : 0 < Real.exp (-8) := Real.exp_pos _
    nlinarith
  change (1 / 4 : ℝ) < |h₂₂ 1|
  rw [hh22_eq, abs_of_nonpos]
  · nlinarith
  · have : 0 < 1 - 16 * Real.exp (-8) - Real.exp (-16) := by linarith
    linarith

/-- **Erratum for Lemma 10 (`thm:Hessian`)**: on the concrete tuple
`(K₄, K₁, K₀', r, Δ, T₀, ι, Tmax) = (1, 4, 1, 4, 1, 1, 1, 200)` with `M = 1`, the trajectory stays
trapped in `[0, Tmax]`, yet `‖∇² (multiStepFlow ... 0) ι‖ > paperCDelta ...`. -/
theorem lem5_uniformHessian_counterexample :
    let K₄ : ℝ := 1; let K₁ : ℝ := 4; let K₀' : ℕ → ℝ := fun _ ↦ 1; let r : ℝ := 4
    let Δ : ℝ := 1; let T₀ : ℝ := 1; let Tmax : ℝ := 200
    let ι : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ι ∈ ODE.quarticTrappedInputSet K₄ K₁ r Tmax K₀' 1 ∧
      (∀ t : Fin 1, multiStepFlow K₄ K₁ r Δ K₀' T₀ t ι ∈ Icc 0 Tmax) ∧
      paperCDelta K₄ K₁ r Δ Tmax <
        ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦
          fderiv ℝ (multiStepFlow K₄ K₁ r Δ K₀' T₀ (0 : Fin 1)) y) ι‖ := by
  intro K₄ K₁ K₀' r Δ T₀ Tmax ι
  have hι_mem : ι ∈ ODE.quarticTrappedInputSet K₄ K₁ r Tmax K₀' 1 := fun t ↦ by
    obtain rfl : t = 0 := Fin.ext (by omega); simp only [ι, K₄, K₁, K₀', r, Tmax]; norm_num
  have htr : ∀ t : Fin 1, multiStepFlow K₄ K₁ r Δ K₀' T₀ t ι ∈ Icc 0 Tmax := fun t ↦ by
    rw [multiStepFlow_apply]
    exact ODE.quarticTrajectoryAt_mem_Icc t (by norm_num : (0 : ℝ) < K₄)
      (by norm_num : (0 : ℝ) ≤ T₀) (by norm_num : T₀ ≤ Tmax) (by norm_num : (0 : ℝ) ≤ Δ) hι_mem
  have hC_paper : paperCDelta K₄ K₁ r Δ Tmax < (1 / 4 : ℝ) := by
    rw [paperCDelta_def, ODE.quarticPaperUniformHessianBound_def, ODE.quarticPaperHessianBound_def]
    dsimp only [K₄, K₁, r, Δ, Tmax]
    have h1m : 1 - Real.exp (-(4 + 4 * 1 * (200 : ℝ) ^ 3) * 1) < 1 := by
      linarith [Real.exp_pos (-(4 + 4 * 1 * (200 : ℝ) ^ 3) * 1)]
    have hpre : 12 * 1 * (200 : ℝ) ^ 2 / (4 + 4 * 1 * (200 : ℝ) ^ 3) *
        (1 + (4 / 4 : ℝ) ^ 2) < (0.04 : ℝ) := by norm_num
    have hM_lt : (12 * 1 * (200 : ℝ) ^ 2 / (4 + 4 * 1 * (200 : ℝ) ^ 3)) *
        (1 + (4 / 4 : ℝ) ^ 2) * (1 - Real.exp (-(4 + 4 * 1 * (200 : ℝ) ^ 3) * 1)) < 0.04 :=
      (mul_lt_of_lt_one_right (by norm_num) h1m).trans hpre
    have hM_nn : 0 ≤ (12 * 1 * (200 : ℝ) ^ 2 / (4 + 4 * 1 * (200 : ℝ) ^ 3)) *
        (1 + (4 / 4 : ℝ) ^ 2) * (1 - Real.exp (-(4 + 4 * 1 * (200 : ℝ) ^ 3) * 1)) := by
      have hexp : Real.exp (-(4 + 4 * 1 * (200 : ℝ) ^ 3) * 1) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by norm_num)
      have : 0 ≤ 1 - Real.exp (-(4 + 4 * 1 * (200 : ℝ) ^ 3) * 1) := sub_nonneg.mpr hexp
      positivity
    have hexp4 := exp_neg_four_lt
    have hden : (49 / 50 : ℝ) < 1 - Real.exp (-(4 : ℝ) * 1) := by
      linarith [show -(4 : ℝ) * 1 = -4 by ring]
    have hdiv_lt : (4 : ℝ) / (1 - Real.exp (-(4 : ℝ) * 1)) < 4 / (49 / 50) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
    set M := (12 * 1 * (200 : ℝ) ^ 2 / (4 + 4 * 1 * (200 : ℝ) ^ 3)) *
      (1 + (4 / 4 : ℝ) ^ 2) * (1 - Real.exp (-(4 + 4 * 1 * (200 : ℝ) ^ 3) * 1))
    have hratio : M * (1 + (4 / 4 : ℝ)) ^ 2 / (1 - Real.exp (-(4 : ℝ) * 1)) =
        M * (4 / (1 - Real.exp (-(4 : ℝ) * 1))) := by ring
    rw [hratio]; nlinarith
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ODE.quarticDissipativeFlow 1 4 1 4 1 (z 0) (z 1)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := multiStepFlow K₄ K₁ r Δ K₀' T₀ (0 : Fin 1)
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight e₂
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 ![1, 0] + L z
  have hψ_apply : ∀ z : EuclideanSpace ℝ (Fin 1), (ψ z) 0 = 1 ∧ (ψ z) 1 = z 0 := fun z ↦
    ⟨by change (1 : ℝ) + z 0 * e₂ 0 = 1; simp [e₂],
     by change (0 : ℝ) + z 0 * e₂ 1 = z 0; simp [e₂]⟩
  have hf_eq : f = g ∘ ψ := by
    ext z; dsimp only [f, Function.comp_apply, g]
    rw [multiStepFlow_apply, ODE.quarticTrajectoryAt_zero, (hψ_apply z).1, (hψ_apply z).2]
  have hψι : ψ ι = x₀ := by
    ext i
    fin_cases i
    · exact (hψ_apply ι).1
    · exact (hψ_apply ι).2
  have hLe₁ : L e₁ = e₂ := by ext i; fin_cases i <;> simp [L, e₁, e₂]
  have hdom : ∀ z ∈ {z : EuclideanSpace ℝ (Fin 2) |
      0 < 1 + 4 * z 1 ∧ ODE.quarticDissipativeNegRoot 1 4 (1 + 4 * z 1) < z 0},
      ContDiffAt ℝ ∞ g z := fun z hz ↦
    (ODE.contDiffOn_quarticDissipativeFlow_stateInput zero_lt_one zero_le_one).contDiffAt
      ((ODE.isOpen_quarticStateInputDomain zero_lt_one).mem_nhds hz)
  have hx₀_mem : x₀ ∈ {z : EuclideanSpace ℝ (Fin 2) |
      0 < 1 + 4 * z 1 ∧ ODE.quarticDissipativeNegRoot 1 4 (1 + 4 * z 1) < z 0} := by
    refine ⟨by norm_num [x₀], ?_⟩
    have hx1 : (1 : ℝ) + 4 * x₀ 1 = 5 := by norm_num [x₀]
    rw [hx1]
    exact (ODE.quarticDissipativeNegRoot_neg zero_lt_one (by norm_num : (0 : ℝ) < 5) 4).trans
      (by norm_num [x₀] : (0 : ℝ) < x₀ 0)
  have hψ_deriv : ∀ y : EuclideanSpace ℝ (Fin 1), HasFDerivAt ψ L y := fun y ↦
    L.hasFDerivAt.const_add (WithLp.toLp 2 ![1, 0])
  have hcont_ψ : Continuous ψ := continuous_const.add L.continuous
  have hev_dom : ∀ᶠ y in 𝓝 ι, ψ y ∈ {z : EuclideanSpace ℝ (Fin 2) |
      0 < 1 + 4 * z 1 ∧ ODE.quarticDissipativeNegRoot 1 4 (1 + 4 * z 1) < z 0} :=
    hcont_ψ.continuousAt.eventually
      ((ODE.isOpen_quarticStateInputDomain zero_lt_one).mem_nhds (by rwa [hψι]))
  let preL : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)) ℝ).flip L
  have hev_fd : fderiv ℝ f =ᶠ[𝓝 ι] fun y ↦ preL (fderiv ℝ g (ψ y)) := by
    filter_upwards [hev_dom] with y hy
    have hg_diff : DifferentiableAt ℝ g (ψ y) := (hdom (ψ y) hy).differentiableAt (by simp)
    rw [hf_eq]; exact (hg_diff.hasFDerivAt.comp y (hψ_deriv y)).fderiv
  have hg_cd2 : ContDiffAt ℝ 2 g x₀ := (hdom x₀ hx₀_mem).of_le (by simp)
  have hg_fderiv : HasFDerivAt (fun y ↦ fderiv ℝ g (ψ y))
      ((fderiv ℝ (fderiv ℝ g) x₀).comp L) ι := by
    have hd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x₀) (ψ ι) := by
      rw [hψι]
      exact ((hg_cd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp ι (hψ_deriv ι)
  have hcomp_deriv : HasFDerivAt (fun y ↦ preL (fderiv ℝ g (ψ y)))
      (preL.comp ((fderiv ℝ (fderiv ℝ g) x₀).comp L)) ι :=
    preL.hasFDerivAt.comp ι hg_fderiv
  have hf_hess : fderiv ℝ (fun y ↦ fderiv ℝ f y) ι =
      preL.comp ((fderiv ℝ (fderiv ℝ g) x₀).comp L) := by
    rw [hev_fd.fderiv_eq, hcomp_deriv.fderiv]
  have heval_eq : fderiv ℝ (fun y ↦ fderiv ℝ f y) ι e₁ e₁ =
      fderiv ℝ (fderiv ℝ g) x₀ e₂ e₂ := by
    rw [hf_hess]; change (fderiv ℝ (fderiv ℝ g) x₀ (L e₁)) (L e₁) = _; rw [hLe₁]
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hnorm_ge : |fderiv ℝ (fun y ↦ fderiv ℝ f y) ι e₁ e₁| ≤
      ‖fderiv ℝ (fun y ↦ fderiv ℝ f y) ι‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fun y ↦ fderiv ℝ f y) ι e₁ e₁‖
        ≤ ‖fderiv ℝ (fun y ↦ fderiv ℝ f y) ι e₁‖ * ‖e₁‖ :=
          (fderiv ℝ (fun y ↦ fderiv ℝ f y) ι e₁).le_opNorm e₁
      _ ≤ ‖fderiv ℝ (fun y ↦ fderiv ℝ f y) ι‖ * ‖e₁‖ * ‖e₁‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fun y ↦ fderiv ℝ f y) ι).le_opNorm e₁)
            (norm_nonneg _)
      _ = ‖fderiv ℝ (fun y ↦ fderiv ℝ f y) ι‖ := by rw [he1_norm]; ring
  have hlb := flow_hess_single_one_one_at_1_4_1_4
  dsimp only at hlb; rw [← heval_eq] at hlb
  exact ⟨hι_mem, htr, hC_paper.trans (hlb.trans_le hnorm_ge)⟩

/-- **Repaired Lemma 5 (`thm:Hessian`)**: for all `t : Fin M` with `T(u) ≤ Tmax` along `[0, Δ]`
for `j ≤ t`, both the uniform sharp second-order bound `‖∇² Φ^t(ι)‖ ≤ sharpCDelta` and the
first-order gradient bound `‖∇ Φ^t(ι)‖ ≤ r / K₁` hold. -/
theorem lem5_uniformHessian_sharp {K₄ K₁ r Δ T₀ Tmax : ℝ} {K₀' : ℕ → ℝ} {M : ℕ}
    (t : Fin M) {ι : EuclideanSpace ℝ (Fin M)}
    (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hr : 0 ≤ r) (hΔ : 0 ≤ Δ) (hT₀ : 0 ≤ T₀)
    (hι : ι ∈ ODE.quarticPosInputSet K₀' r M)
    (hle : ∀ j : Fin M, j ≤ t → ∀ u ∈ Icc 0 Δ,
      ODE.quarticDissipativeFlow K₄ K₁ (K₀' j) r u
        (ODE.quarticStepRec K₄ K₁ r Δ K₀' T₀ j.1 (fun k ↦ if h : k < M then ι ⟨k, h⟩ else 0))
        (ι j) ≤ Tmax) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin M) ↦
      fderiv ℝ (multiStepFlow K₄ K₁ r Δ K₀' T₀ t) y) ι‖ ≤
        sharpCDelta K₄ K₁ r Δ Tmax ∧
      ‖gradient (multiStepFlow K₄ K₁ r Δ K₀' T₀ t) ι‖ ≤ r / K₁ := by
  refine ⟨?_, ?_⟩
  · simp_rw [multiStepFlow_def]
    exact ODE.norm_fderiv_fderiv_quarticTrajectoryAt_le t hK₄ hK₁ hr hΔ hT₀ hι hle
  · rw [multiStepFlow_def]
    exact ODE.norm_gradient_quarticTrajectoryAt_le t hK₄ hK₁ hr hΔ hT₀ (fun j _ ↦ hι j)

end Lemma10AndLemma5

/-! ### 3. Temperature Block LICQ and KKT Necessity -/

section TmpLicqAndKKT

open scoped ContDiff

/-- Nonlinear program formulation of the per-line transient temperature subproblem
`\mathrm{Tmp}_{ij}` with inequality constraints `Tmax - Φ^t(ι) ≥ 0`
(`IEEE_Appendix_convergence_proof.tex:66-74`). -/
def tmpNonlinearProgram {M : ℕ} (obj : EuclideanSpace ℝ (Fin M) → ℝ)
    (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ Tmax : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin M)) Empty (Fin M) where
  obj := obj; eqCon := isEmptyElim; ineqCon t ι := Tmax - multiStepFlow K₄ K₁ r Δ K₀' T₀ t ι

theorem tmpNonlinearProgram_def {M : ℕ} (obj : EuclideanSpace ℝ (Fin M) → ℝ)
    (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ Tmax : ℝ) :
    tmpNonlinearProgram obj K₄ K₁ r Δ K₀' T₀ Tmax =
      ⟨obj, isEmptyElim, fun t ι ↦ Tmax - multiStepFlow K₄ K₁ r Δ K₀' T₀ t ι⟩ := by rfl

@[simp] theorem tmpNonlinearProgram_obj {M : ℕ} (obj : EuclideanSpace ℝ (Fin M) → ℝ)
    (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ Tmax : ℝ) :
    (tmpNonlinearProgram obj K₄ K₁ r Δ K₀' T₀ Tmax).obj = obj := by rfl

@[simp] theorem tmpNonlinearProgram_ineqCon {M : ℕ} (obj : EuclideanSpace ℝ (Fin M) → ℝ)
    (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ Tmax : ℝ) (t : Fin M) (ι : EuclideanSpace ℝ (Fin M)) :
    (tmpNonlinearProgram obj K₄ K₁ r Δ K₀' T₀ Tmax).ineqCon t ι =
      Tmax - multiStepFlow K₄ K₁ r Δ K₀' T₀ t ι := by rfl

theorem tmpNonlinearProgram_isFeasible_iff {M : ℕ} (obj : EuclideanSpace ℝ (Fin M) → ℝ)
    (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ Tmax : ℝ) (ι : EuclideanSpace ℝ (Fin M)) :
    (tmpNonlinearProgram obj K₄ K₁ r Δ K₀' T₀ Tmax).IsFeasible ι ↔
      ∀ t : Fin M, multiStepFlow K₄ K₁ r Δ K₀' T₀ t ι ≤ Tmax := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  exact ⟨fun h t ↦ sub_nonneg.mp (h.2 t), fun h ↦ ⟨isEmptyElim, fun t ↦ sub_nonneg.mpr (h t)⟩⟩

/-- **LICQ for every `\mathrm{Tmp}_{ij}` subproblem** (`IEEE_Appendix_convergence_proof.tex:67-72`):
the Jacobian of `(Φ^t)_{t}` is causally lower-triangular with strictly positive diagonal entries
when `0 < r`, `0 < Δ`, `0 < K₄`, `0 ≤ T₀`, and `ι ∈ quarticPosInputSet`. -/
theorem tmpBlock_hasLICQ {M : ℕ} (obj : EuclideanSpace ℝ (Fin M) → ℝ)
    (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ Tmax : ℝ) {ι : EuclideanSpace ℝ (Fin M)}
    (hr : 0 < r) (hΔ : 0 < Δ) (hK₄ : 0 < K₄) (hT₀ : 0 ≤ T₀)
    (hι : ι ∈ ODE.quarticPosInputSet K₀' r M) :
    (tmpNonlinearProgram obj K₄ K₁ r Δ K₀' T₀ Tmax).HasLICQ ι := by
  let P := tmpNonlinearProgram obj K₄ K₁ r Δ K₀' T₀ Tmax
  let rank : Empty ⊕ Fin M → Fin M := Sum.elim isEmptyElim id
  have hrank : Function.Injective rank := by
    rintro (a | a) (b | b) h
    · exact isEmptyElim a
    · exact isEmptyElim a
    · exact isEmptyElim b
    · exact congrArg Sum.inr h
  let d : Empty ⊕ Fin M → EuclideanSpace ℝ (Fin M) :=
    Sum.elim isEmptyElim fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have hfd_ineq : ∀ t : Fin M,
      fderiv ℝ (P.ineqCon t) ι = -fderiv ℝ (ODE.quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) ι :=
    fun t ↦ by
      have hcd := ODE.contDiffAt_quarticTrajectoryAt (K₁ := K₁) t hK₄ hΔ.le hT₀ fun j _ ↦ hι j
      have hdiff : DifferentiableAt ℝ (ODE.quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t) ι :=
        hcd.differentiableAt (by simp)
      have heq : P.ineqCon t = fun z ↦ Tmax - ODE.quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t z := rfl
      rw [heq]; exact (hdiff.hasFDerivAt.const_sub Tmax).fderiv
  refine AugmentedLagrangian.hasLICQ_of_lowerTriangular P ι rank hrank d ?_ ?_
  · rintro (a | t) (b | j) hlt
    · exact isEmptyElim a
    · exact isEmptyElim a
    · exact isEmptyElim b
    · change t < j at hlt
      change fderiv ℝ (P.ineqCon t) ι (EuclideanSpace.single j (1 : ℝ)) = 0
      rw [hfd_ineq t, neg_apply,
        ODE.fderiv_quarticTrajectoryAt_single_eq_zero_of_lt K₄ K₁ r Δ K₀' T₀ hlt ι, neg_zero]
  · rintro (a | t)
    · exact isEmptyElim a
    · change fderiv ℝ (P.ineqCon t) ι (EuclideanSpace.single t (1 : ℝ)) ≠ 0
      rw [hfd_ineq t, neg_apply, neg_ne_zero]
      exact (ODE.fderiv_quarticTrajectoryAt_single_diag_pos t hr hΔ hK₄ hT₀ hι).ne'

/-- **KKT necessity for `\mathrm{Tmp}_{ij}`** (`IEEE_Appendix_convergence_proof.tex:72`): every
local minimizer of `tmpNonlinearProgram` at a positive-forcing point admits nonnegative
complementary-slack KKT multipliers `lam : Fin M → ℝ`. -/
theorem tmpBlock_exists_isKKTPoint_of_isLocalMinOn {M : ℕ}
    (obj : EuclideanSpace ℝ (Fin M) → ℝ)
    (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ Tmax : ℝ) {ι : EuclideanSpace ℝ (Fin M)}
    (hr : 0 < r) (hΔ : 0 < Δ) (hK₄ : 0 < K₄) (hT₀ : 0 ≤ T₀)
    (hι : ι ∈ ODE.quarticPosInputSet K₀' r M)
    (hx : (tmpNonlinearProgram obj K₄ K₁ r Δ K₀' T₀ Tmax).IsFeasible ι)
    (hmin : IsLocalMinOn obj (tmpNonlinearProgram obj K₄ K₁ r Δ K₀' T₀ Tmax).feasibleSet ι)
    (hObj : DifferentiableAt ℝ obj ι) :
    ∃ lam : Fin M → ℝ,
      (tmpNonlinearProgram obj K₄ K₁ r Δ K₀' T₀ Tmax).IsKKTPoint ι isEmptyElim lam := by
  let P := tmpNonlinearProgram obj K₄ K₁ r Δ K₀' T₀ Tmax
  have hIneq : ∀ t : Fin M, ContDiffAt ℝ 1 (P.ineqCon t) ι := fun t ↦ by
    have hcd := ODE.contDiffAt_quarticTrajectoryAt (K₁ := K₁) t hK₄ hΔ.le hT₀ fun j _ ↦ hι j
    have heq : P.ineqCon t = fun z ↦ Tmax - ODE.quarticTrajectoryAt K₄ K₁ r Δ K₀' T₀ t z := rfl
    rw [heq]; exact contDiffAt_const.sub (hcd.of_le (by simp))
  obtain ⟨μ, lam, hkkt⟩ :=
    Optimization.NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      P hx hmin hObj isEmptyElim hIneq (tmpBlock_hasLICQ obj K₄ K₁ r Δ K₀' T₀ Tmax hr hΔ hK₄ hT₀ hι)
  have hμ : μ = isEmptyElim := funext isEmptyElim; subst hμ; exact ⟨lam, hkkt⟩

end TmpLicqAndKKT

end Papers.arxiv_2510_10832

end
