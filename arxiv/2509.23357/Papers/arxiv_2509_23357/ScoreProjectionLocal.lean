module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.ScoreProjectionExplicit

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2509_23357.SteinScore
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Existential Local Score Projection and Covariance Jacobian (Appendix E.2 Theorem 17)

Formalizes the existential $O(\sigma\lvert\log\sigma\rvert^3)$ version of Appendix E.2
Theorem 17 (`thm:projectionScoreJacobian`) of `arXiv:2509.23357v2` for all intrinsic dimensions
$0 \le k \le d$, together with an ellipse counterexample showing necessity of the within-chart
separation hypothesis `hsep_V` and a joint non-vacuity witness on $\mathbb{S}^1$, inside
`namespace Papers.«arxiv-2509.23357»` under standard Lean axioms.

## Main declarations

- `localScoreProjectionJacobian`: existential $O(\sigma\lvert\log\sigma\rvert^3)$ form of
  Theorem 17 under the repaired within-chart separation hypothesis (`hsep_V`) and finite second
  moment.
- `erratum_localScoreProjection_hsep_V`: counterexample on the ellipse
  $y_0^2 / 4 + y_1^2 = 1$ with uniform Hausdorff probability measure and chart
  $\mathcal{V} = (-\frac{3\pi}{2}, \frac{\pi}{2})$, satisfying every hypothesis of Appendix E.2
  Theorem 17 except `hsep_V` while $\|\mathbb{E}\nu_{0,\sigma} - \psi(0)\| \ge 1$ for all
  $\sigma > 0$.
- `localScoreProjectionJacobian_witness_unitCircle`: joint non-vacuity witness instantiating all
  hypotheses (including `hsep_V`) and the conclusion of `localScoreProjectionJacobian` on
  $\mathbb{S}^1$ with uniform probability measure and $x = \frac{1}{2} e_0$.

## Formalization notes

- `erratum_localScoreProjection_hsep_V` shows that Appendix E.2 Theorem 17
  (`thm:projectionScoreJacobian`, `iclr2026_conference_camera.tex:1663-1694`) cannot hold from
  outer-complement separation $\delta = \inf_{y \in \mathcal{M}\setminus\mathcal{U}} (\|x-y\|^2 -
  \|x-p\|^2) > 0$ alone without within-chart separation `hsep_V` away from $0 \in \mathcal{V}$,
  since $\mathcal{U} = \mathcal{M} \setminus \{(2, 0)\}$ can contain a second global distance
  minimizer $(0, -1) = \psi(-\pi)$ alongside $p = (0, 1) = \psi(0)$.

## Source correspondence

- Appendix E.2 (`thm:projectionScoreJacobian`, lines 1663–1866 of
  `iclr2026_conference_camera.tex` in `arXiv:2509.23357v2`).
-/

public section

namespace Papers.arxiv_2509_23357

open Asymptotics Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace Topology

noncomputable section

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev E2 (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-! ### 1. Private Helpers for Remainder Bounds and Exponential Tail Rates -/

private lemma contDiffOn_fderiv_of_isOpen {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set E} (hV : IsOpen V) {n : ℕ∞ω} (m : ℕ∞ω) (hmn : (m : WithTop ℕ∞) + 1 ≤ n)
    {g : E → F} (hg : ContDiffOn ℝ n g V) :
    ContDiffOn ℝ m (fderiv ℝ g) V :=
  (hg.fderivWithin hV.uniqueDiffOn hmn).congr fun _ hz ↦ (fderivWithin_of_isOpen hV hz).symm

private lemma inv_pow_mul_exp_neg_div_isBigO (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun σ : ℝ ↦ (σ ^ m)⁻¹ * Real.exp (-δ / (2 * σ ^ 2))) =O[𝓝[>] (0 : ℝ)]
      (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
  let N : ℕ := m + 1
  let B : ℝ := (Nat.factorial N : ℝ) * (2 / δ) ^ N
  refine IsBigO.of_bound B ?_
  have hexp_m1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with σ hσ
  have hσ_pos : 0 < σ := hσ.1
  have hσ_lt1 : σ < 1 := hσ.2.trans hexp_m1
  set u : ℝ := δ / (2 * σ ^ 2)
  have hu_pos : 0 < u := div_pos hδ (by positivity)
  have hfac : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hexp_u := Real.pow_div_factorial_le_exp u hu_pos.le N
  have hexp_neg : Real.exp (-u) ≤ B * (σ ^ 2) ^ N := by
    rw [Real.exp_neg]
    refine (inv_anti₀ (div_pos (pow_pos hu_pos N) hfac) hexp_u).trans_eq ?_
    dsimp [u, B]; rw [inv_div, div_pow, div_pow, mul_pow]
    field_simp [hδ.ne', hσ_pos.ne', hfac.ne']
  have hpow : (σ ^ m)⁻¹ * (σ ^ 2) ^ N = σ ^ (m + 2) := by
    rw [← pow_mul, show 2 * N = m + (m + 2) by dsimp [N]; omega, pow_add]
    field_simp [hσ_pos.ne']
  have hσ_pow_le : σ ^ (m + 2) ≤ σ := by
    calc σ ^ (m + 2) ≤ σ ^ 1 := pow_le_pow_of_le_one hσ_pos.le hσ_lt1.le (by omega)
      _ = σ := pow_one σ
  have hlog_ge : 1 ≤ |Real.log σ| ^ 3 := by
    have hlog_lt : Real.log σ < -1 := by
      simpa [Real.log_exp] using Real.log_lt_log hσ_pos hσ.2
    have h1_lt : 1 ≤ |Real.log σ| := by linarith [neg_le_abs (Real.log σ)]
    exact one_le_pow₀ h1_lt
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hσ_pos.le m))
    (Real.exp_pos _).le), Real.norm_of_nonneg (mul_nonneg hσ_pos.le (pow_nonneg (abs_nonneg _) 3))]
  calc (σ ^ m)⁻¹ * Real.exp (-δ / (2 * σ ^ 2))
      = (σ ^ m)⁻¹ * Real.exp (-u) := by dsimp [u]; rw [← neg_div]
    _ ≤ (σ ^ m)⁻¹ * (B * (σ ^ 2) ^ N) := mul_le_mul_of_nonneg_left hexp_neg (by positivity)
    _ = B * σ ^ (m + 2) := by rw [← mul_assoc, mul_comm (σ ^ m)⁻¹ B, mul_assoc, hpow]
    _ ≤ B * (σ * |Real.log σ| ^ 3) := mul_le_mul_of_nonneg_left
        (hσ_pow_le.trans (le_mul_of_one_le_right hσ_pos.le hlog_ge)) (by positivity)

private lemma localUpsilon_isBigO {k : ℕ} (SigmaM : Matrix (Fin k) (Fin k) ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    (fun σ : ℝ ↦ localUpsilon σ SigmaM δ) =O[𝓝[>] (0 : ℝ)]
      (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
  refine ((inv_pow_mul_exp_neg_div_isBigO k hδ).const_mul_left
    (Real.sqrt SigmaM.det * ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [localUpsilon_def, gaussianNormConst_eq_pow_mul k (mem_Ioi.mp hσ)]; ring

private lemma compact_bound_of_continuousOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {V : Set (E n)} {r : ℝ} (hr : 0 ≤ r)
    (hsub : Metric.closedBall (0 : E n) r ⊆ V) {g : E n → F} (hg : ContinuousOn g V) :
    ∃ Cg ≥ 0, ∀ z ∈ Metric.closedBall (0 : E n) r, ‖g z‖ ≤ Cg := by
  have hne : (Metric.closedBall (0 : E n) r).Nonempty := ⟨0, mem_closedBall_self hr⟩
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : E n) r).exists_isMaxOn hne (hg.norm.mono hsub)
  exact ⟨‖g z₀‖, norm_nonneg _, fun z hz ↦ hz₀ hz⟩

private lemma compact_bound2_of_continuousOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {V : Set (E n)} {r : ℝ} (hr : 0 ≤ r)
    (hsub : Metric.closedBall (0 : E n) r ⊆ V) {g : E2 n → F} (hg : ContinuousOn g (V ×ˢ V)) :
    ∃ Cg ≥ 0, ∀ z ∈ Metric.closedBall (0 : E n) r ×ˢ Metric.closedBall (0 : E n) r,
      ‖g z‖ ≤ Cg := by
  have hne : (Metric.closedBall (0 : E n) r ×ˢ Metric.closedBall (0 : E n) r).Nonempty :=
    ⟨(0, 0), mem_closedBall_self hr, mem_closedBall_self hr⟩
  obtain ⟨z₀, _, hz₀⟩ := ((isCompact_closedBall (0 : E n) r).prod
    (isCompact_closedBall (0 : E n) r)).exists_isMaxOn hne (hg.norm.mono (Set.prod_mono hsub hsub))
  exact ⟨‖g z₀‖, norm_nonneg _, fun z hz ↦ hz₀ hz⟩

private lemma exists_bound_laplaceFirstRemainder_f1l {d k : ℕ}
    {V : Set (E k)} (hV_open : IsOpen V) {r η : ℝ} (hr : 0 < r) (hηr2 : η ≤ r / 2)
    (hK₀_sub : Metric.closedBall (0 : E k) (r / 2) ⊆ V)
    {ψ : E k → E d} (hψ_cd : ContDiffOn ℝ 3 ψ V) {lam : E k → ℝ} (hlam_cd : ContDiffOn ℝ 2 lam V)
    (x : E d) (l : Fin d) :
    ∃ C1 ≥ 0, ∀ z ∈ Metric.ball (0 : E k) η,
      |laplaceFirstRemainder (fun z ↦ lam z * (ψ z l - x l)) z| ≤ C1 * ‖z‖ := by
  have hBη_sub : Metric.ball (0 : E k) η ⊆ Metric.closedBall 0 (r / 2) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hηr2)
  let fl : E k → ℝ := fun z ↦ lam z * (ψ z l - x l)
  have hψl_cd : ContDiffOn ℝ 2 (fun z ↦ ψ z l - x l) V :=
    (((EuclideanSpace.proj l).contDiff.contDiffOn.comp (hψ_cd.of_le (by norm_num))
      (mapsTo_image _ _)).sub contDiffOn_const).congr fun _ _ ↦ rfl
  have hfl_cd : ContDiffOn ℝ 2 fl V := hlam_cd.mul hψl_cd
  have hfl_cont : ContinuousOn (fderiv ℝ fl) V :=
    (contDiffOn_fderiv_of_isOpen hV_open 0 (by norm_num) hfl_cd).continuousOn
  obtain ⟨C1, hC1_nn, hC1⟩ := compact_bound_of_continuousOn (half_pos hr).le hK₀_sub hfl_cont
  refine ⟨C1, hC1_nn, fun z hz ↦ ?_⟩
  have hdiff : DifferentiableOn ℝ fl (Metric.ball 0 η) :=
    ((hfl_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableOn one_ne_zero).mono
      (hBη_sub.trans hK₀_sub)
  exact abs_laplaceFirstRemainder_le hdiff (fun y hy ↦ hC1 y (hBη_sub hy)) hz

private lemma exists_bound_laplaceSecondRemainder_barF2 {d k : ℕ}
    {V : Set (E k)} (hV_open : IsOpen V) {r η : ℝ} (hr : 0 < r) (hηr2 : η ≤ r / 2)
    (hK₀_sub : Metric.closedBall (0 : E k) (r / 2) ⊆ V)
    {ψ : E k → E d} (hψ_cd : ContDiffOn ℝ 3 ψ V) {lam : E k → ℝ} (hlam_cd : ContDiffOn ℝ 2 lam V)
    (x : E d) (j l : Fin d) :
    ∃ C2 ≥ 0, ∀ z : E2 k, Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) < η →
      |laplaceSecondRemainder (barF2 ψ lam x j l) z| ≤
        C2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2) := by
  have hVV_open : IsOpen (V ×ˢ V) := hV_open.prod hV_open
  have hK₀2_sub : Metric.closedBall (0 : E k) (r / 2) ×ˢ Metric.closedBall (0 : E k) (r / 2) ⊆
      V ×ˢ V := Set.prod_mono hK₀_sub hK₀_sub
  have hBη2_sub : Metric.ball (0 : E2 k) η ⊆
      Metric.closedBall (0 : E k) (r / 2) ×ˢ Metric.closedBall (0 : E k) (r / 2) := fun z hz ↦ by
    have hlt : ‖z‖ < r / 2 := (mem_ball_zero_iff.mp hz).trans_le hηr2
    exact ⟨mem_closedBall_zero_iff.mpr ((le_max_left ‖z.1‖ ‖z.2‖).trans hlt.le),
      mem_closedBall_zero_iff.mpr ((le_max_right ‖z.1‖ ‖z.2‖).trans hlt.le)⟩
  let a : E2 k → ℝ := fun z ↦ lam z.1 * lam z.2 * (ψ z.1 j - x j)
  let b : E2 k → ℝ := fun z ↦ ψ z.1 l - ψ z.2 l
  have ha_cd : ContDiffOn ℝ 2 a (V ×ˢ V) :=
    ((hlam_cd.comp (contDiffOn_fst (s := V ×ˢ V)) (fun _ hz ↦ hz.1)).mul
      (hlam_cd.comp (contDiffOn_snd (s := V ×ˢ V)) (fun _ hz ↦ hz.2))).mul
      ((((EuclideanSpace.proj j).contDiff.contDiffOn.comp (hψ_cd.of_le (by norm_num))
        (mapsTo_image _ _)).sub contDiffOn_const |>.congr fun _ _ ↦ rfl).comp
          (contDiffOn_fst (s := V ×ˢ V)) (fun _ hz ↦ hz.1))
  have hb_cd : ContDiffOn ℝ 3 b (V ×ˢ V) :=
    (((EuclideanSpace.proj l).contDiff.contDiffOn.comp hψ_cd (mapsTo_image _ _)).congr
        fun _ _ ↦ rfl).comp (contDiffOn_fst (s := V ×ˢ V)) (fun _ hz ↦ hz.1) |>.sub
      ((((EuclideanSpace.proj l).contDiff.contDiffOn.comp hψ_cd (mapsTo_image _ _)).congr
        fun _ _ ↦ rfl).comp (contDiffOn_snd (s := V ×ˢ V)) (fun _ hz ↦ hz.2))
  obtain ⟨Ma2, hMa2_nn, hMa2⟩ := compact_bound2_of_continuousOn (half_pos hr).le hK₀_sub
    (contDiffOn_fderiv_of_isOpen hVV_open 0 (by norm_num)
      (contDiffOn_fderiv_of_isOpen hVV_open 1 (by norm_num) ha_cd)).continuousOn
  obtain ⟨Mb1, hMb1_nn, hMb1⟩ := compact_bound2_of_continuousOn (half_pos hr).le hK₀_sub
    (contDiffOn_fderiv_of_isOpen hVV_open 0 (by norm_num) hb_cd).continuousOn
  obtain ⟨Mb2, hMb2_nn, hMb2⟩ := compact_bound2_of_continuousOn (half_pos hr).le hK₀_sub
    (contDiffOn_fderiv_of_isOpen hVV_open 0 (by norm_num)
      (contDiffOn_fderiv_of_isOpen hVV_open 1 (by norm_num) hb_cd)).continuousOn
  obtain ⟨Mb3, hMb3_nn, hMb3⟩ := compact_bound2_of_continuousOn (half_pos hr).le hK₀_sub
    (contDiffOn_fderiv_of_isOpen hVV_open 0 (by norm_num)
      (contDiffOn_fderiv_of_isOpen hVV_open 1 (by norm_num)
        (contDiffOn_fderiv_of_isOpen hVV_open 2 (by norm_num) hb_cd))).continuousOn
  let C2 : ℝ := |a (0, 0)| * Mb3 / 6 + ‖fderiv ℝ a (0, 0)‖ * Mb2 / 2 + Ma2 * Mb1
  refine ⟨C2, by positivity, fun z hz_sq ↦ ?_⟩
  have hz_ball : z ∈ Metric.ball (0 : E2 k) η := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    refine lt_of_le_of_lt (max_le ?_ ?_) hz_sq
    · exact (Real.sqrt_sq (norm_nonneg z.1)).symm.le.trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    · exact (Real.sqrt_sq (norm_nonneg z.2)).symm.le.trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  have hprod_eq : barF2 ψ lam x j l = a * b := by
    ext w; simp only [barF2_def, Pi.mul_apply, a, b]; ring
  have h1 := abs_laplaceSecondRemainder_mul_le
    (ha_cd.mono (hBη2_sub.trans hK₀2_sub)) (hb_cd.mono (hBη2_sub.trans hK₀2_sub))
    (sub_self (ψ 0 l)) (fun w hw ↦ hMa2 w (hBη2_sub hw)) (fun w hw ↦ hMb1 w (hBη2_sub hw))
    (fun w hw ↦ hMb2 w (hBη2_sub hw)) (fun w hw ↦ hMb3 w (hBη2_sub hw)) hz_ball
  rw [← hprod_eq] at h1
  have hnorm_cub : ‖z‖ ^ 3 ≤ (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2) := by
    have hle_sqrt : ‖z‖ ≤ Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
      rw [Prod.norm_def]
      exact max_le ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))
        ((Real.sqrt_sq (norm_nonneg _)).symm.le.trans
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))))
    have hcub : (Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) ^ 3 =
        (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    exact (pow_le_pow_left₀ (norm_nonneg _) hle_sqrt 3).trans_eq hcub
  exact h1.trans (mul_le_mul_of_nonneg_left hnorm_cub (by positivity))

private lemma local_chart_constants {d k : ℕ}
    {M U : Set (E d)} (hUM : U ⊆ M)
    {V : Set (E k)} (hV_open : IsOpen V) (h0V : (0 : E k) ∈ V)
    {ψ : E k → E d} (hψ_cd : ContDiffOn ℝ 3 ψ V) (hψ_imm : ∀ z ∈ V, Injective (fderiv ℝ ψ z))
    (hU_eq : U = ψ '' V) {ρ : E d → ℝ} (hρψ_cd : ContDiffOn ℝ 2 (ρ ∘ ψ) V)
    {x : E d} (hmin_M : ∀ y ∈ M, ‖x - ψ 0‖ ≤ ‖x - y‖)
    (hSigma_pd : (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).PosDef)
    (hsep_V : ∀ η' > 0, Metric.ball (0 : E k) η' ⊆ V →
      ∃ Δ' > 0, ∀ z ∈ V \ Metric.ball (0 : E k) η',
        Δ' ≤ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2) :
    let h : E k → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
    let SigmaM := hessianMatrix h 0
    let lam := localPullbackDensity ψ ρ
    ∃ r > 0, Metric.ball (0 : E k) r ⊆ V ∧
      ∃ η > 0, η ≤ r ∧ ∃ C > 0, ∃ c > 0, ∃ Δ > 0, ∃ lamMin > 0,
        (∀ w : E k, lamMin * ‖w‖ ^ 2 ≤ ⟪w, SigmaM.toEuclideanLin w⟫) ∧
        (∀ z ∈ Metric.ball (0 : E k) η, c * ‖z‖ ^ 2 ≤ h z - h 0) ∧
        (∀ z ∈ V \ Metric.ball (0 : E k) η, Δ ≤ h z - h 0) ∧
        (∀ z ∈ Metric.ball (0 : E k) η, |laplaceSecondRemainder h z| ≤ C * ‖z‖ ^ 3) ∧
        (∀ z ∈ Metric.ball (0 : E k) η, |laplaceFirstRemainder lam z| ≤ C * ‖z‖) ∧
        (∀ l : Fin d, ∀ z ∈ Metric.ball (0 : E k) η,
          |laplaceFirstRemainder (fun z ↦ lam z * (ψ z l - x l)) z| ≤ C * ‖z‖) ∧
        (∀ j l : Fin d, ∀ z : E2 k, Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) < η →
          |laplaceSecondRemainder (barF2 ψ lam x j l) z| ≤
            C * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2)) := by
  intro h SigmaM lam
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
  have hh_cd3 : ContDiffOn ℝ 3 h V :=
    contDiffOn_const.mul ((((hψ_cd.sub contDiffOn_const).norm_sq ℝ).congr fun z _ ↦ by
      rw [norm_sub_rev]))
  have hh_at2 : ContDiffAt ℝ 2 h 0 := (hh_cd3.of_le (by norm_num)).contDiffAt (hV_open.mem_nhds h0V)
  have hmin_V : ∀ z ∈ V, ‖x - ψ 0‖ ≤ ‖x - ψ z‖ := fun z hz ↦
    hmin_M (ψ z) (hUM (hU_eq ▸ ⟨z, hz, rfl⟩))
  obtain ⟨hgrad_h, _⟩ := hessianMatrix_half_norm_sub_comp_zero hV_open h0V
    (hψ_cd.of_le (by norm_num)) hmin_V
  obtain ⟨lamMin, hlamMin, hlam_eig⟩ : ∃ lamMin > 0,
      ∀ w : E k, lamMin * ‖w‖ ^ 2 ≤ ⟪w, SigmaM.toEuclideanLin w⟫ := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨1, zero_lt_one, fun w ↦ by rw [Subsingleton.elim w 0]; simp⟩
    · exact ⟨minEigenvalue hk (isHermitian_hessianMatrix hh_at2),
        minEigenvalue_pos_of_posDef hk hSigma_pd,
        minEigenvalue_mul_norm_sq_le hk (isHermitian_hessianMatrix hh_at2)⟩
  obtain ⟨hnd_cd, -⟩ := contDiffOn_normDet_fderiv hV_open hψ_cd hψ_imm
  have hlam_cd : ContDiffOn ℝ 2 lam V := hnd_cd.mul hρψ_cd
  set K₀ : Set (E k) := Metric.closedBall 0 (r / 2)
  have hK₀_sub : K₀ ⊆ V := (Metric.closedBall_subset_ball (by linarith)).trans hball_sub
  have hh_d3_cont : ContinuousOn (fderiv ℝ (fderiv ℝ (fderiv ℝ h))) V :=
    (contDiffOn_fderiv_of_isOpen hV_open 0 (by norm_num)
      (contDiffOn_fderiv_of_isOpen hV_open 1 (by norm_num)
        (contDiffOn_fderiv_of_isOpen hV_open 2 (by norm_num) hh_cd3))).continuousOn
  obtain ⟨Ch3, hCh3_nn, hCh3⟩ := compact_bound_of_continuousOn (by positivity) hK₀_sub hh_d3_cont
  obtain ⟨Cf0, hCf0_nn, hCf0⟩ := compact_bound_of_continuousOn (by positivity) hK₀_sub
    (contDiffOn_fderiv_of_isOpen hV_open 0 (by norm_num) hlam_cd).continuousOn
  set η : ℝ := min (r / 2) (lamMin / (4 * max Ch3 1))
  have hη : 0 < η := lt_min (by positivity) (div_pos hlamMin (by positivity))
  have hηr2 : η ≤ r / 2 := min_le_left _ _
  have hηr : η ≤ r := hηr2.trans (by linarith)
  have hBη_sub : Metric.ball (0 : E k) η ⊆ K₀ := Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall hηr2)
  have hBηV : Metric.ball (0 : E k) η ⊆ V := hBη_sub.trans hK₀_sub
  choose Cf1_pt hCf1_nn hCf1_pt using fun l : Fin d ↦
    exists_bound_laplaceFirstRemainder_f1l hV_open hr hηr2 hK₀_sub hψ_cd hlam_cd x l
  choose Cf2_pt hCf2_nn hCf2_pt using fun p : Fin d × Fin d ↦
    exists_bound_laplaceSecondRemainder_barF2 hV_open hr hηr2 hK₀_sub hψ_cd hlam_cd x p.1 p.2
  set Cf1 : ℝ := ∑ l : Fin d, Cf1_pt l
  set Cf2 : ℝ := ∑ p : Fin d × Fin d, Cf2_pt p
  set C : ℝ := max 1 (max (Ch3 / 6) (max Cf0 (max Cf1 Cf2)))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hrem_h : ∀ z ∈ Metric.ball (0 : E k) η, |laplaceSecondRemainder h z| ≤ C * ‖z‖ ^ 3 :=
    fun z hz ↦ (abs_laplaceSecondRemainder_le (hh_cd3.mono hBηV)
      (fun y hy ↦ hCh3 y (hBη_sub hy)) hz).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  have hrem_f0 : ∀ z ∈ Metric.ball (0 : E k) η, |laplaceFirstRemainder lam z| ≤ C * ‖z‖ :=
    fun z hz ↦ (abs_laplaceFirstRemainder_le
      (((hlam_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableOn one_ne_zero).mono hBηV)
      (fun y hy ↦ hCf0 y (hBη_sub hy)) hz).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _))
  have hrem_f1 : ∀ l : Fin d, ∀ z ∈ Metric.ball (0 : E k) η,
      |laplaceFirstRemainder (fun z ↦ lam z * (ψ z l - x l)) z| ≤ C * ‖z‖ := fun l z hz ↦
    (hCf1_pt l z hz).trans (mul_le_mul_of_nonneg_right ((Finset.single_le_sum
      (fun m _ ↦ hCf1_nn m) (Finset.mem_univ l)).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))) (norm_nonneg _))
  have hrem_f2 : ∀ j l : Fin d, ∀ z : E2 k, Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) < η →
      |laplaceSecondRemainder (barF2 ψ lam x j l) z| ≤
        C * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2) := fun j l z hz_sq ↦
    (hCf2_pt (j, l) z hz_sq).trans (mul_le_mul_of_nonneg_right ((Finset.single_le_sum
      (fun q _ ↦ hCf2_nn q) (Finset.mem_univ (j, l))).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))) (by positivity))
  set c : ℝ := lamMin / 4
  have hc : 0 < c := by positivity
  have hquad : ∀ z ∈ Metric.ball (0 : E k) η, c * ‖z‖ ^ 2 ≤ h z - h 0 := fun z hz ↦ by
    have hz_lt : ‖z‖ < η := mem_ball_zero_iff.mp hz
    have hrem : |h z - h 0 - (1 / 2 : ℝ) * ⟪z, SigmaM.toEuclideanLin z⟫| ≤ (Ch3 / 6) * ‖z‖ ^ 3 := by
      have h1 := abs_laplaceSecondRemainder_le (hh_cd3.mono hBηV)
        (fun y hy ↦ hCh3 y (hBη_sub hy)) hz
      have hfd0 : fderiv ℝ h 0 = 0 := by
        change ∇ h 0 = 0 at hgrad_h; rw [gradient] at hgrad_h
        simpa using congrArg (InnerProductSpace.toDual ℝ (E k)) hgrad_h
      have hgrad0 : fderiv ℝ h 0 z = 0 := by rw [hfd0, zero_apply]
      have hhess0 : fderiv ℝ (fderiv ℝ h) 0 z z = ⟪z, SigmaM.toEuclideanLin z⟫ := by
        rw [← inner_hessianMatrix_toEuclideanLin]
      simpa [laplaceSecondRemainder_def, hgrad0, hhess0] using h1
    have hCh_η : (Ch3 / 6) * ‖z‖ ≤ c := by
      have hη2 : η ≤ lamMin / (4 * max Ch3 1) := min_le_right _ _
      calc (Ch3 / 6) * ‖z‖ ≤ (max Ch3 1) * η := mul_le_mul (by linarith [le_max_left Ch3 1])
            hz_lt.le (norm_nonneg _) (by positivity)
        _ ≤ (max Ch3 1) * (lamMin / (4 * max Ch3 1)) :=
            mul_le_mul_of_nonneg_left hη2 (by positivity)
        _ = c := by dsimp only [c]; field_simp [(by positivity : max Ch3 1 ≠ 0)]
    have h1 : (1 / 2 : ℝ) * (lamMin * ‖z‖ ^ 2) ≤ (1 / 2 : ℝ) * ⟪z, SigmaM.toEuclideanLin z⟫ :=
      mul_le_mul_of_nonneg_left (hlam_eig z) (by norm_num)
    have h2 : (Ch3 / 6) * ‖z‖ ^ 3 ≤ c * ‖z‖ ^ 2 := by
      calc (Ch3 / 6) * ‖z‖ ^ 3 = ((Ch3 / 6) * ‖z‖) * ‖z‖ ^ 2 := by ring
        _ ≤ c * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hCh_η (sq_nonneg _)
    have hreml := (abs_le.mp hrem).1
    dsimp only [c] at h2 ⊢
    linarith
  obtain ⟨Δ, hΔ, hsep⟩ := hsep_V η hη ((Metric.ball_subset_ball hηr).trans hball_sub)
  exact ⟨r, hr, hball_sub, η, hη, hηr, C, hC, c, hc, Δ, hΔ, lamMin, hlamMin,
    hlam_eig, hquad, hsep, hrem_h, hrem_f0, hrem_f1, hrem_f2⟩

/-! ### 2. Existential Form of Appendix E.2 Theorem 17 -/

/-- Existential form of Appendix E.2 Theorem 17 (`thm:projectionScoreJacobian`) for all
intrinsic dimensions `0 ≤ k ≤ d`, establishing the $O(\sigma\lvert\log\sigma\rvert^3)$ error rate
for both the posterior mean $\mathbb{E}\nu_{x,\sigma}$ and scaled posterior covariance
$\sigma^{-2}\mathrm{Cov}(\nu_{x,\sigma})$ under the repaired within-chart separation hypothesis
and finite second moment. -/
theorem localScoreProjectionJacobian {d k : ℕ}
    {M U : Set (EuclideanSpace ℝ (Fin d))} (hUM : U ⊆ M) (hM_meas : MeasurableSet M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ_supp : μ Mᶜ = 0)
    {V : Set (EuclideanSpace ℝ (Fin k))} (hV_open : IsOpen V)
    (h0V : (0 : EuclideanSpace ℝ (Fin k)) ∈ V)
    {ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    (hψ_cd : ContDiffOn ℝ 3 ψ V) (hψ_inj : InjOn ψ V)
    (hψ_imm : ∀ z ∈ V, Injective (fderiv ℝ ψ z)) (hU_eq : U = ψ '' V)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ_U : μ.restrict U = (manifoldVolume k U).withDensity (fun y ↦ ENNReal.ofReal (ρ y)))
    (hρ_nn : ∀ y ∈ U, 0 ≤ ρ y) (hρ_cont : ContinuousOn ρ U)
    (hρψ_cd : ContDiffOn ℝ 2 (ρ ∘ ψ) V) (hρp_pos : 0 < ρ (ψ 0))
    {x : EuclideanSpace ℝ (Fin d)} (hμ_sq : Integrable (fun y ↦ ‖y - x‖ ^ 2) μ)
    (hmin_M : ∀ y ∈ M, ‖x - ψ 0‖ ≤ ‖x - y‖)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ : ∀ y ∈ M \ U, δ ≤ ‖x - y‖ ^ 2 - ‖x - ψ 0‖ ^ 2)
    (hSigma_pd : (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).PosDef)
    (hsep_V : ∀ η' > 0, Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η' ⊆ V →
      ∃ Δ' > 0, ∀ z ∈ V \ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η',
        Δ' ≤ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2) :
    (fun σ ↦ ‖posteriorMean μ σ x - ψ 0‖) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ * |Real.log σ| ^ 3) ∧
    (fun σ ↦ ‖(1 / σ ^ 2) • posteriorCov μ σ x - localTangentApproxProj ψ x‖)
      =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ * |Real.log σ| ^ 3) := by
  let h : E k → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
  let SigmaM := hessianMatrix h 0
  let lam := localPullbackDensity ψ ρ
  obtain ⟨r, hr, hball_sub, η, hη, hηr, C, hC, c, hc, Δ, hΔ, lamMin, hlamMin,
      hlam_eig, hquad, hsep, hrem_h, hrem_f0, hrem_f1, hrem_f2⟩ :=
    local_chart_constants hUM hV_open h0V hψ_cd hψ_imm hU_eq hρψ_cd hmin_M hSigma_pd hsep_V
  obtain ⟨σBar, hσBar, _, hbounds⟩ := localScoreProjectionJacobian_explicit hUM hM_meas hμ_supp
    hV_open hr hball_sub hψ_cd hψ_inj hψ_imm hU_eq hμ_U hρ_nn hρ_cont hρψ_cd hρp_pos hμ_sq
    hmin_M hδ_pos hδ hη hηr hC hc hΔ hlamMin hlam_eig hquad hsep hrem_h hrem_f0 hrem_f1 hrem_f2
  set lam0 : ℝ := lam 0
  have hlam0_pos : 0 < lam0 := by
    obtain ⟨_, hnd_pos⟩ := contDiffOn_normDet_fderiv hV_open hψ_cd hψ_imm
    exact mul_pos (hnd_pos 0 h0V) hρp_pos
  let f : ℝ → ℝ := fun σ ↦ σ * |Real.log σ| ^ 3
  have hE10_O : (fun σ ↦ laplaceFirstOrderError k SigmaM.det r c Δ C lamMin lam0
      (∫ z in V, ‖lam z‖) σ) =O[𝓝[>] (0 : ℝ)] f :=
    laplaceFirstOrderError_isBigO k SigmaM.det r c Δ C lamMin lam0 (∫ z in V, ‖lam z‖)
      hr hc hΔ hlamMin
  have hE11_O : (fun σ ↦
      if h0 : (Finset.univ : Finset (Fin d)).Nonempty then
        Finset.univ.sup' h0 fun l ↦
          laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam0 * (ψ 0 l - x l))
            (∫ z in V, ‖lam z * (ψ z l - x l)‖) σ
      else 0) =O[𝓝[>] (0 : ℝ)] f := by
    by_cases h0 : (Finset.univ : Finset (Fin d)).Nonempty
    · simp only [h0, ↓reduceDIte]
      have hsum : (fun σ ↦ ∑ l : Fin d, ‖laplaceFirstOrderError k SigmaM.det r c Δ C lamMin
          (lam0 * (ψ 0 l - x l)) (∫ z in V, ‖lam z * (ψ z l - x l)‖) σ‖) =O[𝓝[>] (0 : ℝ)] f :=
        (IsBigO.sum (s := (Finset.univ : Finset (Fin d))) fun l _ ↦
          (laplaceFirstOrderError_isBigO k SigmaM.det r c Δ C lamMin
            (lam0 * (ψ 0 l - x l)) (∫ z in V, ‖lam z * (ψ z l - x l)‖)
            hr hc hΔ hlamMin).norm_left).congr'
          (Eventually.of_forall fun σ ↦ by simp only [Finset.sum_apply]) EventuallyEq.rfl
      refine (IsBigO.of_bound 1 (Eventually.of_forall fun σ ↦ ?_)).trans hsum
      obtain ⟨l₀, -, hl₀⟩ := Finset.exists_mem_eq_sup' h0 fun l ↦
        laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam0 * (ψ 0 l - x l))
          (∫ z in V, ‖lam z * (ψ z l - x l)‖) σ
      rw [Real.norm_eq_abs, hl₀, ← Real.norm_eq_abs, one_mul,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      exact Finset.single_le_sum (f := fun l : Fin d ↦ ‖laplaceFirstOrderError k SigmaM.det r c Δ C
        lamMin (lam0 * (ψ 0 l - x l)) (∫ z in V, ‖lam z * (ψ z l - x l)‖) σ‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l₀)
    · simp only [h0, ↓reduceDIte]; exact isBigO_zero f (𝓝[>] 0)
  have hUps_O : (fun σ ↦ localUpsilon σ SigmaM δ) =O[𝓝[>] (0 : ℝ)] f :=
    localUpsilon_isBigO SigmaM hδ_pos
  have hE22_div_O : (fun σ ↦
      (if h0 : (Finset.univ : Finset (Fin d × Fin d)).Nonempty then
        Finset.univ.sup' h0 fun p ↦
          laplaceSecondOrderError k SigmaM.det r c Δ C lamMin
            (whitenedProdHessianNorm (barF2 ψ lam x p.1 p.2) h)
            (∫ z in V ×ˢ V, ‖barF2 ψ lam x p.1 p.2 z‖) σ
      else 0) / σ ^ 2) =O[𝓝[>] (0 : ℝ)] f := by
    by_cases h0 : (Finset.univ : Finset (Fin d × Fin d)).Nonempty
    · simp only [h0, ↓reduceDIte]
      have hsum : (fun σ ↦ ∑ p : Fin d × Fin d, ‖laplaceSecondOrderError k SigmaM.det r c Δ C lamMin
          (whitenedProdHessianNorm (barF2 ψ lam x p.1 p.2) h)
          (∫ z in V ×ˢ V, ‖barF2 ψ lam x p.1 p.2 z‖) σ / σ ^ 2‖) =O[𝓝[>] (0 : ℝ)] f :=
        (IsBigO.sum (s := (Finset.univ : Finset (Fin d × Fin d))) fun p _ ↦
          (laplaceSecondOrderError_div_sq_isBigO k SigmaM.det r c Δ C lamMin
            (whitenedProdHessianNorm (barF2 ψ lam x p.1 p.2) h)
            (∫ z in V ×ˢ V, ‖barF2 ψ lam x p.1 p.2 z‖) hr hc hΔ hlamMin).norm_left).congr'
          (Eventually.of_forall fun σ ↦ by simp only [Finset.sum_apply]) EventuallyEq.rfl
      refine (IsBigO.of_bound 1 (Eventually.of_forall fun σ ↦ ?_)).trans hsum
      obtain ⟨p₀, -, hp₀⟩ := Finset.exists_mem_eq_sup' h0 fun p ↦
        laplaceSecondOrderError k SigmaM.det r c Δ C lamMin
          (whitenedProdHessianNorm (barF2 ψ lam x p.1 p.2) h)
          (∫ z in V ×ˢ V, ‖barF2 ψ lam x p.1 p.2 z‖) σ
      rw [Real.norm_eq_abs, hp₀, ← Real.norm_eq_abs, one_mul,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      exact Finset.single_le_sum (f := fun p : Fin d × Fin d ↦ ‖laplaceSecondOrderError k SigmaM.det
        r c Δ C lamMin (whitenedProdHessianNorm (barF2 ψ lam x p.1 p.2) h)
        (∫ z in V ×ˢ V, ‖barF2 ψ lam x p.1 p.2 z‖) σ / σ ^ 2‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ p₀)
    · simp only [h0, ↓reduceDIte, zero_div]; exact isBigO_zero f (𝓝[>] 0)
  have hCross_O : (fun σ ↦
      4 * (SigmaM.det / gaussianNormConst k σ ^ 2 * Real.exp (-δ / (2 * σ ^ 2)) *
        (centeredMoment μ x 2 + centeredMoment μ x 1 ^ 2)) / (lam0 ^ 2 * σ ^ 2))
      =O[𝓝[>] (0 : ℝ)] f := by
    let constC : ℝ := 4 * SigmaM.det * ((2 * Real.pi) ^ (k : ℝ))⁻¹ *
      (centeredMoment μ x 2 + centeredMoment μ x 1 ^ 2) / lam0 ^ 2
    refine ((inv_pow_mul_exp_neg_div_isBigO (2 * k + 2) hδ_pos).const_mul_left constC).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ_pos : 0 < σ := mem_Ioi.mp hσ
    rw [gaussianNormConst_eq_pow_mul k hσ_pos, mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ _),
      ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      show ((k : ℝ) / 2) * 2 = (k : ℝ) by ring,
      ← pow_mul, show k * 2 = 2 * k by ring, pow_add]
    have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ (k : ℝ) := Real.rpow_pos_of_pos (by positivity) k
    dsimp only [constC]; field_simp [hlam0_pos.ne', hσ_pos.ne', hpi_pos.ne']
  have hrhs1_O : (fun σ ↦ 2 * (laplaceFirstOrderError k SigmaM.det r c Δ C lamMin lam0
        (∫ z in V, ‖lam z‖) σ * ‖ψ 0 - x‖ +
      Real.sqrt d * (if h0 : (Finset.univ : Finset (Fin d)).Nonempty then
        Finset.univ.sup' h0 fun l ↦
          laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam0 * (ψ 0 l - x l))
            (∫ z in V, ‖lam z * (ψ z l - x l)‖) σ else 0) +
      (‖ψ 0 - x‖ + centeredMoment μ x 1) * localUpsilon σ SigmaM δ) / lam0)
      =O[𝓝[>] (0 : ℝ)] f :=
    ((((hE10_O.const_mul_left ‖ψ 0 - x‖).add (hE11_O.const_mul_left (Real.sqrt d))).add
      (hUps_O.const_mul_left (‖ψ 0 - x‖ + centeredMoment μ x 1))).const_mul_left
        (2 / lam0)).congr'
      (Eventually.of_forall fun σ ↦ by ring) EventuallyEq.rfl
  have hrhs2_O : (fun σ ↦ 4 * (d : ℝ) * ((if h0 : (Finset.univ : Finset (Fin d × Fin d)).Nonempty
        then Finset.univ.sup' h0 fun p ↦
          laplaceSecondOrderError k SigmaM.det r c Δ C lamMin
            (whitenedProdHessianNorm (barF2 ψ lam x p.1 p.2) h)
            (∫ z in V ×ˢ V, ‖barF2 ψ lam x p.1 p.2 z‖) σ else 0) / σ ^ 2) / lam0 ^ 2 +
      4 * (SigmaM.det / gaussianNormConst k σ ^ 2 * Real.exp (-δ / (2 * σ ^ 2)) *
        (centeredMoment μ x 2 + centeredMoment μ x 1 ^ 2)) / (lam0 ^ 2 * σ ^ 2) +
      12 * ((laplaceFirstOrderError k SigmaM.det r c Δ C lamMin lam0
        (∫ z in V, ‖lam z‖) σ + localUpsilon σ SigmaM δ) / lam0) *
        ‖localTangentApproxProj ψ x‖) =O[𝓝[>] (0 : ℝ)] f :=
    (((hE22_div_O.const_mul_left (4 * (d : ℝ) / lam0 ^ 2)).add hCross_O).add
      ((hE10_O.add hUps_O).const_mul_left (12 * ‖localTangentApproxProj ψ x‖ / lam0))).congr'
      (Eventually.of_forall fun σ ↦ by ring) EventuallyEq.rfl
  refine ⟨?_, ?_⟩
  · refine (IsBigO.of_bound 1 ?_).trans hrhs1_O
    filter_upwards [Ioo_mem_nhdsGT hσBar] with σ hσ
    rw [one_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    exact (hbounds σ hσ).1.trans (le_abs_self _)
  · refine (IsBigO.of_bound 1 ?_).trans hrhs2_O
    filter_upwards [Ioo_mem_nhdsGT hσBar] with σ hσ
    rw [one_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    exact (hbounds σ hσ).2.trans (le_abs_self _)

/-! ### 3. Shared Curve, Hessian, and Volume Helpers for Concrete Witnesses -/

private lemma tendsto_mul_abs_log_cube_zero :
    Tendsto (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ σ ∈ Ioo (0 : ℝ) 1, σ * |Real.log σ| ^ 3 ≤ 64 * σ ^ ((1 : ℝ) / 4) := by
    intro σ hσ
    have ht_pos : 0 < σ ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hσ.1 _
    have ht_le : σ ^ ((1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one hσ.1.le hσ.2.le (by norm_num)
    have hlt := Real.abs_log_mul_self_lt (σ ^ ((1 : ℝ) / 4)) ht_pos ht_le
    rw [Real.log_rpow hσ.1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      abs_of_pos ht_pos] at hlt
    have hq : σ ^ ((1 : ℝ) / 4) * |Real.log σ| ≤ 4 := by linarith
    have hcub : (σ ^ ((1 : ℝ) / 4) * |Real.log σ|) ^ 3 ≤ 4 ^ 3 :=
      pow_le_pow_left₀ (by positivity) hq 3
    have hrpow_mul : (σ ^ ((1 : ℝ) / 4)) ^ 3 * σ ^ ((1 : ℝ) / 4) = σ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.1.le, ← Real.rpow_add hσ.1]
      norm_num
    calc σ * |Real.log σ| ^ 3
        = σ ^ ((1 : ℝ) / 4) * (σ ^ ((1 : ℝ) / 4) * |Real.log σ|) ^ 3 := by
          rw [mul_pow, ← mul_assoc, mul_comm (σ ^ ((1 : ℝ) / 4)), hrpow_mul]
      _ ≤ σ ^ ((1 : ℝ) / 4) * 4 ^ 3 := mul_le_mul_of_nonneg_left hcub ht_pos.le
      _ = 64 * σ ^ ((1 : ℝ) / 4) := by ring
  have h64 : Tendsto (fun σ : ℝ ↦ 64 * σ ^ ((1 : ℝ) / 4)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun σ : ℝ ↦ 64 * σ ^ ((1 : ℝ) / 4)) 0 := continuousAt_const.mul
      (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inr (by norm_num)))
    simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0)] using
      h0.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h64
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun σ hσ ↦
      mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3))
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) hbound)

private lemma singleton_null_hausdorff_one (q : E 2) :
    (μHE[1] : Measure (E 2)) {q} = 0 := by
  have h0 : (μHE[0] : Measure (E 2)) {q} = 1 := by
    rw [Measure.euclideanHausdorffMeasure_zero]; simp
  exact (Measure.euclideanHausdorffMeasure_zero_or_top (by decide : 0 < 1) {q}).resolve_right
    (by rw [h0]; exact ENNReal.one_ne_top)

private lemma injective_proj0_finOne : Injective (EuclideanSpace.proj (0 : Fin 1) : E 1 → ℝ) := by
  intro u v huv; ext i; fin_cases i; exact huv

private lemma norm_finOne (z : E 1) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private lemma normDet_and_inj_of_hasDerivAt {f : ℝ → E 2} {θ : ℝ} {v : E 2}
    (hf : HasDerivAt f v θ) (hv : v ≠ 0) :
    (fderiv ℝ f θ).normDet = ‖v‖ ∧ Injective (fderiv ℝ f θ) := by
  set L : ℝ →L[ℝ] E 2 := fderiv ℝ f θ
  have hL_apply : ∀ t : ℝ, L t = t • v := fun t ↦ by
    rw [show L = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v from hf.hasFDerivAt.fderiv]
    simp
  have hgram : L.adjoint.comp L = (‖v‖ ^ 2) • ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext fun t ↦ ext_inner_left ℝ fun s ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      smul_apply, ContinuousLinearMap.id_apply, hL_apply s, hL_apply t,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul]; ring
  have hdet : (L.adjoint.comp L).det = ‖v‖ ^ 2 := by
    rw [hgram]
    change (((‖v‖ ^ 2) • LinearMap.id (R := ℝ) (M := ℝ))).det = ‖v‖ ^ 2
    rw [LinearMap.det_smul, Module.finrank_self ℝ, pow_one, LinearMap.det_id, mul_one]
  have hsq : L.normDet ^ 2 = ‖v‖ ^ 2 := by
    simpa [hdet] using ContinuousLinearMap.normDet_sq L
  refine ⟨by nlinarith [LinearMap.normDet_nonneg L.toLinearMap, norm_nonneg v], fun s t hst ↦ ?_⟩
  have h0 : ‖(s - t) • v‖ = 0 := by
    rw [sub_smul, ← hL_apply s, ← hL_apply t, hst, sub_self, norm_zero]
  rw [norm_smul, mul_eq_zero] at h0
  rcases h0 with hst0 | hv0
  · exact sub_eq_zero.mp (norm_eq_zero.mp hst0)
  · exact absurd (norm_eq_zero.mp hv0) hv

private lemma posDef_finOne {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : 0 < A 0 0) : A.PosDef := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · exact Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp
  · have hv0 : v 0 ≠ 0 := by
      intro h0; apply hv; exact Finsupp.ext fun i ↦ by fin_cases i; exact h0
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_unique]
    simp only [Fin.default_eq_zero, star_trivial]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_unique]
    simp only [Fin.default_eq_zero]
    have hsq : 0 < v 0 * A 0 0 * v 0 := by
      have : v 0 * A 0 0 * v 0 = A 0 0 * (v 0) ^ 2 := by ring
      rw [this]; exact mul_pos hA (sq_pos_of_ne_zero hv0)
    exact hsq

private lemma hessianMatrix_comp_proj0 {φ φ' : ℝ → ℝ} {φ'' : ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' φ'' 0) :
    hessianMatrix (fun z : E 1 ↦ φ (z 0)) 0 = !![φ''] := by
  let proj0 : E 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfd : fderiv ℝ (fun z : E 1 ↦ φ (z 0)) = fun z : E 1 ↦ φ' (z 0) • proj0 := by
    ext1 z
    exact ((hφ (z 0)).comp_hasFDerivAt z proj0.hasFDerivAt).fderiv
  have hfd2 : HasFDerivAt (fun z : E 1 ↦ φ' (z 0) • proj0)
      ((φ'' • proj0).smulRight proj0) 0 := by
    have h0 : HasFDerivAt (fun z : E 1 ↦ φ' (z 0)) (φ'' • proj0) 0 :=
      (hφ'.comp_hasFDerivAt (0 : E 1) proj0.hasFDerivAt).congr_fderiv
        (by ext v; simp [proj0])
    exact h0.smul_const proj0
  ext i j; fin_cases i; fin_cases j
  rw [hessianMatrix_def, Matrix.of_apply, hfd, hfd2.fderiv]
  simp [proj0, EuclideanSpace.single]

/-! ### 4. Ellipse Counterexample Refuting Appendix E.2 Theorem 17 without `hsep_V` -/

private def ellipseSet : Set (E 2) :=
  {y | (y 0) ^ 2 / 4 + (y 1) ^ 2 = 1}

private def ellipseCurve (θ : ℝ) : E 2 :=
  (2 * Real.sin θ) • EuclideanSpace.single 0 1 + (Real.cos θ) • EuclideanSpace.single 1 1

private lemma ellipseCurve_apply0 (θ : ℝ) : ellipseCurve θ 0 = 2 * Real.sin θ := by
  simp [ellipseCurve, EuclideanSpace.single]

private lemma ellipseCurve_apply1 (θ : ℝ) : ellipseCurve θ 1 = Real.cos θ := by
  simp [ellipseCurve, EuclideanSpace.single]

private lemma ellipseCurve_mem (θ : ℝ) : ellipseCurve θ ∈ ellipseSet := by
  change (ellipseCurve θ 0) ^ 2 / 4 + (ellipseCurve θ 1) ^ 2 = 1
  rw [ellipseCurve_apply0, ellipseCurve_apply1]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma hasDerivAt_ellipseCurve (θ : ℝ) :
    HasDerivAt ellipseCurve
      ((2 * Real.cos θ) • EuclideanSpace.single 0 (1 : ℝ) +
        (-Real.sin θ) • EuclideanSpace.single 1 (1 : ℝ)) θ :=
  (((Real.hasDerivAt_sin θ).const_mul 2).smul_const _).add
    ((Real.hasDerivAt_cos θ).smul_const _)

private lemma ellipseCurve_normDet_and_inj (θ : ℝ) :
    (fderiv ℝ ellipseCurve θ).normDet = Real.sqrt (4 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ∧
      Injective (fderiv ℝ ellipseCurve θ) := by
  let v : E 2 := (2 * Real.cos θ) • EuclideanSpace.single 0 (1 : ℝ) +
    (-Real.sin θ) • EuclideanSpace.single 1 (1 : ℝ)
  have hv_norm : ‖v‖ = Real.sqrt (4 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply, Fin.isValue, ↓reduceIte, mul_one, one_ne_zero, mul_zero,
      add_zero, zero_ne_one, zero_add, Real.norm_eq_abs, sq_abs]
    congr 1; ring
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : 4 * Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0 := by
      have hn : ‖v‖ = 0 := by rw [h0, norm_zero]
      rw [hv_norm, Real.sqrt_eq_zero (by positivity)] at hn
      exact hn
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
  have h := normDet_and_inj_of_hasDerivAt (hasDerivAt_ellipseCurve θ) hv_ne
  change (fderiv ℝ ellipseCurve θ).normDet = ‖v‖ ∧ Injective (fderiv ℝ ellipseCurve θ) at h
  rwa [hv_norm] at h

private lemma ellipseCurve_injOn : InjOn ellipseCurve (Ioo (-3 * Real.pi / 2) (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hsin : Real.sin θ₁ = Real.sin θ₂ := by
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    simpa [ellipseCurve_apply0] using h0
  have hcos : Real.cos θ₁ = Real.cos θ₂ := by
    have h1 := congrFun (congrArg WithLp.ofLp heq) 1
    simpa [ellipseCurve_apply1] using h1
  have h1 := Complex.arg_cos_add_sin_mul_I (θ := θ₁ + Real.pi / 2)
    ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
  have h2 := Complex.arg_cos_add_sin_mul_I (θ := θ₂ + Real.pi / 2)
    ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h1 h2
  have harg_eq : (↑(-Real.sin θ₁) + ↑(Real.cos θ₁) * Complex.I : ℂ).arg =
      (↑(-Real.sin θ₂) + ↑(Real.cos θ₂) * Complex.I : ℂ).arg := by
    rw [hsin, hcos]
  linarith [h1, h2, harg_eq]

private lemma ellipseCurve_image :
    ellipseCurve '' Ioo (-3 * Real.pi / 2) (Real.pi / 2) =
      ellipseSet \ {2 • EuclideanSpace.single 0 (1 : ℝ)} := by
  ext y; constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨ellipseCurve_mem θ, fun heq ↦ ?_⟩
    have hsin : Real.sin θ = 1 := by
      have h0 := congrFun (congrArg WithLp.ofLp heq) 0
      rw [ellipseCurve_apply0, two_smul, PiLp.add_apply, EuclideanSpace.single,
        PiLp.single_apply] at h0
      simp only [Fin.isValue, ↓reduceIte] at h0
      linarith
    have hcos : Real.cos θ = 0 := by
      have h1 := congrFun (congrArg WithLp.ofLp heq) 1
      simpa [ellipseCurve_apply1, EuclideanSpace.single] using h1
    have harg := Complex.arg_cos_add_sin_mul_I (θ := θ + Real.pi / 2)
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, hsin, hcos] at harg
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.arg_neg_one] at harg
    linarith [hθ.2]
  · rintro ⟨hyM, hyne⟩
    change (y 0) ^ 2 / 4 + (y 1) ^ 2 = 1 at hyM
    let z : ℂ := ⟨-y 0 / 2, y 1⟩
    have hzn : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      rw [show z.re * z.re + z.im * z.im = 1 by dsimp [z]; linarith, Real.sqrt_one]
    have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hzn; norm_num at hzn
    set φ : ℝ := z.arg
    have hφ_ne_pi : φ ≠ Real.pi := by
      intro hpi
      obtain ⟨hzre_lt, hzim⟩ := Complex.arg_eq_pi_iff.mp hpi
      change -y 0 / 2 < 0 at hzre_lt; change y 1 = 0 at hzim
      rw [hzim, zero_pow two_ne_zero, add_zero] at hyM
      have hy0 : y 0 = 2 := by nlinarith
      apply hyne; ext i; fin_cases i <;> simp [hy0, hzim, EuclideanSpace.single]
    refine ⟨φ - Real.pi / 2,
      ⟨by linarith [Complex.neg_pi_lt_arg z],
       by linarith [lt_of_le_of_ne (Complex.arg_le_pi z) hφ_ne_pi]⟩, ?_⟩
    ext i; fin_cases i
    · change ellipseCurve (φ - Real.pi / 2) 0 = y 0
      rw [ellipseCurve_apply0, Real.sin_sub_pi_div_two]
      have hcos : Real.cos φ = -y 0 / 2 := by
        simpa [φ, z, hzn] using Complex.cos_arg hz0
      linarith
    · change ellipseCurve (φ - Real.pi / 2) 1 = y 1
      rw [ellipseCurve_apply1, Real.cos_sub_pi_div_two]
      simpa [φ, z, hzn] using Complex.sin_arg z

private lemma ellipseSet_compact_and_volume :
    IsCompact ellipseSet ∧ MeasurableSet ellipseSet ∧
      0 < manifoldVolume 1 ellipseSet Set.univ ∧
      manifoldVolume 1 ellipseSet Set.univ < ⊤ := by
  have hclosed : IsClosed ellipseSet :=
    isClosed_singleton.preimage (by
      exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.pow 2).div_const 4).add
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.pow 2))
  have hsub_ball : ellipseSet ⊆ Metric.closedBall (0 : E 2) 2 := fun y hy ↦ by
    change (y 0) ^ 2 / 4 + (y 1) ^ 2 = 1 at hy
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rw [Real.sqrt_le_left (by norm_num)]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  have hcomp : IsCompact ellipseSet := (isCompact_closedBall (0 : E 2) 2).of_isClosed_subset
    hclosed hsub_ball
  let U : Set (E 2) := ellipseSet \ {2 • EuclideanSpace.single 0 (1 : ℝ)}
  have hrestrict_eq : (μHE[1] : Measure (E 2)).restrict ellipseSet =
      (μHE[1] : Measure (E 2)).restrict U :=
    (Measure.restrict_congr_set (ae_eq_set.mpr ⟨by simp [U], measure_mono_null (fun y hy ↦ by
      simp only [U, Set.mem_sdiff, mem_singleton_iff, not_and, not_not] at hy
      exact hy.2 hy.1) (singleton_null_hausdorff_one _)⟩)).symm
  have hvol_eq : manifoldVolume 1 ellipseSet Set.univ =
      ∫⁻ θ in Ioo (-3 * Real.pi / 2) (Real.pi / 2),
        ENNReal.ofReal (fderiv ℝ ellipseCurve θ).normDet ∂volume := by
    rw [manifoldVolume_def, Measure.restrict_apply_univ,
      ← Measure.restrict_apply_univ (μ := (μHE[1] : Measure (E 2))) (s := ellipseSet),
      hrestrict_eq, Measure.restrict_apply_univ]
    dsimp only [U]
    rw [← ellipseCurve_image]
    have h1 := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul measurableSet_Ioo
      (fun θ _ ↦ (hasDerivAt_ellipseCurve θ).differentiableAt)
      (fun θ _ ↦ (ellipseCurve_normDet_and_inj θ).2) ellipseCurve_injOn (fun _ ↦ 1)
    rw [Module.finrank_self ℝ] at h1
    simpa only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] using h1
  have hnd_bounds : ∀ θ : ℝ, 1 ≤ (fderiv ℝ ellipseCurve θ).normDet ∧
      (fderiv ℝ ellipseCurve θ).normDet ≤ 2 := fun θ ↦ by
    rw [(ellipseCurve_normDet_and_inj θ).1]
    constructor
    · refine Real.le_sqrt_of_sq_le ?_
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    · refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
  have hlow : 0 < manifoldVolume 1 ellipseSet Set.univ := by
    rw [hvol_eq]
    have hle : ∫⁻ _θ in Ioo (-3 * Real.pi / 2) (Real.pi / 2), (1 : ℝ≥0∞) ∂volume ≤
        ∫⁻ θ in Ioo (-3 * Real.pi / 2) (Real.pi / 2),
          ENNReal.ofReal (fderiv ℝ ellipseCurve θ).normDet ∂volume :=
      setLIntegral_mono' measurableSet_Ioo fun θ _ ↦ by
        simpa using ENNReal.ofReal_le_ofReal (hnd_bounds θ).1
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo] at hle
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.pi / 2 - -3 * Real.pi / 2) :=
      ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])
    exact lt_of_lt_of_le (by simpa using hpos) hle
  have htop : manifoldVolume 1 ellipseSet Set.univ < ⊤ := by
    rw [hvol_eq]
    have hle : ∫⁻ θ in Ioo (-3 * Real.pi / 2) (Real.pi / 2),
          ENNReal.ofReal (fderiv ℝ ellipseCurve θ).normDet ∂volume ≤
        ∫⁻ _θ in Ioo (-3 * Real.pi / 2) (Real.pi / 2), (2 : ℝ≥0∞) ∂volume :=
      setLIntegral_mono' measurableSet_Ioo fun θ _ ↦ by
        simpa using ENNReal.ofReal_le_ofReal (hnd_bounds θ).2
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo] at hle
    have hlt : (2 : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 2 - -3 * Real.pi / 2) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hle hlt
  exact ⟨hcomp, hclosed.measurableSet, hlow, htop⟩

/-- Counterexample refuting Appendix E.2 Theorem 17 (`thm:projectionScoreJacobian`,
`iclr2026_conference_camera.tex:1663-1694`) without the within-chart separation hypothesis
`hsep_V`: on the ellipse $\mathcal{M} = \{y \in \mathbb{R}^2 : y_0^2 / 4 + y_1^2 = 1\}$ with
normalized Hausdorff probability measure $\mu$, open chart $\mathcal{V} = (-\frac{3\pi}{2},
\frac{\pi}{2})$, $\psi(z) = (2\sin z_0, \cos z_0)$, $\mathcal{U} = \psi(\mathcal{V}) =
\mathcal{M} \setminus \{(2, 0)\}$, $x = 0$, and $\delta = 3$, every hypothesis of
`localScoreProjectionJacobian` except `hsep_V` holds (with $\Sigma = \mathrm{diag}(3) > 0$), yet
by symmetry $(\mathbb{E}\nu_{0,\sigma})_1 = 0$ while $\psi(0)_1 = 1$, so
$\|\mathbb{E}\nu_{0,\sigma} - \psi(0)\| \ge 1$ for all $\sigma > 0$. -/
theorem erratum_localScoreProjection_hsep_V :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let M : Set (EuclideanSpace ℝ (Fin 2)) := {y | (y 0) ^ 2 / 4 + (y 1) ^ 2 = 1}
    let V : Set (EuclideanSpace ℝ (Fin 1)) :=
      {z | z 0 ∈ Set.Ioo (-3 * Real.pi / 2) (Real.pi / 2)}
    let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ (2 * Real.sin (z 0)) • e₀ + (Real.cos (z 0)) • e₁
    let U : Set (EuclideanSpace ℝ (Fin 2)) := ψ '' V
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let δ : ℝ := 3
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ENNReal.ofReal ((manifoldVolume 1 M Set.univ).toReal)⁻¹ • manifoldVolume 1 M
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ ((manifoldVolume 1 M Set.univ).toReal)⁻¹
    U ⊆ M ∧
    IsCompact M ∧
    MeasurableSet M ∧
    IsProbabilityMeasure μ ∧
    μ Mᶜ = 0 ∧
    IsOpen V ∧
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ V ∧
    ContDiffOn ℝ 3 ψ V ∧
    InjOn ψ V ∧
    (∀ z ∈ V, Injective (fderiv ℝ ψ z)) ∧
    U = ψ '' V ∧
    U = M \ {2 • e₀} ∧
    μ.restrict U = (manifoldVolume 1 U).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) ∧
    (∀ y ∈ U, 0 ≤ ρ y) ∧
    ContinuousOn ρ U ∧
    ContDiffOn ℝ 2 (ρ ∘ ψ) V ∧
    0 < ρ (ψ 0) ∧
    Integrable (fun y ↦ ‖y - x‖ ^ 2) μ ∧
    (∀ y ∈ M, ‖x - ψ 0‖ ≤ ‖x - y‖) ∧
    0 < δ ∧
    (∀ y ∈ M \ U, δ ≤ ‖x - y‖ ^ 2 - ‖x - ψ 0‖ ^ 2) ∧
    hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0 = !![(3 : ℝ)] ∧
    (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).PosDef ∧
    (∀ σ > 0, (1 : ℝ) ≤ ‖posteriorMean μ σ x - ψ 0‖) ∧
    ¬ ((fun σ ↦ ‖posteriorMean μ σ x - ψ 0‖) =O[𝓝[>] (0 : ℝ)]
        (fun σ ↦ σ * |Real.log σ| ^ 3)) := by
  intro e₀ e₁ M V ψ U x δ μ ρ
  obtain ⟨hM_comp, hM_meas, hL_pos, hL_top⟩ := ellipseSet_compact_and_volume
  change IsCompact M at hM_comp
  change MeasurableSet M at hM_meas
  set L : ℝ≥0∞ := manifoldVolume 1 M Set.univ
  have hL_real_pos : 0 < L.toReal := ENNReal.toReal_pos hL_pos.ne' hL_top.ne
  have hL_ofReal : ENNReal.ofReal L.toReal = L := ENNReal.ofReal_toReal hL_top.ne
  have hc_pos : 0 < (L.toReal)⁻¹ := inv_pos.mpr hL_real_pos
  have hV_eq_pre : V = (EuclideanSpace.proj (0 : Fin 1) : E 1 → ℝ) ⁻¹'
      Ioo (-3 * Real.pi / 2) (Real.pi / 2) := rfl
  have hV_open : IsOpen V := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have h0V : (0 : E 1) ∈ V := by
    change (0 : ℝ) ∈ Ioo (-3 * Real.pi / 2) (Real.pi / 2)
    constructor <;> linarith [Real.pi_pos]
  have hψ_eq_curve : ∀ z : E 1, ψ z = ellipseCurve (z 0) := fun _ ↦ rfl
  have hU_eq_img : U = ellipseCurve '' Ioo (-3 * Real.pi / 2) (Real.pi / 2) := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z 0, hz, rfl⟩
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨θ • EuclideanSpace.single 0 (1 : ℝ), ?_, ?_⟩
      · change (θ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 ∈
          Ioo (-3 * Real.pi / 2) (Real.pi / 2)
        simpa [EuclideanSpace.single] using hθ
      · simp [hψ_eq_curve, EuclideanSpace.single]
  have hU_diff : U = M \ {2 • e₀} := by
    rw [hU_eq_img]; exact ellipseCurve_image
  have hUM : U ⊆ M := by rw [hU_diff]; exact Set.sdiff_subset
  have hprob : IsProbabilityMeasure μ := ⟨by
    change (ENNReal.ofReal (L.toReal)⁻¹ • manifoldVolume 1 M) Set.univ = 1
    rw [smul_apply, smul_eq_mul, show manifoldVolume 1 M Set.univ = L from rfl]
    conv_lhs => rhs; rw [← hL_ofReal]
    rw [← ENNReal.ofReal_mul hc_pos.le, inv_mul_cancel₀ hL_real_pos.ne', ENNReal.ofReal_one]⟩
  have hμ_supp : μ Mᶜ = 0 := by
    change (ENNReal.ofReal (L.toReal)⁻¹ • manifoldVolume 1 M) Mᶜ = 0
    rw [smul_apply, smul_eq_mul, manifoldVolume_def, Measure.restrict_apply hM_meas.compl,
      compl_inter_self, measure_empty, mul_zero]
  have hψ_cd_all : ContDiff ℝ 3 ψ := by
    have hproj : ContDiff ℝ 3 ⇑(EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    exact ((contDiff_const.mul (Real.contDiff_sin.comp hproj)).smul contDiff_const).add
      ((Real.contDiff_cos.comp hproj).smul contDiff_const)
  have hψ_cd : ContDiffOn ℝ 3 ψ V := hψ_cd_all.contDiffOn
  have hψ_inj : InjOn ψ V := fun z₁ hz₁ z₂ hz₂ heq ↦
    injective_proj0_finOne (ellipseCurve_injOn hz₁ hz₂ heq)
  have hψ_imm : ∀ z ∈ V, Injective (fderiv ℝ ψ z) := fun z _ ↦ by
    let proj0 : E 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hcomp : ψ = ellipseCurve ∘ proj0 := rfl
    have hfd : fderiv ℝ ψ z = (fderiv ℝ ellipseCurve (z 0)).comp proj0 := by
      rw [hcomp]
      exact ((hasDerivAt_ellipseCurve (z 0)).differentiableAt.hasFDerivAt.comp z
        proj0.hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.coe_comp]
    exact (ellipseCurve_normDet_and_inj (z 0)).2.comp injective_proj0_finOne
  have hU_meas : MeasurableSet U :=
    hU_diff ▸ hM_meas.diff (measurableSet_singleton _)
  have hμ_U : μ.restrict U = (manifoldVolume 1 U).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by
    change (ENNReal.ofReal (L.toReal)⁻¹ • manifoldVolume 1 M).restrict U =
      (manifoldVolume 1 U).withDensity (fun _ ↦ ENNReal.ofReal (L.toReal)⁻¹)
    rw [Measure.restrict_smul, manifoldVolume_def, Measure.restrict_restrict hU_meas,
      inter_eq_left.mpr hUM, ← manifoldVolume_def, MeasureTheory.withDensity_const]
  have hρ_nn : ∀ y ∈ U, 0 ≤ ρ y := fun _ _ ↦ hc_pos.le
  have hρ_cont : ContinuousOn ρ U := continuousOn_const
  have hρψ_cd : ContDiffOn ℝ 2 (ρ ∘ ψ) V := contDiffOn_const
  have hρp_pos : 0 < ρ (ψ 0) := hc_pos
  have hμ_sq : Integrable (fun y ↦ ‖y - x‖ ^ 2) μ := by
    have : IsProbabilityMeasure μ := hprob
    refine Integrable.of_bound (by fun_prop) 4 ((ae_iff.mpr hμ_supp).mono fun y hy ↦ ?_)
    have hyM : (y 0) ^ 2 / 4 + (y 1) ^ 2 = 1 := by simpa [M] using hy
    rw [Real.norm_of_nonneg (sq_nonneg _), show y - x = y from sub_zero y,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith
  have hψ0_eq : ψ 0 = e₁ := by simp [ψ]
  have he0_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e₀, EuclideanSpace.single]
  have he1_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e₁, EuclideanSpace.single]
  have hx_ψ0_norm : ‖x - ψ 0‖ = 1 := by
    rw [hψ0_eq, zero_sub, norm_neg, he1_norm]
  have hmin_M : ∀ y ∈ M, ‖x - ψ 0‖ ≤ ‖x - y‖ := fun y hy ↦ by
    have hyM : (y 0) ^ 2 / 4 + (y 1) ^ 2 = 1 := hy
    rw [hx_ψ0_norm, zero_sub, norm_neg, EuclideanSpace.norm_eq]
    refine Real.le_sqrt_of_sq_le ?_
    rw [Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]; nlinarith
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hδ : ∀ y ∈ M \ U, δ ≤ ‖x - y‖ ^ 2 - ‖x - ψ 0‖ ^ 2 := fun y hy ↦ by
    have hy2 : y = 2 • e₀ := by
      rw [hU_diff] at hy
      have hyU := hy.2
      simp only [Set.mem_sdiff, mem_singleton_iff, not_and, not_not] at hyU
      exact hyU hy.1
    rw [hy2, hx_ψ0_norm, one_pow, zero_sub, norm_neg, two_smul, ← two_smul ℝ e₀, norm_smul,
      Real.norm_of_nonneg (by norm_num), he0_norm]
    norm_num [δ]
  have hh_eq : (fun z : E 1 ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) =
      fun z : E 1 ↦ 1 / 2 + (3 / 2 : ℝ) * Real.sin (z 0) ^ 2 := by
    ext z
    rw [zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hz0 : ψ z 0 = 2 * Real.sin (z 0) := ellipseCurve_apply0 (z 0)
    have hz1 : ψ z 1 = Real.cos (z 0) := ellipseCurve_apply1 (z 0)
    change (1 / 2 : ℝ) * ((ψ z 0) ^ 2 + (ψ z 1) ^ 2) = _
    rw [hz0, hz1]
    nlinarith [Real.sin_sq_add_cos_sq (z 0)]
  have hhess_eq : hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0 = !![(3 : ℝ)] := by
    rw [hh_eq]
    refine hessianMatrix_comp_proj0
      (φ := fun t ↦ 1 / 2 + (3 / 2 : ℝ) * Real.sin t ^ 2)
      (φ' := fun t ↦ 3 * Real.sin t * Real.cos t) (φ'' := 3) (fun t ↦ ?_) ?_
    · have hd := ((Real.hasDerivAt_sin t).pow 2).const_mul (3 / 2 : ℝ)
      exact ((hasDerivAt_const t (1 / 2 : ℝ)).add hd).congr_deriv (by simp; ring)
    · have hd := ((Real.hasDerivAt_sin 0).const_mul 3).mul (Real.hasDerivAt_cos 0)
      exact hd.congr_deriv (by simp)
  have hhess_pd : (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).PosDef :=
    posDef_finOne (by rw [hhess_eq]; norm_num)
  have hmean_ge : ∀ σ > 0, (1 : ℝ) ≤ ‖posteriorMean μ σ x - ψ 0‖ := fun σ hσ ↦ by
    have : IsProbabilityMeasure μ := hprob
    have : IsProbabilityMeasure (posteriorMeasure μ σ x) :=
      posteriorMeasure_isProbabilityMeasure (μ := μ) x
    have hsupp_p : posteriorMeasure μ σ x Mᶜ = 0 := by
      rw [posteriorMeasure_def]; exact MeasureTheory.tilted_absolutelyContinuous _ _ hμ_supp
    have hid_int : Integrable (fun y : E 2 ↦ y) (posteriorMeasure μ σ x) :=
      Integrable.of_bound continuous_id.aestronglyMeasurable 2
        ((ae_iff.mpr hsupp_p).mono fun y hy ↦ by
          have hyM : (y 0) ^ 2 / 4 + (y 1) ^ 2 = 1 := by simpa [M] using hy
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by norm_num)]
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith)
    have hmean1 : (posteriorMean μ σ x) 1 = 0 := by
      change (EuclideanSpace.proj (1 : Fin 2)) (posteriorMean μ σ x) = 0
      rw [posteriorMean_def, ← (EuclideanSpace.proj (1 : Fin 2)).integral_comp_comm hid_int]
      change ∫ y, y 1 ∂(posteriorMeasure μ σ x) = 0
      rw [integral_posteriorMeasure_eq hσ x (fun y ↦ y 1)]
      let g : E 2 → ℝ := fun y ↦ gaussianKernel 2 σ (x - y) * y 1
      have hrestrict_eq : (μHE[1] : Measure (E 2)).restrict M =
          (μHE[1] : Measure (E 2)).restrict U :=
        (Measure.restrict_congr_set (ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hUM],
          measure_mono_null (fun y hy ↦ by
            rw [hU_diff] at hy
            simp only [Set.mem_sdiff, mem_singleton_iff, not_and, not_not] at hy
            exact hy.2 hy.1) (singleton_null_hausdorff_one _)⟩)).symm
      have hint_g : ∫ y, g y ∂μ = 0 := by
        change ∫ y, g y ∂(ENNReal.ofReal (L.toReal)⁻¹ • manifoldVolume 1 M) = 0
        rw [MeasureTheory.integral_smul_measure, manifoldVolume_def, hrestrict_eq]
        change (ENNReal.ofReal (L.toReal)⁻¹).toReal * ∫ y in U, g y ∂(μHE[1] : Measure (E 2)) = 0
        rw [hU_eq_img]
        have hchart := TauCeti.integral_image_eq_integral_normDet_fderiv_smul measurableSet_Ioo
          (fun θ _ ↦ (hasDerivAt_ellipseCurve θ).differentiableAt)
          (fun θ _ ↦ (ellipseCurve_normDet_and_inj θ).2) ellipseCurve_injOn g
        rw [Module.finrank_self ℝ] at hchart
        rw [hchart, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        let F : ℝ → ℝ := fun θ ↦ (fderiv ℝ ellipseCurve θ).normDet * g (ellipseCurve θ)
        have hF_shift : ∫ θ in (-3 * Real.pi / 2)..(Real.pi / 2), F θ =
            ∫ t in (-Real.pi)..Real.pi, F (t - Real.pi / 2) := by
          have hs := intervalIntegral.integral_comp_sub_right F (Real.pi / 2)
            (a := -Real.pi) (b := Real.pi)
          rw [show -Real.pi - Real.pi / 2 = -3 * Real.pi / 2 by ring,
            show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hs
          exact hs.symm
        have hF_odd : ∀ t : ℝ, F (-t - Real.pi / 2) = -F (t - Real.pi / 2) := fun t ↦ by
          dsimp only [F, g]
          have hnd1 : (fderiv ℝ ellipseCurve (-t - Real.pi / 2)).normDet =
              (fderiv ℝ ellipseCurve (t - Real.pi / 2)).normDet := by
            rw [(ellipseCurve_normDet_and_inj _).1, (ellipseCurve_normDet_and_inj _).1,
              Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
              Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_neg, Real.cos_neg]
            congr 1; ring
          have hnorm_eq : ‖x - ellipseCurve (-t - Real.pi / 2)‖ =
              ‖x - ellipseCurve (t - Real.pi / 2)‖ := by
            dsimp only [x]
            rw [zero_sub, norm_neg, zero_sub, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_two,
              EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp only [Real.norm_eq_abs, sq_abs, ellipseCurve_apply0, ellipseCurve_apply1,
              Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, Real.cos_neg, Real.sin_neg]
            congr 2; ring
          have hkern_eq : gaussianKernel 2 σ (x - ellipseCurve (-t - Real.pi / 2)) =
              gaussianKernel 2 σ (x - ellipseCurve (t - Real.pi / 2)) := by
            rw [gaussianKernel_def, gaussianKernel_def, hnorm_eq]
          have hy1_eq : ellipseCurve (-t - Real.pi / 2) 1 = -ellipseCurve (t - Real.pi / 2) 1 := by
            rw [ellipseCurve_apply1, ellipseCurve_apply1, Real.cos_sub_pi_div_two,
              Real.cos_sub_pi_div_two, Real.sin_neg]
          rw [hnd1, hkern_eq, hy1_eq]; ring
        have h0 : ∫ t in (-Real.pi)..Real.pi, F (t - Real.pi / 2) = 0 := by
          have hneg := intervalIntegral.integral_comp_neg (f := fun t ↦ F (t - Real.pi / 2))
            (a := -Real.pi) (b := Real.pi)
          simp only [neg_neg, show ∀ t, F (-t - Real.pi / 2) = -F (t - Real.pi / 2) from hF_odd,
            intervalIntegral.integral_neg] at hneg
          linarith
        change (ENNReal.ofReal (L.toReal)⁻¹).toReal *
            ∫ θ in (-3 * Real.pi / 2)..(Real.pi / 2), F θ = 0
        rw [hF_shift, h0, mul_zero]
      change (blurredDensity μ σ x)⁻¹ * ∫ y, g y ∂μ = 0
      rw [hint_g, mul_zero]
    have hcoord_le := PiLp.norm_apply_le (posteriorMean μ σ x - ψ 0) 1
    have hsub1 : (posteriorMean μ σ x - ψ 0) 1 = -1 := by
      simp [PiLp.sub_apply, hmean1, hψ0_eq, e₁, EuclideanSpace.single]
    rw [hsub1, Real.norm_eq_abs, abs_neg, abs_one] at hcoord_le
    exact hcoord_le
  have hnot_O : ¬ ((fun σ ↦ ‖posteriorMean μ σ x - ψ 0‖) =O[𝓝[>] (0 : ℝ)]
      (fun σ ↦ σ * |Real.log σ| ^ 3)) := by
    intro hO
    have htend : Tendsto (fun σ ↦ ‖posteriorMean μ σ x - ψ 0‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hO.trans_tendsto tendsto_mul_abs_log_cube_zero
    obtain ⟨σ, hσ_pos, hσ_lt⟩ := (htend.eventually (Iio_mem_nhds zero_lt_one) |>.and
      self_mem_nhdsWithin).exists
    linarith [hmean_ge σ (mem_Ioi.mp hσ_lt)]
  exact ⟨hUM, hM_comp, hM_meas, hprob, hμ_supp, hV_open, h0V, hψ_cd, hψ_inj, hψ_imm, rfl,
    hU_diff, hμ_U, hρ_nn, hρ_cont, hρψ_cd, hρp_pos, hμ_sq, hmin_M, hδ_pos, hδ, hhess_eq, hhess_pd,
    hmean_ge, hnot_O⟩

/-! ### 5. Joint Non-Vacuity Witness on the Unit Circle -/

private def unitCircleCurve (θ : ℝ) : E 2 :=
  Real.cos θ • EuclideanSpace.single 0 (1 : ℝ) + Real.sin θ • EuclideanSpace.single 1 (1 : ℝ)

private lemma unitCircleCurve_apply0 (θ : ℝ) : unitCircleCurve θ 0 = Real.cos θ := by
  simp [unitCircleCurve, EuclideanSpace.single]

private lemma unitCircleCurve_apply1 (θ : ℝ) : unitCircleCurve θ 1 = Real.sin θ := by
  simp [unitCircleCurve, EuclideanSpace.single]

private lemma unitCircleCurve_mem (θ : ℝ) : unitCircleCurve θ ∈ unitCircle := by
  rw [unitCircle_def, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [unitCircleCurve_apply0, unitCircleCurve_apply1, Real.cos_sq_add_sin_sq]

private lemma hasDerivAt_unitCircleCurve (θ : ℝ) :
    HasDerivAt unitCircleCurve
      ((-Real.sin θ) • EuclideanSpace.single 0 (1 : ℝ) +
        Real.cos θ • EuclideanSpace.single 1 (1 : ℝ)) θ :=
  ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)

private lemma unitCircleCurve_normDet_and_inj (θ : ℝ) :
    (fderiv ℝ unitCircleCurve θ).normDet = 1 ∧ Injective (fderiv ℝ unitCircleCurve θ) := by
  let v : E 2 := (-Real.sin θ) • EuclideanSpace.single 0 (1 : ℝ) +
    Real.cos θ • EuclideanSpace.single 1 (1 : ℝ)
  have hv_norm : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v, EuclideanSpace.single, Real.sin_sq_add_cos_sq]
  have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  have h := normDet_and_inj_of_hasDerivAt (hasDerivAt_unitCircleCurve θ) hv_ne
  change (fderiv ℝ unitCircleCurve θ).normDet = ‖v‖ ∧ Injective (fderiv ℝ unitCircleCurve θ) at h
  rwa [hv_norm] at h

private lemma unitCircleCurve_injOn : InjOn unitCircleCurve (Ioo (-Real.pi) Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hcos : Real.cos θ₁ = Real.cos θ₂ := by
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    simpa [unitCircleCurve_apply0] using h0
  have hsin : Real.sin θ₁ = Real.sin θ₂ := by
    have h1 := congrFun (congrArg WithLp.ofLp heq) 1
    simpa [unitCircleCurve_apply1] using h1
  have h1 := Complex.arg_cos_add_sin_mul_I ⟨hθ₁.1, hθ₁.2.le⟩
  have h2 := Complex.arg_cos_add_sin_mul_I ⟨hθ₂.1, hθ₂.2.le⟩
  rw [← h1, ← h2, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin,
    Complex.ofReal_cos, Complex.ofReal_sin]

private lemma unitCircleCurve_image_Ioo :
    unitCircleCurve '' Ioo (-Real.pi) Real.pi = unitCircle \ {!₂[(-1 : ℝ), 0]} := by
  ext y; constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨unitCircleCurve_mem θ, fun heq ↦ ?_⟩
    have hcos : Real.cos θ = -1 := by
      have h0 := congrFun (congrArg WithLp.ofLp heq) 0
      simpa [unitCircleCurve_apply0] using h0
    have hsin : Real.sin θ = 0 := by
      have h1 := congrFun (congrArg WithLp.ofLp heq) 1
      simpa [unitCircleCurve_apply1] using h1
    have harg := Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin] at harg
    simp only [Complex.ofReal_neg, Complex.ofReal_one, zero_mul, add_zero, Complex.ofReal_zero,
      Complex.arg_neg_one] at harg
    linarith [hθ.2]
  · rintro ⟨hyM, hyne⟩
    have hyn : ‖y‖ = 1 := by simpa [unitCircle_def, Metric.mem_sphere, dist_zero_right] using hyM
    let z : ℂ := ⟨y 0, y 1⟩
    have hzn : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have h := EuclideanSpace.real_norm_sq_eq y
      rw [hyn, one_pow, Fin.sum_univ_two] at h
      rw [show y 0 * y 0 + y 1 * y 1 = 1 by nlinarith, Real.sqrt_one]
    have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hzn; norm_num at hzn
    set θ : ℝ := z.arg
    have hθ_ne_pi : θ ≠ Real.pi := by
      intro hpi; obtain ⟨hy0_lt, hy1⟩ := Complex.arg_eq_pi_iff.mp hpi
      change y 0 < 0 at hy0_lt; change y 1 = 0 at hy1
      have h := EuclideanSpace.real_norm_sq_eq y
      rw [hyn, one_pow, Fin.sum_univ_two, hy1] at h
      have hy0 : y 0 = -1 := by nlinarith
      apply hyne; ext i; fin_cases i <;> simp [hy0, hy1]
    refine ⟨θ, ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) hθ_ne_pi⟩, ?_⟩
    ext i; fin_cases i
    · change unitCircleCurve θ 0 = y 0; rw [unitCircleCurve_apply0]
      simpa [θ, z, hzn] using Complex.cos_arg hz0
    · change unitCircleCurve θ 1 = y 1; rw [unitCircleCurve_apply1]
      simpa [θ, z, hzn] using Complex.sin_arg z

private lemma manifoldVolume_unitCircle_eq :
    manifoldVolume 1 unitCircle Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  have hrestrict_eq : (μHE[1] : Measure (E 2)).restrict unitCircle =
      (μHE[1] : Measure (E 2)).restrict (unitCircle \ {!₂[(-1 : ℝ), 0]}) :=
    (Measure.restrict_congr_set (ae_eq_set.mpr ⟨by simp, measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_sdiff, mem_singleton_iff, not_and, not_not] at hx
      exact hx.2 hx.1) (singleton_null_hausdorff_one _)⟩)).symm
  rw [manifoldVolume_def, Measure.restrict_apply_univ,
    ← Measure.restrict_apply_univ (μ := (μHE[1] : Measure (E 2))) (s := unitCircle),
    hrestrict_eq, Measure.restrict_apply_univ, ← unitCircleCurve_image_Ioo]
  have h1 := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul measurableSet_Ioo
    (fun θ _ ↦ (hasDerivAt_unitCircleCurve θ).differentiableAt)
    (fun θ _ ↦ (unitCircleCurve_normDet_and_inj θ).2) unitCircleCurve_injOn (fun _ ↦ 1)
  rw [Module.finrank_self ℝ] at h1
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] at h1
  rw [h1]
  have h2 : ∫⁻ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞) ∂volume =
      ENNReal.ofReal (2 * Real.pi) := by
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, one_mul]
    congr 1; ring
  rw [← h2]
  exact setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
    rw [(unitCircleCurve_normDet_and_inj θ).1, ENNReal.ofReal_one]

/-- Joint non-vacuity witness instantiating all hypotheses (including `hsep_V`) and the
conclusion of `localScoreProjectionJacobian` on the unit circle $\mathbb{S}^1 \subseteq
\mathbb{R}^2$ with uniform probability measure, open chart $\mathcal{V} = (-\frac{\pi}{2},
\frac{\pi}{2})$, $\psi(z) = (\cos z_0, \sin z_0)$, $x = \frac{1}{2} e_0$, and $\delta = 1$. -/
theorem localScoreProjectionJacobian_witness_unitCircle :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let M : Set (EuclideanSpace ℝ (Fin 2)) := unitCircle
    let V : Set (EuclideanSpace ℝ (Fin 1)) :=
      {z | z 0 ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)}
    let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ (Real.cos (z 0)) • e₀ + (Real.sin (z 0)) • e₁
    let U : Set (EuclideanSpace ℝ (Fin 2)) := ψ '' V
    let x : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
    let δ : ℝ := 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (manifoldVolume 1 M).withDensity (fun _ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹))
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (2 * Real.pi)⁻¹
    U ⊆ M ∧
    MeasurableSet M ∧
    IsProbabilityMeasure μ ∧
    μ Mᶜ = 0 ∧
    IsOpen V ∧
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ V ∧
    ContDiffOn ℝ 3 ψ V ∧
    InjOn ψ V ∧
    (∀ z ∈ V, Injective (fderiv ℝ ψ z)) ∧
    U = ψ '' V ∧
    μ.restrict U = (manifoldVolume 1 U).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) ∧
    (∀ y ∈ U, 0 ≤ ρ y) ∧
    ContinuousOn ρ U ∧
    ContDiffOn ℝ 2 (ρ ∘ ψ) V ∧
    0 < ρ (ψ 0) ∧
    Integrable (fun y ↦ ‖y - x‖ ^ 2) μ ∧
    (∀ y ∈ M, ‖x - ψ 0‖ ≤ ‖x - y‖) ∧
    0 < δ ∧
    (∀ y ∈ M \ U, δ ≤ ‖x - y‖ ^ 2 - ‖x - ψ 0‖ ^ 2) ∧
    (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).PosDef ∧
    (∀ η' > 0, Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) η' ⊆ V →
      ∃ Δ' > 0, ∀ z ∈ V \ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) η',
        Δ' ≤ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2) ∧
    ((fun σ ↦ ‖posteriorMean μ σ x - ψ 0‖) =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ * |Real.log σ| ^ 3) ∧
      (fun σ ↦ ‖(1 / σ ^ 2) • posteriorCov μ σ x - localTangentApproxProj ψ x‖)
        =O[𝓝[>] (0 : ℝ)] (fun σ ↦ σ * |Real.log σ| ^ 3)) := by
  intro e₀ e₁ M V ψ U x δ μ ρ
  have he0_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e₀, EuclideanSpace.single]
  have he0_0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
  have he0_1 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
  have hUM : U ⊆ M := by
    rintro _ ⟨z, _, rfl⟩
    exact unitCircleCurve_mem (z 0)
  have hM_meas : MeasurableSet M := isClosed_unitCircle.measurableSet
  have hprob : IsProbabilityMeasure μ := ⟨by
    change ((manifoldVolume 1 unitCircle).withDensity
      (fun _ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹))) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_const,
      manifoldVolume_unitCircle_eq, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]⟩
  have hμ_supp : μ Mᶜ = 0 := by
    change ((manifoldVolume 1 M).withDensity _) Mᶜ = 0
    rw [withDensity_apply _ hM_meas.compl, manifoldVolume_def,
      Measure.restrict_restrict hM_meas.compl, compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure]
  have hV_open : IsOpen V := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have h0V : (0 : E 1) ∈ V := by
    change (0 : ℝ) ∈ Ioo (-Real.pi / 2) (Real.pi / 2)
    constructor <;> linarith [Real.pi_pos]
  have hψ_cd_all : ContDiff ℝ 3 ψ := by
    have hproj : ContDiff ℝ 3 ⇑(EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    exact ((Real.contDiff_cos.comp hproj).smul contDiff_const).add
      ((Real.contDiff_sin.comp hproj).smul contDiff_const)
  have hψ_cd : ContDiffOn ℝ 3 ψ V := hψ_cd_all.contDiffOn
  have hψ_inj : InjOn ψ V := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hz1' : z₁ 0 ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos, hz₁.1], by linarith [Real.pi_pos, hz₁.2]⟩
    have hz2' : z₂ 0 ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos, hz₂.1], by linarith [Real.pi_pos, hz₂.2]⟩
    exact injective_proj0_finOne (unitCircleCurve_injOn hz1' hz2' heq)
  have hψ_imm : ∀ z ∈ V, Injective (fderiv ℝ ψ z) := fun z _ ↦ by
    let proj0 : E 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hcomp : ψ = unitCircleCurve ∘ proj0 := rfl
    have hfd : fderiv ℝ ψ z = (fderiv ℝ unitCircleCurve (z 0)).comp proj0 := by
      rw [hcomp]
      exact ((hasDerivAt_unitCircleCurve (z 0)).differentiableAt.hasFDerivAt.comp z
        proj0.hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.coe_comp]
    exact (unitCircleCurve_normDet_and_inj (z 0)).2.comp injective_proj0_finOne
  have hU_meas : MeasurableSet U :=
    measurableSet_image_of_isOpen hV_open hψ_cd.continuousOn
  have hμ_U : μ.restrict U = (manifoldVolume 1 U).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by
    change ((manifoldVolume 1 M).withDensity (fun _ ↦ ENNReal.ofReal (2 * Real.pi)⁻¹)).restrict U =
      (manifoldVolume 1 U).withDensity (fun _ ↦ ENNReal.ofReal (2 * Real.pi)⁻¹)
    rw [MeasureTheory.withDensity_const, Measure.restrict_smul, manifoldVolume_def,
      Measure.restrict_restrict hU_meas, inter_eq_left.mpr hUM, ← manifoldVolume_def,
      MeasureTheory.withDensity_const]
  have hρ_nn : ∀ y ∈ U, 0 ≤ ρ y := fun _ _ ↦ by positivity
  have hρ_cont : ContinuousOn ρ U := continuousOn_const
  have hρψ_cd : ContDiffOn ℝ 2 (ρ ∘ ψ) V := contDiffOn_const
  have hρp_pos : 0 < ρ (ψ 0) := by positivity
  have hμ_sq : Integrable (fun y ↦ ‖y - x‖ ^ 2) μ := by
    have : IsProbabilityMeasure μ := hprob
    refine Integrable.of_bound (by fun_prop) (9 / 4 : ℝ) ((ae_iff.mpr hμ_supp).mono fun y hy ↦ ?_)
    have hyn : ‖y‖ = 1 := by simpa [M, unitCircle_def, Metric.mem_sphere, dist_zero_right] using hy
    have hxn : ‖x‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm]; norm_num
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖y - x‖ ≤ 3 / 2 := (norm_sub_le y x).trans (by linarith)
    nlinarith [norm_nonneg (y - x)]
  have hψ0_eq : ψ 0 = e₀ := by simp [ψ]
  have hx_ψ0_norm : ‖x - ψ 0‖ = 1 / 2 := by
    rw [hψ0_eq, show x - e₀ = (-(1 / 2 : ℝ)) • e₀ by dsimp [x]; module, norm_smul,
      Real.norm_of_nonpos (by norm_num), he0_norm]
    norm_num
  have hmin_M : ∀ y ∈ M, ‖x - ψ 0‖ ≤ ‖x - y‖ := fun y hy ↦ by
    have hyn : ‖y‖ = 1 := by simpa [M, unitCircle_def, Metric.mem_sphere, dist_zero_right] using hy
    have hxn : ‖x‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm]; norm_num
    rw [hx_ψ0_norm, norm_sub_rev]
    have htri := norm_le_norm_sub_add y x
    linarith
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hU_of_pos : ∀ y ∈ M, 0 < y 0 → y ∈ U := fun y hyM hy0 ↦ by
    have hyn : ‖y‖ = 1 := by simpa [M, unitCircle_def, Metric.mem_sphere, dist_zero_right] using hyM
    let z : ℂ := ⟨y 0, y 1⟩
    have hzn : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have h := EuclideanSpace.real_norm_sq_eq y
      rw [hyn, one_pow, Fin.sum_univ_two] at h
      rw [show y 0 * y 0 + y 1 * y 1 = 1 by nlinarith, Real.sqrt_one]
    have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hzn; norm_num at hzn
    set θ : ℝ := z.arg
    have hcos_eq : Real.cos θ = y 0 := by simpa [θ, z, hzn] using Complex.cos_arg hz0
    have hsin_eq : Real.sin θ = y 1 := by simpa [θ, z, hzn] using Complex.sin_arg z
    have hcos_pos : 0 < Real.cos θ := by rwa [hcos_eq]
    have hθ_lt_pi2 : θ < Real.pi / 2 := by
      by_contra! hge
      have hle := Real.cos_nonpos_of_pi_div_two_le_of_le hge
        (by linarith [Complex.arg_le_pi z, Real.pi_pos])
      linarith
    have hθ_gt_neg_pi2 : -Real.pi / 2 < θ := by
      by_contra! hle
      have h1 : Real.pi / 2 ≤ -θ := by linarith
      have h2 : -θ ≤ Real.pi + Real.pi / 2 := by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
      have hle' := Real.cos_nonpos_of_pi_div_two_le_of_le h1 h2
      rw [Real.cos_neg] at hle'
      linarith
    refine ⟨θ • EuclideanSpace.single 0 (1 : ℝ), ?_, ?_⟩
    · simpa [V, EuclideanSpace.single, PiLp.single_apply] using ⟨hθ_gt_neg_pi2, hθ_lt_pi2⟩
    · ext i; fin_cases i
      · change ψ (θ • EuclideanSpace.single 0 1) 0 = y 0
        have hcomp : ψ (θ • EuclideanSpace.single 0 1) = unitCircleCurve θ := by
          simp [ψ, unitCircleCurve, e₀, e₁, EuclideanSpace.single]
        rw [hcomp, unitCircleCurve_apply0, hcos_eq]
      · change ψ (θ • EuclideanSpace.single 0 1) 1 = y 1
        have hcomp : ψ (θ • EuclideanSpace.single 0 1) = unitCircleCurve θ := by
          simp [ψ, unitCircleCurve, e₀, e₁, EuclideanSpace.single]
        rw [hcomp, unitCircleCurve_apply1, hsin_eq]
  have hδ : ∀ y ∈ M \ U, δ ≤ ‖x - y‖ ^ 2 - ‖x - ψ 0‖ ^ 2 := fun y hy ↦ by
    have hyM : y ∈ M := hy.1
    have hy0_le : y 0 ≤ 0 := by
      by_contra! hy0_pos
      exact hy.2 (hU_of_pos y hyM hy0_pos)
    have hysq : y 0 ^ 2 + y 1 ^ 2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq y
      have hyn : ‖y‖ = 1 := by
        simpa [M, unitCircle_def, Metric.mem_sphere, dist_zero_right] using hyM
      rw [hyn, one_pow, Fin.sum_univ_two] at h
      exact h.symm
    have hxysq : ‖x - y‖ ^ 2 = 5 / 4 - y 0 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change ((1 / 2 : ℝ) * e₀ 0 - y 0) ^ 2 + ((1 / 2 : ℝ) * e₀ 1 - y 1) ^ 2 = 5 / 4 - y 0
      rw [he0_0, he0_1]
      nlinarith
    rw [hxysq, hx_ψ0_norm]; norm_num [δ]; linarith
  have hh_eq : (fun z : E 1 ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) =
      fun z : E 1 ↦ 5 / 8 - (1 / 2 : ℝ) * Real.cos (z 0) := by
    ext z
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hz0 : ψ z 0 = Real.cos (z 0) := unitCircleCurve_apply0 (z 0)
    have hz1 : ψ z 1 = Real.sin (z 0) := unitCircleCurve_apply1 (z 0)
    change (1 / 2 : ℝ) * (((1 / 2 : ℝ) * e₀ 0 - ψ z 0) ^ 2 +
        ((1 / 2 : ℝ) * e₀ 1 - ψ z 1) ^ 2) = _
    rw [hz0, hz1, he0_0, he0_1]
    nlinarith [Real.sin_sq_add_cos_sq (z 0)]
  have hhess_eq : hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0 = !![(1 / 2 : ℝ)] := by
    rw [hh_eq]
    refine hessianMatrix_comp_proj0
      (φ := fun t ↦ 5 / 8 - (1 / 2 : ℝ) * Real.cos t)
      (φ' := fun t ↦ (1 / 2 : ℝ) * Real.sin t) (φ'' := 1 / 2) (fun t ↦ ?_) ?_
    · exact ((hasDerivAt_const t (5 / 8 : ℝ)).sub
        ((Real.hasDerivAt_cos t).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
    · exact ((Real.hasDerivAt_sin 0).const_mul (1 / 2 : ℝ)).congr_deriv (by simp)
  have hSigma_pd : (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).PosDef :=
    posDef_finOne (by rw [hhess_eq]; norm_num)
  have hsep_V : ∀ η' > 0, Metric.ball (0 : E 1) η' ⊆ V →
      ∃ Δ' > 0, ∀ z ∈ V \ Metric.ball (0 : E 1) η',
        Δ' ≤ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2 := by
    intro η' hη' hball_sub
    have hη_le : η' ≤ Real.pi / 2 := by
      by_contra! hgt
      have hmem : (Real.pi / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈
          Metric.ball (0 : E 1) η' := by
        rw [Metric.mem_ball, dist_zero_right, norm_finOne]
        simpa [EuclideanSpace.single, abs_of_pos (half_pos Real.pi_pos)] using hgt
      have hzV := hball_sub hmem
      change (Real.pi / 2) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0) ∈
        Ioo (-Real.pi / 2) (Real.pi / 2) at hzV
      simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, mul_one] at hzV
      linarith [hzV.2]
    have hcos_lt : Real.cos η' < 1 := by
      have h1 := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hη'.le, by linarith [Real.pi_pos]⟩ hη'
      simpa using h1
    refine ⟨(1 / 2 : ℝ) * (1 - Real.cos η'), by linarith, fun z hz ↦ ?_⟩
    have hzV := hz.1
    have hz_ball : η' ≤ |z 0| := by
      have h1 : η' ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
      rwa [norm_finOne] at h1
    have hz_abs_lt : |z 0| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [hzV.1], hzV.2⟩
    have hcos_le : Real.cos (z 0) ≤ Real.cos η' := by
      rw [← Real.cos_abs (z 0)]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hη'.le, by linarith [Real.pi_pos]⟩
        ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩ hz_ball
    have hrhs : (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - ψ 0‖ ^ 2 =
        (1 / 2 : ℝ) * (1 - Real.cos (z 0)) := by
      have hfun := congrFun hh_eq
      rw [hfun z, hfun 0]
      simp [Real.cos_zero]; ring
    rw [hrhs]; linarith
  have hconc := localScoreProjectionJacobian hUM hM_meas hμ_supp hV_open h0V hψ_cd hψ_inj hψ_imm
    rfl hμ_U hρ_nn hρ_cont hρψ_cd hρp_pos hμ_sq hmin_M hδ_pos hδ hSigma_pd hsep_V
  exact ⟨hUM, hM_meas, hprob, hμ_supp, hV_open, h0V, hψ_cd, hψ_inj, hψ_imm, rfl, hμ_U,
    hρ_nn, hρ_cont, hρψ_cd, hρp_pos, hμ_sq, hmin_M, hδ_pos, hδ, hSigma_pd, hsep_V, hconc⟩

end

end Papers.arxiv_2509_23357


