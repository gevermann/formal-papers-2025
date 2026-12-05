module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiujiang Jin, Aryan Mokhtari,
   "Affine-Invariant Global Non-Asymptotic Convergence Analysis of BFGS under Self-Concordance",
   arXiv:2507.00361v2, https://arxiv.org/abs/2507.00361. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00361.Defs
public import Papers.arxiv_2507_00361.SelfConcordantLemmas
public import Papers.arxiv_2507_00361.BFGSDescent
public import Papers.arxiv_2507_00361.BFGSPotentialLemmas
public import Papers.arxiv_2507_00361.LinearConvergence
public import Papers.arxiv_2507_00361.StepSizeBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Line-Search Complexity and Repaired Proposition 5.1 for Self-Concordant BFGS

Average line-search complexity (`avgLineSearchCount`, `lineSearchGamma`, `lineSearchGammaInit`),
Appendix E bounds (`avg_max_logb_rho_le`, `avgLineSearchCount_le_sum`), repaired single-logarithm
Proposition 5.1 (`prop_line_search_repaired`, `coro_line_search_repaired`), executable
Armijo–Wolfe log-bisection BFGS trajectory (`bfgsLogBisectionTraj`), and Proposition 5.1
counterexamples (`line1240_ineq_counterexample`, `prop_line_search_log_log_counterexample`,
`prop_line_search_general_log_log_counterexample`) from `arXiv:2507.00361v2` (Section 5 &
Appendix E, `main.tex:428-434, 1200-1274`). All results hold under standard Lean axioms.

## Source correspondence

Read against `main.tex` (`arXiv:2507.00361v2`):
* Section 5 (`\label{prop:line_search}`, `main.tex:428-434`) and Appendix E
  (`main.tex:1200-1274`): `avgLineSearchCount`, `lineSearchGamma`, `lineSearchGammaInit`,
  `avg_max_logb_rho_le`, `avgLineSearchCount_le_sum`, `prop_line_search_repaired`,
  `coro_line_search_repaired`.
* Algorithm 1 (`\label{algo_wolfe}`, `main.tex:1159-1184`): `logBisectionEta`,
  `bfgsLogBisectionState`, `bfgsLogBisectionX`, `bfgsLogBisectionB`, `bfgsLogBisectionEta`,
  `bfgsLogBisectionTraj`, `isArmijoWolfeBFGS_bfgsLogBisectionTraj`,
  `isUnitStepFirst_bfgsLogBisectionTraj`, `eta_eq_logBisectionEta`.
* Counterexamples to `\label{prop:line_search}` (`main.tex:428-434`) and its proof step at
  `main.tex:1256-1260`: `line1240_ineq_counterexample`,
  `prop_line_search_log_log_counterexample`, `prop_line_search_general_log_log_counterexample`.

## Formalization notes

* At `main.tex:1256-1260` (`arXiv:2507.00361v2`), replacing
  `log₂(1 + (∑ Dᵢ)/t) + (6 Ψ(B̃₀) + 12 ∑ Dᵢ)/t` by `log₂(1 + (6 Ψ(B̃₀) + 14 ∑ Dᵢ)/t)` is
  reversed in direction (`line1240_ineq_counterexample`) and invalidates the `v2` iterated
  logarithm claim `O(1 + log(1 + Γ/t) + log(1 + log(1 + (Ψ(B̃₀) + Γ)/t)))` in
  `\label{prop:line_search}` even for `(1/2) ‖x‖²` in `ℝ²`
  (`prop_line_search_log_log_counterexample`, `prop_line_search_general_log_log_counterexample`).
  The sharp single-logarithm repair retaining `main.tex:1256-1257` is proved in
  `prop_line_search_repaired` and `coro_line_search_repaired`.
-/

public section

open Filter InnerProductSpace Set
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2507_00361

/-! ### 1. Line-Search Complexity Definitions -/

section LineSearchDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Average number of log-bisection iterations per BFGS step over the first `t` steps. -/
noncomputable def avgLineSearchCount (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (B : ℕ → Matrix ι ι ℝ) (t : ℕ) : ℝ :=
  (∑ i ∈ Finset.range t, (logBisectionCount f α β (x i) (qnDir f (B i) (x i)) : ℝ)) / t

theorem avgLineSearchCount_def (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (B : ℕ → Matrix ι ι ℝ) (t : ℕ) :
    avgLineSearchCount f α β x B t = (∑ i ∈ Finset.range t,
      (logBisectionCount f α β (x i) (qnDir f (B i) (x i)) : ℝ)) / t := by rfl

/-- Nonnegativity of `avgLineSearchCount`. -/
theorem avgLineSearchCount_nonneg (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (B : ℕ → Matrix ι ι ℝ) (t : ℕ) :
    0 ≤ avgLineSearchCount f α β x B t := by
  rw [avgLineSearchCount_def]; positivity

/-- Line-search complexity constant `Γ = D₀ (Ψ(B̄₀) + 3 (1 + D₀)² / (α (1 - β)))`. -/
noncomputable def lineSearchGamma (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) : ℝ :=
  scaledGap f M x_star x0 * (potentialPsi (barB0 f M x_star x0 B0) +
    3 * (1 + scaledGap f M x_star x0) ^ 2 / (α * (1 - β)))

theorem lineSearchGamma_def (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) :
    lineSearchGamma f M α β x_star x0 B0 = scaledGap f M x_star x0 *
      (potentialPsi (barB0 f M x_star x0 B0) +
        3 * (1 + scaledGap f M x_star x0) ^ 2 / (α * (1 - β))) := by rfl

/-- Nonnegativity of `lineSearchGamma` when `B₀.PosDef`, `(∇²f(x_*)).PosDef`, `0 < α < 1 > β`. -/
theorem lineSearchGamma_nonneg {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x_star x0 : EuclideanSpace ℝ ι} {B0 : Matrix ι ι ℝ}
    (hH : (Optimization.hessianMat f x_star).PosDef) (hB0 : B0.PosDef)
    (hα : 0 < α) (hβ1 : β < 1) : 0 ≤ lineSearchGamma f M α β x_star x0 B0 := by
  have hD := scaledGap_nonneg f M x_star x0; have hαβ := mul_pos hα (sub_pos.mpr hβ1)
  have hbar : (barB0 f M x_star x0 B0).PosDef := by
    rw [barB0_def, tildeB0_def]
    exact (posDef_weightedBFGSMat hH hB0).smul (one_div_pos.mpr (by linarith))
  have hψ := potentialPsi_nonneg hbar; rw [lineSearchGamma_def]; positivity

/-- Scaled-identity line-search constant `Γ̃ = D₀ (Δ₁ + 3 (1 + D₀)² / (α (1 - β)))`. -/
noncomputable def lineSearchGammaInit (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (a : ℝ) : ℝ :=
  scaledGap f M x_star x0 *
    (delta1Init f M x_star x0 a + 3 * (1 + scaledGap f M x_star x0) ^ 2 / (α * (1 - β)))

theorem lineSearchGammaInit_def (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (a : ℝ) :
    lineSearchGammaInit f M α β x_star x0 a = scaledGap f M x_star x0 *
      (delta1Init f M x_star x0 a +
        3 * (1 + scaledGap f M x_star x0) ^ 2 / (α * (1 - β))) := by rfl

/-- Identification of `lineSearchGamma` with `lineSearchGammaInit` when `B₀ = a • 1`. -/
theorem lineSearchGamma_smul_one {f : EuclideanSpace ℝ ι → ℝ} (M α β : ℝ)
    {x_star : EuclideanSpace ℝ ι} (hH : (Optimization.hessianMat f x_star).PosDef)
    (x0 : EuclideanSpace ℝ ι) (a : ℝ) :
    lineSearchGamma f M α β x_star x0 (a • (1 : Matrix ι ι ℝ)) =
      lineSearchGammaInit f M α β x_star x0 a := by
  rw [lineSearchGamma_def, lineSearchGammaInit_def,
    (potentialPsi_tildeB0_and_barB0_smul_one hH a).2]

/-- Nonnegativity of `lineSearchGammaInit` when `(∇²f(x_*)).PosDef`, `0 < a`, `0 < α`, `β < 1`. -/
theorem lineSearchGammaInit_nonneg {f : EuclideanSpace ℝ ι → ℝ} {M α β a : ℝ}
    {x_star x0 : EuclideanSpace ℝ ι} (hH : (Optimization.hessianMat f x_star).PosDef)
    (ha : 0 < a) (hα : 0 < α) (hβ1 : β < 1) :
    0 ≤ lineSearchGammaInit f M α β x_star x0 a := by
  rw [← lineSearchGamma_smul_one M α β hH x0 a]
  exact lineSearchGamma_nonneg hH (Matrix.PosDef.one.smul ha) hα hβ1

end LineSearchDefs

/-! ### 2. Summation and Jensen Bounds -/

section AppendixEBounds

private lemma logb_two_le_logb_two {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.logb 2 a ≤ Real.logb 2 b :=
  div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_pos one_lt_two).le

private lemma logb_two_pos_of_one_lt {a : ℝ} (ha : 1 < a) : 0 < Real.logb 2 a :=
  div_pos (Real.log_pos ha) (Real.log_pos one_lt_two)

private lemma logb_two_eight : Real.logb 2 8 = 3 := by
  rw [Real.logb, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  push_cast; field_simp [(Real.log_pos one_lt_two).ne']

private lemma max_logb_rho_le_of_pos {ρ : ℝ} (hρ : 0 < ρ) :
    max (Real.logb 2 ρ) (Real.logb 2 (1 / ρ)) ≤
      1 + (4 / Real.log 2) * Conic.nesterovOmega (ρ - 1) := by
  have hlog2 := Real.log_pos one_lt_two
  have hω_nn := Conic.nesterovOmega_nonneg (t := ρ - 1) (by linarith)
  have hlog_eq : Real.log ρ = (ρ - 1) - Conic.nesterovOmega (ρ - 1) := by
    rw [Conic.nesterovOmega_def, show 1 + (ρ - 1) = ρ by ring]; ring
  by_cases hge2 : 2 ≤ ρ
  · have hmax : max (Real.logb 2 ρ) (Real.logb 2 (1 / ρ)) = Real.logb 2 ρ := max_eq_left
      (logb_two_le_logb_two (one_div_pos.mpr hρ) ((div_le_iff₀ hρ).mpr (by nlinarith)))
    have hω := nesterovOmega_ge_of_nonneg (x := ρ - 1) (by linarith)
    rw [show 2 * (1 + (ρ - 1)) = 2 * ρ by ring, div_le_iff₀ (by positivity)] at hω
    have hρ1 : ρ - 1 ≤ 5 * Conic.nesterovOmega (ρ - 1) :=
      le_of_mul_le_mul_right (by nlinarith) (by linarith : 0 < ρ - 1)
    rw [hmax, Real.logb, div_le_iff₀ hlog2]; nlinarith [div_mul_cancel₀ (4 : ℝ) hlog2.ne']
  · by_cases hle_half : ρ ≤ 1 / 2
    · have hmax : max (Real.logb 2 ρ) (Real.logb 2 (1 / ρ)) = Real.logb 2 (1 / ρ) :=
        max_eq_right (logb_two_le_logb_two hρ ((le_div_iff₀ hρ).mpr (by nlinarith)))
      have hω := nesterovOmega_ge_of_nonpos (x := ρ - 1) (by linarith) (by linarith)
      rw [show (ρ - 1) ^ 2 = (1 - ρ) ^ 2 by ring, show 2 + (ρ - 1) = 1 + ρ by ring,
        div_le_iff₀ (by linarith)] at hω
      have h1_sub : 1 - ρ ≤ 3 * Conic.nesterovOmega (ρ - 1) :=
        le_of_mul_le_mul_right (by nlinarith) (by linarith : 0 < 1 - ρ)
      have hlog_inv : Real.log (1 / ρ) = Conic.nesterovOmega (ρ - 1) + (1 - ρ) := by
        rw [one_div, Real.log_inv, hlog_eq]; ring
      rw [hmax, Real.logb, div_le_iff₀ hlog2]; nlinarith [div_mul_cancel₀ (4 : ℝ) hlog2.ne']
    · push Not at hge2 hle_half
      have hlog2_eq : Real.logb 2 2 = 1 := by rw [Real.logb, div_self hlog2.ne']
      have h1 := (logb_two_le_logb_two hρ hge2.le).trans_eq hlog2_eq
      have h2 := (logb_two_le_logb_two (one_div_pos.mpr hρ)
        ((div_le_iff₀ hρ).mpr (by linarith))).trans_eq hlog2_eq
      have : 0 ≤ (4 / Real.log 2) * Conic.nesterovOmega (ρ - 1) := by positivity
      linarith [max_le h1 h2]

private lemma sum_logb_two_div_le_logb_two {t : ℕ} (ht : 1 ≤ t) {p : ℕ → ℝ}
    (hp : ∀ i ∈ Finset.range t, 0 < p i) :
    (∑ i ∈ Finset.range t, Real.logb 2 (p i)) / t ≤
      Real.logb 2 ((∑ i ∈ Finset.range t, p i) / t) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (w := fun _ ↦ (t : ℝ)⁻¹)
    (fun _ _ ↦ inv_nonneg.mpr ht_pos.le) (by simp [mul_inv_cancel₀ ht_pos.ne'])
    fun i hi ↦ Set.mem_Ioi.mpr (hp i hi)
  simp only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div] at hj
  rw [show (∑ i ∈ Finset.range t, Real.logb 2 (p i)) / t =
      ((∑ i ∈ Finset.range t, Real.log (p i)) / t) / Real.log 2 by
    simp only [Real.logb, ← Finset.sum_div]; rw [div_right_comm], Real.logb]
  exact div_le_div_of_nonneg_right hj (Real.log_pos one_lt_two).le

private lemma qnDir_eq_zero_of_grad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {B : Matrix ι ι ℝ} {x : EuclideanSpace ℝ ι}
    (hg : gradient f x = 0) : qnDir f B x = 0 := by ext i; simp [qnDir_def, hg]

private lemma logBisectionStopIdx_zero_dir {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ) (x : EuclideanSpace ℝ ι) :
    logBisectionStopIdx f α β x 0 = 0 :=
  logBisectionStopIdx_def f α β x 0 ▸
    Nat.eq_zero_of_le_zero (Nat.sInf_le (by simp [satisfiesArmijoWolfeStep_iff]))

private lemma max_logb_rho_nonneg_of_traj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ} {x_star : EuclideanSpace ℝ ι}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hβ1 : β < 1) (hB0 : (B 0).PosDef) (i : ℕ) :
    0 ≤ max (Real.logb 2 (rhoSeq f x_star x B i))
      (Real.logb 2 (1 / rhoSeq f x_star x B i)) := by
  by_cases hg : gradient f (x i) = 0
  · rw [rhoSeq_def, rhoVal_def, qnDir_eq_zero_of_grad hg, inner_zero_right, neg_zero, zero_div]
    simp [Real.logb]
  · have hρ : 0 < rhoSeq f x_star x B i := rhoSeq_def f x_star x B i ▸
      rhoVal_pos (hf.posDef_hessianMat x_star) (htraj.posDef_B hβ1 hB0 i) hg
    rcases le_or_gt 1 (rhoSeq f x_star x B i) with h1 | h1
    · exact (Real.logb_nonneg one_lt_two h1).trans (le_max_left _ _)
    · exact (logb_two_pos_of_one_lt ((one_lt_div hρ).mpr h1)).le.trans (le_max_right _ _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Average log-curvature ratio bound along an Armijo–Wolfe BFGS trajectory. -/
theorem avg_max_logb_rho_le {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    {x_star : EuclideanSpace ℝ ι}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hα : 0 ≤ α) (hβ1 : β < 1)
    (hB0 : (B 0).PosDef) (t : ℕ) :
    (∑ i ∈ Finset.range t, max (Real.logb 2 (rhoSeq f x_star x B i))
      (Real.logb 2 (1 / rhoSeq f x_star x B i))) / t ≤ 2 + (6 / t) *
        (potentialPsi (tildeB0 f x_star (B 0)) +
          2 * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i)) := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  · have ht_r : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
    have htraj_raw := htraj; rw [isArmijoWolfeBFGS_def, isBFGSTrajectory_def] at htraj_raw
    obtain ⟨t', ht'_le, hnz, hzero⟩ : ∃ t' ≤ t, (∀ i < t', gradient f (x i) ≠ 0) ∧
        (∀ i, t' ≤ i → i < t → gradient f (x i) = 0) := by
      by_cases hex : ∃ i, i < t ∧ gradient f (x i) = 0
      · set t' := Nat.find hex; have hspec := Nat.find_spec hex
        refine ⟨t', hspec.1.le, fun i hi hg ↦ Nat.find_min hex hi ⟨hi.trans hspec.1, hg⟩,
          fun i hi _ ↦ Nat.le_induction hspec.2 (fun k _ ih ↦ ?_) i hi⟩
        rw [(htraj_raw.1 k).2.1, qnDir_eq_zero_of_grad ih, smul_zero, add_zero]; exact ih
      · push Not at hex; exact ⟨t, le_rfl, hex, fun _ hi hit ↦ (Nat.not_lt_of_ge hi hit).elim⟩
    have hsplit : ∑ i ∈ Finset.range t, max (Real.logb 2 (rhoSeq f x_star x B i))
          (Real.logb 2 (1 / rhoSeq f x_star x B i)) = ∑ i ∈ Finset.range t',
          max (Real.logb 2 (rhoSeq f x_star x B i))
            (Real.logb 2 (1 / rhoSeq f x_star x B i)) := by
      have htail : ∑ j ∈ Finset.range (t - t'), max (Real.logb 2 (rhoSeq f x_star x B (t' + j)))
          (Real.logb 2 (1 / rhoSeq f x_star x B (t' + j))) = 0 := Finset.sum_eq_zero fun j hj ↦ by
        have hg0 := hzero (t' + j) (Nat.le_add_right t' j)
          (by have := Finset.mem_range.mp hj; omega)
        rw [rhoSeq_def, rhoVal_def, qnDir_eq_zero_of_grad hg0, inner_zero_right, neg_zero,
          zero_div]; simp [Real.logb]
      have heq := Finset.sum_range_add (fun i ↦ max (Real.logb 2 (rhoSeq f x_star x B i))
        (Real.logb 2 (1 / rhoSeq f x_star x B i))) t' (t - t')
      rwa [Nat.add_sub_of_le ht'_le, htail, add_zero] at heq
    have hsum_t' : ∑ i ∈ Finset.range t', max (Real.logb 2 (rhoSeq f x_star x B i))
          (Real.logb 2 (1 / rhoSeq f x_star x B i)) ≤ (t' : ℝ) + (4 / Real.log 2) *
          ∑ i ∈ Finset.range t', Conic.nesterovOmega (rhoSeq f x_star x B i - 1) :=
      (Finset.sum_le_sum fun i hi ↦ max_logb_rho_le_of_pos <| rhoSeq_def f x_star x B i ▸
        rhoVal_pos (hf.posDef_hessianMat x_star) (htraj.posDef_B hβ1 hB0 i)
          (hnz i (Finset.mem_range.mp hi))).trans_eq <| by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum]
    have hRHS_nn : 0 ≤ potentialPsi (tildeB0 f x_star (B 0)) + 2 *
        ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) := add_nonneg (potentialPsi_nonneg
      (tildeB0_def f x_star (B 0) ▸ posDef_weightedBFGSMat (hf.posDef_hessianMat x_star) hB0))
      (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ ↦ scaledGap_nonneg f M x_star _))
    have hsum_D := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht'_le)
      fun i _ _ ↦ scaledGap_nonneg f M x_star (x i)
    have h46 : 4 / Real.log 2 < 6 :=
      (div_lt_iff₀ (Real.log_pos one_lt_two)).mpr (by linarith [Real.log_two_gt_d9])
    have hmul_le := (mul_le_mul_of_nonneg_left ((lemma_BFGS_superlinear hf hx_star htraj hα hβ1
      hB0 t').trans (by linarith)) (div_nonneg (by norm_num) (Real.log_pos one_lt_two).le)).trans
      (mul_le_mul_of_nonneg_right h46.le hRHS_nn)
    rw [hsplit, div_le_iff₀ ht_r]
    linarith [Nat.cast_le (α := ℝ).mpr ht'_le, show (2 + (6 / (t : ℝ)) * (potentialPsi
      (tildeB0 f x_star (B 0)) + 2 * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i))) * t =
      2 * (t : ℝ) + 6 * (potentialPsi (tildeB0 f x_star (B 0)) +
        2 * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i)) by field_simp [ht_r.ne']]

/-- Average line-search complexity bound in terms of `∑_{i < t} D_i`. -/
theorem avgLineSearchCount_le_sum {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    {x_star : EuclideanSpace ℝ ι}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hB0 : (B 0).PosDef)
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1) (hα_half : α < 1 / 2) {t : ℕ} (ht : 1 ≤ t) :
    avgLineSearchCount f α β x B t ≤ 2 + Real.logb 2 (1 + (1 - β) / (β - α) +
        2 * (1 - β) / (β - α) * ((∑ i ∈ Finset.range t, scaledGap f M x_star (x i)) / t)) +
        2 * Real.logb 2 (Real.logb 2 (16 * (1 - α)) +
          Real.logb 2 (1 + (∑ i ∈ Finset.range t, scaledGap f M x_star (x i)) / t) +
          (6 * potentialPsi (tildeB0 f x_star (B 0)) +
            12 * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i)) / t) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have h1β := sub_pos.mpr hβ1; have hβα := sub_pos.mpr hαβ; have h1α : 0 < 1 - α := by linarith
  let D := fun i ↦ scaledGap f M x_star (x i)
  let m := fun i ↦ max (Real.logb 2 (rhoSeq f x_star x B i))
    (Real.logb 2 (1 / rhoSeq f x_star x B i))
  let p := fun i ↦ 1 + (1 - β) * (1 + 2 * D i) / (β - α)
  let q := fun i ↦ 1 + Real.logb 2 (2 * (1 - α) * (1 + D i)) + m i
  have hD_nn : ∀ i, 0 ≤ D i := fun i ↦ scaledGap_nonneg f M x_star (x i)
  have hm_nn : ∀ i, 0 ≤ m i := fun i ↦ max_logb_rho_nonneg_of_traj hf htraj hβ1 hB0 i
  have hp_gt : ∀ i, 1 < p i := fun i ↦
    lt_add_of_pos_right 1 (div_pos (mul_pos h1β (by linarith [hD_nn i])) hβα)
  have hq_gt : ∀ i, 1 < q i := fun i ↦ by
    have := logb_two_pos_of_one_lt (by nlinarith [hD_nn i] : 1 < 2 * (1 - α) * (1 + D i))
    dsimp [q]; linarith [hm_nn i]
  have havg_le : avgLineSearchCount f α β x B t ≤
      2 + (∑ i ∈ Finset.range t, Real.logb 2 (p i)) / t +
        2 * ((∑ i ∈ Finset.range t, Real.logb 2 (q i)) / t) := by
    have hsum : ∑ i ∈ Finset.range t, (logBisectionCount f α β (x i) (qnDir f (B i) (x i)) : ℝ) ≤
        ∑ i ∈ Finset.range t, (2 + Real.logb 2 (p i) + 2 * Real.logb 2 (q i)) :=
      Finset.sum_le_sum fun i _ ↦ by
        by_cases hg : gradient f (x i) = 0
        · rw [qnDir_eq_zero_of_grad hg, logBisectionCount_eq_stopIdx_add_one,
            logBisectionStopIdx_zero_dir, zero_add, Nat.cast_one]
          linarith [logb_two_pos_of_one_lt (hp_gt i), logb_two_pos_of_one_lt (hq_gt i)]
        · exact proposition_stepsize_trajectory hf hx_star htraj hB0 hα hαβ hβ1 hα_half i hg
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum
    rw [avgLineSearchCount_def, div_le_iff₀ ht_pos]
    linarith [show (2 + (∑ i ∈ Finset.range t, Real.logb 2 (p i)) / t +
      2 * ((∑ i ∈ Finset.range t, Real.logb 2 (q i)) / t)) * t = (t : ℝ) * 2 +
      ∑ i ∈ Finset.range t, Real.logb 2 (p i) + 2 * ∑ i ∈ Finset.range t, Real.logb 2 (q i) by
      field_simp [ht_pos.ne']]
  have hj1 := sum_logb_two_div_le_logb_two ht fun i _ ↦ zero_lt_one.trans (hp_gt i)
  have hj2 := sum_logb_two_div_le_logb_two ht fun i _ ↦ zero_lt_one.trans (hq_gt i)
  have hj3 := sum_logb_two_div_le_logb_two (p := fun i ↦ 1 + D i) ht
    fun i _ ↦ by linarith [hD_nn i]
  have hp_avg : (∑ i ∈ Finset.range t, p i) / t = 1 + (1 - β) / (β - α) +
      2 * (1 - β) / (β - α) * ((∑ i ∈ Finset.range t, D i) / t) := by
    simp_rw [show ∀ i, p i = (1 + (1 - β) / (β - α)) + (2 * (1 - β) / (β - α)) * D i from
      fun i ↦ by dsimp [p]; ring, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]; field_simp [ht_pos.ne']
  have hD_avg : (∑ i ∈ Finset.range t, (1 + D i)) / t = 1 + (∑ i ∈ Finset.range t, D i) / t := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp [ht_pos.ne']
  have hq_avg : (∑ i ∈ Finset.range t, q i) / t = 1 + Real.logb 2 (2 * (1 - α)) +
      (∑ i ∈ Finset.range t, Real.logb 2 (1 + D i)) / t + (∑ i ∈ Finset.range t, m i) / t := by
    simp_rw [show ∀ i, q i = (1 + Real.logb 2 (2 * (1 - α))) + Real.logb 2 (1 + D i) + m i from
      fun i ↦ by dsimp [q]; rw [Real.logb, Real.logb, Real.logb,
        Real.log_mul (by positivity) (by linarith [hD_nn i]), add_div]; ring,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [ht_pos.ne']
  have hlog16 : 3 + Real.logb 2 (2 * (1 - α)) = Real.logb 2 (16 * (1 - α)) := by
    rw [← logb_two_eight, Real.logb, Real.logb, Real.logb, ← add_div, ← Real.log_mul
      (by norm_num) (by positivity), show (8 : ℝ) * (2 * (1 - α)) = 16 * (1 - α) by ring]
  have hq_avg_pos : 0 < (∑ i ∈ Finset.range t, q i) / t := div_pos (Finset.sum_pos
    (fun i _ ↦ zero_lt_one.trans (hq_gt i)) ⟨0, Finset.mem_range.mpr ht⟩) ht_pos
  have hq_bound : (∑ i ∈ Finset.range t, q i) / t ≤ Real.logb 2 (16 * (1 - α)) +
      Real.logb 2 (1 + (∑ i ∈ Finset.range t, D i) / t) +
      (6 * potentialPsi (tildeB0 f x_star (B 0)) + 12 * ∑ i ∈ Finset.range t, D i) / t := by
    rw [hq_avg, ← hlog16, ← hD_avg]; dsimp [m]
    linarith [hj3, avg_max_logb_rho_le hf hx_star htraj hα.le hβ1 hB0 t,
      show (6 / (t : ℝ)) * (potentialPsi (tildeB0 f x_star (B 0)) +
        2 * ∑ i ∈ Finset.range t, D i) = (6 * potentialPsi (tildeB0 f x_star (B 0)) +
        12 * ∑ i ∈ Finset.range t, D i) / t by ring]
  rw [hp_avg] at hj1; linarith [havg_le, hj1, hj2, logb_two_le_logb_two hq_avg_pos hq_bound]

end AppendixEBounds

/-! ### 3. Repaired Sharp Line-Search Complexity Bounds -/

section RepairedLineSearch

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Repaired sharp line-search complexity bound for general positive-definite `B₀`
(single-logarithm form valid for all `t ≥ 1`). -/
theorem prop_line_search_repaired {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    {x_star : EuclideanSpace ℝ ι}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hB0 : (B 0).PosDef)
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1) (hα_half : α < 1 / 2) {t : ℕ} (ht : 1 ≤ t) :
    avgLineSearchCount f α β x B t ≤ 2 + Real.logb 2 (1 + (1 - β) / (β - α) +
        2 * (1 - β) / (β - α) * (lineSearchGamma f M α β x_star (x 0) (B 0) / t)) +
        2 * Real.logb 2 (Real.logb 2 (16 * (1 - α)) +
          Real.logb 2 (1 + lineSearchGamma f M α β x_star (x 0) (B 0) / t) +
          (6 * potentialPsi (tildeB0 f x_star (B 0)) +
            12 * lineSearchGamma f M α β x_star (x 0) (B 0)) / t) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have h1β := sub_pos.mpr hβ1; have hβα := sub_pos.mpr hαβ
  set S := ∑ i ∈ Finset.range t, scaledGap f M x_star (x i)
  set Γ := lineSearchGamma f M α β x_star (x 0) (B 0)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ scaledGap_nonneg f M x_star (x i)
  have hS_le : S ≤ Γ := by
    dsimp [S, Γ]; rw [lineSearchGamma_def]
    exact sum_scaledGap_le hf hx_star htraj hα hαβ hβ1 hα_half hB0 t
  have hsum := avgLineSearchCount_le_sum hf hx_star htraj hB0 hα hαβ hβ1 hα_half ht
  have hlog1 := logb_two_le_logb_two (by positivity :
    0 < 1 + (1 - β) / (β - α) + 2 * (1 - β) / (β - α) * (S / t)) (by gcongr :
    1 + (1 - β) / (β - α) + 2 * (1 - β) / (β - α) * (S / t) ≤
      1 + (1 - β) / (β - α) + 2 * (1 - β) / (β - α) * (Γ / t))
  have hlogS := logb_two_le_logb_two (by positivity : 0 < 1 + S / t)
    (by gcongr : 1 + S / t ≤ 1 + Γ / t)
  have hψ_nn : 0 ≤ potentialPsi (tildeB0 f x_star (B 0)) := tildeB0_def f x_star (B 0) ▸
    potentialPsi_nonneg (posDef_weightedBFGSMat (hf.posDef_hessianMat x_star) hB0)
  have harg2 : 0 < Real.logb 2 (16 * (1 - α)) + Real.logb 2 (1 + S / t) +
      (6 * potentialPsi (tildeB0 f x_star (B 0)) + 12 * S) / t := by
    have h16 : 3 < Real.logb 2 (16 * (1 - α)) := by
      rw [← logb_two_eight, Real.logb, Real.logb]
      exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by linarith))
        (Real.log_pos one_lt_two)
    have := Real.logb_nonneg one_lt_two (by linarith [div_nonneg hS_nn ht_pos.le] : 1 ≤ 1 + S / t)
    linarith [show 0 ≤ (6 * potentialPsi (tildeB0 f x_star (B 0)) + 12 * S) / t by positivity]
  have hlog2 := logb_two_le_logb_two harg2 (by gcongr : Real.logb 2 (16 * (1 - α)) +
    Real.logb 2 (1 + S / t) + (6 * potentialPsi (tildeB0 f x_star (B 0)) + 12 * S) / t ≤
    Real.logb 2 (16 * (1 - α)) + Real.logb 2 (1 + Γ / t) +
      (6 * potentialPsi (tildeB0 f x_star (B 0)) + 12 * Γ) / t)
  linarith

/-- Specialization of `prop_line_search_repaired` to `B₀ = a • 1` (`0 < a`). -/
theorem coro_line_search_repaired {f : EuclideanSpace ℝ ι → ℝ} {M α β a : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    {x_star : EuclideanSpace ℝ ι}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (ha : 0 < a) (hB0 : B 0 = a • (1 : Matrix ι ι ℝ))
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1) (hα_half : α < 1 / 2) {t : ℕ} (ht : 1 ≤ t) :
    avgLineSearchCount f α β x B t ≤ 2 + Real.logb 2 (1 + (1 - β) / (β - α) +
        2 * (1 - β) / (β - α) * (lineSearchGammaInit f M α β x_star (x 0) a / t)) +
        2 * Real.logb 2 (Real.logb 2 (16 * (1 - α)) +
          Real.logb 2 (1 + lineSearchGammaInit f M α β x_star (x 0) a / t) +
          (6 * delta2Init f x_star a + 12 * lineSearchGammaInit f M α β x_star (x 0) a) / t) := by
  have hH := hf.posDef_hessianMat x_star
  have hmain := prop_line_search_repaired hf hx_star htraj
    (by rw [hB0]; exact Matrix.PosDef.one.smul ha) hα hαβ hβ1 hα_half ht
  rwa [hB0, (potentialPsi_tildeB0_and_barB0_smul_one (M := M) (x0 := x 0) hH a).1,
    lineSearchGamma_smul_one M α β hH (x 0) a] at hmain

end RepairedLineSearch

/-! ### 4. Executable Armijo–Wolfe Log-Bisection BFGS Trajectory Generator -/

section ExecutableTrajectory

variable {ι : Type*} [Fintype ι]

/-- Step size selected by log-bisection at termination index `logBisectionStopIdx`. -/
noncomputable def logBisectionEta (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x d : EuclideanSpace ℝ ι) : ℝ :=
  (logBisectionSeq f α β x d (logBisectionStopIdx f α β x d)).eta

theorem logBisectionEta_def (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ) (x d : EuclideanSpace ℝ ι) :
    logBisectionEta f α β x d =
      (logBisectionSeq f α β x d (logBisectionStopIdx f α β x d)).eta := by rfl

/-- Strict positivity `0 < logBisectionEta f α β x d`. -/
theorem logBisectionEta_pos (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ) (x d : EuclideanSpace ℝ ι) :
    0 < logBisectionEta f α β x d := logBisectionSeq_eta_pos f α β x d _

/-- Unit-step-first property: whenever `η = 1` satisfies Armijo–Wolfe, `logBisectionEta = 1`. -/
theorem logBisectionEta_eq_one_of_wolfe {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} (h1 : SatisfiesArmijoWolfeStep f α β x d 1) :
    logBisectionEta f α β x d = 1 := by
  have hidx : logBisectionStopIdx f α β x d = 0 := by
    rw [logBisectionStopIdx_def]
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le (by simpa [logBisectionSeq_zero] using h1))
  rw [logBisectionEta_def, hidx, logBisectionSeq_zero, logBisectionInit_eta]

variable [DecidableEq ι]

/-- Admissibility of `logBisectionEta f α β x (qnDir f B x)` (including `gradient f x = 0`). -/
theorem satisfiesArmijoWolfeStep_logBisectionEta {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {B : Matrix ι ι ℝ} {x_star x : EuclideanSpace ℝ ι}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (hx_star : IsMinOn f Set.univ x_star)
    (hB : B.PosDef) (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1) :
    SatisfiesArmijoWolfeStep f α β x (qnDir f B x)
      (logBisectionEta f α β x (qnDir f B x)) := by
  by_cases hg : gradient f x = 0
  · rw [qnDir_eq_zero_of_grad hg, logBisectionEta_def, logBisectionStopIdx_zero_dir,
      logBisectionSeq_zero, logBisectionInit_eta]; simp [satisfiesArmijoWolfeStep_iff]
  · exact satisfiesArmijoWolfeStep_logBisectionStopIdx
      (logBisectionSeq_terminates hf hx_star hB hg hα hαβ hβ1)

/-- Recursive state `(x_t, B_t)` of BFGS using `logBisectionEta` at every step. -/
noncomputable def bfgsLogBisectionState (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (B₀ : Matrix ι ι ℝ) : ℕ → EuclideanSpace ℝ ι × Matrix ι ι ℝ
  | 0 => (x₀, B₀)
  | t + 1 =>
    let st := bfgsLogBisectionState f α β x₀ B₀ t
    let xNext := st.1 + logBisectionEta f α β st.1 (qnDir f st.2 st.1) • qnDir f st.2 st.1
    (xNext, Optimization.bfgsUpdate st.2 (xNext - st.1).ofLp
      (gradient f xNext - gradient f st.1).ofLp)

@[simp] theorem bfgsLogBisectionState_zero (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (B₀ : Matrix ι ι ℝ) :
    bfgsLogBisectionState f α β x₀ B₀ 0 = (x₀, B₀) := by rfl

theorem bfgsLogBisectionState_succ (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (B₀ : Matrix ι ι ℝ) (t : ℕ) :
    bfgsLogBisectionState f α β x₀ B₀ (t + 1) =
      let st := bfgsLogBisectionState f α β x₀ B₀ t
      let xNext := st.1 + logBisectionEta f α β st.1 (qnDir f st.2 st.1) • qnDir f st.2 st.1
      (xNext, Optimization.bfgsUpdate st.2 (xNext - st.1).ofLp
        (gradient f xNext - gradient f st.1).ofLp) := by rfl

/-- Iterate sequence `x_t` generated by `bfgsLogBisectionState`. -/
noncomputable def bfgsLogBisectionX (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (B₀ : Matrix ι ι ℝ) (t : ℕ) : EuclideanSpace ℝ ι :=
  (bfgsLogBisectionState f α β x₀ B₀ t).1

@[simp] theorem bfgsLogBisectionX_zero (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (B₀ : Matrix ι ι ℝ) :
    bfgsLogBisectionX f α β x₀ B₀ 0 = x₀ := by rfl

/-- Hessian-approximation sequence `B_t` generated by `bfgsLogBisectionState`. -/
noncomputable def bfgsLogBisectionB (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (B₀ : Matrix ι ι ℝ) (t : ℕ) : Matrix ι ι ℝ :=
  (bfgsLogBisectionState f α β x₀ B₀ t).2

@[simp] theorem bfgsLogBisectionB_zero (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (B₀ : Matrix ι ι ℝ) :
    bfgsLogBisectionB f α β x₀ B₀ 0 = B₀ := by rfl

/-- Step-size sequence `η_t` selected by log-bisection along `bfgsLogBisectionState`. -/
noncomputable def bfgsLogBisectionEta (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (B₀ : Matrix ι ι ℝ) (t : ℕ) : ℝ :=
  logBisectionEta f α β (bfgsLogBisectionX f α β x₀ B₀ t)
    (qnDir f (bfgsLogBisectionB f α β x₀ B₀ t) (bfgsLogBisectionX f α β x₀ B₀ t))

/-- Exact equation identifying `bfgsLogBisectionEta` with `logBisectionEta`. -/
theorem eta_eq_logBisectionEta (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (B₀ : Matrix ι ι ℝ) (t : ℕ) :
    bfgsLogBisectionEta f α β x₀ B₀ t = logBisectionEta f α β
      (bfgsLogBisectionX f α β x₀ B₀ t) (qnDir f (bfgsLogBisectionB f α β x₀ B₀ t)
        (bfgsLogBisectionX f α β x₀ B₀ t)) := by rfl

theorem bfgsLogBisectionX_succ (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (B₀ : Matrix ι ι ℝ) (t : ℕ) :
    bfgsLogBisectionX f α β x₀ B₀ (t + 1) =
      bfgsLogBisectionX f α β x₀ B₀ t + bfgsLogBisectionEta f α β x₀ B₀ t •
        qnDir f (bfgsLogBisectionB f α β x₀ B₀ t) (bfgsLogBisectionX f α β x₀ B₀ t) := by rfl

theorem bfgsLogBisectionB_succ (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (B₀ : Matrix ι ι ℝ) (t : ℕ) :
    bfgsLogBisectionB f α β x₀ B₀ (t + 1) =
      Optimization.bfgsUpdate (bfgsLogBisectionB f α β x₀ B₀ t)
        (bfgsLogBisectionX f α β x₀ B₀ (t + 1) - bfgsLogBisectionX f α β x₀ B₀ t).ofLp
        (gradient f (bfgsLogBisectionX f α β x₀ B₀ (t + 1)) -
          gradient f (bfgsLogBisectionX f α β x₀ B₀ t)).ofLp := by rfl

/-- Bundled Armijo–Wolfe log-bisection BFGS trajectory `(x, B, η)`. -/
noncomputable def bfgsLogBisectionTraj (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (B₀ : Matrix ι ι ℝ) :
    (ℕ → EuclideanSpace ℝ ι) × (ℕ → Matrix ι ι ℝ) × (ℕ → ℝ) :=
  (bfgsLogBisectionX f α β x₀ B₀, bfgsLogBisectionB f α β x₀ B₀,
    bfgsLogBisectionEta f α β x₀ B₀)

theorem bfgsLogBisectionTraj_def (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (B₀ : Matrix ι ι ℝ) : bfgsLogBisectionTraj f α β x₀ B₀ =
      (bfgsLogBisectionX f α β x₀ B₀, bfgsLogBisectionB f α β x₀ B₀,
        bfgsLogBisectionEta f α β x₀ B₀) := by rfl

/-- `bfgsLogBisectionTraj` satisfies `IsArmijoWolfeBFGS` when `f` is strictly convex and
strongly self-concordant with minimizer `x_*`, `B₀.PosDef`, and `0 < α < β < 1`. -/
theorem isArmijoWolfeBFGS_bfgsLogBisectionTraj {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x_star x₀ : EuclideanSpace ℝ ι} {B₀ : Matrix ι ι ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (hx_star : IsMinOn f Set.univ x_star)
    (hB0 : B₀.PosDef) (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1) :
    IsArmijoWolfeBFGS f α β (bfgsLogBisectionX f α β x₀ B₀)
      (bfgsLogBisectionB f α β x₀ B₀) (bfgsLogBisectionEta f α β x₀ B₀) := by
  let x := bfgsLogBisectionX f α β x₀ B₀; let B := bfgsLogBisectionB f α β x₀ B₀
  let η := bfgsLogBisectionEta f α β x₀ B₀
  have hinv : ∀ t : ℕ, (B t).PosDef ∧
      SatisfiesArmijoWolfeStep f α β (x t) (qnDir f (B t) (x t)) (η t) := fun t ↦ by
    induction t with
    | zero => exact ⟨hB0, satisfiesArmijoWolfeStep_logBisectionEta hf hx_star hB0 hα hαβ hβ1⟩
    | succ k ih =>
      rcases ih with ⟨hBk, hstep⟩
      have hBk1 : (B (k + 1)).PosDef := by
        change (bfgsLogBisectionB f α β x₀ B₀ (k + 1)).PosDef; rw [bfgsLogBisectionB_succ]
        by_cases hg : (gradient f (x k)).ofLp = 0
        · have hxk1 : x (k + 1) = x k := by
            change bfgsLogBisectionX f α β x₀ B₀ (k + 1) = _
            rw [bfgsLogBisectionX_succ, qnDir_eq_zero_of_grad ((WithLp.ofLp_eq_zero _).mp hg)]
            simp [x]
          rw [show bfgsLogBisectionX f α β x₀ B₀ (k + 1) - bfgsLogBisectionX f α β x₀ B₀ k = 0
            from by simp [x, hxk1], WithLp.ofLp_zero, Optimization.bfgsUpdate_def]
          simpa using hBk
        · have hgd : ⟪gradient f (x k), qnDir f (B k) (x k)⟫_ℝ < 0 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, qnDir_ofLp,
              dotProduct_comm]
            exact Optimization.dotProduct_neg_inv_mulVec_lt_zero hBk hg
          have hηk := logBisectionEta_pos f α β (x k) (qnDir f (B k) (x k))
          have hxk1 : x (k + 1) = x k + η k • qnDir f (B k) (x k) :=
            bfgsLogBisectionX_succ f α β x₀ B₀ k
          have hs_eq : x (k + 1) - x k = η k • qnDir f (B k) (x k) := by
            rw [hxk1, add_sub_cancel_left]
          have hs_ne : (x (k + 1) - x k).ofLp ≠ 0 := by
            rw [hs_eq, WithLp.ofLp_smul]; exact smul_ne_zero hηk.ne' fun h0 ↦ by
              rw [(WithLp.ofLp_eq_zero _).mp h0, inner_zero_right] at hgd; exact lt_irrefl 0 hgd
          have hys_pos : 0 < (gradient f (x (k + 1)) - gradient f (x k)).ofLp ⬝ᵥ
              (x (k + 1) - x k).ofLp := by
            have hcurv := (satisfiesArmijoWolfeStep_iff.mp hstep).2
            rw [← star_trivial (gradient f (x (k + 1)) - gradient f (x k)).ofLp, dotProduct_comm,
              ← EuclideanSpace.inner_eq_star_dotProduct, hs_eq, inner_smul_right, inner_sub_left,
              hxk1]
            exact mul_pos hηk (lt_of_lt_of_le (mul_pos (sub_pos.mpr hβ1) (neg_pos.mpr hgd))
              (by linarith))
          exact Optimization.posDef_bfgsUpdate hBk hs_ne hys_pos
      exact ⟨hBk1, satisfiesArmijoWolfeStep_logBisectionEta hf hx_star hBk1 hα hαβ hβ1⟩
  rw [isArmijoWolfeBFGS_def, isBFGSTrajectory_def]
  exact ⟨fun t ↦ ⟨logBisectionEta_pos f α β (x t) (qnDir f (B t) (x t)),
    bfgsLogBisectionX_succ f α β x₀ B₀ t, bfgsLogBisectionB_succ f α β x₀ B₀ t⟩,
    fun t ↦ (hinv t).2⟩

/-- `bfgsLogBisectionTraj` satisfies the unit-step-first selection rule `IsUnitStepFirst`. -/
theorem isUnitStepFirst_bfgsLogBisectionTraj (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (B₀ : Matrix ι ι ℝ) :
    IsUnitStepFirst f α β (bfgsLogBisectionX f α β x₀ B₀)
      (bfgsLogBisectionB f α β x₀ B₀) (bfgsLogBisectionEta f α β x₀ B₀) := by
  rw [isUnitStepFirst_def]; exact fun _ h1 ↦ logBisectionEta_eq_one_of_wolfe h1

end ExecutableTrajectory

/-! ### 5. Proposition 5.1 Counterexamples -/

section Proposition51Counterexamples

/-- Numerical counterexample refuting the inequality at `main.tex:1256-1260` (`arXiv:2507.00361v2`),
`log₂(16(1 - α)) + log₂(1 + S / t) + (6 Ψ + 12 S) / t ≤`
`log₂(16(1 - α)) + log₂(1 + (6 Ψ + 14 S) / t)`, at `α = 1/4, β = 1/2, Ψ = 1, S = 0, t = 1`. -/
theorem line1240_ineq_counterexample : ∃ (α β Ψ S : ℝ) (t : ℕ), 0 < α ∧ α < β ∧ β < 1 ∧
    α < 1 / 2 ∧ 0 ≤ Ψ ∧ 0 ≤ S ∧ 1 ≤ t ∧
    ¬ (Real.logb 2 (16 * (1 - α)) + Real.logb 2 (1 + S / t) + (6 * Ψ + 12 * S) / t ≤
        Real.logb 2 (16 * (1 - α)) + Real.logb 2 (1 + (6 * Ψ + 14 * S) / t)) := by
  refine ⟨1 / 4, 1 / 2, 1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, le_rfl, ?_⟩
  have hlog7 : Real.logb 2 7 < 6 := by
    rw [Real.logb, div_lt_iff₀ (Real.log_pos one_lt_two)]
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num) (by norm_num : (7 : ℝ) < 2 ^ 6)
  norm_num; linarith

private lemma halfSq_eq_halfNormSq2D :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ x.ofLp)) =
      Optimization.halfNormSq2D := by
  ext x; rw [Optimization.halfNormSq2D_def, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma isStrictlyConvex_halfSq : IsStrictlyConvexStronglySelfConcordant
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ x.ofLp)) 1 :=
  halfSq_eq_halfNormSq2D ▸ IsStrictlyConvexStronglySelfConcordant.of_isStronglySelfConcordant
    Optimization.isStronglySelfConcordant_halfNormSq2D Optimization.strictConvexOn_halfNormSq2D

private lemma isMinOn_halfSq_zero :
    IsMinOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ x.ofLp)) Set.univ 0 := by
  intro y _; change (1 / 2 : ℝ) * ((0 : EuclideanSpace ℝ (Fin 2)).ofLp ⬝ᵥ 0) ≤
    (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ y.ofLp)
  rw [congrFun halfSq_eq_halfNormSq2D y, Optimization.halfNormSq2D_def]; simp

private lemma log_two_lt_one : Real.log 2 < 1 := by
  simpa only [Real.log_exp] using Real.log_lt_log (by norm_num)
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (2 : ℝ) < Real.exp 1)

private lemma potentialPsi_smul_one_fin_two (c : ℝ) :
    potentialPsi (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 2 * (c - 1 - Real.log c) := by
  rw [potentialPsi_def, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, Real.log_pow]; push_cast; ring

private lemma delta2Init_halfSq_le (N : ℕ) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ x.ofLp)
    delta2Init f 0 (((2 : ℝ) ^ (2 ^ N))⁻¹) ≤ (2 : ℝ) ^ (N + 1) := by
  intro f; set a : ℝ := ((2 : ℝ) ^ (2 ^ N))⁻¹
  have ha_lt1 : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rw [delta2Init_def, show f = _ from halfSq_eq_halfNormSq2D,
    Optimization.hessianMat_halfNormSq2D, inv_one, potentialPsi_smul_one_fin_two a]
  have hlog_a : -Real.log a = (2 : ℝ) ^ N * Real.log 2 := by simp [a, Real.log_inv, Real.log_pow]
  nlinarith [log_two_lt_one, show 0 < (2 : ℝ) ^ N by positivity, (pow_succ' (2 : ℝ) N).symm]

private lemma scaledGap_halfSq_witness {u : ℝ} (hu : 0 < u) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ x.ofLp)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt (8 * Conic.nesterovOmega u), 0]
    x₀ ≠ 0 ∧ scaledGap f 1 0 x₀ = 2 * u := by
  intro f x₀; have hω := Conic.nesterovOmega_pos hu; refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp only [x₀, Matrix.cons_val_zero, WithLp.ofLp_zero, Pi.zero_apply] at h00
    exact (Real.sqrt_pos.mpr (by positivity : 0 < 8 * Conic.nesterovOmega u)).ne' h00
  · have hdot : x₀.ofLp ⬝ᵥ x₀.ofLp = 8 * Conic.nesterovOmega u := by
      rw [dotProduct, Fin.sum_univ_two]
      simpa [x₀] using Real.mul_self_sqrt (by positivity : 0 ≤ 8 * Conic.nesterovOmega u)
    rw [scaledGap_def, suboptimalityGap_def, show f x₀ = 4 * Conic.nesterovOmega u from by
        dsimp [f]; rw [hdot]; ring, show f 0 = 0 by simp [f], sub_zero, one_pow, one_mul,
      show 4 * Conic.nesterovOmega u / 4 = Conic.nesterovOmega u by ring,
      nesterovOmegaInv_nesterovOmega hu.le]

private lemma lineSearchGammaInit_halfSq_le {N : ℕ} (hN : 6 ≤ N) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ x.ofLp)
    let u : ℝ := ((2 : ℝ) ^ (N + 1))⁻¹; let a : ℝ := ((2 : ℝ) ^ (2 ^ N))⁻¹
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt (8 * Conic.nesterovOmega u), 0]
    lineSearchGammaInit f 1 (1 / 4) (1 / 2) 0 x₀ a ≤ 4 := by
  intro f u a x₀; have hu : 0 < u := by positivity
  have hD0 : scaledGap f 1 0 x₀ = ((2 : ℝ) ^ N)⁻¹ := by
    rw [(scaledGap_halfSq_witness hu).2]; dsimp [u]; rw [pow_succ', mul_inv]; ring
  have hD0_le : scaledGap f 1 0 x₀ ≤ 1 / 64 := hD0 ▸ (inv_le_inv₀ (by positivity)
    (by norm_num)).mpr ((by norm_num : (64 : ℝ) = 2 ^ 6).trans_le
      (pow_le_pow_right₀ one_lt_two.le hN)) |>.trans (by norm_num)
  set c : ℝ := a / (1 + scaledGap f 1 0 x₀)
  have hc_lt1 : c ≤ 1 := (div_le_one (by linarith [scaledGap_nonneg f 1 0 x₀])).mpr <|
    by have : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
       linarith [scaledGap_nonneg f 1 0 x₀]
  have hlog_c : -Real.log c ≤ (2 : ℝ) ^ N + 1 := by
    rw [show c = a / (1 + scaledGap f 1 0 x₀) from rfl, Real.log_div
      (by positivity : (0 : ℝ) < a).ne' (by linarith [scaledGap_nonneg f 1 0 x₀]), neg_sub]
    have h1 : -Real.log a = (2 : ℝ) ^ N * Real.log 2 := by simp [a, Real.log_inv, Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos (by linarith [scaledGap_nonneg f 1 0 x₀] :
      0 < 1 + scaledGap f 1 0 x₀)
    nlinarith [log_two_lt_one, show 0 < (2 : ℝ) ^ N by positivity]
  have hΔ1 : delta1Init f 1 0 x₀ a ≤ 2 * (2 : ℝ) ^ N + 2 := by
    rw [delta1Init_def, show Optimization.hessianMat f 0 = 1 from by
      rw [show f = _ from halfSq_eq_halfNormSq2D, Optimization.hessianMat_halfNormSq2D],
      inv_one, potentialPsi_smul_one_fin_two c]; nlinarith
  have hterm1 : scaledGap f 1 0 x₀ * delta1Init f 1 0 x₀ a ≤ 2 + 1 / 32 := by
    have hmul := mul_le_mul_of_nonneg_left hΔ1 (scaledGap_nonneg f 1 0 x₀)
    rw [hD0, show ((2 : ℝ) ^ N)⁻¹ * (2 * (2 : ℝ) ^ N + 2) = 2 + 2 * ((2 : ℝ) ^ N)⁻¹ by
      field_simp [(by positivity : (2 : ℝ) ^ N ≠ 0)]] at hmul
    rw [hD0] at hD0_le ⊢; linarith
  have hterm2 : scaledGap f 1 0 x₀ *
      (3 * (1 + scaledGap f 1 0 x₀) ^ 2 / ((1 / 4 : ℝ) * (1 - 1 / 2))) ≤ 25 / 64 := by
    have h24 : 3 * (1 + scaledGap f 1 0 x₀) ^ 2 / ((1 / 4 : ℝ) * (1 - 1 / 2)) ≤ 25 := by
      rw [show 3 * (1 + scaledGap f 1 0 x₀) ^ 2 / ((1 / 4 : ℝ) * (1 - 1 / 2)) =
        24 * (1 + scaledGap f 1 0 x₀) ^ 2 by ring]
      nlinarith [scaledGap_nonneg f 1 0 x₀]
    exact (mul_le_mul hD0_le h24 (by positivity) (by norm_num)).trans_eq (by norm_num)
  rw [lineSearchGammaInit_def, mul_add]; linarith

private lemma logBisectionStopIdx_halfSq_ge {N : ℕ} (hN : 1 ≤ N) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x₀ ≠ 0) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ x.ofLp)
    let a : ℝ := ((2 : ℝ) ^ (2 ^ N))⁻¹
    N ≤ logBisectionStopIdx f (1 / 4) (1 / 2) x₀ (qnDir f (a • 1) x₀) := by
  intro f a; have ha_pos : 0 < a := by positivity
  have hgrad_x0 : gradient f x₀ = x₀ := by
    rw [show f = _ from halfSq_eq_halfNormSq2D, Optimization.gradient_halfNormSq2D]
  have hd_eq : qnDir f (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x₀ = (-a⁻¹) • x₀ := by
    let _ : Invertible a := invertibleOfNonzero ha_pos.ne'
    have hinv : (a • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = a⁻¹ • 1 := by
      rw [Matrix.inv_smul 1 a (by simp), inv_one, invOf_eq_inv]
    ext i; simp [qnDir_def, hgrad_x0, hinv, Matrix.smul_mulVec]
  have hfx0_pos : 0 < f x₀ := by
    rw [show f = _ from halfSq_eq_halfNormSq2D, Optimization.halfNormSq2D_def]
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hx0))
  have hfail : ∀ {η : ℝ}, (3 / 2 : ℝ) * a < η →
      ¬ SatisfiesArmijoStep f (1 / 4) x₀ (qnDir f (a • 1) x₀) η := fun {η} hη_gt harm ↦ by
    rw [satisfiesArmijoStep_iff, hd_eq] at harm; rcases harm with ⟨hη_pos, hle⟩
    have hf_step : f (x₀ + η • ((-a⁻¹) • x₀)) = (1 - η / a) ^ 2 * f x₀ := by
      rw [show x₀ + η • ((-a⁻¹) • x₀) = (1 - η / a) • x₀ by ext i; simp [div_eq_mul_inv]; ring,
        show f = _ from halfSq_eq_halfNormSq2D, Optimization.halfNormSq2D_def,
        Optimization.halfNormSq2D_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hinner : ⟪gradient f x₀, (-a⁻¹) • x₀⟫_ℝ = (-2 / a) * f x₀ := by
      rw [hgrad_x0, inner_smul_right, real_inner_self_eq_norm_sq,
        show f = _ from halfSq_eq_halfNormSq2D, Optimization.halfNormSq2D_def]; ring
    rw [hf_step, hinner] at hle
    have hquad : (1 - η / a) ^ 2 ≤ 1 - (1 / 2 : ℝ) * (η / a) := le_of_mul_le_mul_right (by
      linarith [show f x₀ + 1 / 4 * η * ((-2 / a) * f x₀) = (1 - 1 / 2 * (η / a)) * f x₀ by
        field_simp [ha_pos.ne']; ring]) hfx0_pos
    nlinarith [mul_pos (div_pos hη_pos ha_pos)
      (by linarith [(lt_div_iff₀ ha_pos).mpr hη_gt] : 0 < η / a - 3 / 2)]
  have hpow_gt : ∀ j < N, (3 / 2 : ℝ) * a < (1 / 2 : ℝ) ^ (2 ^ j - 1) := fun j hj ↦ by
    refine (by linarith : (3 / 2 : ℝ) * a < 4 * a).trans_le ?_
    have hexp : 2 + (2 ^ j - 1) ≤ 2 ^ N := by
      have := Nat.one_le_two_pow (n := j)
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : j ≤ N - 1)
      rw [show N = (N - 1) + 1 by omega, pow_succ']; omega
    have hpow2 := (by rw [pow_add]; norm_num : (4 : ℝ) * (2 : ℝ) ^ (2 ^ j - 1) =
      (2 : ℝ) ^ (2 + (2 ^ j - 1))).trans_le (pow_le_pow_right₀ one_lt_two.le hexp)
    rw [one_div, inv_pow]; dsimp [a]; rw [mul_inv_le_iff₀ (by positivity)]
    exact ((le_div_iff₀ (by positivity)).mpr hpow2).trans_eq (by ring)
  have hnot_arm : ∀ j ≤ N, ∀ i < j, ¬ SatisfiesArmijoStep f (1 / 4) x₀ (qnDir f (a • 1) x₀)
      (logBisectionSeq f (1 / 4) (1 / 2) x₀ (qnDir f (a • 1) x₀) i).eta := fun j hj ↦ by
    induction j with
    | zero => exact fun _ hi ↦ (Nat.not_lt_zero _ hi).elim
    | succ m ih =>
      intro i hi; have hprev := ih (Nat.le_of_succ_le hj)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
      · exact hprev i him
      · rcases Nat.eq_zero_or_pos i with rfl | hp
        · rw [logBisectionSeq_zero, logBisectionInit_eta]
          exact hfail (by simpa using hpow_gt 0 (by omega))
        · rw [congrArg LogBisectionState.eta (logBisectionSeq_of_forall_not_armijo hp hprev)]
          exact hfail (hpow_gt i (by omega))
  have hterm := satisfiesArmijoWolfeStep_logBisectionStopIdx (logBisectionSeq_terminates
    (α := 1 / 4) (β := 1 / 2) isStrictlyConvex_halfSq isMinOn_halfSq_zero
    (Matrix.PosDef.one.smul ha_pos) (by rw [hgrad_x0]; exact hx0)
    (by norm_num) (by norm_num) (by norm_num))
  rw [satisfiesArmijoWolfeStep_def] at hterm; by_contra! hlt
  exact hnot_arm N le_rfl _ hlt hterm.1

/-- Genuine-carrier counterexample refuting the `log log` bound even on `f(x) = (1/2) ‖x‖²` in
`ℝ²` (`M = 1`, `α = 1/4`, `β = 1/2`, `t = 1`). -/
theorem prop_line_search_log_log_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ x.ofLp)
    IsStrictlyConvexStronglySelfConcordant f 1 ∧
      IsMinOn f Set.univ (0 : EuclideanSpace ℝ (Fin 2)) ∧
      ∀ C > 0, ∀ K > 0, ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (a : ℝ), 0 < a ∧
        let B₀ := a • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        let traj := bfgsLogBisectionTraj f (1 / 4) (1 / 2) x₀ B₀
        let x := traj.1; let B := traj.2.1; let η := traj.2.2
        B 0 = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ (B 0).PosDef ∧
        IsArmijoWolfeBFGS f (1 / 4) (1 / 2) x B η ∧ IsUnitStepFirst f (1 / 4) (1 / 2) x B η ∧
        (∀ i : ℕ, η i = logBisectionEta f (1 / 4) (1 / 2) (x i) (qnDir f (B i) (x i))) ∧
        C * (1 + Real.log (1 + K * lineSearchGammaInit f 1 (1 / 4) (1 / 2) 0 x₀ a / 1) +
          Real.log (1 + Real.log (1 + (delta2Init f 0 a +
            K * lineSearchGammaInit f 1 (1 / 4) (1 / 2) 0 x₀ a) / 1))) <
          avgLineSearchCount f (1 / 4) (1 / 2) x B 1 := by
  intro f; refine ⟨isStrictlyConvex_halfSq, isMinOn_halfSq_zero, fun C hC K hK ↦ ?_⟩
  let B₀_const : ℝ := 2 + Real.log (2 + 4 * K); let R : ℝ := 2 * C + 1
  let M₀ : ℝ := C * (1 + Real.log (1 + 4 * K) + Real.log R + B₀_const / R)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 6 (2 * M₀))
  have hN6 : 6 ≤ N := Nat.le_of_lt (Nat.cast_lt.mp ((le_max_left 6 (2 * M₀)).trans_lt hN_gt))
  have hN_M0 : 2 * M₀ < N := (le_max_right 6 (2 * M₀)).trans_lt hN_gt
  let u : ℝ := ((2 : ℝ) ^ (N + 1))⁻¹; let a : ℝ := ((2 : ℝ) ^ (2 ^ N))⁻¹
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt (8 * Conic.nesterovOmega u), 0]
  have ha_pos : 0 < a := by positivity
  have hx0_ne : x₀ ≠ 0 := (scaledGap_halfSq_witness (by positivity : 0 < u)).1
  refine ⟨x₀, a, ha_pos, rfl, Matrix.PosDef.one.smul ha_pos,
    isArmijoWolfeBFGS_bfgsLogBisectionTraj isStrictlyConvex_halfSq isMinOn_halfSq_zero
      (Matrix.PosDef.one.smul ha_pos) (by norm_num) (by norm_num) (by norm_num),
    isUnitStepFirst_bfgsLogBisectionTraj f (1 / 4) (1 / 2) x₀ (a • 1),
    fun i ↦ eta_eq_logBisectionEta f (1 / 4) (1 / 2) x₀ (a • 1) i, ?_⟩
  set Gtilde := lineSearchGammaInit f 1 (1 / 4) (1 / 2) 0 x₀ a; set D2 := delta2Init f 0 a
  have hH := isStrictlyConvex_halfSq.posDef_hessianMat 0
  have hΓ_nn : 0 ≤ Gtilde := lineSearchGammaInit_nonneg hH ha_pos (by norm_num) (by norm_num)
  have hΓ_le : Gtilde ≤ 4 := lineSearchGammaInit_halfSq_le hN6
  have hΔ2_nn : 0 ≤ D2 := by
    dsimp [D2]; rw [delta2Init_def]
    exact potentialPsi_nonneg ((Matrix.PosDef.inv hH).smul ha_pos)
  have hΔ2_le : D2 ≤ (2 : ℝ) ^ (N + 1) := delta2Init_halfSq_le N
  have hlog1 : Real.log (1 + K * Gtilde / 1) ≤ Real.log (1 + 4 * K) := Real.log_le_log
    (by rw [div_one]; linarith [mul_nonneg hK.le hΓ_nn]) (by rw [div_one]; nlinarith)
  have hinner_ge1 : 1 ≤ 1 + (D2 + K * Gtilde) / 1 := by
    rw [div_one]; linarith [mul_nonneg hK.le hΓ_nn]
  have hlog_mid : 1 + Real.log (1 + (D2 + K * Gtilde) / 1) ≤ B₀_const + (N : ℝ) := by
    have h2N1 : (1 : ℝ) ≤ (2 : ℝ) ^ (N + 1) := one_le_pow₀ (by norm_num)
    have h1 := Real.log_le_log (by linarith)
      (by rw [div_one]; nlinarith : 1 + (D2 + K * Gtilde) / 1 ≤ (2 + 4 * K) * (2 : ℝ) ^ (N + 1))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1; push_cast at h1
    nlinarith [log_two_lt_one, show (0 : ℝ) ≤ N + 1 by positivity]
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hB0N_pos : 0 < B₀_const + (N : ℝ) := by
    have := Real.log_pos (by linarith : 1 < 2 + 4 * K); dsimp [B₀_const]; positivity
  have hlog_outer : Real.log (1 + Real.log (1 + (D2 + K * Gtilde) / 1)) ≤
      Real.log R + B₀_const / R + (N : ℝ) / R := by
    have h1 := (Real.log_le_log (by linarith [Real.log_nonneg hinner_ge1]) hlog_mid).trans_eq <|
      by rw [← mul_div_cancel₀ (B₀_const + (N : ℝ)) hR_pos.ne',
        Real.log_mul hR_pos.ne' (div_pos hB0N_pos hR_pos).ne']
    linarith [(Real.log_le_sub_one_of_pos (div_pos hB0N_pos hR_pos)).trans_eq
      (by ring : (B₀_const + (N : ℝ)) / R - 1 = B₀_const / R + (N : ℝ) / R - 1)]
  have hCR : C / R ≤ 1 / 2 := by dsimp [R]; rw [div_le_div_iff₀ hR_pos two_pos]; linarith
  have hRHS_bound : C * (1 + Real.log (1 + K * Gtilde / 1) +
      Real.log (1 + Real.log (1 + (D2 + K * Gtilde) / 1))) ≤ M₀ + (N : ℝ) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith [hlog1, hlog_outer] :
      1 + Real.log (1 + K * Gtilde / 1) + Real.log (1 + Real.log (1 + (D2 + K * Gtilde) / 1)) ≤
        1 + Real.log (1 + 4 * K) + Real.log R + B₀_const / R + (N : ℝ) / R) hC.le
    have h2 := mul_le_mul_of_nonneg_right hCR (Nat.cast_nonneg N)
    have h3 : C * (1 + Real.log (1 + 4 * K) + Real.log R + B₀_const / R + (N : ℝ) / R) =
        M₀ + (C / R) * N := by dsimp [M₀]; ring
    linarith
  have hLHS_ge : (N : ℝ) + 1 ≤ avgLineSearchCount f (1 / 4) (1 / 2)
      (bfgsLogBisectionTraj f (1 / 4) (1 / 2) x₀ (a • 1)).1
      (bfgsLogBisectionTraj f (1 / 4) (1 / 2) x₀ (a • 1)).2.1 1 := by
    rw [avgLineSearchCount_def, Finset.range_one, Finset.sum_singleton, Nat.cast_one, div_one,
      bfgsLogBisectionTraj_def]
    change (N : ℝ) + 1 ≤ (logBisectionCount f (1 / 4) (1 / 2) x₀ (qnDir f (a • 1) x₀) : ℝ)
    rw [logBisectionCount_eq_stopIdx_add_one]; push_cast
    linarith [Nat.cast_le (α := ℝ).mpr (logBisectionStopIdx_halfSq_ge (N := N) (by omega) hx0_ne)]
  linarith

/-- Genuine-carrier counterexample refuting the general `B₀ ∈ 𝕊ᵈ₊₊` `v2` statement of
Proposition 5.1 (`\label{prop:line_search}`, `main.tex:428-434` of `arXiv:2507.00361v2`) on
`f(x) = (1/2) ‖x‖²` in `ℝ²` (`M = 1`, `α = 1/4`, `β = 1/2`, `t = 1`). -/
theorem prop_line_search_general_log_log_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ x.ofLp)
    IsStrictlyConvexStronglySelfConcordant f 1 ∧
      IsMinOn f Set.univ (0 : EuclideanSpace ℝ (Fin 2)) ∧
      ∀ C > 0, ∀ K > 0, ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (B₀ : Matrix (Fin 2) (Fin 2) ℝ),
        B₀.PosDef ∧
        let traj := bfgsLogBisectionTraj f (1 / 4) (1 / 2) x₀ B₀
        let x := traj.1; let B := traj.2.1; let η := traj.2.2
        IsArmijoWolfeBFGS f (1 / 4) (1 / 2) x B η ∧ IsUnitStepFirst f (1 / 4) (1 / 2) x B η ∧
        (∀ i : ℕ, η i = logBisectionEta f (1 / 4) (1 / 2) (x i) (qnDir f (B i) (x i))) ∧
        C * (1 + Real.log (1 + K * lineSearchGamma f 1 (1 / 4) (1 / 2) 0 x₀ B₀ / 1) +
          Real.log (1 + Real.log (1 + (potentialPsi (tildeB0 f 0 B₀) +
            K * lineSearchGamma f 1 (1 / 4) (1 / 2) 0 x₀ B₀) / 1))) <
          avgLineSearchCount f (1 / 4) (1 / 2) x B 1 := by
  intro f
  obtain ⟨hf, hmin, hce⟩ := prop_line_search_log_log_counterexample
  refine ⟨hf, hmin, fun C hC K hK ↦ ?_⟩
  obtain ⟨x₀, a, ha, _, hB0, haw, hunit, heta, hlt⟩ := hce C hC K hK
  have hH : (Optimization.hessianMat f 0).PosDef := hf.posDef_hessianMat 0
  refine ⟨x₀, a • (1 : Matrix (Fin 2) (Fin 2) ℝ), hB0, haw, hunit, heta, ?_⟩
  rwa [lineSearchGamma_smul_one 1 (1 / 4) (1 / 2) hH x₀ a,
    (potentialPsi_tildeB0_and_barB0_smul_one (M := 1) (x0 := x₀) hH a).1]

end Proposition51Counterexamples

end Papers.arxiv_2507_00361
