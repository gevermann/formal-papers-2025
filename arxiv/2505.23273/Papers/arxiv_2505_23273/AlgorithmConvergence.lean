/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan
   Liu, "Robust sparse phase retrieval: statistical guarantee, optimality theory and convergent
   algorithm", arXiv:2505.23273, https://arxiv.org/abs/2505.23273, DOI:
   https://doi.org/10.1088/1361-6420/ae5e02. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23273.Optimality

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Majorization–Minimization Algorithm, Subsequence Convergence, and Semialgebraicity

This module formalizes Section 5.1, Theorem 5.3 (`\label{conv-sub}`), real lifting, Lemma 5.4
(`\label{huber-semialg}`), and Appendix B (`\label{fkdec}`) of
`IP2025.tex`:

1. **MM iteration step, Armijo backtracking (`\label{MM}`, `\label{iter}`, `\label{armijo}`),
   Lemma 5.1 (`\label{armi1}`), and Appendix B (`\label{fkdec}`)**:
   `mmStep`, `armijoCond`, `armijoMaxIndex`, `huberPRObjective_sub_mmStep_ge`,
   `exists_armijoExponent_le`, `armijoExponent`, `armijoStepSize`, `mmSeq`, and the disproof
   `not_armijo_with_L_plus_delta_bound` showing why $\tau \le (L + 2\delta)^{-1}$ (rather than
   Appendix B's $(L + \delta)^{-1}$) is required for `(\ref{armijo})`.
2. **Boundedness of iterates and uniform step-size bounds (Lemma 5.2, `\label{xktaukbound}`)**:
   `huberPRObjective_mmSeq_succ_le`, `huberPRObjective_mmSeq_antitone`, `mmSeq_mem_sublevelSet`,
   and `mmStepSize_mem_Icc`.
3. **Subsequence convergence (Theorem 5.3, `\label{conv-sub}`)**:
   `tendsto_huberPRObjective_mmSeq_of_mapClusterPt`, `summable_norm_mmSeq_succ_sub_sq`,
   `tendsto_norm_mmSeq_succ_sub_zero`, and `mem_halfThreshSet_of_mapClusterPt`.
4. **Real lifting and semialgebraicity (Lemma 5.4, `\label{huber-semialg}`)**:
   `complexToRealVec`, `realToComplexVec`, `complexLiftQuadMat`, `complexLiftCoordProj`,
   `normSq_inner_complex_eq_quadForm`, `halfNormPow_complex_eq_sum_norm_rpow`,
   `isSemialgebraicEReal_huberScore`, `isSemialgebraicEReal_norm_linearMap_rpow_half`, and the
   semialgebraic Kurdyka–Łojasiewicz theorems for the real and real-lifted complex objectives.

## Main declarations

* `Papers.«arxiv-2505.23273».mmStep`, `Papers.«arxiv-2505.23273».armijoCond`,
  `Papers.«arxiv-2505.23273».armijoMaxIndex`, `Papers.«arxiv-2505.23273».armijoExponent`,
  `Papers.«arxiv-2505.23273».armijoStepSize`, `Papers.«arxiv-2505.23273».mmSeq`,
  `Papers.«arxiv-2505.23273».mmStepSize`
* `Papers.«arxiv-2505.23273».huberPRObjective_sub_mmStep_ge`,
  `Papers.«arxiv-2505.23273».exists_armijoExponent_le`,
  `Papers.«arxiv-2505.23273».not_armijo_with_L_plus_delta_bound`
* `Papers.«arxiv-2505.23273».huberPRObjective_mmSeq_antitone`,
  `Papers.«arxiv-2505.23273».mmSeq_mem_sublevelSet`,
  `Papers.«arxiv-2505.23273».mmStepSize_mem_Icc`
* `Papers.«arxiv-2505.23273».tendsto_huberPRObjective_mmSeq_of_mapClusterPt`,
  `Papers.«arxiv-2505.23273».summable_norm_mmSeq_succ_sub_sq`,
  `Papers.«arxiv-2505.23273».tendsto_norm_mmSeq_succ_sub_zero`,
  `Papers.«arxiv-2505.23273».mem_halfThreshSet_of_mapClusterPt`
* `Papers.«arxiv-2505.23273».complexToRealVec`, `Papers.«arxiv-2505.23273».realToComplexVec`,
  `Papers.«arxiv-2505.23273».complexLiftQuadMat`, `Papers.«arxiv-2505.23273».complexLiftCoordProj`,
  `Papers.«arxiv-2505.23273».isSemialgebraicEReal_huberScore`,
  `Papers.«arxiv-2505.23273».isSemialgebraicEReal_norm_linearMap_rpow_half`

## Source correspondence

Anchored to `IP2025.tex` (Section 5.1, Theorem 5.3, Lemma 5.4,
lines 1050–1263, and Appendix B, lines 2072–2112):

* Algorithm 1 (`\label{MM}`, `\label{iter}`, `\label{armijo}`, lines 1051–1079): `mmStep`,
  `armijoCond`, `armijoExponent`, `armijoStepSize`, `mmSeq`, `mmStepSize`.
* Lemma 5.1 (`\label{armi1}`, lines 1091–1099) & Appendix B (`\label{fkdec}`, lines 2072–2112):
  `armijoMaxIndex`, `huberPRObjective_sub_mmStep_ge`, `exists_armijoExponent_le`,
  `not_armijo_with_L_plus_delta_bound`.
* Lemma 5.2 (`\label{xktaukbound}`, lines 1108–1116): `huberPRObjective_mmSeq_succ_le`,
  `huberPRObjective_mmSeq_antitone`, `mmSeq_mem_sublevelSet`, `mmStepSize_mem_Icc`.
* Theorem 5.3 (`\label{conv-sub}`, lines 1121–1162):
  `tendsto_huberPRObjective_mmSeq_of_mapClusterPt`, `summable_norm_mmSeq_succ_sub_sq`,
  `tendsto_norm_mmSeq_succ_sub_zero`, `mem_halfThreshSet_of_mapClusterPt`.
* Real lifting & Lemma 5.4 (`\label{huber-semialg}`, lines 1175–1263): `complexToRealVec`,
  `realToComplexVec`, `complexLiftQuadMat`, `complexLiftCoordProj`,
  `normSq_inner_complex_eq_quadForm`, `halfNormPow_complex_eq_sum_norm_rpow`,
  `isSemialgebraicEReal_huberScore`, `isSemialgebraicEReal_norm_linearMap_rpow_half`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

namespace Papers.arxiv_2505_23273

/-! ### 1. Algorithm 1: MM Iteration, Armijo Backtracking, and Lemma 5.1 -/

section ArmijoLineSearch

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Single Majorization–Minimization (MM) update with step size $\tau > 0$:
$\mathbf{x}^+(\tau) = \mathcal{H}_{2\lambda\tau}(\mathbf{x} - 2\tau g(\mathbf{x}))$
(`Algorithm 1`, line 1062, and Appendix B, line 2092). -/
noncomputable def mmStep {n p : ℕ} (α lam τ : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x : EuclideanSpace 𝕜 (Fin p)) : EuclideanSpace 𝕜 (Fin p) :=
  halfThreshVec (2 * lam * τ) (x - (2 * τ : 𝕜) • huberPRGrad α a b x)

/-- Definitional unfolding of `mmStep`. -/
theorem mmStep_def {n p : ℕ} (α lam τ : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x : EuclideanSpace 𝕜 (Fin p)) :
    mmStep α lam τ a b x =
      halfThreshVec (2 * lam * τ) (x - (2 * τ : 𝕜) • huberPRGrad α a b x) := rfl

/-- Armijo-type sufficient-decrease condition `(\ref{armijo})` (line 1066) at backtracking
exponent $j \in \mathbb{N}$ ($\tau = \gamma\beta^j$). -/
def armijoCond {n p : ℕ} (α lam δ γ β : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x : EuclideanSpace 𝕜 (Fin p)) (j : ℕ) : Prop :=
  huberPRObjective α lam a b (mmStep α lam (γ * β ^ j) a b x) ≤
    huberPRObjective α lam a b x - δ * ‖mmStep α lam (γ * β ^ j) a b x - x‖ ^ 2

/-- Unified Lipschitz constant
$L = \frac{4}{n}\sum_{i=1}^n (\alpha + 2r^2\|\mathbf{a}_i\|^2)\|\mathbf{a}_i\|^2$ on $B_r$. -/
noncomputable def unifiedLipConst {n p : ℕ} (α r : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) : ℝ :=
  (4 / (n : ℝ)) * ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2

theorem unifiedLipConst_def {n p : ℕ} (α r : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) :
    unifiedLipConst α r a =
      (4 / (n : ℝ)) * ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2 := rfl

theorem unifiedLipConst_nonneg {n p : ℕ} {α : ℝ} (hα : 0 ≤ α) (r : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) :
    0 ≤ unifiedLipConst α r a := by
  rw [unifiedLipConst_def]
  positivity

/-- Uniform upper bound $\overline{j}$ on the Armijo backtracking exponent $j_k \in \{0, \dots,
\overline{j}\}$ (`Lemma 5.1`, `\label{armi1}`). -/
noncomputable def armijoMaxIndex (δ γ β L : ℝ) : ℕ :=
  Nat.ceil (Real.log (max 1 (γ * max 1 (L + 2 * δ))) / (-Real.log β))

/-- **Appendix B descent bound (`\label{fkdec}` with sharp threshold $L + 2\delta$)**:
for any `x ∈ sublevelSet α lam a b x₀` and `τ ∈ (0, 1]` satisfying
`τ * (unifiedLipConst α r a + 2 * δ) ≤ 1`, the MM update `y = mmStep α lam τ a b x` achieves
$F(\mathbf{x}) - F(\mathbf{y}) \ge \delta\|\mathbf{y} - \mathbf{x}\|^2$. -/
theorem huberPRObjective_sub_mmStep_ge {n p : ℕ}
    {α lam δ τ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (_hδ : 0 < δ)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    {x₀ x : EuclideanSpace 𝕜 (Fin p)} (hx : x ∈ sublevelSet α lam a b x₀)
    (hτL : τ * (unifiedLipConst α (levelSetRadius α a (sublevelSet α lam a b x₀)) a +
      2 * δ) ≤ 1) :
    huberPRObjective α lam a b (mmStep α lam τ a b x) ≤
      huberPRObjective α lam a b x - δ * ‖mmStep α lam τ a b x - x‖ ^ 2 := by
  set r : ℝ := levelSetRadius α a (sublevelSet α lam a b x₀)
  set L : ℝ := unifiedLipConst α r a
  set y : EuclideanSpace 𝕜 (Fin p) := mmStep α lam τ a b x
  have hr : 0 ≤ r := levelSetRadius_nonneg hα.le hlam a b x₀
  have hx_ball : x ∈ Metric.closedBall 0 r :=
    sublevelSet_subset_closedBall_levelSetRadius hα.le hlam a b x₀ hx
  have hy_ball : y ∈ Metric.closedBall 0 r :=
    halfThreshVec_gradStep_mem_closedBall hα.le hlam ⟨hτ0, hτ1⟩ a b hx
  have hmaj_min : huberPRMajorizer α lam a b τ y x ≤ huberPRMajorizer α lam a b τ x x :=
    isGlobalMin_huberPRMajorizer_halfThreshVec hlam hτ0 α a b x x
  have hmaj_self : huberPRMajorizer α lam a b τ x x = huberPRObjective α lam a b x :=
    huberPRMajorizer_self α lam a b τ x
  have hL_nonneg : 0 ≤ L := unifiedLipConst_nonneg hα.le r a
  have hquad_gap : huberPRObjective α lam a b y ≤
      huberPRMajorizer α lam a b τ y x - δ * ‖y - x‖ ^ 2 := by
    rcases eq_or_lt_of_le hL_nonneg with hL0 | hLpos
    · have ha_zero : ∀ i : Fin n, a i = 0 := by
        intro i
        by_cases hn0 : n = 0
        · exact Fin.elim0 (hn0 ▸ i)
        · have hn_pos : (0 : ℝ) < 4 / (n : ℝ) := by positivity
          have hsum_zero : ∑ k : Fin n, (α + 2 * r ^ 2 * ‖a k‖ ^ 2) * ‖a k‖ ^ 2 = 0 := by
            have hmul0 : (4 / (n : ℝ)) *
                ∑ k : Fin n, (α + 2 * r ^ 2 * ‖a k‖ ^ 2) * ‖a k‖ ^ 2 = 0 := hL0.symm
            exact (mul_eq_zero.1 hmul0).resolve_left hn_pos.ne'
          have hterm0 : (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by positivity).1 hsum_zero i
              (Finset.mem_univ i)
          have hpos_fac : 0 < α + 2 * r ^ 2 * ‖a i‖ ^ 2 := by positivity
          have hnorm_sq0 : ‖a i‖ ^ 2 = 0 :=
            (mul_eq_zero.1 hterm0).resolve_left hpos_fac.ne'
          exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq0)
      have hloss_eq : huberPRLoss α a b y = huberPRLoss α a b x := by
        simp [huberPRLoss_def, ha_zero]
      have hgrad_zero : huberPRGrad α a b x = 0 := by
        simp [huberPRGrad_def, ha_zero]
      have hδ_le : δ ≤ 1 / (2 * τ) := by
        rw [le_div_iff₀ (by positivity)]
        rw [← hL0, zero_add] at hτL
        linarith
      rw [huberPRObjective_def, huberPRMajorizer_def, hloss_eq, hgrad_zero, inner_zero_left,
        map_zero, mul_zero, add_zero]
      have hmul_le : δ * ‖y - x‖ ^ 2 ≤ (1 / (2 * τ)) * ‖y - x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hδ_le (sq_nonneg _)
      linarith
    · have hτ'0 : 0 < L⁻¹ := inv_pos.2 hLpos
      have hτ'L : L⁻¹ * unifiedLipConst α r a ≤ 1 := by
        change L⁻¹ * L ≤ 1
        rw [inv_mul_cancel₀ hLpos.ne']
      have hmaj' := huberPRObjective_le_huberPRMajorizer (lam := lam) hα hr hτ'0 a b hτ'L
        hy_ball hx_ball
      have hL_le : L ≤ 1 / τ - 2 * δ := by
        have h1 : L + 2 * δ ≤ 1 / τ := (le_div_iff₀ hτ0).2 (by rwa [mul_comm])
        linarith
      have hcoeff_le : 1 / (2 * L⁻¹) ≤ 1 / (2 * τ) - δ := by
        have h1 : 1 / (2 * L⁻¹) = L / 2 := by field_simp [hLpos.ne']
        have h2 : 1 / (2 * τ) = (1 / τ) / 2 := by ring
        linarith
      rw [huberPRMajorizer_def] at hmaj' ⊢
      have hmul_le : (1 / (2 * L⁻¹)) * ‖y - x‖ ^ 2 ≤ (1 / (2 * τ) - δ) * ‖y - x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)
      linarith [show (1 / (2 * τ) - δ) * ‖y - x‖ ^ 2 =
        (1 / (2 * τ)) * ‖y - x‖ ^ 2 - δ * ‖y - x‖ ^ 2 by ring]
  linarith

/-- **Lemma 5.1 (`\label{armi1}`)**: for any $\delta > 0$, $\gamma > 0$, $\beta \in (0, 1)$, and
any $x \in \mathrm{sublevelSet}\;\alpha\;\lambda\;a\;b\;x_0$, there exists an integer
$j \le \overline{j} = \mathrm{armijoMaxIndex}\;\delta\;\gamma\;\beta\;L$ such that
`armijoCond α lam δ γ β a b x j` holds. -/
theorem exists_armijoExponent_le {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    {x₀ x : EuclideanSpace 𝕜 (Fin p)} (hx : x ∈ sublevelSet α lam a b x₀) :
    ∃ j ≤ armijoMaxIndex δ γ β
        (unifiedLipConst α (levelSetRadius α a (sublevelSet α lam a b x₀)) a),
      armijoCond α lam δ γ β a b x j := by
  set L : ℝ := unifiedLipConst α (levelSetRadius α a (sublevelSet α lam a b x₀)) a
  set j : ℕ := armijoMaxIndex δ γ β L
  refine ⟨j, le_rfl, ?_⟩
  set M : ℝ := max 1 (γ * max 1 (L + 2 * δ))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hlogβ_neg : Real.log β < 0 := Real.log_neg hβ0 hβ1
  have hneg_logβ_pos : 0 < -Real.log β := neg_pos.2 hlogβ_neg
  have hj_ge : Real.log M / (-Real.log β) ≤ (j : ℝ) := Nat.le_ceil _
  have hlog_pow : Real.log (β ^ j) ≤ Real.log M⁻¹ := by
    rw [Real.log_pow, Real.log_inv]
    have hmul := (div_le_iff₀ hneg_logβ_pos).1 hj_ge
    linarith
  have hpow_le_inv : β ^ j ≤ M⁻¹ :=
    (Real.log_le_log_iff (pow_pos hβ0 j) (inv_pos.2 hM_pos)).1 hlog_pow
  have hM_mul : M * β ^ j ≤ 1 := by
    calc M * β ^ j ≤ M * M⁻¹ := mul_le_mul_of_nonneg_left hpow_le_inv hM_pos.le
      _ = 1 := mul_inv_cancel₀ hM_pos.ne'
  have hτ0 : 0 < γ * β ^ j := mul_pos hγ (pow_pos hβ0 j)
  have hτ1 : γ * β ^ j ≤ 1 := by
    have hγ_le : γ ≤ M := (mul_one γ).symm.trans_le
      ((mul_le_mul_of_nonneg_left (le_max_left 1 (L + 2 * δ)) hγ.le).trans (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_right hγ_le (pow_nonneg hβ0.le j)).trans hM_mul
  have hτL : (γ * β ^ j) * (L + 2 * δ) ≤ 1 := by
    have hγL_le : γ * (L + 2 * δ) ≤ M :=
      (mul_le_mul_of_nonneg_left (le_max_right 1 (L + 2 * δ)) hγ.le).trans (le_max_right _ _)
    calc (γ * β ^ j) * (L + 2 * δ) = (γ * (L + 2 * δ)) * β ^ j := by ring
      _ ≤ M * β ^ j := mul_le_mul_of_nonneg_right hγL_le (pow_nonneg hβ0.le j)
      _ ≤ 1 := hM_mul
  exact huberPRObjective_sub_mmStep_ge hα hlam hδ hτ0 hτ1 a b hx hτL

/-- Smallest nonnegative Armijo backtracking exponent $j_k \in \mathbb{N}$ satisfying
`armijoCond α lam δ γ β a b x j` (`Algorithm 1`, line 1064). -/
noncomputable def armijoExponent {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    {x₀ x : EuclideanSpace 𝕜 (Fin p)} (hx : x ∈ sublevelSet α lam a b x₀) : ℕ := by
  classical
  exact Nat.find ⟨(exists_armijoExponent_le hα hlam hδ hγ hβ0 hβ1 a b hx).choose,
    (exists_armijoExponent_le hα hlam hδ hγ hβ0 hβ1 a b hx).choose_spec.2⟩

/-- Armijo step size $\tau_k = \gamma \beta^{j_k}$ (`Algorithm 1`, line 1064). -/
noncomputable def armijoStepSize {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    {x₀ x : EuclideanSpace 𝕜 (Fin p)} (hx : x ∈ sublevelSet α lam a b x₀) : ℝ :=
  γ * β ^ armijoExponent hα hlam hδ hγ hβ0 hβ1 a b hx

/-- Joint iterate-and-sublevel-membership sequence generated by `Algorithm 1` (`\label{MM}`). -/
noncomputable def mmSeqWithMem {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) :
    ℕ → {x : EuclideanSpace 𝕜 (Fin p) // x ∈ sublevelSet α lam a b x₀}
  | 0 => ⟨x₀, mem_sublevelSet_self α lam a b x₀⟩
  | k + 1 =>
    let xk := mmSeqWithMem hα hlam hδ hγ hβ0 hβ1 a b x₀ k
    let τk := armijoStepSize hα hlam hδ hγ hβ0 hβ1 a b xk.2
    ⟨mmStep α lam τk a b xk.1, by
      have harm : armijoCond α lam δ γ β a b xk.1
          (armijoExponent hα hlam hδ hγ hβ0 hβ1 a b xk.2) := by
        classical
        exact Nat.find_spec ⟨(exists_armijoExponent_le hα hlam hδ hγ hβ0 hβ1 a b xk.2).choose,
          (exists_armijoExponent_le hα hlam hδ hγ hβ0 hβ1 a b xk.2).choose_spec.2⟩
      rw [armijoCond] at harm
      have hnonneg : 0 ≤ δ * ‖mmStep α lam τk a b xk.1 - xk.1‖ ^ 2 := by positivity
      have hle : huberPRObjective α lam a b (mmStep α lam τk a b xk.1) ≤
          huberPRObjective α lam a b xk.1 := by
        dsimp [τk, armijoStepSize] at hnonneg ⊢
        linarith
      exact hle.trans xk.2⟩

/-- Sequence $\{\mathbf{x}^k\}_{k \ge 0}$ generated by `Algorithm 1` (`\label{MM}`). -/
noncomputable def mmSeq {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) (k : ℕ) : EuclideanSpace 𝕜 (Fin p) :=
  (mmSeqWithMem hα hlam hδ hγ hβ0 hβ1 a b x₀ k).1

/-- **Source Erratum Counterexample (`IP2025.tex`, Lemma 5.1 `\label{armi1}` lines 1091–1099 &
Appendix B `\label{fkdec}` lines 2075–2111)**: with `n = p = 1`, `a₀ = (1)`, `b₀ = 0`, `α = 1`,
`lam = 1000`, `x₀ = (1)`, `L = unifiedLipConst 1 (levelSetRadius 1 a (sublevelSet 1 1000 a b x₀))
a`, `δ = 5000 / 3 - L > 0`, `γ = 3 / 5000 ≤ 1`, and `β = 1 / 2`, we have `γ * (L + δ) = 1 ≤ 1`
(so the printed `(L + δ)⁻¹` threshold permits `j = 0`, i.e. `τ = γ * β ^ 0 = (L + δ)⁻¹`), yet
`mmStep 1 1000 (γ * β ^ 0) a b x₀ = 0` gives `F(x₀) - F(0) = 1000.5 < 3452 / 3 ≤ δ =
δ * ‖0 - x₀‖²`, refuting `armijoCond 1 1000 δ γ β a b x₀ 0`. -/
theorem not_armijo_with_L_plus_delta_bound :
    ∃ (a : Fin 1 → EuclideanSpace ℝ (Fin 1)) (b : Fin 1 → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (α lam δ γ β : ℝ),
      0 < α ∧ 0 < lam ∧ 0 < δ ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < β ∧ β < 1 ∧
      let L := unifiedLipConst α (levelSetRadius α a (sublevelSet α lam a b x₀)) a
      γ * (L + δ) = 1 ∧ ¬ armijoCond α lam δ γ β a b x₀ 0 := by
  let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let b : Fin 1 → ℝ := fun _ ↦ 0
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let r : ℝ := levelSetRadius 1 a (sublevelSet 1 1000 a b x₀)
  let L : ℝ := unifiedLipConst 1 r a
  let δ : ℝ := 5000 / 3 - L
  let γ : ℝ := 3 / 5000
  let β : ℝ := 1 / 2
  have ha0 : ‖a 0‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp [a]
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp [x₀]
  have hinner : ⟪a 0, x₀⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [a, x₀]
  have hFx₀ : huberPRObjective 1 1000 a b x₀ = 2001 / 2 := by
    rw [huberPRObjective_def, huberPRLoss_def, halfNormPow_def, Fin.sum_univ_one, Fin.sum_univ_one,
      hinner]
    simp only [Real.norm_eq_abs, one_pow, b, sub_zero, abs_one, x₀, Real.sqrt_one]
    rw [huberScore_of_abs_le (by norm_num : |(1 : ℝ)| ≤ 1)]
    norm_num
  have hsup_le : sSup ((fun x ↦ ‖x‖) '' sublevelSet 1 1000 a b x₀) ≤ 2 := by
    refine csSup_le ⟨‖x₀‖, x₀, mem_sublevelSet_self 1 1000 a b x₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle : huberPRObjective 1 1000 a b x ≤ 2001 / 2 := by
      rw [sublevelSet_def, Set.mem_ofPred_eq, hFx₀] at hx
      exact hx
    have hcoerc := mul_sqrt_norm_le_huberPRObjective (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1000) a b x
    have hsqrt : Real.sqrt ‖x‖ ≤ 2001 / 2000 := by linarith
    have hsq : Real.sqrt ‖x‖ ^ 2 ≤ (2001 / 2000 : ℝ) ^ 2 :=
      sq_le_sq.2 (by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by norm_num)]
        exact hsqrt)
    rw [Real.sq_sqrt (norm_nonneg x)] at hsq
    linarith [show (2001 / 2000 : ℝ) ^ 2 ≤ 2 by norm_num]
  have hr_nn : 0 ≤ r :=
    levelSetRadius_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1000) a b x₀
  have hr_le : r ≤ 8 := by
    dsimp only [r]
    rw [levelSetRadius_def, Fin.sum_univ_one, ha0]
    norm_num
    linarith
  have hL_le : L ≤ 516 := by
    dsimp only [L]
    rw [unifiedLipConst_def, Fin.sum_univ_one, ha0]
    have hr2 : r ^ 2 ≤ 64 := by nlinarith
    nlinarith
  have hδ_ge : 3452 / 3 ≤ δ := by dsimp only [δ]; linarith
  have hδ_pos : 0 < δ := by linarith
  refine ⟨a, b, x₀, 1, 1000, δ, γ, β,
    by norm_num, by norm_num, hδ_pos, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_⟩
  · dsimp only [γ, δ]
    ring
  · intro harm
    rw [armijoCond] at harm
    have hgrad : huberPRGrad 1 a b x₀ = x₀ := by
      rw [huberPRGrad_def, Fin.sum_univ_one, hinner]
      simp only [Real.norm_eq_abs, one_pow, b, sub_zero, abs_one]
      rw [huberScoreDeriv_of_abs_le (by norm_num : |(1 : ℝ)| ≤ 1)]
      ext j
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      simp [a, x₀]
    have hstep0 : mmStep 1 1000 (γ * β ^ 0) a b x₀ = 0 := by
      rw [mmStep_def, hgrad]
      have harg : (x₀ - (2 * (γ * β ^ 0) : ℝ) • x₀) 0 = 2497 / 2500 := by
        simp [x₀, γ, β]
        norm_num
      have hcut_cube : halfThreshCutoff (2 * 1000 * (γ * β ^ 0)) ^ 3 = 243 / 200 := by
        rw [halfThreshCutoff_pow_three (by dsimp [γ, β]; norm_num)]
        dsimp [γ, β]
        norm_num
      have hnorm_lt : ‖(x₀ - (2 * (γ * β ^ 0) : ℝ) • x₀) 0‖ <
          halfThreshCutoff (2 * 1000 * (γ * β ^ 0)) := by
        rw [harg, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have hlt_cube : (2497 / 2500 : ℝ) ^ 3 < halfThreshCutoff (2 * 1000 * (γ * β ^ 0)) ^ 3 := by
          rw [hcut_cube]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 3
          (halfThreshCutoff_pos (by dsimp [γ, β]; norm_num)).le hlt_cube
      ext j
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      rw [halfThreshVec_apply, halfThresh_def, RCLike.ofReal_real_eq_id, id_eq,
        ite_eq_right_iff.2 fun h ↦ False.elim (lt_asymm hnorm_lt h)]
      rfl
    have hF0 : huberPRObjective 1 1000 a b 0 = 0 := by
      rw [huberPRObjective_def, huberPRLoss_def, halfNormPow_zero, mul_zero, add_zero,
        Fin.sum_univ_one]
      simp [b]
    rw [hstep0, hF0, hFx₀, zero_sub, norm_neg, hx₀_norm, one_pow, mul_one] at harm
    linarith

end ArmijoLineSearch

/-! ### 2. Lemma 5.2 and Theorem 5.3: Boundedness and Subsequence Convergence -/

section SubsequenceConvergence

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Lemma 5.2 (`\label{xktaukbound}`, sublevel invariance)**: every iterate `mmSeq ... k`
remains in `sublevelSet α lam a b x₀`. -/
theorem mmSeq_mem_sublevelSet {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) (k : ℕ) :
    mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k ∈ sublevelSet α lam a b x₀ :=
  (mmSeqWithMem hα hlam hδ hγ hβ0 hβ1 a b x₀ k).2

/-- Step size $\tau_k$ at iteration $k$ of `Algorithm 1`. -/
noncomputable def mmStepSize {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) (k : ℕ) : ℝ :=
  armijoStepSize hα hlam hδ hγ hβ0 hβ1 a b
    (mmSeq_mem_sublevelSet hα hlam hδ hγ hβ0 hβ1 a b x₀ k)

/-- One-step recurrence $\mathbf{x}^{k+1} = \mathrm{mmStep}(\tau_k, \mathbf{x}^k)$. -/
theorem mmSeq_succ {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) (k : ℕ) :
    mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ (k + 1) =
      mmStep α lam (mmStepSize hα hlam hδ hγ hβ0 hβ1 a b x₀ k) a b
        (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k) := rfl

/-- Armijo sufficient decrease at every step $k$:
$F(\mathbf{x}^{k+1}) \le F(\mathbf{x}^k) - \delta\|\mathbf{x}^{k+1} - \mathbf{x}^k\|^2$. -/
theorem huberPRObjective_mmSeq_succ_le {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) (k : ℕ) :
    huberPRObjective α lam a b (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ (k + 1)) ≤
      huberPRObjective α lam a b (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k) -
        δ * ‖mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ (k + 1) -
          mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k‖ ^ 2 := by
  classical
  have hx := mmSeq_mem_sublevelSet hα hlam hδ hγ hβ0 hβ1 a b x₀ k
  exact Nat.find_spec ⟨(exists_armijoExponent_le hα hlam hδ hγ hβ0 hβ1 a b hx).choose,
    (exists_armijoExponent_le hα hlam hδ hγ hβ0 hβ1 a b hx).choose_spec.2⟩

/-- Monotone decrease of objective values $\{F(\mathbf{x}^k)\}_{k \ge 0}$. -/
theorem huberPRObjective_mmSeq_antitone {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) :
    Antitone (fun k ↦ huberPRObjective α lam a b (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdec := huberPRObjective_mmSeq_succ_le hα hlam hδ hγ hβ0 hβ1 a b x₀ k
  have hnn : 0 ≤ δ * ‖mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ (k + 1) -
      mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k‖ ^ 2 := by positivity
  linarith

/-- **Lemma 5.2 (`\label{xktaukbound}`, uniform step-size bounds)**:
for every $k \in \mathbb{N}$, $\tau_k \in [\gamma\beta^{\overline{j}}, \gamma]$ with
$\overline{j} = \mathrm{armijoMaxIndex}\;\delta\;\gamma\;\beta\;L$. -/
theorem mmStepSize_mem_Icc {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) (k : ℕ) :
    mmStepSize hα hlam hδ hγ hβ0 hβ1 a b x₀ k ∈
      Set.Icc
        (γ * β ^ armijoMaxIndex δ γ β
          (unifiedLipConst α (levelSetRadius α a (sublevelSet α lam a b x₀)) a))
        γ := by
  classical
  have hx := mmSeq_mem_sublevelSet hα hlam hδ hγ hβ0 hβ1 a b x₀ k
  obtain ⟨j₀, hj₀_le, hj₀_cond⟩ := exists_armijoExponent_le hα hlam hδ hγ hβ0 hβ1 a b hx
  have hj_le : armijoExponent hα hlam hδ hγ hβ0 hβ1 a b hx ≤
      armijoMaxIndex δ γ β
        (unifiedLipConst α (levelSetRadius α a (sublevelSet α lam a b x₀)) a) :=
    (Nat.find_min' ⟨j₀, hj₀_cond⟩ hj₀_cond).trans hj₀_le
  refine ⟨?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hβ0.le hβ1.le hj_le) hγ.le
  · exact mul_le_of_le_one_right hγ.le (pow_le_one₀ hβ0.le hβ1.le)

/-- **Theorem 5.3(i) (`\label{conv-sub}`)**: $\{F(\mathbf{x}^k)\}$ converges decreasingly to
$F(\mathbf{x}^*)$ for every cluster point $\mathbf{x}^*$ of $\{\mathbf{x}^k\}$. -/
theorem tendsto_huberPRObjective_mmSeq_of_mapClusterPt {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ x_star : EuclideanSpace 𝕜 (Fin p))
    (hcl : MapClusterPt x_star atTop (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀)) :
    Tendsto (fun k ↦ huberPRObjective α lam a b (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k))
      atTop (nhds (huberPRObjective α lam a b x_star)) := by
  set Fseq : ℕ → ℝ := fun k ↦
    huberPRObjective α lam a b (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k)
  have hant : Antitone Fseq := huberPRObjective_mmSeq_antitone hα hlam hδ hγ hβ0 hβ1 a b x₀
  have hbdd : BddBelow (Set.range Fseq) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact huberPRObjective_nonneg hα.le hlam.le a b _⟩
  have htend_inf : Tendsto Fseq atTop (nhds (⨅ k, Fseq k)) :=
    tendsto_atTop_ciInf hant hbdd
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := subseq_tendsto_of_neBot hcl
  have hF_sub : Tendsto (Fseq ∘ φ) atTop (nhds (huberPRObjective α lam a b x_star)) :=
    ((continuous_huberPRLoss α a b).add
      ((continuous_const).mul continuous_halfNormPow)).tendsto x_star |>.comp hφ_lim
  have hF_sub' : Tendsto (Fseq ∘ φ) atTop (nhds (⨅ k, Fseq k)) :=
    htend_inf.comp hφ_mono.tendsto_atTop
  have heq : (⨅ k, Fseq k) = huberPRObjective α lam a b x_star :=
    tendsto_nhds_unique hF_sub' hF_sub
  rwa [heq] at htend_inf

/-- **Theorem 5.3(ii) (`\label{conv-sub}`, square-summability)**:
$\sum_{k=0}^\infty \|\mathbf{x}^{k+1} - \mathbf{x}^k\|^2 < \infty$. -/
theorem summable_norm_mmSeq_succ_sub_sq {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) :
    Summable (fun k ↦ ‖mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ (k + 1) -
      mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k‖ ^ 2) := by
  refine summable_of_sum_range_le (c := huberPRObjective α lam a b x₀ / δ)
    (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have hsum_le : δ * ∑ k ∈ Finset.range N,
      ‖mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ (k + 1) -
        mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k‖ ^ 2 ≤
      huberPRObjective α lam a b x₀ -
        huberPRObjective α lam a b (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ N) := by
    induction N with
    | zero =>
      have h0 : mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ 0 = x₀ := rfl
      rw [h0]
      simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hdec := huberPRObjective_mmSeq_succ_le hα hlam hδ hγ hβ0 hβ1 a b x₀ N
      linarith
  have hFN_nn : 0 ≤ huberPRObjective α lam a b (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ N) :=
    huberPRObjective_nonneg hα.le hlam.le a b _
  rw [le_div_iff₀ hδ, mul_comm]
  linarith

/-- **Theorem 5.3(ii) (`\label{conv-sub}`, vanishing increments)**:
$\lim_{k \to \infty} \|\mathbf{x}^{k+1} - \mathbf{x}^k\| = 0$. -/
theorem tendsto_norm_mmSeq_succ_sub_zero {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin p)) :
    Tendsto (fun k ↦ ‖mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ (k + 1) -
      mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k‖) atTop (nhds 0) := by
  have hsq : Tendsto (fun k ↦ ‖mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ (k + 1) -
      mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k‖ ^ 2) atTop (nhds 0) :=
    (summable_norm_mmSeq_succ_sub_sq hα hlam hδ hγ hβ0 hβ1 a b x₀).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k ↦ ?_
  exact Real.sqrt_sq (norm_nonneg _)

/-- **Theorem 5.3(iii) (`\label{conv-sub}`, fixed point inclusion at cluster points)**:
every cluster point $\mathbf{x}^*$ of $\{\mathbf{x}^k\}$ satisfies the fixed point inclusion
$x^*_j \in \chi_{2\lambda\tau^*}((\mathbf{x}^* - 2\tau^* g(\mathbf{x}^*))_j)$ for some
$\tau^* \in [\gamma\beta^{\overline{j}}, \gamma]$. -/
theorem mem_halfThreshSet_of_mapClusterPt {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ x_star : EuclideanSpace 𝕜 (Fin p))
    (hcl : MapClusterPt x_star atTop (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀)) :
    ∃ τ_star ∈ Set.Icc
        (γ * β ^ armijoMaxIndex δ γ β
          (unifiedLipConst α (levelSetRadius α a (sublevelSet α lam a b x₀)) a))
        γ,
      0 < τ_star ∧
      ∀ j : Fin p,
        x_star j ∈ halfThreshSet (2 * lam * τ_star)
          ((x_star - (2 * τ_star : 𝕜) • huberPRGrad α a b x_star) j) := by
  set xseq := mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀
  set τseq := mmStepSize hα hlam hδ hγ hβ0 hβ1 a b x₀
  set τ_lo : ℝ := γ * β ^ armijoMaxIndex δ γ β
    (unifiedLipConst α (levelSetRadius α a (sublevelSet α lam a b x₀)) a)
  have hτ_lo_pos : 0 < τ_lo := mul_pos hγ (pow_pos hβ0 _)
  obtain ⟨φ, hφ_mono, hφ_x⟩ := subseq_tendsto_of_neBot hcl
  have hτ_mem : ∀ m : ℕ, τseq (φ m) ∈ Set.Icc τ_lo γ := fun m ↦
    mmStepSize_mem_Icc hα hlam hδ hγ hβ0 hβ1 a b x₀ (φ m)
  obtain ⟨τ_star, hτ_star_mem, ψ, hψ_mono, hψ_τ⟩ :=
    isCompact_Icc.tendsto_subseq hτ_mem
  set η : ℕ → ℕ := φ ∘ ψ
  have hη_mono : StrictMono η := hφ_mono.comp hψ_mono
  have hη_x : Tendsto (fun m ↦ xseq (η m)) atTop (nhds x_star) :=
    hφ_x.comp hψ_mono.tendsto_atTop
  have hdiff_zero : Tendsto (fun m ↦ xseq (η m + 1) - xseq (η m)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      ((tendsto_norm_mmSeq_succ_sub_zero hα hlam hδ hγ hβ0 hβ1 a b x₀).comp
        hη_mono.tendsto_atTop)
  have hη_x_succ : Tendsto (fun m ↦ xseq (η m + 1)) atTop (nhds x_star) := by
    have hsum : Tendsto (fun m ↦ (xseq (η m + 1) - xseq (η m)) + xseq (η m))
        atTop (nhds (0 + x_star)) := hdiff_zero.add hη_x
    simpa [sub_add_cancel, zero_add] using hsum
  have hτ_star_pos : 0 < τ_star := lt_of_lt_of_le hτ_lo_pos hτ_star_mem.1
  refine ⟨τ_star, hτ_star_mem, hτ_star_pos, ?_⟩
  rw [← isGlobalMin_halfReg_iff (by positivity : 0 < 2 * lam * τ_star)]
  intro w
  have hmaj_lim : ∀ (useq : ℕ → EuclideanSpace 𝕜 (Fin p)) (u : EuclideanSpace 𝕜 (Fin p)),
      Tendsto useq atTop (nhds u) →
      Tendsto (fun m ↦ huberPRMajorizer α lam a b (τseq (η m)) (useq m) (xseq (η m)))
        atTop (nhds (huberPRMajorizer α lam a b τ_star u x_star)) := by
    intro useq u hu
    simp_rw [huberPRMajorizer_def]
    have h1 : Tendsto (fun m ↦ huberPRLoss α a b (xseq (η m))) atTop
        (nhds (huberPRLoss α a b x_star)) :=
      ((continuous_huberPRLoss α a b).tendsto x_star).comp hη_x
    have h2 : Tendsto (fun m ↦ 2 * RCLike.re ⟪huberPRGrad α a b (xseq (η m)),
        useq m - xseq (η m)⟫_𝕜) atTop
        (nhds (2 * RCLike.re ⟪huberPRGrad α a b x_star, u - x_star⟫_𝕜)) :=
      tendsto_const_nhds.mul (RCLike.continuous_re.continuousAt.tendsto.comp
        ((((continuous_huberPRGrad α a b).tendsto x_star).comp hη_x).inner (hu.sub hη_x)))
    have h3 : Tendsto (fun m ↦ (1 / (2 * τseq (η m))) * ‖useq m - xseq (η m)‖ ^ 2) atTop
        (nhds ((1 / (2 * τ_star)) * ‖u - x_star‖ ^ 2)) := by
      have h2τ : Tendsto (fun m ↦ 2 * τseq (η m)) atTop (nhds (2 * τ_star)) :=
        tendsto_const_nhds.mul hψ_τ
      have hinv : Tendsto (fun m ↦ 1 / (2 * τseq (η m))) atTop (nhds (1 / (2 * τ_star))) := by
        simpa [one_div] using h2τ.inv₀ (mul_ne_zero two_ne_zero hτ_star_pos.ne')
      exact hinv.mul ((hu.sub hη_x).norm.pow 2)
    have h4 : Tendsto (fun m ↦ lam * halfNormPow (useq m)) atTop
        (nhds (lam * halfNormPow u)) :=
      tendsto_const_nhds.mul (((continuous_halfNormPow (𝕜 := 𝕜) (p := p)).tendsto u).comp hu)
    exact ((h1.add h2).add h3).add h4
  have hle_seq : ∀ m : ℕ,
      huberPRMajorizer α lam a b (τseq (η m)) (xseq (η m + 1)) (xseq (η m)) ≤
        huberPRMajorizer α lam a b (τseq (η m)) w (xseq (η m)) := fun m ↦ by
    have hτm_pos : 0 < τseq (η m) := lt_of_lt_of_le hτ_lo_pos (hτ_mem (ψ m)).1
    exact isGlobalMin_huberPRMajorizer_halfThreshVec hlam hτm_pos α a b w (xseq (η m))
  have hmaj_w : huberPRMajorizer α lam a b τ_star x_star x_star ≤
      huberPRMajorizer α lam a b τ_star w x_star :=
    le_of_tendsto_of_tendsto' (hmaj_lim (fun m ↦ xseq (η m + 1)) x_star hη_x_succ)
      (hmaj_lim (fun _ ↦ w) w tendsto_const_nhds) hle_seq
  rw [huberPRMajorizer_eq_quad_halfReg α lam a b hτ_star_pos.ne',
    huberPRMajorizer_eq_quad_halfReg α lam a b hτ_star_pos.ne'] at hmaj_w
  have hscale : 0 < 1 / (2 * τ_star) := by positivity
  have hdiff : (1 / (2 * τ_star)) *
      (‖x_star - (x_star - (2 * τ_star : 𝕜) • huberPRGrad α a b x_star)‖ ^ 2 +
        (2 * lam * τ_star) * halfNormPow x_star) ≤
      (1 / (2 * τ_star)) *
      (‖w - (x_star - (2 * τ_star : 𝕜) • huberPRGrad α a b x_star)‖ ^ 2 +
        (2 * lam * τ_star) * halfNormPow w) := by linarith
  exact le_of_mul_le_mul_left hdiff hscale

end SubsequenceConvergence

/-! ### 3. Real Lifting and Semialgebraicity (`Lemma 5.4`, `\label{huber-semialg}`) -/

section RealLiftingAndSemialgebraic

/-- Real lifting $\tilde{\mathbf{x}} = (\mathcal{R}(\mathbf{x})^\top,
\mathcal{I}(\mathbf{x})^\top)^\top \in \mathbb{R}^{2p}$ of $\mathbf{x} \in \mathbb{C}^p$
(line 1175). -/
noncomputable def complexToRealVec {p : ℕ}
    (x : EuclideanSpace ℂ (Fin p)) : EuclideanSpace ℝ (Fin (p + p)) :=
  WithLp.toLp 2 (Fin.addCases (fun j ↦ (x j).re) (fun j ↦ (x j).im))

theorem complexToRealVec_castAdd {p : ℕ} (x : EuclideanSpace ℂ (Fin p)) (j : Fin p) :
    complexToRealVec x (Fin.castAdd p j) = (x j).re := by
  simp only [complexToRealVec, WithLp.ofLp_toLp, Fin.addCases_left]

theorem complexToRealVec_natAdd {p : ℕ} (x : EuclideanSpace ℂ (Fin p)) (j : Fin p) :
    complexToRealVec x (Fin.natAdd p j) = (x j).im := by
  simp only [complexToRealVec, WithLp.ofLp_toLp, Fin.addCases_right]

theorem complexToRealVec_addNat {p : ℕ} (x : EuclideanSpace ℂ (Fin p)) (j : Fin p) :
    complexToRealVec x (j.addNat p) = (x j).im := by
  have hidx : j.addNat p = Fin.natAdd p j := Fin.ext (Nat.add_comm j p)
  rw [hidx]
  simp only [complexToRealVec, WithLp.ofLp_toLp, Fin.addCases_right]

/-- Inverse map $\mathbb{R}^{2p} \to \mathbb{C}^p$ reconstructing $\mathbf{x}$ from
$(\mathcal{R}(\mathbf{x})^\top, \mathcal{I}(\mathbf{x})^\top)^\top$. -/
noncomputable def realToComplexVec {p : ℕ}
    (u : EuclideanSpace ℝ (Fin (p + p))) : EuclideanSpace ℂ (Fin p) :=
  WithLp.toLp 2 fun j ↦ ⟨u (Fin.castAdd p j), u (Fin.natAdd p j)⟩

@[simp] theorem realToComplexVec_apply {p : ℕ}
    (u : EuclideanSpace ℝ (Fin (p + p))) (j : Fin p) :
    realToComplexVec u j = ⟨u (Fin.castAdd p j), u (Fin.natAdd p j)⟩ := rfl

theorem realToComplexVec_complexToRealVec {p : ℕ} (x : EuclideanSpace ℂ (Fin p)) :
    realToComplexVec (complexToRealVec x) = x := by
  ext j
  simp only [realToComplexVec, complexToRealVec, WithLp.ofLp_toLp, Fin.addCases_left,
    Fin.addCases_right]

theorem complexToRealVec_realToComplexVec {p : ℕ} (u : EuclideanSpace ℝ (Fin (p + p))) :
    complexToRealVec (realToComplexVec u) = u := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp only [complexToRealVec, realToComplexVec, WithLp.ofLp_toLp, Fin.addCases_left,
      Fin.addCases_right]

theorem real_inner_complexToRealVec {p : ℕ} (x y : EuclideanSpace ℂ (Fin p)) :
    ⟪complexToRealVec x, complexToRealVec y⟫_ℝ = Complex.re ⟪x, y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, Fin.sum_univ_add]
  simp only [complexToRealVec, WithLp.ofLp_toLp, Fin.addCases_left, Fin.addCases_right,
    RCLike.inner_apply, conj_trivial, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem norm_complexToRealVec {p : ℕ} (x : EuclideanSpace ℂ (Fin p)) :
    ‖complexToRealVec x‖ = ‖x‖ := by
  have hsq : ‖complexToRealVec x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, real_inner_complexToRealVec, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h1 : 0 ≤ ‖complexToRealVec x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

/-- Real-lifted $2p \times 2p$ quadratic measurement matrix $\mathbf{A}_i$ (lines 1177–1178). -/
noncomputable def complexLiftQuadMat {p : ℕ} (a : EuclideanSpace ℂ (Fin p)) :
    Matrix (Fin (p + p)) (Fin (p + p)) ℝ :=
  Matrix.of fun r s ↦
    Fin.addCases
      (fun j ↦ Fin.addCases
        (fun k ↦ (a j).re * (a k).re + (a j).im * (a k).im)
        (fun k ↦ (a j).re * (a k).im - (a j).im * (a k).re) s)
      (fun j ↦ Fin.addCases
        (fun k ↦ (a j).im * (a k).re - (a j).re * (a k).im)
        (fun k ↦ (a j).re * (a k).re + (a j).im * (a k).im) s) r

/-- Entrywise evaluation of `complexLiftQuadMat`. -/
@[simp] theorem complexLiftQuadMat_apply {p : ℕ} (a : EuclideanSpace ℂ (Fin p))
    (r s : Fin (p + p)) :
    complexLiftQuadMat a r s =
      Fin.addCases
        (fun j ↦ Fin.addCases
          (fun k ↦ (a j).re * (a k).re + (a j).im * (a k).im)
          (fun k ↦ (a j).re * (a k).im - (a j).im * (a k).re) s)
        (fun j ↦ Fin.addCases
          (fun k ↦ (a j).im * (a k).re - (a j).re * (a k).im)
          (fun k ↦ (a j).re * (a k).re + (a j).im * (a k).im) s) r := rfl

/-- Coordinate block projection $\mathbf{W}_j \in \mathbb{R}^{2 \times 2p}$ (lines 1182–1184). -/
noncomputable def complexLiftCoordProj {p : ℕ} (j : Fin p) :
    EuclideanSpace ℝ (Fin (p + p)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := WithLp.toLp 2 ![u (Fin.castAdd p j), u (Fin.natAdd p j)]
  map_add' u v := by
    ext k; fin_cases k <;> simp
  map_smul' c u := by
    ext k; fin_cases k <;> simp

/-- Pointwise evaluation of `complexLiftCoordProj`. -/
@[simp] theorem complexLiftCoordProj_apply {p : ℕ} (j : Fin p)
    (u : EuclideanSpace ℝ (Fin (p + p))) :
    complexLiftCoordProj j u = WithLp.toLp 2 ![u (Fin.castAdd p j), u (Fin.natAdd p j)] := rfl

/-- Exact quadratic identity $|\langle \mathbf{a}, \mathbf{x}\rangle|^2 =
\tilde{\mathbf{x}}^\top \mathbf{A} \tilde{\mathbf{x}}$ (line 1188). -/
theorem normSq_inner_complex_eq_quadForm {p : ℕ} (a x : EuclideanSpace ℂ (Fin p)) :
    ‖⟪a, x⟫_ℂ‖ ^ 2 =
      ∑ r : Fin (p + p), ∑ s : Fin (p + p),
        complexToRealVec x r * complexLiftQuadMat a r s * complexToRealVec x s := by
  have hnorm : ‖⟪a, x⟫_ℂ‖ ^ 2 = (⟪a, x⟫_ℂ).re ^ 2 + (⟪a, x⟫_ℂ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : (⟪a, x⟫_ℂ).re =
      ∑ j : Fin p, ((a j).re * (x j).re + (a j).im * (x j).im) := by
    rw [PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have him : (⟪a, x⟫_ℂ).im =
      ∑ j : Fin p, ((a j).re * (x j).im - (a j).im * (x j).re) := by
    rw [PiLp.inner_apply, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hnorm, hre, him, Fin.sum_univ_add]
  simp only [Fin.sum_univ_add, complexToRealVec, WithLp.ofLp_toLp, complexLiftQuadMat,
    Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
  set S_ux : ℝ := ∑ j : Fin p, (a j).re * (x j).re
  set S_vx : ℝ := ∑ j : Fin p, (a j).im * (x j).im
  set S_uy : ℝ := ∑ j : Fin p, (a j).re * (x j).im
  set S_vy : ℝ := ∑ j : Fin p, (a j).im * (x j).re
  have htl : ∑ j : Fin p, ∑ k : Fin p,
      (x j).re * ((a j).re * (a k).re + (a j).im * (a k).im) * (x k).re =
      S_ux * S_ux + S_vy * S_vy := by
    have h1 : ∀ j k : Fin p,
        (x j).re * ((a j).re * (a k).re + (a j).im * (a k).im) * (x k).re =
          ((a j).re * (x j).re) * ((a k).re * (x k).re) +
          ((a j).im * (x j).re) * ((a k).im * (x k).re) := fun j k ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, S_ux, S_vy]
  have htr : ∑ j : Fin p, ∑ k : Fin p,
      (x j).re * ((a j).re * (a k).im - (a j).im * (a k).re) * (x k).im =
      S_ux * S_vx - S_vy * S_uy := by
    have h1 : ∀ j k : Fin p,
        (x j).re * ((a j).re * (a k).im - (a j).im * (a k).re) * (x k).im =
          ((a j).re * (x j).re) * ((a k).im * (x k).im) -
          ((a j).im * (x j).re) * ((a k).re * (x k).im) := fun j k ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, S_ux, S_vx, S_vy, S_uy]
  have hbl : ∑ j : Fin p, ∑ k : Fin p,
      (x j).im * ((a j).im * (a k).re - (a j).re * (a k).im) * (x k).re =
      S_vx * S_ux - S_uy * S_vy := by
    have h1 : ∀ j k : Fin p,
        (x j).im * ((a j).im * (a k).re - (a j).re * (a k).im) * (x k).re =
          ((a j).im * (x j).im) * ((a k).re * (x k).re) -
          ((a j).re * (x j).im) * ((a k).im * (x k).re) := fun j k ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, S_vx, S_ux, S_uy, S_vy]
  have hbr : ∑ j : Fin p, ∑ k : Fin p,
      (x j).im * ((a j).re * (a k).re + (a j).im * (a k).im) * (x k).im =
      S_uy * S_uy + S_vx * S_vx := by
    have h1 : ∀ j k : Fin p,
        (x j).im * ((a j).re * (a k).re + (a j).im * (a k).im) * (x k).im =
          ((a j).re * (x j).im) * ((a k).re * (x k).im) +
          ((a j).im * (x j).im) * ((a k).im * (x k).im) := fun j k ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, S_uy, S_vx]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [htl, htr, hbl, hbr]
  dsimp [S_ux, S_vx, S_uy, S_vy]
  ring

/-- Exact $\ell_{1/2}$ block-norm identity
$\|\mathbf{x}\|_{1/2}^{1/2} = \sum_{j=1}^p \|\mathbf{W}_j \tilde{\mathbf{x}}\|^{1/2}$
(line 1191). -/
theorem halfNormPow_complex_eq_sum_norm_rpow {p : ℕ} (x : EuclideanSpace ℂ (Fin p)) :
    halfNormPow x =
      ∑ j : Fin p, ‖complexLiftCoordProj j (complexToRealVec x)‖ ^ ((1 : ℝ) / 2) := by
  rw [halfNormPow_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : ‖x j‖ ^ 2 = ‖complexLiftCoordProj j (complexToRealVec x)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [complexLiftCoordProj, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, complexToRealVec,
      Fin.addCases_left, Fin.addCases_right, Real.norm_eq_abs, abs_mul_abs_self, sq]
  have h1 : 0 ≤ ‖x j‖ := norm_nonneg _
  have h2 : 0 ≤ ‖complexLiftCoordProj j (complexToRealVec x)‖ := norm_nonneg _
  have heq : ‖x j‖ = ‖complexLiftCoordProj j (complexToRealVec x)‖ := by nlinarith
  rw [heq, Real.sqrt_eq_rpow]

/-- **Lemma 5.4(i) (`\label{huber-semialg}`)**: the scaled Huber function
$u \mapsto h_\alpha(u)$ is semialgebraic (`0 < α`). -/
theorem isSemialgebraicEReal_huberScore {α : ℝ} (hα : 0 < α) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun u : Fin 1 → ℝ ↦ (huberScore α (u 0) : EReal)) := by
  have heq : (fun u : Fin 1 → ℝ ↦ (huberScore α (u 0) : EReal)) =
      fun u : Fin 1 → ℝ ↦ ((α * VariationalAnalysis.huberLoss α (u 0) : ℝ) : EReal) := by
    funext u
    rw [huberScore_eq_mul_huberLoss hα]
  rw [heq]
  exact VariationalAnalysis.isSemialgebraicEReal_const_mul α
    (VariationalAnalysis.isSemialgebraicEReal_huberLoss α)

/-- **Lemma 5.4(ii) (`\label{huber-semialg}`)**: for every $\mathbb{R}$-linear map
$\mathbf{D} : \mathbb{R}^d \to \mathbb{R}^m$, the function
$\mathbf{u} \mapsto \|\mathbf{D}\mathbf{u}\|^{1/2}$ is semialgebraic. -/
theorem isSemialgebraicEReal_norm_linearMap_rpow_half {d m : ℕ}
    (D : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun u : Fin d → ℝ ↦ ((‖D u‖ ^ ((1 : ℝ) / 2) : ℝ) : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  let y : MvPolynomial (Fin (d + 1)) ℝ := MvPolynomial.X (Fin.last d)
  let P : MvPolynomial (Fin (d + 1)) ℝ :=
    ∑ k : Fin m,
      (∑ r : Fin d, MvPolynomial.C (D (Pi.single r 1) k) *
        MvPolynomial.X (Fin.castSucc r)) ^ 2
  convert (TauCeti.isSemialgebraic_eval_le 0 y).inter
    (TauCeti.isSemialgebraic_eval_eq (y ^ 4) P) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, map_zero, map_pow, map_sum, map_mul,
    MvPolynomial.eval_X, MvPolynomial.eval_C, y, P]
  have hinit : Fin.init z = fun r : Fin d ↦ z (Fin.castSucc r) := rfl
  have hP_eval : ∑ k : Fin m,
      (∑ r : Fin d, D (Pi.single r 1) k * z (Fin.castSucc r)) ^ 2 =
      ‖D (Fin.init z)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1
    have hu : Fin.init z = ∑ r : Fin d, z (Fin.castSucc r) • Pi.single r 1 := by
      ext r'
      simp [Fin.init, Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [WithLp.ofLp_sum, map_smul, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm (D (Pi.single r 1) k) (z (Fin.castSucc r))
  rw [hinit, hP_eval, EReal.coe_eq_coe_iff]
  constructor
  · intro h
    refine ⟨h ▸ Real.rpow_nonneg (norm_nonneg _) _, ?_⟩
    rw [← h]
    calc (‖D (Fin.init z)‖ ^ ((1 : ℝ) / 2)) ^ 4
        = (‖D (Fin.init z)‖ ^ ((1 : ℝ) / 2)) ^ (4 : ℝ) := by norm_cast
      _ = ‖D (Fin.init z)‖ ^ (((1 : ℝ) / 2) * 4) :=
          (Real.rpow_mul (norm_nonneg _) _ _).symm
      _ = ‖D (Fin.init z)‖ ^ (2 : ℝ) := by congr 1; norm_num
      _ = ‖D (Fin.init z)‖ ^ 2 := by norm_cast
  · rintro ⟨hy0, hpow4⟩
    have hsq2 : (z (Fin.last d) ^ 2) ^ 2 = ‖D (Fin.init z)‖ ^ 2 := by linarith
    have hsq_eq : z (Fin.last d) ^ 2 = ‖D (Fin.init z)‖ := by
      have h1 : 0 ≤ z (Fin.last d) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ‖D (Fin.init z)‖ := norm_nonneg _
      nlinarith
    calc ‖D (Fin.init z)‖ ^ ((1 : ℝ) / 2)
        = Real.sqrt ‖D (Fin.init z)‖ := (Real.sqrt_eq_rpow _).symm
      _ = Real.sqrt (z (Fin.last d) ^ 2) := by rw [← hsq_eq]
      _ = z (Fin.last d) := Real.sqrt_sq hy0

private lemma coe_ereal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- Unified semialgebraic KL property for `huberPRObjective` on real Euclidean space
`EuclideanSpace ℝ (Fin p)` (`0 < α`). -/
theorem exists_rat_exponent_subdiffKL_huberPRObjective_real {n p : ℕ}
    {α lam : ℝ} (hα : 0 < α)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (x_star : EuclideanSpace ℝ (Fin p)) :
    ∃ U ∈ 𝓝 x_star, ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ ϱ : ℚ,
      (ϱ : ℝ) ∈ Set.Ico 0 1 ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn
        (fun x : EuclideanSpace ℝ (Fin p) ↦ (huberPRObjective α lam a b x : EReal))
        U (huberPRObjective α lam a b x_star) η
        (fun t ↦ c * t ^ (1 - (ϱ : ℝ))) := by
  let e := (EuclideanSpace.equiv (Fin p) ℝ).symm
  let ψ : EuclideanSpace ℝ (Fin p) → EReal := fun x ↦ (huberPRObjective α lam a b x : EReal)
  have hψ_sa : VariationalAnalysis.IsSemialgebraicEReal (ψ ∘ e) := by
    have heq : (ψ ∘ e) = fun u : Fin p → ℝ ↦
        (∑ i ∈ Finset.univ,
          (((1 / (n : ℝ)) * huberScore α (‖⟪a i, e u⟫_ℝ‖ ^ 2 - b i) : ℝ) : EReal)) +
        ∑ j ∈ Finset.univ, ((lam * |u j| ^ ((1 : ℝ) / 2) : ℝ) : EReal) := by
      funext u
      simp only [Function.comp_apply, ψ, huberPRObjective_def, huberPRLoss_def, halfNormPow_def,
        Finset.mul_sum, EReal.coe_add, coe_ereal_finset_sum]
      congr 2
      ext j
      simp [e, Real.norm_eq_abs, Real.sqrt_eq_rpow]
    rw [heq]
    refine VariationalAnalysis.isSemialgebraicEReal_add
      (VariationalAnalysis.isSemialgebraicEReal_sum Finset.univ fun i _ ↦ ?_)
      (VariationalAnalysis.isSemialgebraicEReal_sum Finset.univ fun j _ ↦ ?_)
    · refine VariationalAnalysis.isSemialgebraicEReal_const_mul (1 / (n : ℝ)) ?_
      let poly_i : Fin 1 → MvPolynomial (Fin p) ℝ := fun _ ↦
        (∑ r : Fin p, MvPolynomial.C (a i r) * MvPolynomial.X r) ^ 2 - MvPolynomial.C (b i)
      have hcomp_i := VariationalAnalysis.isSemialgebraicEReal_comp_mvPolynomial
        (isSemialgebraicEReal_huberScore hα) poly_i
      convert hcomp_i using 1
      funext u
      simp only [poly_i, map_sub, map_pow, map_sum, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, EReal.coe_eq_coe_iff,
        Real.norm_eq_abs, sq_abs]
      congr 3
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by
        have her : (e u).ofLp r = u r := rfl
        simp [RCLike.inner_apply, her, mul_comm]
    · refine VariationalAnalysis.isSemialgebraicEReal_const_mul lam ?_
      let D_j : (Fin p → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
        { toFun := fun u ↦ WithLp.toLp 2 fun _ ↦ u j
          map_add' := fun u v ↦ by ext _; simp
          map_smul' := fun c u ↦ by ext _; simp }
      have hD_j := isSemialgebraicEReal_norm_linearMap_rpow_half D_j
      convert hD_j using 1
      funext u
      simp [D_j, PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]
  exact exists_rat_exponent_subdiffKL_euclidean_of_isSemialgebraicEReal hψ_sa x_star

/-- Unified semialgebraic KL property for the real-lifted complex objective
`u ↦ huberPRObjective α lam a b (realToComplexVec u)` on `EuclideanSpace ℝ (Fin (p + p))`
(`0 < α`). -/
theorem exists_rat_exponent_subdiffKL_huberPRObjective_complex_lift {n p : ℕ}
    {α lam : ℝ} (hα : 0 < α)
    (a : Fin n → EuclideanSpace ℂ (Fin p)) (b : Fin n → ℝ)
    (u_star : EuclideanSpace ℝ (Fin (p + p))) :
    ∃ U ∈ 𝓝 u_star, ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ ϱ : ℚ,
      (ϱ : ℝ) ∈ Set.Ico 0 1 ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn
        (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦
          (huberPRObjective α lam a b (realToComplexVec u) : EReal))
        U (huberPRObjective α lam a b (realToComplexVec u_star)) η
        (fun t ↦ c * t ^ (1 - (ϱ : ℝ))) := by
  let e := (EuclideanSpace.equiv (Fin (p + p)) ℝ).symm
  let ψ : EuclideanSpace ℝ (Fin (p + p)) → EReal :=
    fun u ↦ (huberPRObjective α lam a b (realToComplexVec u) : EReal)
  have hψ_sa : VariationalAnalysis.IsSemialgebraicEReal (ψ ∘ e) := by
    have heq : (ψ ∘ e) = fun w : Fin (p + p) → ℝ ↦
        (∑ i ∈ Finset.univ,
          (((1 / (n : ℝ)) * huberScore α (‖⟪a i, realToComplexVec (e w)⟫_ℂ‖ ^ 2 - b i) : ℝ) :
            EReal)) +
        ∑ j ∈ Finset.univ,
          ((lam * ‖(complexLiftCoordProj j).comp (e : (Fin (p + p) → ℝ) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (p + p))) w‖ ^ ((1 : ℝ) / 2) : ℝ) : EReal) := by
      funext w
      simp only [Function.comp_apply, ψ, huberPRObjective_def, huberPRLoss_def,
        halfNormPow_complex_eq_sum_norm_rpow, complexToRealVec_realToComplexVec,
        Finset.mul_sum, EReal.coe_add, coe_ereal_finset_sum]
      rfl
    rw [heq]
    refine VariationalAnalysis.isSemialgebraicEReal_add
      (VariationalAnalysis.isSemialgebraicEReal_sum Finset.univ fun i _ ↦ ?_)
      (VariationalAnalysis.isSemialgebraicEReal_sum Finset.univ fun j _ ↦ ?_)
    · refine VariationalAnalysis.isSemialgebraicEReal_const_mul (1 / (n : ℝ)) ?_
      let poly_i : Fin 1 → MvPolynomial (Fin (p + p)) ℝ := fun _ ↦
        (∑ r : Fin (p + p), ∑ s : Fin (p + p),
          MvPolynomial.C (complexLiftQuadMat (a i) r s) * MvPolynomial.X r * MvPolynomial.X s) -
        MvPolynomial.C (b i)
      have hcomp_i := VariationalAnalysis.isSemialgebraicEReal_comp_mvPolynomial
        (isSemialgebraicEReal_huberScore hα) poly_i
      convert hcomp_i using 1
      funext w
      simp only [poly_i, map_sub, map_sum, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, EReal.coe_eq_coe_iff]
      congr 1
      rw [normSq_inner_complex_eq_quadForm, complexToRealVec_realToComplexVec]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      have her : (e w).ofLp r = w r := rfl
      have hes : (e w).ofLp s = w s := rfl
      rw [her, hes]
      ring
    · refine VariationalAnalysis.isSemialgebraicEReal_const_mul lam ?_
      exact isSemialgebraicEReal_norm_linearMap_rpow_half
        ((complexLiftCoordProj j).comp
          (e : (Fin (p + p) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (p + p))))
  exact exists_rat_exponent_subdiffKL_euclidean_of_isSemialgebraicEReal hψ_sa u_star

end RealLiftingAndSemialgebraic

end Papers.arxiv_2505_23273
