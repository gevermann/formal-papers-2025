module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "$\mathcal{KL}$ and Lyapunov
   Approaches for Discrete-time Peak Computation Problems", arXiv:2509.24689,
   https://arxiv.org/abs/2509.24689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24689.RunningExampleTheory
import Papers.arxiv_2509_24689.RunningExampleNumericalKL
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Running Example Numerical Application: $\mathsf{X}_c$ (`arXiv:2509.24689`)

Formalization of the numerical application for $\mathsf{X}_c = \{z^0\}$ (`z⁰ = (2.2, -2)`) in
Section 5.3.3 from Assalé Adjé, *"$\mathcal{KL}$ and Lyapunov Approaches for Discrete-time Peak
Computation Problems"* (`arXiv:2509.24689`), under standard Lean axioms.

## Main declarations

1. **`runningInitC_lyap_setup`**: $r^c = 8.84 \in (\underline{\rho}, \overline{\rho})$,
   $\overline{\mathsf{V}_{\mathsf{X}_c}} = e \|\mathsf{H}(z^0)\|^2 = e \mathfrak{f}(8.84) \in
   (23.453, 23.454)$, contraction ratio $N_{\mathsf{H}}^{8.84}(\mathsf{V}) =
   \mathfrak{g}(\mathfrak{f}(8.84)) \in (0.924801, 0.924802)$, useful-pair certificates, and
   closed-form stopping-bound formulas.
2. **`runningInitC_iterates`**: exact `k = 0, 1` coordinates, interval box bounds for `k = 2..6`,
   and sign/norm exclusions establishing the first positive step `5` for $\omega_c^2$.
3. **`runningInitC_lyap_solution`**: verified stopping bounds at `k = 0, 1, 2` for $\omega_c^1$
   (floors `20, 17, 16`) and `k = 5` for $\omega_c^2$ (floor `88`), maximizer sets `{2}` and
   `{5}`, optimal DPCP values and solutions `(z⁰, 2)` and `(z⁰, 5)`, and exact `algoRunSteps`
   termination states.
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_24689

/-! ## 1. Private Numerical Helpers -/

private lemma runningH_vec2 (a b : ℝ) :
    runningH (vec2 a b) =
      vec2 (((a ^ 2 + b ^ 2 - 1) * a - b) / 8) ((a + (a ^ 2 + b ^ 2 - 1) * b) / 8) := by
  rw [runningH_def, vec2_norm_sq, vec2_zero_apply, vec2_one_apply]

private lemma log_two_pow_three_pow_five (a b c : ℤ) :
    Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c) =
      (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 := by
  have h2 : (2 : ℝ) ^ a ≠ 0 := zpow_ne_zero a (by norm_num)
  have h3 : (3 : ℝ) ^ b ≠ 0 := zpow_ne_zero b (by norm_num)
  have h5 : (5 : ℝ) ^ c ≠ 0 := zpow_ne_zero c (by norm_num)
  rw [Real.log_mul (mul_ne_zero h2 h3) h5, Real.log_mul h2 h3,
    Real.log_zpow, Real.log_zpow, Real.log_zpow]

private lemma log_one_sub_bounds {x : ℝ} (hx : |x| < 1) :
    -(x + x ^ 2 / 2 + x ^ 3 / 3) - |x| ^ 4 / (1 - |x|) ≤ Real.log (1 - x) ∧
      Real.log (1 - x) ≤ -(x + x ^ 2 / 2 + x ^ 3 / 3) + |x| ^ 4 / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx 3
  have hsum : (∑ i ∈ Finset.range 3, x ^ (i + 1) / (i + 1)) =
      x + x ^ 2 / 2 + x ^ 3 / 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  rw [hsum, show (3 : ℕ) + 1 = 4 from rfl, abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma le_log_of_scale {y : ℝ} (a b c : ℤ) (x lo : ℝ) (hx : |x| < 1)
    (hy : (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - x) ≤ y)
    (hlo : lo ≤ (if 0 ≤ a then (a : ℝ) * 0.6931471803 else (a : ℝ) * 0.6931471808) +
      (if 0 ≤ b then (b : ℝ) * 1.0986122885 else (b : ℝ) * 1.0986122888) +
      (if 0 ≤ c then (c : ℝ) * 1.6094379123 else (c : ℝ) * 1.6094379126) -
      (x + x ^ 2 / 2 + x ^ 3 / 3) - |x| ^ 4 / (1 - |x|)) :
    lo ≤ Real.log y := by
  have h1mx : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hpos : 0 < (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - x) := by positivity
  have hlog_le : Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - x)) ≤ Real.log y :=
    Real.log_le_log hpos hy
  have hmul : Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - x)) =
      (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
        Real.log (1 - x) := by
    rw [Real.log_mul (by positivity) h1mx.ne', log_two_pow_three_pow_five]
  have ha : (if 0 ≤ a then (a : ℝ) * 0.6931471803 else (a : ℝ) * 0.6931471808) ≤
      (a : ℝ) * Real.log 2 := by
    split_ifs with ha0
    · exact mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by exact_mod_cast ha0)
    · exact mul_le_mul_of_nonpos_left Real.log_two_lt_d9.le
        (by exact_mod_cast (not_le.mp ha0).le)
  have hb : (if 0 ≤ b then (b : ℝ) * 1.0986122885 else (b : ℝ) * 1.0986122888) ≤
      (b : ℝ) * Real.log 3 := by
    split_ifs with hb0
    · exact mul_le_mul_of_nonneg_left Real.log_three_gt_d9.le (by exact_mod_cast hb0)
    · exact mul_le_mul_of_nonpos_left Real.log_three_lt_d9.le
        (by exact_mod_cast (not_le.mp hb0).le)
  have hc : (if 0 ≤ c then (c : ℝ) * 1.6094379123 else (c : ℝ) * 1.6094379126) ≤
      (c : ℝ) * Real.log 5 := by
    split_ifs with hc0
    · exact mul_le_mul_of_nonneg_left Real.log_five_gt_d9.le (by exact_mod_cast hc0)
    · exact mul_le_mul_of_nonpos_left Real.log_five_lt_d9.le
        (by exact_mod_cast (not_le.mp hc0).le)
  linarith [(log_one_sub_bounds hx).1]

private lemma log_le_of_scale {y : ℝ} (a b c : ℤ) (x hi : ℝ) (hy_pos : 0 < y) (hx : |x| < 1)
    (hy : y ≤ (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - x))
    (hhi : (if 0 ≤ a then (a : ℝ) * 0.6931471808 else (a : ℝ) * 0.6931471803) +
      (if 0 ≤ b then (b : ℝ) * 1.0986122888 else (b : ℝ) * 1.0986122885) +
      (if 0 ≤ c then (c : ℝ) * 1.6094379126 else (c : ℝ) * 1.6094379123) -
      (x + x ^ 2 / 2 + x ^ 3 / 3) + |x| ^ 4 / (1 - |x|) ≤ hi) :
    Real.log y ≤ hi := by
  have h1mx : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hlog_le : Real.log y ≤ Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - x)) :=
    Real.log_le_log hy_pos hy
  have hmul : Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * (1 - x)) =
      (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
        Real.log (1 - x) := by
    rw [Real.log_mul (by positivity) h1mx.ne', log_two_pow_three_pow_five]
  have ha : (a : ℝ) * Real.log 2 ≤
      (if 0 ≤ a then (a : ℝ) * 0.6931471808 else (a : ℝ) * 0.6931471803) := by
    split_ifs with ha0
    · exact mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by exact_mod_cast ha0)
    · exact mul_le_mul_of_nonpos_left Real.log_two_gt_d9.le
        (by exact_mod_cast (not_le.mp ha0).le)
  have hb : (b : ℝ) * Real.log 3 ≤
      (if 0 ≤ b then (b : ℝ) * 1.0986122888 else (b : ℝ) * 1.0986122885) := by
    split_ifs with hb0
    · exact mul_le_mul_of_nonneg_left Real.log_three_lt_d9.le (by exact_mod_cast hb0)
    · exact mul_le_mul_of_nonpos_left Real.log_three_gt_d9.le
        (by exact_mod_cast (not_le.mp hb0).le)
  have hc : (c : ℝ) * Real.log 5 ≤
      (if 0 ≤ c then (c : ℝ) * 1.6094379126 else (c : ℝ) * 1.6094379123) := by
    split_ifs with hc0
    · exact mul_le_mul_of_nonneg_left Real.log_five_lt_d9.le (by exact_mod_cast hc0)
    · exact mul_le_mul_of_nonpos_left Real.log_five_gt_d9.le
        (by exact_mod_cast (not_le.mp hc0).le)
  linarith [(log_one_sub_bounds hx).2]

private lemma div_bounds_of_neg {N : ℝ} (N_lo N_hi : ℝ) {D D_lo D_hi L U : ℝ}
    (hN_lo : N_lo ≤ N) (hN_hi : N ≤ N_hi) (hN_nonpos : N_hi ≤ 0)
    (hD_lo : D_lo ≤ D) (hD_hi : D ≤ D_hi) (hD_neg : D_hi < 0)
    (hL : L ≤ N_hi / D_lo) (hU : N_lo / D_hi ≤ U) :
    L ≤ N / D ∧ N / D ≤ U := by
  have hmD_pos : 0 < -D := neg_pos.mpr (hD_hi.trans_lt hD_neg)
  have hmD_hi_pos : 0 < -D_hi := neg_pos.mpr hD_neg
  have hmD_lo_pos : 0 < -D_lo := neg_pos.mpr (hD_lo.trans_lt (hD_hi.trans_lt hD_neg))
  have h1 : (-N_hi) / (-D_lo) ≤ (-N) / (-D) := by
    calc (-N_hi) / (-D_lo) ≤ (-N) / (-D_lo) :=
          div_le_div_of_nonneg_right (neg_le_neg hN_hi) hmD_lo_pos.le
      _ ≤ (-N) / (-D) :=
          div_le_div_of_nonneg_left (neg_nonneg.mpr (hN_hi.trans hN_nonpos))
            hmD_pos (neg_le_neg hD_lo)
  have h2 : (-N) / (-D) ≤ (-N_lo) / (-D_hi) := by
    calc (-N) / (-D) ≤ (-N_lo) / (-D) :=
          div_le_div_of_nonneg_right (neg_le_neg hN_lo) hmD_pos.le
      _ ≤ (-N_lo) / (-D_hi) :=
          div_le_div_of_nonneg_left (neg_nonneg.mpr (hN_lo.trans (hN_hi.trans hN_nonpos)))
            hmD_hi_pos (neg_le_neg hD_hi)
  simp only [neg_div_neg_eq] at h1 h2
  exact ⟨hL.trans h1, h2.trans hU⟩

private lemma floor_eq_of_Ioo {x : ℝ} {n : ℕ} (hlo : (n : ℝ) < x)
    (hhi : x < ((n + 1 : ℕ) : ℝ)) : ⌊x⌋₊ = n :=
  (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hlo.le)).mpr ⟨hlo.le, by simpa using hhi⟩

private lemma singleton_omega_eq {p : EuclideanSpace ℝ (Fin 2)}
    {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X = {p})
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (k : ℕ) :
    dpcpStepVal X runningH φ k = φ (runningH^[k] p) := by
  rw [dpcpStepVal_apply, hX, Set.image_singleton, csSup_singleton]; rfl

/-! ## 2. Section 5.3.3: Initial Condition Set $\mathsf{X}_c = \{z^0\}$ -/

section CaseXc

private lemma z0_norm_sq : ‖vec2 (22 / 10) (-2)‖ ^ 2 = 221 / 25 := by
  rw [vec2_norm_sq]; norm_num

private lemma rC_mem_Ioo : runningRhoUnder < (221 / 25 : ℝ) ∧ (221 / 25 : ℝ) < runningRhoBar :=
  ⟨by linarith [runningRhoUnder_bounds], by linarith [runningRhoBar_bounds]⟩

private lemma fc_eq : runningAuxF (221 / 25) = 8628061 / 1000000 := by
  rw [runningAuxF_apply]; norm_num

private lemma fc_gt_rhoUnder : runningRhoUnder < runningAuxF (221 / 25) := by
  rw [fc_eq]; linarith [runningRhoUnder_bounds]

private lemma bc_eq : runningAuxG (runningAuxF (221 / 25)) = 59187314619721 / 64000000000000 := by
  rw [fc_eq, runningAuxG_eq (by norm_num)]; norm_num

/-- Setup and closed-form Lyapunov stopping formula for $\mathsf{X}_c = \{(2.2, -2)\}$
(Section 5.3.3): $r^c = \|z^0\|^2 = 8.84 \in (\underline{\rho}, \overline{\rho})$ is the smallest
enclosing ball radius, $\overline{\mathsf{V}_{\mathsf{X}_c}} = e \|\mathsf{H}(z^0)\|^2 =
e \mathfrak{f}(8.84) \in (23.453, 23.454)$, and
$N_{\mathsf{H}}^{8.84}(\mathsf{V}) = \mathfrak{g}(\mathfrak{f}(8.84)) \in (0.924801, 0.924802)$. -/
theorem runningInitC_lyap_setup :
    let z0 := vec2 (22 / 10) (-2)
    let rc : ℝ := 221 / 25
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt rc)
    let h := runningHLyapFun runningInitC
    let β := (posDefRatioOp runningH D runningV).toReal
    runningInitC.Nonempty ∧ runningInitC ≠ {0} ∧
      ‖z0‖ ^ 2 = rc ∧
      runningRhoUnder < rc ∧ rc < runningRhoBar ∧
      runningInitC ⊆ D ∧
      (∀ r : ℝ, runningInitC ⊆ Metric.closedBall 0 (Real.sqrt r) → rc ≤ r) ∧
      runningAuxF rc = 8628061 / 1000000 ∧
      runningRhoUnder < runningAuxF rc ∧
      stateSupOn runningV runningInitC = Real.exp 1 * ‖runningH z0‖ ^ 2 ∧
      stateSupOn runningV runningInitC = Real.exp 1 * runningAuxF rc ∧
      (23453 / 1000 < stateSupOn runningV runningInitC ∧
        stateSupOn runningV runningInitC < 23454 / 1000) ∧
      posDefRatioOp runningH D runningV = ENNReal.ofReal (runningAuxG (runningAuxF rc)) ∧
      β = runningAuxG (runningAuxF rc) ∧
      β = 59187314619721 / 64000000000000 ∧
      (924801 / 1000000 < β ∧ β < 924802 / 1000000) ∧
      HoldsMainAssum runningInitC runningH coordProj1 ∧
      HoldsMainAssum runningInitC runningH coordProj2 ∧
      HoldsPositivityAssum runningInitC runningH coordProj1 ∧
      HoldsPositivityAssum runningInitC runningH coordProj2 ∧
      IsUsefulPair (runningOmega1 runningInitC) h β ∧
      IsUsefulPair (runningOmega2 runningInitC) h β ∧
      (∀ y ∈ Set.Icc (0 : ℝ) (Real.sqrt (stateSupOn runningV runningInitC)),
        omegaInv h y = y ^ 2 / (Real.exp 1 * ‖runningH z0‖ ^ 2)) ∧
      (∀ k : ℕ, 0 < runningOmega1 runningInitC k →
        k ∈ residualRanks (runningOmega1 runningInitC) h ∧
        stoppingBoundFuReal (runningOmega1 runningInitC) k h β =
          (2 * Real.log (runningOmega1 runningInitC k) - 2 * Real.log ‖runningH z0‖ - 1) /
            Real.log β ∧
        stoppingBoundFuReal (runningOmega1 runningInitC) k h β =
          (2 * Real.log (runningOmega1 runningInitC k) - 1 - Real.log (8628061 / 1000000)) /
            Real.log β) ∧
      (∀ k : ℕ, 0 < runningOmega2 runningInitC k →
        k ∈ residualRanks (runningOmega2 runningInitC) h ∧
        stoppingBoundFuReal (runningOmega2 runningInitC) k h β =
          (2 * Real.log (runningOmega2 runningInitC k) - 2 * Real.log ‖runningH z0‖ - 1) /
            Real.log β ∧
        stoppingBoundFuReal (runningOmega2 runningInitC) k h β =
          (2 * Real.log (runningOmega2 runningInitC k) - 1 - Real.log (8628061 / 1000000)) /
            Real.log β) := by
  intro z0 rc D h β
  have hne : runningInitC.Nonempty := ⟨z0, by rw [runningInitC_def]; exact Set.mem_singleton z0⟩
  have hz0_ne0 : z0 ≠ 0 := fun h0 ↦ by
    have hsq0 : ‖z0‖ ^ 2 = 0 := by simp [h0]
    dsimp only [z0] at hsq0
    rw [z0_norm_sq] at hsq0
    norm_num at hsq0
  have hne0 : runningInitC ≠ {0} := fun heq ↦ by
    have hmem : z0 ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← heq, runningInitC_def]; exact Set.mem_singleton z0
    exact hz0_ne0 (Set.mem_singleton_iff.mp hmem)
  have hsub : runningInitC ⊆ D := fun x hx ↦ by
    rw [runningInitC_def, Set.mem_singleton_iff] at hx
    subst hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le (by dsimp only [z0, rc]; rw [z0_norm_sq])
  have hmin : ∀ r : ℝ, runningInitC ⊆ Metric.closedBall 0 (Real.sqrt r) → rc ≤ r := fun r hr ↦ by
    have hz_mem := hr (by rw [runningInitC_def]; exact Set.mem_singleton z0)
    rw [Metric.mem_closedBall, dist_zero_right] at hz_mem
    have hsqrt_pos : 0 < Real.sqrt r :=
      lt_of_lt_of_le (norm_pos_iff.mpr hz0_ne0) hz_mem
    have hr_pos : 0 < r := Real.sqrt_pos.mp hsqrt_pos
    have hsq : ‖z0‖ ^ 2 ≤ (Real.sqrt r) ^ 2 := (sq_le_sq₀ (norm_nonneg z0) hsqrt_pos.le).mpr hz_mem
    rw [Real.sq_sqrt hr_pos.le] at hsq
    dsimp only [z0, rc] at hsq ⊢
    rwa [z0_norm_sq] at hsq
  have hsupV_eq : stateSupOn runningV runningInitC = Real.exp 1 * runningAuxF rc :=
    running_stateSupOn_runningV_gt_rhoUnder rC_mem_Ioo.1 rC_mem_Ioo.2 hsub
      ⟨z0, by rw [runningInitC_def]; exact Set.mem_singleton z0,
        by dsimp only [z0, rc]; exact z0_norm_sq⟩
  have hHz0_sq : ‖runningH z0‖ ^ 2 = runningAuxF rc := by
    rw [runningH_norm_sq]; dsimp only [z0, rc]; rw [z0_norm_sq]
  have hsupV_Hz : stateSupOn runningV runningInitC = Real.exp 1 * ‖runningH z0‖ ^ 2 := by
    rw [hsupV_eq, hHz0_sq]
  have hsupV_bounds :
      23453 / 1000 < stateSupOn runningV runningInitC ∧
        stateSupOn runningV runningInitC < 23454 / 1000 := by
    rw [hsupV_eq, fc_eq]
    exact ⟨by nlinarith [Real.exp_one_gt_d9], by nlinarith [Real.exp_one_lt_d9]⟩
  have hratio :
      posDefRatioOp runningH D runningV = ENNReal.ofReal (runningAuxG (runningAuxF rc)) := by
    rw [runningV_posDefRatioOp_eq_gt_rhoUnder rC_mem_Ioo.1 rC_mem_Ioo.2]
    exact ite_eq_right_iff.mpr fun hle ↦ absurd fc_gt_rhoUnder hle.not_gt
  have hβ_eq : β = runningAuxG (runningAuxF rc) := by
    dsimp only [β]
    rw [hratio, ENNReal.toReal_ofReal (runningAuxG_pos _).le]
  have hβ_val : β = 59187314619721 / 64000000000000 := by
    rw [hβ_eq]; exact bc_eq
  have hβ_bounds : 924801 / 1000000 < β ∧ β < 924802 / 1000000 := by
    rw [hβ_val]; constructor <;> norm_num
  have hmain := runningOmega_holdsMainAssum hne (by norm_num) rC_mem_Ioo.2.le hsub
  have hpos := runningOmega_positivity hne hne0 (by norm_num) rC_mem_Ioo.2 hsub
  have hlyap := running_lyap_pair_useful hne hne0 (by norm_num) rC_mem_Ioo.2 hsub
  have hMV_pos : 0 < stateSupOn runningV runningInitC := by linarith [hsupV_bounds.1]
  have hinv : ∀ y ∈ Set.Icc (0 : ℝ) (Real.sqrt (stateSupOn runningV runningInitC)),
      omegaInv h y = y ^ 2 / (Real.exp 1 * ‖runningH z0‖ ^ 2) := fun y hy ↦ by
    rw [← hsupV_Hz]
    exact omegaInv_runningHLyapFun hMV_pos hy.1 hy.2
  have hlogMV_Hz : Real.log (stateSupOn runningV runningInitC) =
      1 + 2 * Real.log ‖runningH z0‖ := by
    have hHz_pos : 0 < ‖runningH z0‖ := norm_pos_iff.mpr (runningH_ne_zero_of_ne_zero hz0_ne0)
    rw [hsupV_Hz, Real.log_mul (Real.exp_pos 1).ne' (pow_pos hHz_pos 2).ne', Real.log_exp,
      Real.log_pow]
    push_cast; rfl
  have hlogMV_fc : Real.log (stateSupOn runningV runningInitC) =
      1 + Real.log (8628061 / 1000000) := by
    rw [hsupV_eq, fc_eq, Real.log_mul (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
  refine ⟨hne, hne0, by dsimp only [z0, rc]; exact z0_norm_sq, rC_mem_Ioo.1, rC_mem_Ioo.2,
    hsub, hmin, fc_eq, fc_gt_rhoUnder, hsupV_Hz, hsupV_eq, hsupV_bounds, hratio, hβ_eq, hβ_val,
    hβ_bounds, hmain.1, hmain.2, hpos.1, hpos.2, hlyap.2.2.1, hlyap.2.2.2.1, hinv,
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have h1 := hlyap.2.2.2.2.1 k hk
    refine ⟨h1.1, ?_, ?_⟩
    · rw [h1.2, hlogMV_Hz]; dsimp only [β, D]; ring
    · rw [h1.2, hlogMV_fc]; dsimp only [β, D]; ring
  · have h2 := hlyap.2.2.2.2.2 k hk
    refine ⟨h2.1, ?_, ?_⟩
    · rw [h2.2, hlogMV_Hz]; dsimp only [β, D]; ring
    · rw [h2.2, hlogMV_fc]; dsimp only [β, D]; ring

/-- Trajectory coordinates and interval box bounds for $z^0 = (2.2, -2)$ at steps `k = 0..6`
(Section 5.3.3): exact values at `k = 0, 1`, box bounds at `k = 2..6`, norm-square contractions
at `k = 4, 6`, and first positive rank `5` for $\omega_c^2$. -/
theorem runningInitC_iterates :
    let z0 := vec2 (22 / 10) (-2)
    runningH z0 = vec2 (1203 / 500) (-337 / 200) ∧
      (626191 / 250000 ≤ (runningH^[2] z0) 0 ∧ (runningH^[2] z0) 0 ≤ 500953 / 200000) ∧
      (-1305911 / 1000000 ≤ (runningH^[2] z0) 1 ∧ (runningH^[2] z0) 1 ≤ -130591 / 100000) ∧
      (293551 / 125000 ≤ (runningH^[3] z0) 0 ∧ (runningH^[3] z0) 0 ≤ 587103 / 250000) ∧
      (-82619 / 100000 ≤ (runningH^[3] z0) 1 ∧ (runningH^[3] z0) 1 ≤ -826187 / 1000000) ∧
      (325807 / 200000 ≤ (runningH^[4] z0) 0 ∧ (runningH^[4] z0) 0 ≤ 814523 / 500000) ∧
      (-60807 / 250000 ≤ (runningH^[4] z0) 1 ∧ (runningH^[4] z0) 1 ≤ -121611 / 500000) ∧
      (379201 / 1000000 ≤ (runningH^[5] z0) 0 ∧ (runningH^[5] z0) 0 ≤ 379213 / 1000000) ∧
      (151549 / 1000000 ≤ (runningH^[5] z0) 1 ∧ (runningH^[5] z0) 1 ≤ 75777 / 500000) ∧
      ‖runningH^[4] z0‖ ^ 2 ≤ 2712951 / 1000000 ∧
      ‖runningH^[6] z0‖ ^ 2 ≤ 4416 / 1000000 ∧
      runningOmega1 runningInitC 0 = 22 / 10 ∧
      runningOmega1 runningInitC 1 = 1203 / 500 ∧
      runningOmega1 runningInitC 2 = coordProj1 (runningH^[2] z0) ∧
      runningOmega1 runningInitC 3 ≤ 587103 / 250000 ∧
      runningOmega2 runningInitC 0 < 0 ∧
      runningOmega2 runningInitC 1 < 0 ∧
      runningOmega2 runningInitC 2 < 0 ∧
      runningOmega2 runningInitC 3 < 0 ∧
      runningOmega2 runningInitC 4 < 0 ∧
      runningOmega2 runningInitC 5 = coordProj2 (runningH^[5] z0) ∧
      sInf {k : ℕ | 0 < runningOmega2 runningInitC k} = 5 := by
  intro z0
  have h1_eq : runningH z0 = vec2 (1203 / 500) (-337 / 200) := by
    dsimp only [z0]; rw [runningH_vec2]; norm_num
  have h1_box : (1203 / 500 ≤ (runningH z0) 0 ∧ (runningH z0) 0 ≤ 1203 / 500) ∧
      (-337 / 200 ≤ (runningH z0) 1 ∧ (runningH z0) 1 ≤ -337 / 200) := by
    simp [h1_eq]
  have h2 : (626191 / 250000 ≤ (runningH^[2] z0) 0 ∧ (runningH^[2] z0) 0 ≤ 500953 / 200000) ∧
      (-1305911 / 1000000 ≤ (runningH^[2] z0) 1 ∧ (runningH^[2] z0) 1 ≤ -130591 / 100000) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact runningH_box_step h1_box.1 h1_box.2 (Or.inl (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (293551 / 125000 ≤ (runningH^[3] z0) 0 ∧ (runningH^[3] z0) 0 ≤ 587103 / 250000) ∧
      (-82619 / 100000 ≤ (runningH^[3] z0) 1 ∧ (runningH^[3] z0) 1 ≤ -826187 / 1000000) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h2.1 h2.2 (Or.inl (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : (325807 / 200000 ≤ (runningH^[4] z0) 0 ∧ (runningH^[4] z0) 0 ≤ 814523 / 500000) ∧
      (-60807 / 250000 ≤ (runningH^[4] z0) 1 ∧ (runningH^[4] z0) 1 ≤ -121611 / 500000) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h3.1 h3.2 (Or.inl (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : (379201 / 1000000 ≤ (runningH^[5] z0) 0 ∧ (runningH^[5] z0) 0 ≤ 379213 / 1000000) ∧
      (151549 / 1000000 ≤ (runningH^[5] z0) 1 ∧ (runningH^[5] z0) 1 ≤ 75777 / 500000) := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h4.1 h4.2 (Or.inl (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : (-29221 / 500000 ≤ (runningH^[6] z0) 0 ∧ (runningH^[6] z0) 0 ≤ -29219 / 500000) ∧
      (6323 / 200000 ≤ (runningH^[6] z0) 1 ∧ (runningH^[6] z0) 1 ≤ 15809 / 500000) := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h5.1 h5.2 (Or.inl (by norm_num)) (Or.inl (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hn4 : ‖runningH^[4] z0‖ ^ 2 ≤ 2712951 / 1000000 :=
    runningH_norm_sq_le_of_box h4.1 h4.2 (Or.inl (by norm_num)) (Or.inr (by norm_num)) (by norm_num)
  have hn6 : ‖runningH^[6] z0‖ ^ 2 ≤ 4416 / 1000000 :=
    runningH_norm_sq_le_of_box h6.1 h6.2 (Or.inr (by norm_num)) (Or.inl (by norm_num)) (by norm_num)
  have hw1_0 : runningOmega1 runningInitC 0 = 22 / 10 := by
    rw [runningOmega1_def, singleton_omega_eq runningInitC_def]
    simp [coordProj1_apply]
  have hw1_1 : runningOmega1 runningInitC 1 = 1203 / 500 := by
    rw [runningOmega1_def, singleton_omega_eq runningInitC_def]
    simp only [Function.iterate_one, coordProj1_apply]
    dsimp only [z0] at h1_eq
    rw [h1_eq, vec2_zero_apply]
  have hw1_2 : runningOmega1 runningInitC 2 = coordProj1 (runningH^[2] z0) := by
    rw [runningOmega1_def, singleton_omega_eq runningInitC_def]
  have hw1_3 : runningOmega1 runningInitC 3 ≤ 587103 / 250000 := by
    rw [runningOmega1_def, singleton_omega_eq runningInitC_def, coordProj1_apply]
    exact h3.1.2
  have hw2_0 : runningOmega2 runningInitC 0 < 0 := by
    rw [runningOmega2_def, singleton_omega_eq runningInitC_def]
    simp [coordProj2_apply]
  have hw2_1 : runningOmega2 runningInitC 1 < 0 := by
    rw [runningOmega2_def, singleton_omega_eq runningInitC_def]
    simp only [Function.iterate_one, coordProj2_apply]
    dsimp only [z0] at h1_eq
    rw [h1_eq, vec2_one_apply]; norm_num
  have hw2_2 : runningOmega2 runningInitC 2 < 0 := by
    rw [runningOmega2_def, singleton_omega_eq runningInitC_def, coordProj2_apply]
    have hb : (runningH^[2] (vec2 (22 / 10) (-2))) 1 ≤ -130591 / 100000 := h2.2.2
    linarith [hb]
  have hw2_3 : runningOmega2 runningInitC 3 < 0 := by
    rw [runningOmega2_def, singleton_omega_eq runningInitC_def, coordProj2_apply]
    have hb : (runningH^[3] (vec2 (22 / 10) (-2))) 1 ≤ -826187 / 1000000 := h3.2.2
    linarith [hb]
  have hw2_4 : runningOmega2 runningInitC 4 < 0 := by
    rw [runningOmega2_def, singleton_omega_eq runningInitC_def, coordProj2_apply]
    have hb : (runningH^[4] (vec2 (22 / 10) (-2))) 1 ≤ -121611 / 500000 := h4.2.2
    linarith [hb]
  have hw2_5 : runningOmega2 runningInitC 5 = coordProj2 (runningH^[5] z0) := by
    rw [runningOmega2_def, singleton_omega_eq runningInitC_def]
  have hsInf : sInf {k : ℕ | 0 < runningOmega2 runningInitC k} = 5 := by
    refine le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨5, ?_⟩ fun k hk ↦ ?_)
    · change 0 < runningOmega2 runningInitC 5
      rw [hw2_5, coordProj2_apply]; linarith [h5.2.1]
    · change 0 < runningOmega2 runningInitC 5
      rw [hw2_5, coordProj2_apply]; linarith [h5.2.1]
    · by_contra hlt
      have hk5 : k < 5 := not_le.mp hlt
      interval_cases k
      · exact hw2_0.not_gt hk
      · exact hw2_1.not_gt hk
      · exact hw2_2.not_gt hk
      · exact hw2_3.not_gt hk
      · exact hw2_4.not_gt hk
  exact ⟨h1_eq, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, hn4, hn6,
    hw1_0, hw1_1, hw1_2, hw1_3, hw2_0, hw2_1, hw2_2, hw2_3, hw2_4, hw2_5, hsInf⟩

private lemma xc_log_const_bounds :
    ((2155019 / 1000000 : ℝ) ≤ Real.log (8628061 / 1000000) ∧
      Real.log (8628061 / 1000000) ≤ (2155021 / 1000000 : ℝ)) ∧
    ((-78177 / 1000000 : ℝ) ≤ Real.log (59187314619721 / 64000000000000 : ℝ) ∧
      Real.log (59187314619721 / 64000000000000 : ℝ) ≤ (-3127 / 40000 : ℝ)) := by
  have hfc_lo : (2155019 / 1000000 : ℝ) ≤ Real.log (8628061 / 1000000) :=
    le_log_of_scale 3 3 (-2) (691 / 500000) (2155019 / 1000000) (by norm_num) (by norm_num)
      (by norm_num)
  have hfc_hi : Real.log (8628061 / 1000000) ≤ (2155021 / 1000000 : ℝ) :=
    log_le_of_scale 3 3 (-2) (1381 / 1000000) (2155021 / 1000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hbc_lo : (-78177 / 1000000 : ℝ) ≤ Real.log (59187314619721 / 64000000000000 : ℝ) :=
    le_log_of_scale 0 (-3) 2 (243 / 200000) (-78177 / 1000000) (by norm_num) (by norm_num)
      (by norm_num)
  have hbc_hi : Real.log (59187314619721 / 64000000000000 : ℝ) ≤ (-3127 / 40000 : ℝ) :=
    log_le_of_scale 0 (-3) 2 (607 / 500000) (-3127 / 40000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact ⟨⟨hfc_lo, hfc_hi⟩, ⟨hbc_lo, hbc_hi⟩⟩

private lemma xc_omega_log_bounds :
    ((98557 / 125000 : ℝ) ≤ Real.log (runningOmega1 runningInitC 0) ∧
      Real.log (runningOmega1 runningInitC 0) ≤ (394229 / 500000 : ℝ)) ∧
    ((175593 / 200000 : ℝ) ≤ Real.log (runningOmega1 runningInitC 1) ∧
      Real.log (runningOmega1 runningInitC 1) ≤ (877967 / 1000000 : ℝ)) ∧
    ((918193 / 1000000 : ℝ) ≤ Real.log (runningOmega1 runningInitC 2) ∧
      Real.log (runningOmega1 runningInitC 2) ≤ (183639 / 200000 : ℝ)) ∧
    ((-1886847 / 1000000 : ℝ) ≤ Real.log (runningOmega2 runningInitC 5) ∧
      Real.log (runningOmega2 runningInitC 5) ≤ (-471703 / 250000 : ℝ)) := by
  rcases runningInitC_iterates with
    ⟨_, h2_0, _, _, _, _, _, _, h5_1, _, _, hw1_0, hw1_1, hw1_2, _, _, _, _, _, _, hw2_5, _⟩
  have hw1_0_pos : 0 < runningOmega1 runningInitC 0 := by linarith [hw1_0]
  have hw1_1_pos : 0 < runningOmega1 runningInitC 1 := by linarith [hw1_1]
  have hw1_2_bounds : 626191 / 250000 ≤ runningOmega1 runningInitC 2 ∧
      runningOmega1 runningInitC 2 ≤ 500953 / 200000 := by
    rw [hw1_2, coordProj1_apply]; exact h2_0
  have hw1_2_pos : 0 < runningOmega1 runningInitC 2 := by linarith [hw1_2_bounds.1]
  have hw2_5_bounds : 151549 / 1000000 ≤ runningOmega2 runningInitC 5 ∧
      runningOmega2 runningInitC 5 ≤ 75777 / 500000 := by
    rw [hw2_5, coordProj2_apply]; exact h5_1
  have hw2_5_pos : 0 < runningOmega2 runningInitC 5 := by linarith [hw2_5_bounds.1]
  have hlog_w10_lo : (98557 / 125000 : ℝ) ≤ Real.log (runningOmega1 runningInitC 0) :=
    le_log_of_scale (-9) 2 3 (-311 / 250000) (98557 / 125000) (by norm_num)
      (by rw [hw1_0]; norm_num) (by norm_num)
  have hlog_w10_hi : Real.log (runningOmega1 runningInitC 0) ≤ (394229 / 500000 : ℝ) :=
    log_le_of_scale (-9) 2 3 (-249 / 200000) (394229 / 500000) hw1_0_pos (by norm_num)
      (by rw [hw1_0]; norm_num) (by norm_num)
  have hlog_w11_lo : (175593 / 200000 : ℝ) ≤ Real.log (runningOmega1 runningInitC 1) :=
    le_log_of_scale (-4) (-4) 5 (273 / 125000) (175593 / 200000) (by norm_num)
      (by rw [hw1_1]; norm_num) (by norm_num)
  have hlog_w11_hi : Real.log (runningOmega1 runningInitC 1) ≤ (877967 / 1000000 : ℝ) :=
    log_le_of_scale (-4) (-4) 5 (2183 / 1000000) (877967 / 1000000) hw1_1_pos (by norm_num)
      (by rw [hw1_1]; norm_num) (by norm_num)
  have hlog_w12_lo : (918193 / 1000000 : ℝ) ≤ Real.log (runningOmega1 runningInitC 2) :=
    le_log_of_scale (-1) 0 1 (-381 / 200000) (918193 / 1000000) (by norm_num)
      (le_trans (by norm_num) hw1_2_bounds.1) (by norm_num)
  have hlog_w12_hi : Real.log (runningOmega1 runningInitC 2) ≤ (183639 / 200000 : ℝ) :=
    log_le_of_scale (-1) 0 1 (-953 / 500000) (183639 / 200000) hw1_2_pos (by norm_num)
      (le_trans hw1_2_bounds.2 (by norm_num)) (by norm_num)
  have hlog_w25_lo : (-1886847 / 1000000 : ℝ) ≤ Real.log (runningOmega2 runningInitC 5) :=
    le_log_of_scale 9 (-3) (-3) (51 / 50000) (-1886847 / 1000000) (by norm_num)
      (le_trans (by norm_num) hw2_5_bounds.1) (by norm_num)
  have hlog_w25_hi : Real.log (runningOmega2 runningInitC 5) ≤ (-471703 / 250000 : ℝ) :=
    log_le_of_scale 9 (-3) (-3) (493 / 500000) (-471703 / 250000) hw2_5_pos (by norm_num)
      (le_trans hw2_5_bounds.2 (by norm_num)) (by norm_num)
  exact ⟨⟨hlog_w10_lo, hlog_w10_hi⟩, ⟨hlog_w11_lo, hlog_w11_hi⟩,
    ⟨hlog_w12_lo, hlog_w12_hi⟩, ⟨hlog_w25_lo, hlog_w25_hi⟩⟩

private lemma xc_fu1_bounds :
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (221 / 25))
    let h := runningHLyapFun runningInitC
    let β := (posDefRatioOp runningH D runningV).toReal
    (0 ∈ residualRanks (runningOmega1 runningInitC) h ∧
      1 ∈ residualRanks (runningOmega1 runningInitC) h ∧
      2 ∈ residualRanks (runningOmega1 runningInitC) h) ∧
    (20186 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitC) 0 h β ∧
      stoppingBoundFuReal (runningOmega1 runningInitC) 0 h β < 20187 / 1000 ∧
      ⌊stoppingBoundFuReal (runningOmega1 runningInitC) 0 h β⌋₊ = 20) ∧
    (17896 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitC) 1 h β ∧
      stoppingBoundFuReal (runningOmega1 runningInitC) 1 h β < 17897 / 1000 ∧
      ⌊stoppingBoundFuReal (runningOmega1 runningInitC) 1 h β⌋₊ = 17) ∧
    (16867 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitC) 2 h β ∧
      stoppingBoundFuReal (runningOmega1 runningInitC) 2 h β < 16868 / 1000 ∧
      ⌊stoppingBoundFuReal (runningOmega1 runningInitC) 2 h β⌋₊ = 16) := by
  intro D h β
  rcases runningInitC_lyap_setup with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hβ_val, _, _, _, _, _, _, _, _, hresF1, _⟩
  rcases runningInitC_iterates with ⟨_, h2_0, _, _, _, _, _, _, _, _, _, hw1_0, hw1_1, hw1_2, _⟩
  have hw1_0_pos : 0 < runningOmega1 runningInitC 0 := by linarith [hw1_0]
  have hw1_1_pos : 0 < runningOmega1 runningInitC 1 := by linarith [hw1_1]
  have hw1_2_lo : 626191 / 250000 ≤ runningOmega1 runningInitC 2 := by
    rw [hw1_2, coordProj1_apply]; exact h2_0.1
  have hw1_2_pos : 0 < runningOmega1 runningInitC 2 := by linarith [hw1_2_lo]
  obtain ⟨hres1_0, _, hF1_0⟩ := hresF1 0 hw1_0_pos
  obtain ⟨hres1_1, _, hF1_1⟩ := hresF1 1 hw1_1_pos
  obtain ⟨hres1_2, _, hF1_2⟩ := hresF1 2 hw1_2_pos
  obtain ⟨⟨hlog_fc_lo, hlog_fc_hi⟩, ⟨hlog_bc_lo0, hlog_bc_hi0⟩⟩ := xc_log_const_bounds
  obtain ⟨⟨hlog_w10_lo, hlog_w10_hi⟩, ⟨hlog_w11_lo, hlog_w11_hi⟩,
    ⟨hlog_w12_lo, hlog_w12_hi⟩, _⟩ := xc_omega_log_bounds
  have hlog_bc_lo : (-78177 / 1000000 : ℝ) ≤ Real.log β := by
    dsimp only [β, D]; rw [hβ_val]; exact hlog_bc_lo0
  have hlog_bc_hi : Real.log β ≤ (-3127 / 40000 : ℝ) := by
    dsimp only [β, D]; rw [hβ_val]; exact hlog_bc_hi0
  have hfu10_lo_le : 201862 / 10000 ≤ stoppingBoundFuReal (runningOmega1 runningInitC) 0 h β ∧
      stoppingBoundFuReal (runningOmega1 runningInitC) 0 h β ≤ 201869 / 10000 := by
    rw [hF1_0]
    exact div_bounds_of_neg (-1578109 / 1000000) (-1578103 / 1000000)
      (by linarith [hlog_w10_lo, hlog_fc_hi]) (by linarith [hlog_w10_hi, hlog_fc_lo])
      (by norm_num) hlog_bc_lo hlog_bc_hi (by norm_num) (by norm_num) (by norm_num)
  have hfu10_icc :
      20186 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitC) 0 h β ∧
        stoppingBoundFuReal (runningOmega1 runningInitC) 0 h β < 20187 / 1000 :=
    ⟨by linarith [hfu10_lo_le.1], by linarith [hfu10_lo_le.2]⟩
  have hfu11_lo_le : 178963 / 10000 ≤ stoppingBoundFuReal (runningOmega1 runningInitC) 1 h β ∧
      stoppingBoundFuReal (runningOmega1 runningInitC) 1 h β ≤ 1789695 / 100000 := by
    rw [hF1_1]
    exact div_bounds_of_neg (-1399091 / 1000000) (-279817 / 200000)
      (by linarith [hlog_w11_lo, hlog_fc_hi]) (by linarith [hlog_w11_hi, hlog_fc_lo])
      (by norm_num) hlog_bc_lo hlog_bc_hi (by norm_num) (by norm_num) (by norm_num)
  have hfu11_icc :
      17896 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitC) 1 h β ∧
        stoppingBoundFuReal (runningOmega1 runningInitC) 1 h β < 17897 / 1000 :=
    ⟨by linarith [hfu11_lo_le.1], by linarith [hfu11_lo_le.2]⟩
  have hfu12_lo_le : 168672 / 10000 ≤ stoppingBoundFuReal (runningOmega1 runningInitC) 2 h β ∧
      stoppingBoundFuReal (runningOmega1 runningInitC) 2 h β ≤ 168678 / 10000 := by
    rw [hF1_2]
    exact div_bounds_of_neg (-263727 / 200000) (-1318629 / 1000000)
      (by linarith [hlog_w12_lo, hlog_fc_hi]) (by linarith [hlog_w12_hi, hlog_fc_lo])
      (by norm_num) hlog_bc_lo hlog_bc_hi (by norm_num) (by norm_num) (by norm_num)
  have hfu12_icc :
      16867 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitC) 2 h β ∧
        stoppingBoundFuReal (runningOmega1 runningInitC) 2 h β < 16868 / 1000 :=
    ⟨by linarith [hfu12_lo_le.1], by linarith [hfu12_lo_le.2]⟩
  have hfl10 : ⌊stoppingBoundFuReal (runningOmega1 runningInitC) 0 h β⌋₊ = 20 :=
    floor_eq_of_Ioo (by push_cast; linarith [hfu10_icc.1]) (by push_cast; linarith [hfu10_icc.2])
  have hfl11 : ⌊stoppingBoundFuReal (runningOmega1 runningInitC) 1 h β⌋₊ = 17 :=
    floor_eq_of_Ioo (by push_cast; linarith [hfu11_icc.1]) (by push_cast; linarith [hfu11_icc.2])
  have hfl12 : ⌊stoppingBoundFuReal (runningOmega1 runningInitC) 2 h β⌋₊ = 16 :=
    floor_eq_of_Ioo (by push_cast; linarith [hfu12_icc.1]) (by push_cast; linarith [hfu12_icc.2])
  exact ⟨⟨hres1_0, hres1_1, hres1_2⟩, ⟨hfu10_icc.1, hfu10_icc.2, hfl10⟩,
    ⟨hfu11_icc.1, hfu11_icc.2, hfl11⟩, ⟨hfu12_icc.1, hfu12_icc.2, hfl12⟩⟩

private lemma xc_fu2_bounds :
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (221 / 25))
    let h := runningHLyapFun runningInitC
    let β := (posDefRatioOp runningH D runningV).toReal
    (0 ∉ residualRanks (runningOmega2 runningInitC) h ∧
      1 ∉ residualRanks (runningOmega2 runningInitC) h ∧
      2 ∉ residualRanks (runningOmega2 runningInitC) h ∧
      3 ∉ residualRanks (runningOmega2 runningInitC) h ∧
      4 ∉ residualRanks (runningOmega2 runningInitC) h ∧
      5 ∈ residualRanks (runningOmega2 runningInitC) h) ∧
    (88627 / 1000 < stoppingBoundFuReal (runningOmega2 runningInitC) 5 h β ∧
      stoppingBoundFuReal (runningOmega2 runningInitC) 5 h β < 88631 / 1000 ∧
      ⌊stoppingBoundFuReal (runningOmega2 runningInitC) 5 h β⌋₊ = 88) := by
  intro D h β
  rcases runningInitC_lyap_setup with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hβ_val, _, _, _, _, _, _, _, _, _, hresF2⟩
  rcases runningInitC_iterates with
    ⟨_, _, _, _, _, _, _, _, h5_1, _, _, _, _, _, _, hw2_0, hw2_1, hw2_2, hw2_3, hw2_4, hw2_5, _⟩
  have hh0 : h 0 = 0 := (runningHLyapFun_zero_and_one runningInitC).1
  have hw2_5_lo : 151549 / 1000000 ≤ runningOmega2 runningInitC 5 := by
    rw [hw2_5, coordProj2_apply]; exact h5_1.1
  obtain ⟨hres2_5, _, hF2_5⟩ := hresF2 5 (by linarith [hw2_5_lo])
  have hres2_0 : 0 ∉ residualRanks (runningOmega2 runningInitC) h := by
    rw [mem_residualRanks_iff, hh0]; linarith [hw2_0]
  have hres2_1 : 1 ∉ residualRanks (runningOmega2 runningInitC) h := by
    rw [mem_residualRanks_iff, hh0]; linarith [hw2_1]
  have hres2_2 : 2 ∉ residualRanks (runningOmega2 runningInitC) h := by
    rw [mem_residualRanks_iff, hh0]; linarith [hw2_2]
  have hres2_3 : 3 ∉ residualRanks (runningOmega2 runningInitC) h := by
    rw [mem_residualRanks_iff, hh0]; linarith [hw2_3]
  have hres2_4 : 4 ∉ residualRanks (runningOmega2 runningInitC) h := by
    rw [mem_residualRanks_iff, hh0]; linarith [hw2_4]
  obtain ⟨⟨hlog_fc_lo, hlog_fc_hi⟩, ⟨hlog_bc_lo0, hlog_bc_hi0⟩⟩ := xc_log_const_bounds
  obtain ⟨_, _, _, ⟨hlog_w25_lo, hlog_w25_hi⟩⟩ := xc_omega_log_bounds
  have hlog_bc_lo : (-78177 / 1000000 : ℝ) ≤ Real.log β := by
    dsimp only [β, D]; rw [hβ_val]; exact hlog_bc_lo0
  have hlog_bc_hi : Real.log β ≤ (-3127 / 40000 : ℝ) := by
    dsimp only [β, D]; rw [hβ_val]; exact hlog_bc_hi0
  have hfu25_lo_le : 886276 / 10000 ≤ stoppingBoundFuReal (runningOmega2 runningInitC) 5 h β ∧
      stoppingBoundFuReal (runningOmega2 runningInitC) 5 h β ≤ 886309 / 10000 := by
    rw [hF2_5]
    exact div_bounds_of_neg (-1385743 / 200000) (-6928643 / 1000000)
      (by linarith [hlog_w25_lo, hlog_fc_hi]) (by linarith [hlog_w25_hi, hlog_fc_lo])
      (by norm_num) hlog_bc_lo hlog_bc_hi (by norm_num) (by norm_num) (by norm_num)
  have hfu25_icc :
      88627 / 1000 < stoppingBoundFuReal (runningOmega2 runningInitC) 5 h β ∧
        stoppingBoundFuReal (runningOmega2 runningInitC) 5 h β < 88631 / 1000 :=
    ⟨by linarith [hfu25_lo_le.1], by linarith [hfu25_lo_le.2]⟩
  have hfl25 : ⌊stoppingBoundFuReal (runningOmega2 runningInitC) 5 h β⌋₊ = 88 :=
    floor_eq_of_Ioo (by push_cast; linarith [hfu25_icc.1]) (by push_cast; linarith [hfu25_icc.2])
  exact ⟨⟨hres2_0, hres2_1, hres2_2, hres2_3, hres2_4, hres2_5⟩,
    ⟨hfu25_icc.1, hfu25_icc.2, hfl25⟩⟩

private lemma xc_strict_max :
    (∀ j : ℕ, j ≠ 2 → runningOmega1 runningInitC j < runningOmega1 runningInitC 2) ∧
      (∀ j : ℕ, j ≠ 5 → runningOmega2 runningInitC j < runningOmega2 runningInitC 5) := by
  let z0 := vec2 (22 / 10) (-2)
  rcases runningInitC_lyap_setup with ⟨_, _, hz0_sq, _, hrc_bar, _⟩
  rcases runningInitC_iterates with
    ⟨_, h2_0, _, _, _, _, _, _, h5_1, hn4, hn6,
      hw1_0, hw1_1, hw1_2, hw1_3, hw2_0, hw2_1, hw2_2, hw2_3, hw2_4, hw2_5, _⟩
  have hw1_2_bounds : 626191 / 250000 ≤ runningOmega1 runningInitC 2 ∧
      runningOmega1 runningInitC 2 ≤ 500953 / 200000 := by
    rw [hw1_2, coordProj1_apply]; exact h2_0
  have hw2_5_bounds : 151549 / 1000000 ≤ runningOmega2 runningInitC 5 ∧
      runningOmega2 runningInitC 5 ≤ 75777 / 500000 := by
    rw [hw2_5, coordProj2_apply]; exact h5_1
  have hz0_anti := runningH_iterate_norm_antitone (by rw [hz0_sq]; exact hrc_bar.le)
  have hn4' : ‖runningH^[4] z0‖ ^ 2 ≤ 2712951 / 1000000 := hn4
  have hn6' : ‖runningH^[6] z0‖ ^ 2 ≤ 4416 / 1000000 := hn6
  have h4norm : ‖runningH^[4] z0‖ < 626191 / 250000 :=
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith [hn4'])
  have h6norm : ‖runningH^[6] z0‖ < 151549 / 1000000 :=
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith [hn6'])
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rcases lt_trichotomy j 2 with hlt | rfl | hgt
    · interval_cases j
      · linarith [hw1_0, hw1_2_bounds.1]
      · linarith [hw1_1, hw1_2_bounds.1]
    · exact absurd rfl hj
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hj4
      · linarith [hw1_3, hw1_2_bounds.1]
      · have b := (coordProj1_le_norm _).trans_lt ((hz0_anti hj4).trans_lt h4norm)
        have hlt_w : runningOmega1 runningInitC j < 626191 / 250000 := by
          rw [runningOmega1_def, singleton_omega_eq runningInitC_def]
          exact b
        linarith [hw1_2_bounds.1, hlt_w]
  · rcases lt_trichotomy j 5 with hlt | rfl | hgt
    · interval_cases j
      · linarith [hw2_0, hw2_5_bounds.1]
      · linarith [hw2_1, hw2_5_bounds.1]
      · linarith [hw2_2, hw2_5_bounds.1]
      · linarith [hw2_3, hw2_5_bounds.1]
      · linarith [hw2_4, hw2_5_bounds.1]
    · exact absurd rfl hj
    · have b := (coordProj2_le_norm _).trans_lt ((hz0_anti hgt).trans_lt h6norm)
      have hlt_w : runningOmega2 runningInitC j < 151549 / 1000000 := by
        rw [runningOmega2_def, singleton_omega_eq runningInitC_def]
        exact b
      linarith [hw2_5_bounds.1, hlt_w]

private lemma algoStep_of_not_mem {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    {st : AlgoState} {k : ℕ} (hk : k ∉ residualRanks u h) :
    algoStep u h β st k = st := by
  rw [algoStep_def]
  split_ifs with h1 h2
  · exact absurd h2.1 hk
  · rfl
  · rfl

private lemma xc_algo_runs :
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (221 / 25))
    let h := runningHLyapFun runningInitC
    let β := (posDefRatioOp runningH D runningV).toReal
    algoRunSteps (runningOmega1 runningInitC) h β 17 =
        { stopK := 16, uMax := (runningOmega1 runningInitC 2 : EReal), kMax := 2 } ∧
      algoRunSteps (runningOmega2 runningInitC) h β 89 =
        { stopK := 88, uMax := (runningOmega2 runningInitC 5 : EReal), kMax := 5 } := by
  intro D h β
  rcases runningInitC_lyap_setup with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, huse1, huse2, _⟩
  rcases runningInitC_iterates with
    ⟨_, h2_0, _, _, _, _, _, _, _, _, _, hw1_0, hw1_1, hw1_2, _⟩
  rcases xc_fu1_bounds with
    ⟨⟨hres1_0, hres1_1, hres1_2⟩, ⟨_, _, hfl10⟩, ⟨_, _, hfl11⟩, ⟨_, _, hfl12⟩⟩
  rcases xc_fu2_bounds with
    ⟨⟨hres2_0, hres2_1, hres2_2, hres2_3, hres2_4, hres2_5⟩, ⟨_, _, hfl25⟩⟩
  obtain ⟨hstrict1, hstrict2⟩ := xc_strict_max
  have hw1_2_lo : 626191 / 250000 ≤ runningOmega1 runningInitC 2 := by
    rw [hw1_2, coordProj1_apply]; exact h2_0.1
  have halgo1 : algoRunSteps (runningOmega1 runningInitC) h β 17 =
      { stopK := 16, uMax := (runningOmega1 runningInitC 2 : EReal), kMax := 2 } := by
    have hp1 := (isUsefulPair_iff.mp huse1).1
    have hs1 : algoRunSteps (runningOmega1 runningInitC) h β 1 =
        { stopK := (20 : ℕ∞), uMax := (runningOmega1 runningInitC 0 : EReal), kMax := 0 } := by
      rw [algoRunSteps_succ, algoRunSteps_zero, algoStep_def]
      split_ifs with hk hcond
      · rw [(stoppingBoundFu_eq_coe_of_mem hp1 hres1_0).1, erealFloorNat_coe, hfl10]
        rfl
      · exact absurd ⟨hres1_0, EReal.bot_lt_coe _⟩ hcond
      · exact absurd (le_top : (0 : ℕ∞) ≤ ⊤) hk
    have hs2 : algoRunSteps (runningOmega1 runningInitC) h β 2 =
        { stopK := (17 : ℕ∞), uMax := (runningOmega1 runningInitC 1 : EReal), kMax := 1 } := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, algoRunSteps_succ, hs1, algoStep_def]
      split_ifs with hk hcond
      · rw [(stoppingBoundFu_eq_coe_of_mem hp1 hres1_1).1, erealFloorNat_coe, hfl11]
        rfl
      · exact absurd ⟨hres1_1, EReal.coe_lt_coe_iff.mpr (by linarith [hw1_0, hw1_1])⟩ hcond
      · exact absurd (by norm_num : (1 : ℕ∞) ≤ 20) hk
    have hs3 : algoRunSteps (runningOmega1 runningInitC) h β 3 =
        { stopK := (16 : ℕ∞), uMax := (runningOmega1 runningInitC 2 : EReal), kMax := 2 } := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, algoRunSteps_succ, hs2, algoStep_def]
      split_ifs with hk hcond
      · rw [(stoppingBoundFu_eq_coe_of_mem hp1 hres1_2).1, erealFloorNat_coe, hfl12]
        rfl
      · exact absurd ⟨hres1_2, EReal.coe_lt_coe_iff.mpr (by linarith [hw1_1, hw1_2_lo])⟩ hcond
      · exact absurd (by norm_num : (2 : ℕ∞) ≤ 17) hk
    have hall : ∀ d : ℕ, algoRunSteps (runningOmega1 runningInitC) h β (3 + d) =
        { stopK := (16 : ℕ∞), uMax := (runningOmega1 runningInitC 2 : EReal), kMax := 2 } := by
      intro d
      induction d with
      | zero => exact hs3
      | succ d ih =>
        rw [← add_assoc, algoRunSteps_succ, ih, algoStep_def]
        split_ifs with hk hcond
        · exact absurd (EReal.coe_lt_coe_iff.mp hcond.2) (hstrict1 (3 + d) (by omega)).not_gt
        · rfl
        · rfl
    exact hall 14
  have halgo2 : algoRunSteps (runningOmega2 runningInitC) h β 89 =
      { stopK := 88, uMax := (runningOmega2 runningInitC 5 : EReal), kMax := 5 } := by
    have hp2 := (isUsefulPair_iff.mp huse2).1
    have hs1 : algoRunSteps (runningOmega2 runningInitC) h β 1 =
        { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, algoRunSteps_zero, algoStep_of_not_mem hres2_0]
    have hs2 : algoRunSteps (runningOmega2 runningInitC) h β 2 =
        { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, hs1, algoStep_of_not_mem hres2_1]
    have hs3 : algoRunSteps (runningOmega2 runningInitC) h β 3 =
        { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, hs2, algoStep_of_not_mem hres2_2]
    have hs4 : algoRunSteps (runningOmega2 runningInitC) h β 4 =
        { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, hs3, algoStep_of_not_mem hres2_3]
    have hs5 : algoRunSteps (runningOmega2 runningInitC) h β 5 =
        { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, hs4, algoStep_of_not_mem hres2_4]
    have hs6 : algoRunSteps (runningOmega2 runningInitC) h β 6 =
        { stopK := (88 : ℕ∞), uMax := (runningOmega2 runningInitC 5 : EReal), kMax := 5 } := by
      rw [show (6 : ℕ) = 5 + 1 from rfl, algoRunSteps_succ, hs5, algoStep_def]
      split_ifs with hk hcond
      · rw [(stoppingBoundFu_eq_coe_of_mem hp2 hres2_5).1, erealFloorNat_coe, hfl25]
        rfl
      · exact absurd ⟨hres2_5, EReal.bot_lt_coe _⟩ hcond
      · exact absurd (le_top : (5 : ℕ∞) ≤ ⊤) hk
    have hall : ∀ d : ℕ, algoRunSteps (runningOmega2 runningInitC) h β (6 + d) =
        { stopK := (88 : ℕ∞), uMax := (runningOmega2 runningInitC 5 : EReal), kMax := 5 } := by
      intro d
      induction d with
      | zero => exact hs6
      | succ d ih =>
        rw [← add_assoc, algoRunSteps_succ, ih, algoStep_def]
        split_ifs with hk hcond
        · exact absurd (EReal.coe_lt_coe_iff.mp hcond.2) (hstrict2 (6 + d) (by omega)).not_gt
        · rfl
        · rfl
    exact hall 83
  exact ⟨halgo1, halgo2⟩

/-- Complete Lyapunov resolution for $\mathsf{X}_c$ (Section 5.3.3): stopping bounds at
`k = 0, 1, 2` for $\omega_c^1$ (`20.186..20.187`, `17.896..17.897`, `16.867..16.868`; floors
`20, 17, 16`), non-membership of `0..4` and stopping bound at `k = 5` for $\omega_c^2$
(`88.627..88.631`; floor `88`), maximizer sets `{2}` and `{5}`, optimal DPCP values and solutions
`(z⁰, 2)` and `(z⁰, 5)`, and exact `algoRunSteps` states. -/
theorem runningInitC_lyap_solution :
    let z0 := vec2 (22 / 10) (-2)
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (221 / 25))
    let h := runningHLyapFun runningInitC
    let β := (posDefRatioOp runningH D runningV).toReal
    0 ∈ residualRanks (runningOmega1 runningInitC) h ∧
      1 ∈ residualRanks (runningOmega1 runningInitC) h ∧
      2 ∈ residualRanks (runningOmega1 runningInitC) h ∧
      0 ∉ residualRanks (runningOmega2 runningInitC) h ∧
      1 ∉ residualRanks (runningOmega2 runningInitC) h ∧
      2 ∉ residualRanks (runningOmega2 runningInitC) h ∧
      3 ∉ residualRanks (runningOmega2 runningInitC) h ∧
      4 ∉ residualRanks (runningOmega2 runningInitC) h ∧
      5 ∈ residualRanks (runningOmega2 runningInitC) h ∧
      (20186 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitC) 0 h β ∧
        stoppingBoundFuReal (runningOmega1 runningInitC) 0 h β < 20187 / 1000 ∧
        ⌊stoppingBoundFuReal (runningOmega1 runningInitC) 0 h β⌋₊ = 20) ∧
      (17896 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitC) 1 h β ∧
        stoppingBoundFuReal (runningOmega1 runningInitC) 1 h β < 17897 / 1000 ∧
        ⌊stoppingBoundFuReal (runningOmega1 runningInitC) 1 h β⌋₊ = 17) ∧
      (16867 / 1000 < stoppingBoundFuReal (runningOmega1 runningInitC) 2 h β ∧
        stoppingBoundFuReal (runningOmega1 runningInitC) 2 h β < 16868 / 1000 ∧
        ⌊stoppingBoundFuReal (runningOmega1 runningInitC) 2 h β⌋₊ = 16) ∧
      (88627 / 1000 < stoppingBoundFuReal (runningOmega2 runningInitC) 5 h β ∧
        stoppingBoundFuReal (runningOmega2 runningInitC) 5 h β < 88631 / 1000 ∧
        ⌊stoppingBoundFuReal (runningOmega2 runningInitC) 5 h β⌋₊ = 88) ∧
      IsStoppingInteger runningInitC runningH coordProj1 20 ∧
      IsStoppingInteger runningInitC runningH coordProj1 17 ∧
      IsStoppingInteger runningInitC runningH coordProj1 16 ∧
      IsStoppingInteger runningInitC runningH coordProj2 88 ∧
      argmaxSeq (runningOmega1 runningInitC) = {2} ∧
      argmaxSeq (runningOmega2 runningInitC) = {5} ∧
      dpcpOptVal runningInitC runningH coordProj1 = coordProj1 (runningH^[2] z0) ∧
      dpcpOptVal runningInitC runningH coordProj2 = coordProj2 (runningH^[5] z0) ∧
      IsDPCPOptSol runningInitC runningH coordProj1 z0 2 ∧
      IsDPCPOptSol runningInitC runningH coordProj2 z0 5 ∧
      algoRunSteps (runningOmega1 runningInitC) h β 17 =
        { stopK := 16, uMax := (runningOmega1 runningInitC 2 : EReal), kMax := 2 } ∧
      algoRunSteps (runningOmega2 runningInitC) h β 89 =
        { stopK := 88, uMax := (runningOmega2 runningInitC 5 : EReal), kMax := 5 } := by
  intro z0 D h β
  rcases runningInitC_lyap_setup with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hmain1, hmain2, _, _, huse1, huse2, _⟩
  rcases runningInitC_iterates with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw1_2, _, _, _, _, _, _, hw2_5, _⟩
  rcases xc_fu1_bounds with ⟨⟨hres1_0, hres1_1, hres1_2⟩, hb10, hb11, hb12⟩
  rcases xc_fu2_bounds with
    ⟨⟨hres2_0, hres2_1, hres2_2, hres2_3, hres2_4, hres2_5⟩, hb25⟩
  obtain ⟨hstrict1, hstrict2⟩ := xc_strict_max
  obtain ⟨halgo1, halgo2⟩ := xc_algo_runs
  have hstop1_20 : IsStoppingInteger runningInitC runningH coordProj1 20 := by
    rw [isStoppingInteger_iff, ← runningOmega1_def, ← hb10.2.2]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse1 hres1_0
  have hstop1_17 : IsStoppingInteger runningInitC runningH coordProj1 17 := by
    rw [isStoppingInteger_iff, ← runningOmega1_def, ← hb11.2.2]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse1 hres1_1
  have hstop1_16 : IsStoppingInteger runningInitC runningH coordProj1 16 := by
    rw [isStoppingInteger_iff, ← runningOmega1_def, ← hb12.2.2]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse1 hres1_2
  have hstop2_88 : IsStoppingInteger runningInitC runningH coordProj2 88 := by
    rw [isStoppingInteger_iff, ← runningOmega2_def, ← hb25.2.2]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse2 hres2_5
  have harg1 := argmaxSeq_eq_singleton_of_strictMax huse1.bddAbove hstrict1
  have harg2 := argmaxSeq_eq_singleton_of_strictMax huse2.bddAbove hstrict2
  have hopt1 : dpcpOptVal runningInitC runningH coordProj1 = coordProj1 (runningH^[2] z0) := by
    rw [dpcpOptVal_eq_seqSup, ← runningOmega1_def, harg1.1, hw1_2]
  have hopt2 : dpcpOptVal runningInitC runningH coordProj2 = coordProj2 (runningH^[5] z0) := by
    rw [dpcpOptVal_eq_seqSup, ← runningOmega2_def, harg2.1, hw2_5]
  have hsol1 : IsDPCPOptSol runningInitC runningH coordProj1 z0 2 := by
    refine isDPCPOptSol_of_argmaxSeq hmain1 ?_
      (by rw [runningInitC_def]; exact Set.mem_singleton z0) ?_
    · rw [← runningOmega1_def, harg1.2]; exact Set.mem_singleton 2
    · dsimp only [z0]; rw [← runningOmega1_def, hw1_2]
  have hsol2 : IsDPCPOptSol runningInitC runningH coordProj2 z0 5 := by
    refine isDPCPOptSol_of_argmaxSeq hmain2 ?_
      (by rw [runningInitC_def]; exact Set.mem_singleton z0) ?_
    · rw [← runningOmega2_def, harg2.2]; exact Set.mem_singleton 5
    · dsimp only [z0]; rw [← runningOmega2_def, hw2_5]
  exact ⟨hres1_0, hres1_1, hres1_2, hres2_0, hres2_1, hres2_2, hres2_3, hres2_4, hres2_5,
    hb10, hb11, hb12, hb25, hstop1_20, hstop1_17, hstop1_16, hstop2_88, harg1.2, harg2.2,
    hopt1, hopt2, hsol1, hsol2, halgo1, halgo2⟩

end CaseXc

end Papers.arxiv_2509_24689
