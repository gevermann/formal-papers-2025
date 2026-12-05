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
# Running Example Numerical Application: $\mathsf{X}_d$ (`arXiv:2509.24689`)

Formalization of the numerical application for $\mathsf{X}_d = \{z^1, z^2\}$ (`z¹ = (-2.3, -1.9)`,
`z² = (-2.5, -1.5)`) in Section 5.3.3 from Assalé Adjé, *"$\mathcal{KL}$ and Lyapunov Approaches
for Discrete-time Peak Computation Problems"* (`arXiv:2509.24689`), under standard Lean axioms.

## Main declarations

1. **`runningInitD_lyap_setup`**: $r^d = 8.9 \in (\underline{\rho}, \overline{\rho})$ is the
   smallest enclosing ball radius, $\overline{\mathsf{V}_{\mathsf{X}_d}} =
   e \|\mathsf{H}(z^1)\|^2 = e \mathfrak{f}(8.9) \in (23.969, 23.970)$, contraction ratio
   $N_{\mathsf{H}}^{8.9}(\mathsf{V}) = \mathfrak{g}(\mathfrak{f}(8.9)) \in (0.9706, 0.9707)$,
   useful-pair certificates, and closed-form stopping-bound formulas.
2. **`runningInitD_iterates`**: exact `k = 0, 1` coordinates, verified box propagation for `z¹`
   (`k = 2..8`) and `z²` (`k = 2..6`), exact minimum positive hitting times (`6, 7, 4, 5`), and
   `runningOmega1`/`runningOmega2` step values.
3. **`runningInitD_lyap_solution`**: verified stopping bounds at `k = 4` (`268.45..268.48`, floor
   `268`) and `k = 6` (`233.32..233.35`, floor `233`) for $\omega_d^1$, and at `k = 5`
   (`339.83..339.87`, floor `339`) and `k = 7` (`316.76..316.80`, floor `316`) for $\omega_d^2$,
   maximizer sets `{6}` and `{7}`, optimal DPCP values and solutions `(z¹, 6)` and `(z¹, 7)`,
   and exact `algoRunSteps` termination states.
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_24689

/-! ## 1. Private Numerical and Pair-Set Helpers -/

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

private lemma two_point_omega_eq {X : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hX : X = {p, q})
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (k : ℕ) :
    dpcpStepVal X runningH φ k = max (φ (runningH^[k] p)) (φ (runningH^[k] q)) := by
  rw [dpcpStepVal_apply, hX, Set.image_pair, csSup_pair]; rfl

private lemma pair_ne_zero {p q : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ^ 2 ≠ 0) :
    ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ≠ {0} := fun h ↦ by
  have hmem : p ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := h ▸ Set.mem_insert p {q}
  rw [Set.mem_singleton_iff] at hmem
  exact hp (by simp [hmem])

private lemma pair_sub_closedBall {p q : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hp : ‖p‖ ^ 2 ≤ r) (hq : ‖q‖ ^ 2 ≤ r) :
    ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 (Real.sqrt r) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hx with rfl | rfl
  · exact Real.le_sqrt_of_sq_le hp
  · exact Real.le_sqrt_of_sq_le hq

/-! ## 2. Section 5.3.3: Initial Condition Set $\mathsf{X}_d = \{z^1, z^2\}$ -/

section CaseXd

private lemma z1_norm_sq : ‖vec2 (-23 / 10) (-19 / 10)‖ ^ 2 = 89 / 10 := by
  rw [vec2_norm_sq]; norm_num

private lemma z2_norm_sq : ‖vec2 (-25 / 10) (-15 / 10)‖ ^ 2 = 17 / 2 := by
  rw [vec2_norm_sq]; norm_num

private lemma rD_mem_Ioo : runningRhoUnder < (89 / 10 : ℝ) ∧ (89 / 10 : ℝ) < runningRhoBar :=
  ⟨by linarith [runningRhoUnder_bounds], by linarith [runningRhoBar_bounds]⟩

private lemma fd_eq : runningAuxF (89 / 10) = 564349 / 64000 := by
  rw [runningAuxF_apply]; norm_num

private lemma fd_gt_rhoUnder : runningRhoUnder < runningAuxF (89 / 10) := by
  rw [fd_eq]; linarith [runningRhoUnder_bounds]

private lemma bd_eq : runningAuxG (runningAuxF (89 / 10)) = 254445121801 / 262144000000 := by
  rw [fd_eq, runningAuxG_eq (by norm_num)]; norm_num

/-- Setup and closed-form Lyapunov stopping formula for $\mathsf{X}_d = \{(-2.3, -1.9),
(-2.5, -1.5)\}$ (Section 5.3.3): $r^d = \max\{\|z^1\|^2, \|z^2\|^2\} = 8.9 \in
(\underline{\rho}, \overline{\rho})$ is the smallest enclosing ball radius,
$\overline{\mathsf{V}_{\mathsf{X}_d}} = e \|\mathsf{H}(z^1)\|^2 = e \mathfrak{f}(8.9) \in
(23.969, 23.970)$, and $N_{\mathsf{H}}^{8.9}(\mathsf{V}) = \mathfrak{g}(\mathfrak{f}(8.9)) \in
(0.9706, 0.9707)$. -/
theorem runningInitD_lyap_setup :
    let z1 := vec2 (-23 / 10) (-19 / 10)
    let z2 := vec2 (-25 / 10) (-15 / 10)
    let rd : ℝ := 89 / 10
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt rd)
    let h := runningHLyapFun runningInitD
    let β := (posDefRatioOp runningH D runningV).toReal
    runningInitD.Nonempty ∧ runningInitD ≠ {0} ∧
      ‖z1‖ ^ 2 = rd ∧ ‖z2‖ ^ 2 = 17 / 2 ∧
      runningRhoUnder < rd ∧ rd < runningRhoBar ∧
      runningInitD ⊆ D ∧
      (∀ r : ℝ, runningInitD ⊆ Metric.closedBall 0 (Real.sqrt r) → rd ≤ r) ∧
      runningAuxF rd = 564349 / 64000 ∧
      runningRhoUnder < runningAuxF rd ∧
      stateSupOn runningV runningInitD = Real.exp 1 * ‖runningH z1‖ ^ 2 ∧
      stateSupOn runningV runningInitD = Real.exp 1 * runningAuxF rd ∧
      (23969 / 1000 < stateSupOn runningV runningInitD ∧
        stateSupOn runningV runningInitD < 23970 / 1000) ∧
      posDefRatioOp runningH D runningV = ENNReal.ofReal (runningAuxG (runningAuxF rd)) ∧
      β = runningAuxG (runningAuxF rd) ∧
      β = 254445121801 / 262144000000 ∧
      (9706 / 10000 < β ∧ β < 9707 / 10000) ∧
      HoldsMainAssum runningInitD runningH coordProj1 ∧
      HoldsMainAssum runningInitD runningH coordProj2 ∧
      HoldsPositivityAssum runningInitD runningH coordProj1 ∧
      HoldsPositivityAssum runningInitD runningH coordProj2 ∧
      IsUsefulPair (runningOmega1 runningInitD) h β ∧
      IsUsefulPair (runningOmega2 runningInitD) h β ∧
      (∀ y ∈ Set.Icc (0 : ℝ) (Real.sqrt (stateSupOn runningV runningInitD)),
        omegaInv h y = y ^ 2 / (Real.exp 1 * ‖runningH z1‖ ^ 2)) ∧
      (∀ k : ℕ, 0 < runningOmega1 runningInitD k →
        k ∈ residualRanks (runningOmega1 runningInitD) h ∧
        stoppingBoundFuReal (runningOmega1 runningInitD) k h β =
          (2 * Real.log (runningOmega1 runningInitD k) - 2 * Real.log ‖runningH z1‖ - 1) /
            Real.log β ∧
        stoppingBoundFuReal (runningOmega1 runningInitD) k h β =
          (2 * Real.log (runningOmega1 runningInitD k) - 1 - Real.log (564349 / 64000)) /
            Real.log β) ∧
      (∀ k : ℕ, 0 < runningOmega2 runningInitD k →
        k ∈ residualRanks (runningOmega2 runningInitD) h ∧
        stoppingBoundFuReal (runningOmega2 runningInitD) k h β =
          (2 * Real.log (runningOmega2 runningInitD k) - 2 * Real.log ‖runningH z1‖ - 1) /
            Real.log β ∧
        stoppingBoundFuReal (runningOmega2 runningInitD) k h β =
          (2 * Real.log (runningOmega2 runningInitD k) - 1 - Real.log (564349 / 64000)) /
            Real.log β) := by
  intro z1 z2 rd D h β
  have hne : runningInitD.Nonempty := ⟨z1, by rw [runningInitD_def]; exact Set.mem_insert _ _⟩
  have hz1_ne0 : z1 ≠ 0 := fun h0 ↦ by
    have hsq0 : ‖z1‖ ^ 2 = 0 := by simp [h0]
    dsimp only [z1] at hsq0; rw [z1_norm_sq] at hsq0; norm_num at hsq0
  have hne0 : runningInitD ≠ {0} := by
    rw [runningInitD_def]; exact pair_ne_zero (by rw [z1_norm_sq]; norm_num)
  have hsub : runningInitD ⊆ D := by
    rw [runningInitD_def]
    exact pair_sub_closedBall (by rw [z1_norm_sq]) (by rw [z2_norm_sq]; norm_num)
  have hmin : ∀ r : ℝ, runningInitD ⊆ Metric.closedBall 0 (Real.sqrt r) → rd ≤ r := fun r hr ↦ by
    have hz_mem := hr (by rw [runningInitD_def]; exact Set.mem_insert _ _)
    rw [Metric.mem_closedBall, dist_zero_right] at hz_mem
    have hsqrt_pos : 0 < Real.sqrt r :=
      lt_of_lt_of_le (norm_pos_iff.mpr hz1_ne0) hz_mem
    have hr_pos : 0 < r := Real.sqrt_pos.mp hsqrt_pos
    have hsq : ‖z1‖ ^ 2 ≤ (Real.sqrt r) ^ 2 := (sq_le_sq₀ (norm_nonneg z1) hsqrt_pos.le).mpr hz_mem
    rw [Real.sq_sqrt hr_pos.le] at hsq
    dsimp only [z1, rd] at hsq ⊢
    rwa [z1_norm_sq] at hsq
  have hsupV_eq : stateSupOn runningV runningInitD = Real.exp 1 * runningAuxF rd :=
    running_stateSupOn_runningV_gt_rhoUnder rD_mem_Ioo.1 rD_mem_Ioo.2 hsub
      ⟨z1, by rw [runningInitD_def]; exact Set.mem_insert _ _,
        by dsimp only [z1, rd]; exact z1_norm_sq⟩
  have hHz1_sq : ‖runningH z1‖ ^ 2 = runningAuxF rd := by
    rw [runningH_norm_sq]; dsimp only [z1, rd]; rw [z1_norm_sq]
  have hsupV_Hz : stateSupOn runningV runningInitD = Real.exp 1 * ‖runningH z1‖ ^ 2 := by
    rw [hsupV_eq, hHz1_sq]
  have hsupV_bounds :
      23969 / 1000 < stateSupOn runningV runningInitD ∧
        stateSupOn runningV runningInitD < 23970 / 1000 := by
    rw [hsupV_eq, fd_eq]
    exact ⟨by nlinarith [Real.exp_one_gt_d9], by nlinarith [Real.exp_one_lt_d9]⟩
  have hratio :
      posDefRatioOp runningH D runningV = ENNReal.ofReal (runningAuxG (runningAuxF rd)) := by
    rw [runningV_posDefRatioOp_eq_gt_rhoUnder rD_mem_Ioo.1 rD_mem_Ioo.2]
    exact ite_eq_right_iff.mpr fun hle ↦ absurd fd_gt_rhoUnder hle.not_gt
  have hβ_eq : β = runningAuxG (runningAuxF rd) := by
    dsimp only [β]
    rw [hratio, ENNReal.toReal_ofReal (runningAuxG_pos _).le]
  have hβ_val : β = 254445121801 / 262144000000 := by
    rw [hβ_eq]; exact bd_eq
  have hβ_bounds : 9706 / 10000 < β ∧ β < 9707 / 10000 := by
    rw [hβ_val]; constructor <;> norm_num
  have hmain := runningOmega_holdsMainAssum hne (by norm_num) rD_mem_Ioo.2.le hsub
  have hpos := runningOmega_positivity hne hne0 (by norm_num) rD_mem_Ioo.2 hsub
  have hlyap := running_lyap_pair_useful hne hne0 (by norm_num) rD_mem_Ioo.2 hsub
  have hMV_pos : 0 < stateSupOn runningV runningInitD := by linarith [hsupV_bounds.1]
  have hinv : ∀ y ∈ Set.Icc (0 : ℝ) (Real.sqrt (stateSupOn runningV runningInitD)),
      omegaInv h y = y ^ 2 / (Real.exp 1 * ‖runningH z1‖ ^ 2) := fun y hy ↦ by
    rw [← hsupV_Hz]
    exact omegaInv_runningHLyapFun hMV_pos hy.1 hy.2
  have hlogMV_Hz : Real.log (stateSupOn runningV runningInitD) =
      1 + 2 * Real.log ‖runningH z1‖ := by
    have hHz_pos : 0 < ‖runningH z1‖ := norm_pos_iff.mpr (runningH_ne_zero_of_ne_zero hz1_ne0)
    rw [hsupV_Hz, Real.log_mul (Real.exp_pos 1).ne' (pow_pos hHz_pos 2).ne', Real.log_exp,
      Real.log_pow]
    push_cast; rfl
  have hlogMV_fd : Real.log (stateSupOn runningV runningInitD) =
      1 + Real.log (564349 / 64000) := by
    rw [hsupV_eq, fd_eq, Real.log_mul (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
  refine ⟨hne, hne0, by dsimp only [z1, rd]; exact z1_norm_sq,
    by dsimp only [z2]; exact z2_norm_sq, rD_mem_Ioo.1, rD_mem_Ioo.2, hsub, hmin, fd_eq,
    fd_gt_rhoUnder, hsupV_Hz, hsupV_eq, hsupV_bounds, hratio, hβ_eq, hβ_val, hβ_bounds,
    hmain.1, hmain.2, hpos.1, hpos.2, hlyap.2.2.1, hlyap.2.2.2.1, hinv,
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have h1 := hlyap.2.2.2.2.1 k hk
    refine ⟨h1.1, ?_, ?_⟩
    · rw [h1.2, hlogMV_Hz]; dsimp only [β, D]; ring
    · rw [h1.2, hlogMV_fd]; dsimp only [β, D]; ring
  · have h2 := hlyap.2.2.2.2.2 k hk
    refine ⟨h2.1, ?_, ?_⟩
    · rw [h2.2, hlogMV_Hz]; dsimp only [β, D]; ring
    · rw [h2.2, hlogMV_fd]; dsimp only [β, D]; ring

private lemma z1_box_trace :
    let z1 := vec2 (-23 / 10) (-19 / 10)
    runningH z1 = vec2 (-1627 / 800) (-1731 / 800) ∧
      (-858501 / 500000 ≤ (runningH^[2] z1) 0 ∧ (runningH^[2] z1) 0 ≤ -1717001 / 1000000) ∧
      (-2368731 / 1000000 ≤ (runningH^[2] z1) 1 ∧ (runningH^[2] z1) 1 ≤ -236873 / 100000) ∧
      (-663129 / 500000 ≤ (runningH^[3] z1) 0 ∧ (runningH^[3] z1) 0 ≤ -663127 / 500000) ∧
      (-98111 / 40000 ≤ (runningH^[3] z1) 1 ∧ (runningH^[3] z1) 1 ≤ -2452771 / 1000000) ∧
      (-81659 / 100000 ≤ (runningH^[4] z1) 0 ∧ (runningH^[4] z1) 0 ≤ -40829 / 50000) ∧
      (-2242997 / 1000000 ≤ (runningH^[4] z1) 1 ∧ (runningH^[4] z1) 1 ≤ -1121491 / 500000) ∧
      (-39831 / 200000 ≤ (runningH^[5] z1) 0 ∧ (runningH^[5] z1) 0 ≤ -99569 / 500000) ∧
      (-709617 / 500000 ≤ (runningH^[5] z1) 1 ∧ (runningH^[5] z1) 1 ≤ -1419199 / 1000000) ∧
      (151163 / 1000000 ≤ (runningH^[6] z1) 0 ∧ (runningH^[6] z1) 0 ≤ 75587 / 500000) ∧
      (-211859 / 1000000 ≤ (runningH^[6] z1) 1 ∧ (runningH^[6] z1) 1 ≤ -26479 / 125000) ∧
      (8861 / 1000000 ≤ (runningH^[7] z1) 0 ∧ (runningH^[7] z1) 0 ≤ 8867 / 1000000) ∧
      (2179 / 50000 ≤ (runningH^[7] z1) 1 ∧ (runningH^[7] z1) 1 ≤ 21793 / 500000) ∧
      ‖runningH^[7] z1‖ ^ 2 ≤ 197837 / 100000000 ∧
      ‖runningH^[8] z1‖ ^ 2 ≤ 6172 / 100000000 := by
  intro z1
  have h1_eq : runningH z1 = vec2 (-1627 / 800) (-1731 / 800) := by
    dsimp only [z1]; rw [runningH_vec2]; norm_num
  have h1_box : (-1627 / 800 ≤ (runningH z1) 0 ∧ (runningH z1) 0 ≤ -1627 / 800) ∧
      (-1731 / 800 ≤ (runningH z1) 1 ∧ (runningH z1) 1 ≤ -1731 / 800) := by
    simp [h1_eq]
  have h2 : (-858501 / 500000 ≤ (runningH^[2] z1) 0 ∧ (runningH^[2] z1) 0 ≤ -1717001 / 1000000) ∧
      (-2368731 / 1000000 ≤ (runningH^[2] z1) 1 ∧ (runningH^[2] z1) 1 ≤ -236873 / 100000) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact runningH_box_step h1_box.1 h1_box.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (-663129 / 500000 ≤ (runningH^[3] z1) 0 ∧ (runningH^[3] z1) 0 ≤ -663127 / 500000) ∧
      (-98111 / 40000 ≤ (runningH^[3] z1) 1 ∧ (runningH^[3] z1) 1 ≤ -2452771 / 1000000) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h2.1 h2.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : (-81659 / 100000 ≤ (runningH^[4] z1) 0 ∧ (runningH^[4] z1) 0 ≤ -40829 / 50000) ∧
      (-2242997 / 1000000 ≤ (runningH^[4] z1) 1 ∧ (runningH^[4] z1) 1 ≤ -1121491 / 500000) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h3.1 h3.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : (-39831 / 200000 ≤ (runningH^[5] z1) 0 ∧ (runningH^[5] z1) 0 ≤ -99569 / 500000) ∧
      (-709617 / 500000 ≤ (runningH^[5] z1) 1 ∧ (runningH^[5] z1) 1 ≤ -1419199 / 1000000) := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h4.1 h4.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : (151163 / 1000000 ≤ (runningH^[6] z1) 0 ∧ (runningH^[6] z1) 0 ≤ 75587 / 500000) ∧
      (-211859 / 1000000 ≤ (runningH^[6] z1) 1 ∧ (runningH^[6] z1) 1 ≤ -26479 / 125000) := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h5.1 h5.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : (8861 / 1000000 ≤ (runningH^[7] z1) 0 ∧ (runningH^[7] z1) 0 ≤ 8867 / 1000000) ∧
      (2179 / 50000 ≤ (runningH^[7] z1) 1 ∧ (runningH^[7] z1) 1 ≤ 21793 / 500000) := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h6.1 h6.2 (Or.inl (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : (-1311 / 200000 ≤ (runningH^[8] z1) 0 ∧ (runningH^[8] z1) 0 ≤ -819 / 125000) ∧
      (-433 / 100000 ≤ (runningH^[8] z1) 1 ∧ (runningH^[8] z1) 1 ≤ -541 / 125000) := by
    rw [show (8 : ℕ) = 7 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h7.1 h7.2 (Or.inl (by norm_num)) (Or.inl (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hn7 : ‖runningH^[7] z1‖ ^ 2 ≤ 197837 / 100000000 :=
    runningH_norm_sq_le_of_box h7.1 h7.2 (Or.inl (by norm_num)) (Or.inl (by norm_num)) (by norm_num)
  have hn8 : ‖runningH^[8] z1‖ ^ 2 ≤ 6172 / 100000000 :=
    runningH_norm_sq_le_of_box h8.1 h8.2 (Or.inr (by norm_num)) (Or.inr (by norm_num)) (by norm_num)
  exact ⟨h1_eq, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, hn7, hn8⟩

private lemma z2_box_trace :
    let z2 := vec2 (-25 / 10) (-15 / 10)
    runningH z2 = vec2 (-69 / 32) (-55 / 32) ∧
      (-1565011 / 1000000 ≤ (runningH^[2] z2) 0 ∧ (runningH^[2] z2) 0 ≤ -156501 / 100000) ∧
      (-26379 / 15625 ≤ (runningH^[2] z2) 1 ∧ (runningH^[2] z2) 1 ≤ -337651 / 200000) ∧
      (-315029 / 500000 ≤ (runningH^[3] z2) 0 ∧ (runningH^[3] z2) 0 ≤ -126011 / 200000) ∧
      (-137869 / 125000 ≤ (runningH^[3] z2) 1 ∧ (runningH^[3] z2) 1 ≤ -1102949 / 1000000) ∧
      (5597 / 62500 ≤ (runningH^[4] z2) 0 ∧ (runningH^[4] z2) 0 ≤ 17911 / 200000) ∧
      (-163337 / 1000000 ≤ (runningH^[4] z2) 1 ∧ (runningH^[4] z2) 1 ≤ -81667 / 500000) ∧
      (961 / 100000 ≤ (runningH^[5] z2) 0 ∧ (runningH^[5] z2) 0 ≤ 2403 / 250000) ∧
      (15451 / 500000 ≤ (runningH^[5] z2) 1 ∧ (runningH^[5] z2) 1 ≤ 3863 / 125000) ∧
      (-633 / 125000 ≤ (runningH^[6] z2) 0 ∧ (runningH^[6] z2) 0 ≤ -2531 / 500000) ∧
      (-1329 / 500000 ≤ (runningH^[6] z2) 1 ∧ (runningH^[6] z2) 1 ≤ -2657 / 1000000) ∧
      ‖runningH^[6] z2‖ ^ 2 ≤ 3271 / 100000000 := by
  intro z2
  have h1_eq : runningH z2 = vec2 (-69 / 32) (-55 / 32) := by
    dsimp only [z2]; rw [runningH_vec2]; norm_num
  have h1_box : (-69 / 32 ≤ (runningH z2) 0 ∧ (runningH z2) 0 ≤ -69 / 32) ∧
      (-55 / 32 ≤ (runningH z2) 1 ∧ (runningH z2) 1 ≤ -55 / 32) := by
    simp [h1_eq]
  have h2 : (-1565011 / 1000000 ≤ (runningH^[2] z2) 0 ∧ (runningH^[2] z2) 0 ≤ -156501 / 100000) ∧
      (-26379 / 15625 ≤ (runningH^[2] z2) 1 ∧ (runningH^[2] z2) 1 ≤ -337651 / 200000) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact runningH_box_step h1_box.1 h1_box.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (-315029 / 500000 ≤ (runningH^[3] z2) 0 ∧ (runningH^[3] z2) 0 ≤ -126011 / 200000) ∧
      (-137869 / 125000 ≤ (runningH^[3] z2) 1 ∧ (runningH^[3] z2) 1 ≤ -1102949 / 1000000) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h2.1 h2.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : (5597 / 62500 ≤ (runningH^[4] z2) 0 ∧ (runningH^[4] z2) 0 ≤ 17911 / 200000) ∧
      (-163337 / 1000000 ≤ (runningH^[4] z2) 1 ∧ (runningH^[4] z2) 1 ≤ -81667 / 500000) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h3.1 h3.2 (Or.inr (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : (961 / 100000 ≤ (runningH^[5] z2) 0 ∧ (runningH^[5] z2) 0 ≤ 2403 / 250000) ∧
      (15451 / 500000 ≤ (runningH^[5] z2) 1 ∧ (runningH^[5] z2) 1 ≤ 3863 / 125000) := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h4.1 h4.2 (Or.inl (by norm_num)) (Or.inr (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : (-633 / 125000 ≤ (runningH^[6] z2) 0 ∧ (runningH^[6] z2) 0 ≤ -2531 / 500000) ∧
      (-1329 / 500000 ≤ (runningH^[6] z2) 1 ∧ (runningH^[6] z2) 1 ≤ -2657 / 1000000) := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, Function.iterate_succ_apply']
    exact runningH_box_step h5.1 h5.2 (Or.inl (by norm_num)) (Or.inl (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hn6 : ‖runningH^[6] z2‖ ^ 2 ≤ 3271 / 100000000 :=
    runningH_norm_sq_le_of_box h6.1 h6.2 (Or.inr (by norm_num)) (Or.inr (by norm_num)) (by norm_num)
  exact ⟨h1_eq, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, hn6⟩

private lemma xd_sInf_z1_1 :
    sInf {k : ℕ | 0 < coordProj1 (runningH^[k] (vec2 (-23 / 10) (-19 / 10)))} = 6 := by
  rcases z1_box_trace with
    ⟨h1z1, h2z1_0, _, h3z1_0, _, h4z1_0, _, h5z1_0, _, h6z1_0, _, _, _, _, _⟩
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨6, ?_⟩ fun k hk ↦ ?_)
  · change 0 < coordProj1 (runningH^[6] (vec2 (-23 / 10) (-19 / 10)))
    rw [coordProj1_apply]; exact lt_of_lt_of_le (by norm_num) h6z1_0.1
  · change 0 < coordProj1 (runningH^[6] (vec2 (-23 / 10) (-19 / 10)))
    rw [coordProj1_apply]; exact lt_of_lt_of_le (by norm_num) h6z1_0.1
  · by_contra hlt
    have hk6 : k < 6 := not_le.mp hlt
    interval_cases k
    · change 0 < coordProj1 (vec2 (-23 / 10) (-19 / 10)) at hk
      rw [coordProj1_apply, vec2_zero_apply] at hk; norm_num at hk
    · change 0 < coordProj1 (runningH (vec2 (-23 / 10) (-19 / 10))) at hk
      rw [coordProj1_apply, h1z1, vec2_zero_apply] at hk; norm_num at hk
    · change 0 < coordProj1 (runningH^[2] (vec2 (-23 / 10) (-19 / 10))) at hk
      rw [coordProj1_apply] at hk
      exact absurd (hk.trans_le h2z1_0.2) (by norm_num)
    · change 0 < coordProj1 (runningH^[3] (vec2 (-23 / 10) (-19 / 10))) at hk
      rw [coordProj1_apply] at hk
      exact absurd (hk.trans_le h3z1_0.2) (by norm_num)
    · change 0 < coordProj1 (runningH^[4] (vec2 (-23 / 10) (-19 / 10))) at hk
      rw [coordProj1_apply] at hk
      exact absurd (hk.trans_le h4z1_0.2) (by norm_num)
    · change 0 < coordProj1 (runningH^[5] (vec2 (-23 / 10) (-19 / 10))) at hk
      rw [coordProj1_apply] at hk
      exact absurd (hk.trans_le h5z1_0.2) (by norm_num)

private lemma xd_sInf_z1_2 :
    sInf {k : ℕ | 0 < coordProj2 (runningH^[k] (vec2 (-23 / 10) (-19 / 10)))} = 7 := by
  rcases z1_box_trace with
    ⟨h1z1, _, h2z1_1, _, h3z1_1, _, h4z1_1, _, h5z1_1, _, h6z1_1, _, h7z1_1, _, _⟩
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨7, ?_⟩ fun k hk ↦ ?_)
  · change 0 < coordProj2 (runningH^[7] (vec2 (-23 / 10) (-19 / 10)))
    rw [coordProj2_apply]; exact lt_of_lt_of_le (by norm_num) h7z1_1.1
  · change 0 < coordProj2 (runningH^[7] (vec2 (-23 / 10) (-19 / 10)))
    rw [coordProj2_apply]; exact lt_of_lt_of_le (by norm_num) h7z1_1.1
  · by_contra hlt
    have hk7 : k < 7 := not_le.mp hlt
    interval_cases k
    · change 0 < coordProj2 (vec2 (-23 / 10) (-19 / 10)) at hk
      rw [coordProj2_apply, vec2_one_apply] at hk; norm_num at hk
    · change 0 < coordProj2 (runningH (vec2 (-23 / 10) (-19 / 10))) at hk
      rw [coordProj2_apply, h1z1, vec2_one_apply] at hk; norm_num at hk
    · change 0 < coordProj2 (runningH^[2] (vec2 (-23 / 10) (-19 / 10))) at hk
      rw [coordProj2_apply] at hk
      exact absurd (hk.trans_le h2z1_1.2) (by norm_num)
    · change 0 < coordProj2 (runningH^[3] (vec2 (-23 / 10) (-19 / 10))) at hk
      rw [coordProj2_apply] at hk
      exact absurd (hk.trans_le h3z1_1.2) (by norm_num)
    · change 0 < coordProj2 (runningH^[4] (vec2 (-23 / 10) (-19 / 10))) at hk
      rw [coordProj2_apply] at hk
      exact absurd (hk.trans_le h4z1_1.2) (by norm_num)
    · change 0 < coordProj2 (runningH^[5] (vec2 (-23 / 10) (-19 / 10))) at hk
      rw [coordProj2_apply] at hk
      exact absurd (hk.trans_le h5z1_1.2) (by norm_num)
    · change 0 < coordProj2 (runningH^[6] (vec2 (-23 / 10) (-19 / 10))) at hk
      rw [coordProj2_apply] at hk
      exact absurd (hk.trans_le h6z1_1.2) (by norm_num)

private lemma xd_sInf_z2_1 :
    sInf {k : ℕ | 0 < coordProj1 (runningH^[k] (vec2 (-25 / 10) (-15 / 10)))} = 4 := by
  rcases z2_box_trace with ⟨h1z2, h2z2_0, _, h3z2_0, _, h4z2_0, _, _, _, _, _, _⟩
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨4, ?_⟩ fun k hk ↦ ?_)
  · change 0 < coordProj1 (runningH^[4] (vec2 (-25 / 10) (-15 / 10)))
    rw [coordProj1_apply]; exact lt_of_lt_of_le (by norm_num) h4z2_0.1
  · change 0 < coordProj1 (runningH^[4] (vec2 (-25 / 10) (-15 / 10)))
    rw [coordProj1_apply]; exact lt_of_lt_of_le (by norm_num) h4z2_0.1
  · by_contra hlt
    have hk4 : k < 4 := not_le.mp hlt
    interval_cases k
    · change 0 < coordProj1 (vec2 (-25 / 10) (-15 / 10)) at hk
      rw [coordProj1_apply, vec2_zero_apply] at hk; norm_num at hk
    · change 0 < coordProj1 (runningH (vec2 (-25 / 10) (-15 / 10))) at hk
      rw [coordProj1_apply, h1z2, vec2_zero_apply] at hk; norm_num at hk
    · change 0 < coordProj1 (runningH^[2] (vec2 (-25 / 10) (-15 / 10))) at hk
      rw [coordProj1_apply] at hk
      exact absurd (hk.trans_le h2z2_0.2) (by norm_num)
    · change 0 < coordProj1 (runningH^[3] (vec2 (-25 / 10) (-15 / 10))) at hk
      rw [coordProj1_apply] at hk
      exact absurd (hk.trans_le h3z2_0.2) (by norm_num)

private lemma xd_sInf_z2_2 :
    sInf {k : ℕ | 0 < coordProj2 (runningH^[k] (vec2 (-25 / 10) (-15 / 10)))} = 5 := by
  rcases z2_box_trace with ⟨h1z2, _, h2z2_1, _, h3z2_1, _, h4z2_1, _, h5z2_1, _, _, _⟩
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨5, ?_⟩ fun k hk ↦ ?_)
  · change 0 < coordProj2 (runningH^[5] (vec2 (-25 / 10) (-15 / 10)))
    rw [coordProj2_apply]; exact lt_of_lt_of_le (by norm_num) h5z2_1.1
  · change 0 < coordProj2 (runningH^[5] (vec2 (-25 / 10) (-15 / 10)))
    rw [coordProj2_apply]; exact lt_of_lt_of_le (by norm_num) h5z2_1.1
  · by_contra hlt
    have hk5 : k < 5 := not_le.mp hlt
    interval_cases k
    · change 0 < coordProj2 (vec2 (-25 / 10) (-15 / 10)) at hk
      rw [coordProj2_apply, vec2_one_apply] at hk; norm_num at hk
    · change 0 < coordProj2 (runningH (vec2 (-25 / 10) (-15 / 10))) at hk
      rw [coordProj2_apply, h1z2, vec2_one_apply] at hk; norm_num at hk
    · change 0 < coordProj2 (runningH^[2] (vec2 (-25 / 10) (-15 / 10))) at hk
      rw [coordProj2_apply] at hk
      exact absurd (hk.trans_le h2z2_1.2) (by norm_num)
    · change 0 < coordProj2 (runningH^[3] (vec2 (-25 / 10) (-15 / 10))) at hk
      rw [coordProj2_apply] at hk
      exact absurd (hk.trans_le h3z2_1.2) (by norm_num)
    · change 0 < coordProj2 (runningH^[4] (vec2 (-25 / 10) (-15 / 10))) at hk
      rw [coordProj2_apply] at hk
      exact absurd (hk.trans_le h4z2_1.2) (by norm_num)

/-- Exact first positive hitting times (`6, 7, 4, 5`) and verified coordinate bounds along the
trajectories of $z^1, z^2 \in \mathsf{X}_d$ (Section 5.3.3). -/
theorem runningInitD_iterates :
    let z1 := vec2 (-23 / 10) (-19 / 10)
    let z2 := vec2 (-25 / 10) (-15 / 10)
    sInf {k : ℕ | 0 < coordProj1 (runningH^[k] z1)} = 6 ∧
      sInf {k : ℕ | 0 < coordProj2 (runningH^[k] z1)} = 7 ∧
      sInf {k : ℕ | 0 < coordProj1 (runningH^[k] z2)} = 4 ∧
      sInf {k : ℕ | 0 < coordProj2 (runningH^[k] z2)} = 5 ∧
      runningOmega1 runningInitD 0 < 0 ∧
      runningOmega1 runningInitD 1 < 0 ∧
      runningOmega1 runningInitD 2 < 0 ∧
      runningOmega1 runningInitD 3 < 0 ∧
      runningOmega1 runningInitD 4 = coordProj1 (runningH^[4] z2) ∧
      (5597 / 62500 ≤ runningOmega1 runningInitD 4 ∧
        runningOmega1 runningInitD 4 ≤ 17911 / 200000) ∧
      runningOmega1 runningInitD 5 ≤ 2403 / 250000 ∧
      runningOmega1 runningInitD 6 = coordProj1 (runningH^[6] z1) ∧
      (151163 / 1000000 ≤ runningOmega1 runningInitD 6 ∧
        runningOmega1 runningInitD 6 ≤ 75587 / 500000) ∧
      runningOmega2 runningInitD 0 < 0 ∧
      runningOmega2 runningInitD 1 < 0 ∧
      runningOmega2 runningInitD 2 < 0 ∧
      runningOmega2 runningInitD 3 < 0 ∧
      runningOmega2 runningInitD 4 < 0 ∧
      runningOmega2 runningInitD 5 = coordProj2 (runningH^[5] z2) ∧
      (15451 / 500000 ≤ runningOmega2 runningInitD 5 ∧
        runningOmega2 runningInitD 5 ≤ 3863 / 125000) ∧
      runningOmega2 runningInitD 6 < 0 ∧
      runningOmega2 runningInitD 7 = coordProj2 (runningH^[7] z1) ∧
      (2179 / 50000 ≤ runningOmega2 runningInitD 7 ∧
        runningOmega2 runningInitD 7 ≤ 21793 / 500000) ∧
      ‖runningH^[6] z2‖ ^ 2 ≤ 3271 / 100000000 ∧
      ‖runningH^[7] z1‖ ^ 2 ≤ 197837 / 100000000 ∧
      ‖runningH^[8] z1‖ ^ 2 ≤ 6172 / 100000000 := by
  intro z1 z2
  rcases z1_box_trace with
    ⟨h1z1, h2z1_0, h2z1_1, h3z1_0, h3z1_1, h4z1_0, h4z1_1, h5z1_0, h5z1_1,
      h6z1_0, h6z1_1, h7z1_0, h7z1_1, hn7z1, hn8z1⟩
  rcases z2_box_trace with
    ⟨h1z2, h2z2_0, h2z2_1, h3z2_0, h3z2_1, h4z2_0, h4z2_1, h5z2_0, h5z2_1,
      h6z2_0, h6z2_1, hn6z2⟩
  have h0z1_0 : coordProj1 (runningH^[0] z1) < 0 := by
    rw [Function.iterate_zero, id_eq, coordProj1_apply]; dsimp only [z1]; rw [vec2_zero_apply]
    norm_num
  have h0z1_1 : coordProj2 (runningH^[0] z1) < 0 := by
    rw [Function.iterate_zero, id_eq, coordProj2_apply]; dsimp only [z1]; rw [vec2_one_apply]
    norm_num
  have h0z2_0 : coordProj1 (runningH^[0] z2) < 0 := by
    rw [Function.iterate_zero, id_eq, coordProj1_apply]; dsimp only [z2]; rw [vec2_zero_apply]
    norm_num
  have h0z2_1 : coordProj2 (runningH^[0] z2) < 0 := by
    rw [Function.iterate_zero, id_eq, coordProj2_apply]; dsimp only [z2]; rw [vec2_one_apply]
    norm_num
  have h1z1_0 : coordProj1 (runningH^[1] z1) < 0 := by
    rw [Function.iterate_one, coordProj1_apply]; dsimp only [z1]; rw [h1z1, vec2_zero_apply]
    norm_num
  have h1z1_1 : coordProj2 (runningH^[1] z1) < 0 := by
    rw [Function.iterate_one, coordProj2_apply]; dsimp only [z1]; rw [h1z1, vec2_one_apply]
    norm_num
  have h1z2_0 : coordProj1 (runningH^[1] z2) < 0 := by
    rw [Function.iterate_one, coordProj1_apply]; dsimp only [z2]; rw [h1z2, vec2_zero_apply]
    norm_num
  have h1z2_1 : coordProj2 (runningH^[1] z2) < 0 := by
    rw [Function.iterate_one, coordProj2_apply]; dsimp only [z2]; rw [h1z2, vec2_one_apply]
    norm_num
  have hw1_0 : runningOmega1 runningInitD 0 < 0 := by
    rw [runningOmega1_def, two_point_omega_eq runningInitD_def]; exact max_lt h0z1_0 h0z2_0
  have hw1_1 : runningOmega1 runningInitD 1 < 0 := by
    rw [runningOmega1_def, two_point_omega_eq runningInitD_def]; exact max_lt h1z1_0 h1z2_0
  have hw1_2 : runningOmega1 runningInitD 2 < 0 := by
    rw [runningOmega1_def, two_point_omega_eq runningInitD_def, coordProj1_apply, coordProj1_apply]
    dsimp only [z1, z2]
    exact max_lt (lt_of_le_of_lt h2z1_0.2 (by norm_num)) (lt_of_le_of_lt h2z2_0.2 (by norm_num))
  have hw1_3 : runningOmega1 runningInitD 3 < 0 := by
    rw [runningOmega1_def, two_point_omega_eq runningInitD_def, coordProj1_apply, coordProj1_apply]
    dsimp only [z1, z2]
    exact max_lt (lt_of_le_of_lt h3z1_0.2 (by norm_num)) (lt_of_le_of_lt h3z2_0.2 (by norm_num))
  have hw1_4_eq : runningOmega1 runningInitD 4 = coordProj1 (runningH^[4] z2) := by
    rw [runningOmega1_def, two_point_omega_eq runningInitD_def]
    dsimp only [z1, z2]
    rw [coordProj1_apply, coordProj1_apply]
    exact max_eq_right (h4z1_0.2.trans (le_trans (by norm_num) h4z2_0.1))
  have hw1_4_b : 5597 / 62500 ≤ runningOmega1 runningInitD 4 ∧
      runningOmega1 runningInitD 4 ≤ 17911 / 200000 := by
    rw [hw1_4_eq, coordProj1_apply]; dsimp only [z2]; exact h4z2_0
  have hw1_5 : runningOmega1 runningInitD 5 ≤ 2403 / 250000 := by
    rw [runningOmega1_def, two_point_omega_eq runningInitD_def, coordProj1_apply, coordProj1_apply]
    dsimp only [z1, z2]
    exact max_le (h5z1_0.2.trans (by norm_num)) h5z2_0.2
  have hw1_6_eq : runningOmega1 runningInitD 6 = coordProj1 (runningH^[6] z1) := by
    rw [runningOmega1_def, two_point_omega_eq runningInitD_def]
    dsimp only [z1, z2]
    rw [coordProj1_apply, coordProj1_apply]
    exact max_eq_left (h6z2_0.2.trans (le_trans (by norm_num) h6z1_0.1))
  have hw1_6_b : 151163 / 1000000 ≤ runningOmega1 runningInitD 6 ∧
      runningOmega1 runningInitD 6 ≤ 75587 / 500000 := by
    rw [hw1_6_eq, coordProj1_apply]; dsimp only [z1]; exact h6z1_0
  have hw2_0 : runningOmega2 runningInitD 0 < 0 := by
    rw [runningOmega2_def, two_point_omega_eq runningInitD_def]; exact max_lt h0z1_1 h0z2_1
  have hw2_1 : runningOmega2 runningInitD 1 < 0 := by
    rw [runningOmega2_def, two_point_omega_eq runningInitD_def]; exact max_lt h1z1_1 h1z2_1
  have hw2_2 : runningOmega2 runningInitD 2 < 0 := by
    rw [runningOmega2_def, two_point_omega_eq runningInitD_def, coordProj2_apply, coordProj2_apply]
    dsimp only [z1, z2]
    exact max_lt (lt_of_le_of_lt h2z1_1.2 (by norm_num)) (lt_of_le_of_lt h2z2_1.2 (by norm_num))
  have hw2_3 : runningOmega2 runningInitD 3 < 0 := by
    rw [runningOmega2_def, two_point_omega_eq runningInitD_def, coordProj2_apply, coordProj2_apply]
    dsimp only [z1, z2]
    exact max_lt (lt_of_le_of_lt h3z1_1.2 (by norm_num)) (lt_of_le_of_lt h3z2_1.2 (by norm_num))
  have hw2_4 : runningOmega2 runningInitD 4 < 0 := by
    rw [runningOmega2_def, two_point_omega_eq runningInitD_def, coordProj2_apply, coordProj2_apply]
    dsimp only [z1, z2]
    exact max_lt (lt_of_le_of_lt h4z1_1.2 (by norm_num)) (lt_of_le_of_lt h4z2_1.2 (by norm_num))
  have hw2_5_eq : runningOmega2 runningInitD 5 = coordProj2 (runningH^[5] z2) := by
    rw [runningOmega2_def, two_point_omega_eq runningInitD_def]
    dsimp only [z1, z2]
    rw [coordProj2_apply, coordProj2_apply]
    exact max_eq_right (h5z1_1.2.trans (le_trans (by norm_num) h5z2_1.1))
  have hw2_5_b : 15451 / 500000 ≤ runningOmega2 runningInitD 5 ∧
      runningOmega2 runningInitD 5 ≤ 3863 / 125000 := by
    rw [hw2_5_eq, coordProj2_apply]; dsimp only [z2]; exact h5z2_1
  have hw2_6 : runningOmega2 runningInitD 6 < 0 := by
    rw [runningOmega2_def, two_point_omega_eq runningInitD_def, coordProj2_apply, coordProj2_apply]
    dsimp only [z1, z2]
    exact max_lt (lt_of_le_of_lt h6z1_1.2 (by norm_num)) (lt_of_le_of_lt h6z2_1.2 (by norm_num))
  have hw2_7_eq : runningOmega2 runningInitD 7 = coordProj2 (runningH^[7] z1) := by
    rw [runningOmega2_def, two_point_omega_eq runningInitD_def]
    dsimp only [z1, z2]
    have hz2_7 : (runningH^[7] (vec2 (-25 / 10) (-15 / 10))) 1 < 2179 / 50000 := by
      have hz2_anti := runningH_iterate_norm_antitone
        (by rw [z2_norm_sq]; linarith [runningRhoBar_bounds] :
          ‖vec2 (-25 / 10) (-15 / 10)‖ ^ 2 ≤ runningRhoBar)
      have hz2_n6 : ‖runningH^[6] (vec2 (-25 / 10) (-15 / 10))‖ < 2179 / 50000 :=
        (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (lt_of_le_of_lt hn6z2 (by norm_num))
      have hb := (coordProj2_le_norm _).trans_lt ((hz2_anti (by omega : 6 ≤ 7)).trans_lt hz2_n6)
      rwa [coordProj2_apply] at hb
    rw [coordProj2_apply, coordProj2_apply]
    exact max_eq_left (hz2_7.le.trans h7z1_1.1)
  have hw2_7_b : 2179 / 50000 ≤ runningOmega2 runningInitD 7 ∧
      runningOmega2 runningInitD 7 ≤ 21793 / 500000 := by
    rw [hw2_7_eq, coordProj2_apply]; dsimp only [z1]; exact h7z1_1
  exact ⟨xd_sInf_z1_1, xd_sInf_z1_2, xd_sInf_z2_1, xd_sInf_z2_2, hw1_0, hw1_1, hw1_2, hw1_3,
    hw1_4_eq, hw1_4_b, hw1_5, hw1_6_eq, hw1_6_b, hw2_0, hw2_1, hw2_2, hw2_3, hw2_4, hw2_5_eq,
    hw2_5_b, hw2_6, hw2_7_eq, hw2_7_b, hn6z2, hn7z1, hn8z1⟩

private lemma xd_log_const_bounds :
    ((2176789 / 1000000 : ℝ) ≤ Real.log (564349 / 64000) ∧
      Real.log (564349 / 64000) ≤ (2176791 / 1000000 : ℝ)) ∧
    ((-2981 / 100000 : ℝ) ≤ Real.log (254445121801 / 262144000000 : ℝ) ∧
      Real.log (254445121801 / 262144000000 : ℝ) ≤ (-1863 / 62500 : ℝ)) := by
  have hfd_lo : (2176789 / 1000000 : ℝ) ≤ Real.log (564349 / 64000) :=
    le_log_of_scale (-7) 2 3 (-3287 / 1000000) (2176789 / 1000000) (by norm_num) (by norm_num)
      (by norm_num)
  have hfd_hi : Real.log (564349 / 64000) ≤ (2176791 / 1000000 : ℝ) :=
    log_le_of_scale (-7) 2 3 (-411 / 125000) (2176791 / 1000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hbd_lo : (-2981 / 100000 : ℝ) ≤ Real.log (254445121801 / 262144000000 : ℝ) :=
    le_log_of_scale (-1) 5 (-3) (1409 / 1000000) (-2981 / 100000) (by norm_num) (by norm_num)
      (by norm_num)
  have hbd_hi : Real.log (254445121801 / 262144000000 : ℝ) ≤ (-1863 / 62500 : ℝ) :=
    log_le_of_scale (-1) 5 (-3) (22 / 15625) (-1863 / 62500) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact ⟨⟨hfd_lo, hfd_hi⟩, ⟨hbd_lo, hbd_hi⟩⟩

private lemma xd_omega_log_bounds :
    ((-2412937 / 1000000 : ℝ) ≤ Real.log (runningOmega1 runningInitD 4) ∧
      Real.log (runningOmega1 runningInitD 4) ≤ (-2412901 / 1000000 : ℝ)) ∧
    ((-434617 / 125000 : ℝ) ≤ Real.log (runningOmega2 runningInitD 5) ∧
      Real.log (runningOmega2 runningInitD 5) ≤ (-3476869 / 1000000 : ℝ)) ∧
    ((-1889397 / 1000000 : ℝ) ≤ Real.log (runningOmega1 runningInitD 6) ∧
      Real.log (runningOmega1 runningInitD 6) ≤ (-944661 / 500000 : ℝ)) ∧
    ((-3133157 / 1000000 : ℝ) ≤ Real.log (runningOmega2 runningInitD 7) ∧
      Real.log (runningOmega2 runningInitD 7) ≤ (-1566509 / 500000 : ℝ)) := by
  rcases runningInitD_iterates with
    ⟨_, _, _, _, _, _, _, _, _, hw1_4_b, _, _, hw1_6_b,
      _, _, _, _, _, _, hw2_5_b, _, _, hw2_7_b, _, _, _⟩
  have hw1_4_pos : 0 < runningOmega1 runningInitD 4 := by linarith [hw1_4_b.1]
  have hw1_6_pos : 0 < runningOmega1 runningInitD 6 := by linarith [hw1_6_b.1]
  have hw2_5_pos : 0 < runningOmega2 runningInitD 5 := by linarith [hw2_5_b.1]
  have hw2_7_pos : 0 < runningOmega2 runningInitD 7 := by linarith [hw2_7_b.1]
  have hlog_w14_lo : (-2412937 / 1000000 : ℝ) ≤ Real.log (runningOmega1 runningInitD 4) :=
    le_log_of_scale (-2) 2 (-2) (2489 / 500000) (-2412937 / 1000000) (by norm_num)
      (le_trans (by norm_num) hw1_4_b.1) (by norm_num)
  have hlog_w14_hi : Real.log (runningOmega1 runningInitD 4) ≤ (-2412901 / 1000000 : ℝ) :=
    log_le_of_scale (-2) 2 (-2) (309 / 62500) (-2412901 / 1000000) hw1_4_pos (by norm_num)
      (le_trans hw1_4_b.2 (by norm_num)) (by norm_num)
  have hlog_w25_lo : (-434617 / 125000 : ℝ) ≤ Real.log (runningOmega2 runningInitD 5) :=
    le_log_of_scale (-1) (-4) 1 (-153 / 125000) (-434617 / 125000) (by norm_num)
      (le_trans (by norm_num) hw2_5_b.1) (by norm_num)
  have hlog_w25_hi : Real.log (runningOmega2 runningInitD 5) ≤ (-3476869 / 1000000 : ℝ) :=
    log_le_of_scale (-1) (-4) 1 (-129 / 100000) (-3476869 / 1000000) hw2_5_pos (by norm_num)
      (le_trans hw2_5_b.2 (by norm_num)) (by norm_num)
  have hlog_w16_lo : (-1889397 / 1000000 : ℝ) ≤ Real.log (runningOmega1 runningInitD 6) :=
    le_log_of_scale (-8) (-4) 5 (-609 / 200000) (-1889397 / 1000000) (by norm_num)
      (le_trans (by norm_num) hw1_6_b.1) (by norm_num)
  have hlog_w16_hi : Real.log (runningOmega1 runningInitD 6) ≤ (-944661 / 500000 : ℝ) :=
    log_le_of_scale (-8) (-4) 5 (-3119 / 1000000) (-944661 / 500000) hw1_6_pos (by norm_num)
      (le_trans hw1_6_b.2 (by norm_num)) (by norm_num)
  have hlog_w27_lo : (-3133157 / 1000000 : ℝ) ≤ Real.log (runningOmega2 runningInitD 7) :=
    le_log_of_scale 11 (-1) (-6) (2533 / 1000000) (-3133157 / 1000000) (by norm_num)
      (le_trans (by norm_num) hw2_7_b.1) (by norm_num)
  have hlog_w27_hi : Real.log (runningOmega2 runningInitD 7) ≤ (-1566509 / 500000 : ℝ) :=
    log_le_of_scale 11 (-1) (-6) (479 / 200000) (-1566509 / 500000) hw2_7_pos (by norm_num)
      (le_trans hw2_7_b.2 (by norm_num)) (by norm_num)
  exact ⟨⟨hlog_w14_lo, hlog_w14_hi⟩, ⟨hlog_w25_lo, hlog_w25_hi⟩,
    ⟨hlog_w16_lo, hlog_w16_hi⟩, ⟨hlog_w27_lo, hlog_w27_hi⟩⟩

private lemma xd_residual_ranks :
    let h := runningHLyapFun runningInitD
    (0 ∉ residualRanks (runningOmega1 runningInitD) h ∧
      1 ∉ residualRanks (runningOmega1 runningInitD) h ∧
      2 ∉ residualRanks (runningOmega1 runningInitD) h ∧
      3 ∉ residualRanks (runningOmega1 runningInitD) h ∧
      4 ∈ residualRanks (runningOmega1 runningInitD) h ∧
      6 ∈ residualRanks (runningOmega1 runningInitD) h) ∧
    (0 ∉ residualRanks (runningOmega2 runningInitD) h ∧
      1 ∉ residualRanks (runningOmega2 runningInitD) h ∧
      2 ∉ residualRanks (runningOmega2 runningInitD) h ∧
      3 ∉ residualRanks (runningOmega2 runningInitD) h ∧
      4 ∉ residualRanks (runningOmega2 runningInitD) h ∧
      5 ∈ residualRanks (runningOmega2 runningInitD) h ∧
      6 ∉ residualRanks (runningOmega2 runningInitD) h ∧
      7 ∈ residualRanks (runningOmega2 runningInitD) h) := by
  intro h
  rcases runningInitD_lyap_setup with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hresF1, hresF2⟩
  rcases runningInitD_iterates with
    ⟨_, _, _, _, hw1_0, hw1_1, hw1_2, hw1_3, _, hw1_4_b, _, _, hw1_6_b,
      hw2_0, hw2_1, hw2_2, hw2_3, hw2_4, _, hw2_5_b, hw2_6, _, hw2_7_b, _, _, _⟩
  have hh0 : h 0 = 0 := (runningHLyapFun_zero_and_one runningInitD).1
  exact ⟨⟨by rw [mem_residualRanks_iff, hh0]; linarith [hw1_0],
      by rw [mem_residualRanks_iff, hh0]; linarith [hw1_1],
      by rw [mem_residualRanks_iff, hh0]; linarith [hw1_2],
      by rw [mem_residualRanks_iff, hh0]; linarith [hw1_3],
      (hresF1 4 (by linarith [hw1_4_b.1])).1,
      (hresF1 6 (by linarith [hw1_6_b.1])).1⟩,
    ⟨by rw [mem_residualRanks_iff, hh0]; linarith [hw2_0],
      by rw [mem_residualRanks_iff, hh0]; linarith [hw2_1],
      by rw [mem_residualRanks_iff, hh0]; linarith [hw2_2],
      by rw [mem_residualRanks_iff, hh0]; linarith [hw2_3],
      by rw [mem_residualRanks_iff, hh0]; linarith [hw2_4],
      (hresF2 5 (by linarith [hw2_5_b.1])).1,
      by rw [mem_residualRanks_iff, hh0]; linarith [hw2_6],
      (hresF2 7 (by linarith [hw2_7_b.1])).1⟩⟩

private lemma xd_fu1_bounds :
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (89 / 10))
    let h := runningHLyapFun runningInitD
    let β := (posDefRatioOp runningH D runningV).toReal
    (26845 / 100 < stoppingBoundFuReal (runningOmega1 runningInitD) 4 h β ∧
      stoppingBoundFuReal (runningOmega1 runningInitD) 4 h β < 26848 / 100 ∧
      ⌊stoppingBoundFuReal (runningOmega1 runningInitD) 4 h β⌋₊ = 268) ∧
    (23332 / 100 < stoppingBoundFuReal (runningOmega1 runningInitD) 6 h β ∧
      stoppingBoundFuReal (runningOmega1 runningInitD) 6 h β < 23335 / 100 ∧
      ⌊stoppingBoundFuReal (runningOmega1 runningInitD) 6 h β⌋₊ = 233) := by
  intro D h β
  rcases runningInitD_lyap_setup with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hβ_val, _, _, _, _, _, _, _, _, hresF1, _⟩
  rcases runningInitD_iterates with
    ⟨_, _, _, _, _, _, _, _, _, hw1_4_b, _, _, hw1_6_b, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨_, _, hF1_4⟩ := hresF1 4 (by linarith [hw1_4_b.1])
  obtain ⟨_, _, hF1_6⟩ := hresF1 6 (by linarith [hw1_6_b.1])
  obtain ⟨⟨hlog_fd_lo, hlog_fd_hi⟩, ⟨hlog_bd_lo0, hlog_bd_hi0⟩⟩ := xd_log_const_bounds
  obtain ⟨⟨hlog_w14_lo, hlog_w14_hi⟩, _, ⟨hlog_w16_lo, hlog_w16_hi⟩, _⟩ := xd_omega_log_bounds
  have hlog_bd_lo : (-2981 / 100000 : ℝ) ≤ Real.log β := by
    dsimp only [β, D]; rw [hβ_val]; exact hlog_bd_lo0
  have hlog_bd_hi : Real.log β ≤ (-1863 / 62500 : ℝ) := by
    dsimp only [β, D]; rw [hβ_val]; exact hlog_bd_hi0
  have hfu14_lo_le : 268453 / 1000 ≤ stoppingBoundFuReal (runningOmega1 runningInitD) 4 h β ∧
      stoppingBoundFuReal (runningOmega1 runningInitD) 4 h β ≤ 268474 / 1000 := by
    rw [hF1_4]
    exact div_bounds_of_neg (-1600533 / 200000) (-8002591 / 1000000)
      (by linarith [hlog_w14_lo, hlog_fd_hi]) (by linarith [hlog_w14_hi, hlog_fd_lo])
      (by norm_num) hlog_bd_lo hlog_bd_hi (by norm_num) (by norm_num) (by norm_num)
  have hfu14_icc :
      26845 / 100 < stoppingBoundFuReal (runningOmega1 runningInitD) 4 h β ∧
        stoppingBoundFuReal (runningOmega1 runningInitD) 4 h β < 26848 / 100 :=
    ⟨by linarith [hfu14_lo_le.1], by linarith [hfu14_lo_le.2]⟩
  have hfu16_lo_le : 233325 / 1000 ≤ stoppingBoundFuReal (runningOmega1 runningInitD) 6 h β ∧
      stoppingBoundFuReal (runningOmega1 runningInitD) 6 h β ≤ 233347 / 1000 := by
    rw [hF1_6]
    exact div_bounds_of_neg (-1391117 / 200000) (-6955433 / 1000000)
      (by linarith [hlog_w16_lo, hlog_fd_hi]) (by linarith [hlog_w16_hi, hlog_fd_lo])
      (by norm_num) hlog_bd_lo hlog_bd_hi (by norm_num) (by norm_num) (by norm_num)
  have hfu16_icc :
      23332 / 100 < stoppingBoundFuReal (runningOmega1 runningInitD) 6 h β ∧
        stoppingBoundFuReal (runningOmega1 runningInitD) 6 h β < 23335 / 100 :=
    ⟨by linarith [hfu16_lo_le.1], by linarith [hfu16_lo_le.2]⟩
  have hfl14 : ⌊stoppingBoundFuReal (runningOmega1 runningInitD) 4 h β⌋₊ = 268 :=
    floor_eq_of_Ioo (by push_cast; linarith [hfu14_icc.1]) (by push_cast; linarith [hfu14_icc.2])
  have hfl16 : ⌊stoppingBoundFuReal (runningOmega1 runningInitD) 6 h β⌋₊ = 233 :=
    floor_eq_of_Ioo (by push_cast; linarith [hfu16_icc.1]) (by push_cast; linarith [hfu16_icc.2])
  exact ⟨⟨hfu14_icc.1, hfu14_icc.2, hfl14⟩, ⟨hfu16_icc.1, hfu16_icc.2, hfl16⟩⟩

private lemma xd_fu2_bounds :
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (89 / 10))
    let h := runningHLyapFun runningInitD
    let β := (posDefRatioOp runningH D runningV).toReal
    (33983 / 100 < stoppingBoundFuReal (runningOmega2 runningInitD) 5 h β ∧
      stoppingBoundFuReal (runningOmega2 runningInitD) 5 h β < 33987 / 100 ∧
      ⌊stoppingBoundFuReal (runningOmega2 runningInitD) 5 h β⌋₊ = 339) ∧
    (31676 / 100 < stoppingBoundFuReal (runningOmega2 runningInitD) 7 h β ∧
      stoppingBoundFuReal (runningOmega2 runningInitD) 7 h β < 31680 / 100 ∧
      ⌊stoppingBoundFuReal (runningOmega2 runningInitD) 7 h β⌋₊ = 316) := by
  intro D h β
  rcases runningInitD_lyap_setup with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hβ_val, _, _, _, _, _, _, _, _, _, hresF2⟩
  rcases runningInitD_iterates with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw2_5_b, _, _, hw2_7_b, _, _, _⟩
  obtain ⟨_, _, hF2_5⟩ := hresF2 5 (by linarith [hw2_5_b.1])
  obtain ⟨_, _, hF2_7⟩ := hresF2 7 (by linarith [hw2_7_b.1])
  obtain ⟨⟨hlog_fd_lo, hlog_fd_hi⟩, ⟨hlog_bd_lo0, hlog_bd_hi0⟩⟩ := xd_log_const_bounds
  obtain ⟨_, ⟨hlog_w25_lo, hlog_w25_hi⟩, _, ⟨hlog_w27_lo, hlog_w27_hi⟩⟩ := xd_omega_log_bounds
  have hlog_bd_lo : (-2981 / 100000 : ℝ) ≤ Real.log β := by
    dsimp only [β, D]; rw [hβ_val]; exact hlog_bd_lo0
  have hlog_bd_hi : Real.log β ≤ (-1863 / 62500 : ℝ) := by
    dsimp only [β, D]; rw [hβ_val]; exact hlog_bd_hi0
  have hfu25_lo_le : 339836 / 1000 ≤ stoppingBoundFuReal (runningOmega2 runningInitD) 5 h β ∧
      stoppingBoundFuReal (runningOmega2 runningInitD) 5 h β ≤ 339864 / 1000 := by
    rw [hF2_5]
    exact div_bounds_of_neg (-10130663 / 1000000) (-10130527 / 1000000)
      (by linarith [hlog_w25_lo, hlog_fd_hi]) (by linarith [hlog_w25_hi, hlog_fd_lo])
      (by norm_num) hlog_bd_lo hlog_bd_hi (by norm_num) (by norm_num) (by norm_num)
  have hfu25_icc :
      33983 / 100 < stoppingBoundFuReal (runningOmega2 runningInitD) 5 h β ∧
        stoppingBoundFuReal (runningOmega2 runningInitD) 5 h β < 33987 / 100 :=
    ⟨by linarith [hfu25_lo_le.1], by linarith [hfu25_lo_le.2]⟩
  have hfu27_lo_le : 316767 / 1000 ≤ stoppingBoundFuReal (runningOmega2 runningInitD) 7 h β ∧
      stoppingBoundFuReal (runningOmega2 runningInitD) 7 h β ≤ 316798 / 1000 := by
    rw [hF2_7]
    exact div_bounds_of_neg (-1888621 / 200000) (-377713 / 40000)
      (by linarith [hlog_w27_lo, hlog_fd_hi]) (by linarith [hlog_w27_hi, hlog_fd_lo])
      (by norm_num) hlog_bd_lo hlog_bd_hi (by norm_num) (by norm_num) (by norm_num)
  have hfu27_icc :
      31676 / 100 < stoppingBoundFuReal (runningOmega2 runningInitD) 7 h β ∧
        stoppingBoundFuReal (runningOmega2 runningInitD) 7 h β < 31680 / 100 :=
    ⟨by linarith [hfu27_lo_le.1], by linarith [hfu27_lo_le.2]⟩
  have hfl25 : ⌊stoppingBoundFuReal (runningOmega2 runningInitD) 5 h β⌋₊ = 339 :=
    floor_eq_of_Ioo (by push_cast; linarith [hfu25_icc.1]) (by push_cast; linarith [hfu25_icc.2])
  have hfl27 : ⌊stoppingBoundFuReal (runningOmega2 runningInitD) 7 h β⌋₊ = 316 :=
    floor_eq_of_Ioo (by push_cast; linarith [hfu27_icc.1]) (by push_cast; linarith [hfu27_icc.2])
  exact ⟨⟨hfu25_icc.1, hfu25_icc.2, hfl25⟩, ⟨hfu27_icc.1, hfu27_icc.2, hfl27⟩⟩

private lemma xd_strict_max :
    (∀ j : ℕ, j ≠ 6 → runningOmega1 runningInitD j < runningOmega1 runningInitD 6) ∧
      (∀ j : ℕ, j ≠ 7 → runningOmega2 runningInitD j < runningOmega2 runningInitD 7) := by
  let z1 := vec2 (-23 / 10) (-19 / 10)
  let z2 := vec2 (-25 / 10) (-15 / 10)
  rcases runningInitD_lyap_setup with ⟨_, _, hz1_sq, hz2_sq, _, hrd_bar, _⟩
  rcases runningInitD_iterates with
    ⟨_, _, _, _, hw1_0, hw1_1, hw1_2, hw1_3, _, hw1_4_b, hw1_5, _, hw1_6_b,
      hw2_0, hw2_1, hw2_2, hw2_3, hw2_4, _, hw2_5_b, hw2_6, _, hw2_7_b,
      hn6z2, hn7z1, hn8z1⟩
  have hz1_anti := runningH_iterate_norm_antitone (by rw [hz1_sq]; exact hrd_bar.le)
  have hz2_anti := runningH_iterate_norm_antitone
    (by dsimp only [z2]; rw [hz2_sq]; linarith [rD_mem_Ioo.2] : ‖z2‖ ^ 2 ≤ runningRhoBar)
  have hn6z2' : ‖runningH^[6] z2‖ ^ 2 ≤ 3271 / 100000000 := hn6z2
  have hn7z1' : ‖runningH^[7] z1‖ ^ 2 ≤ 197837 / 100000000 := hn7z1
  have hn8z1' : ‖runningH^[8] z1‖ ^ 2 ≤ 6172 / 100000000 := hn8z1
  have h6norm_z2_1 : ‖runningH^[6] z2‖ < 151163 / 1000000 :=
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith [hn6z2'])
  have h7norm_z1_1 : ‖runningH^[7] z1‖ < 151163 / 1000000 :=
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith [hn7z1'])
  have h6norm_z2_2 : ‖runningH^[6] z2‖ < 2179 / 50000 :=
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith [hn6z2'])
  have h8norm_z1_2 : ‖runningH^[8] z1‖ < 2179 / 50000 :=
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith [hn8z1'])
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rcases lt_trichotomy j 6 with hlt | rfl | hgt
    · interval_cases j
      · linarith [hw1_0, hw1_6_b.1]
      · linarith [hw1_1, hw1_6_b.1]
      · linarith [hw1_2, hw1_6_b.1]
      · linarith [hw1_3, hw1_6_b.1]
      · linarith [hw1_4_b.2, hw1_6_b.1]
      · linarith [hw1_5, hw1_6_b.1]
    · exact absurd rfl hj
    · have h7j : 7 ≤ j := hgt
      have h6j : 6 ≤ j := by omega
      have b1 : coordProj1 (runningH^[j] z1) < 151163 / 1000000 :=
        (coordProj1_le_norm _).trans_lt ((hz1_anti h7j).trans_lt h7norm_z1_1)
      have b2 : coordProj1 (runningH^[j] z2) < 151163 / 1000000 :=
        (coordProj1_le_norm _).trans_lt ((hz2_anti h6j).trans_lt h6norm_z2_1)
      have hlt_w : runningOmega1 runningInitD j < 151163 / 1000000 := by
        rw [runningOmega1_def, two_point_omega_eq runningInitD_def]
        exact max_lt b1 b2
      linarith [hw1_6_b.1, hlt_w]
  · rcases lt_trichotomy j 7 with hlt | rfl | hgt
    · interval_cases j
      · linarith [hw2_0, hw2_7_b.1]
      · linarith [hw2_1, hw2_7_b.1]
      · linarith [hw2_2, hw2_7_b.1]
      · linarith [hw2_3, hw2_7_b.1]
      · linarith [hw2_4, hw2_7_b.1]
      · linarith [hw2_5_b.2, hw2_7_b.1]
      · linarith [hw2_6, hw2_7_b.1]
    · exact absurd rfl hj
    · have h8j : 8 ≤ j := hgt
      have h6j : 6 ≤ j := by omega
      have b1 : coordProj2 (runningH^[j] z1) < 2179 / 50000 :=
        (coordProj2_le_norm _).trans_lt ((hz1_anti h8j).trans_lt h8norm_z1_2)
      have b2 : coordProj2 (runningH^[j] z2) < 2179 / 50000 :=
        (coordProj2_le_norm _).trans_lt ((hz2_anti h6j).trans_lt h6norm_z2_2)
      have hlt_w : runningOmega2 runningInitD j < 2179 / 50000 := by
        rw [runningOmega2_def, two_point_omega_eq runningInitD_def]
        exact max_lt b1 b2
      linarith [hw2_7_b.1, hlt_w]

private lemma algoStep_of_not_mem {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    {st : AlgoState} {k : ℕ} (hk : k ∉ residualRanks u h) :
    algoStep u h β st k = st := by
  rw [algoStep_def]
  split_ifs with h1 h2
  · exact absurd h2.1 hk
  · rfl
  · rfl

private lemma xd_algo_runs :
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (89 / 10))
    let h := runningHLyapFun runningInitD
    let β := (posDefRatioOp runningH D runningV).toReal
    algoRunSteps (runningOmega1 runningInitD) h β 234 =
        { stopK := 233, uMax := (runningOmega1 runningInitD 6 : EReal), kMax := 6 } ∧
      algoRunSteps (runningOmega2 runningInitD) h β 317 =
        { stopK := 316, uMax := (runningOmega2 runningInitD 7 : EReal), kMax := 7 } := by
  intro D h β
  rcases runningInitD_lyap_setup with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, huse1, huse2, _⟩
  rcases runningInitD_iterates with
    ⟨_, _, _, _, _, _, _, _, _, hw1_4_b, hw1_5, _, hw1_6_b,
      _, _, _, _, _, _, hw2_5_b, _, _, hw2_7_b, _, _, _⟩
  rcases xd_residual_ranks with
    ⟨⟨hres1_0, hres1_1, hres1_2, hres1_3, hres1_4, hres1_6⟩,
      ⟨hres2_0, hres2_1, hres2_2, hres2_3, hres2_4, hres2_5, hres2_6, hres2_7⟩⟩
  rcases xd_fu1_bounds with ⟨⟨_, _, hfl14⟩, ⟨_, _, hfl16⟩⟩
  rcases xd_fu2_bounds with ⟨⟨_, _, hfl25⟩, ⟨_, _, hfl27⟩⟩
  obtain ⟨hstrict1, hstrict2⟩ := xd_strict_max
  have halgo1 : algoRunSteps (runningOmega1 runningInitD) h β 234 =
      { stopK := 233, uMax := (runningOmega1 runningInitD 6 : EReal), kMax := 6 } := by
    have hp1 := (isUsefulPair_iff.mp huse1).1
    have hs1 : algoRunSteps (runningOmega1 runningInitD) h β 1 =
        { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, algoRunSteps_zero, algoStep_of_not_mem hres1_0]
    have hs2 : algoRunSteps (runningOmega1 runningInitD) h β 2 =
        { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, hs1, algoStep_of_not_mem hres1_1]
    have hs3 : algoRunSteps (runningOmega1 runningInitD) h β 3 =
        { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, hs2, algoStep_of_not_mem hres1_2]
    have hs4 : algoRunSteps (runningOmega1 runningInitD) h β 4 =
        { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, hs3, algoStep_of_not_mem hres1_3]
    have hs5 : algoRunSteps (runningOmega1 runningInitD) h β 5 =
        { stopK := (268 : ℕ∞), uMax := (runningOmega1 runningInitD 4 : EReal), kMax := 4 } := by
      rw [show (5 : ℕ) = 4 + 1 from rfl, algoRunSteps_succ, hs4, algoStep_def]
      split_ifs with hk hcond
      · rw [(stoppingBoundFu_eq_coe_of_mem hp1 hres1_4).1, erealFloorNat_coe, hfl14]
        rfl
      · exact absurd ⟨hres1_4, EReal.bot_lt_coe _⟩ hcond
      · exact absurd (le_top : (4 : ℕ∞) ≤ ⊤) hk
    have hs6 : algoRunSteps (runningOmega1 runningInitD) h β 6 =
        { stopK := (268 : ℕ∞), uMax := (runningOmega1 runningInitD 4 : EReal), kMax := 4 } := by
      rw [show (6 : ℕ) = 5 + 1 from rfl, algoRunSteps_succ, hs5, algoStep_def]
      split_ifs with hk hcond
      · exact absurd (EReal.coe_lt_coe_iff.mp hcond.2) (by linarith [hw1_4_b.1, hw1_5])
      · rfl
      · rfl
    have hs7 : algoRunSteps (runningOmega1 runningInitD) h β 7 =
        { stopK := (233 : ℕ∞), uMax := (runningOmega1 runningInitD 6 : EReal), kMax := 6 } := by
      rw [show (7 : ℕ) = 6 + 1 from rfl, algoRunSteps_succ, hs6, algoStep_def]
      split_ifs with hk hcond
      · rw [(stoppingBoundFu_eq_coe_of_mem hp1 hres1_6).1, erealFloorNat_coe, hfl16]
        rfl
      · exact absurd ⟨hres1_6, EReal.coe_lt_coe_iff.mpr (by linarith [hw1_4_b.2, hw1_6_b.1])⟩ hcond
      · exact absurd (by norm_num : (6 : ℕ∞) ≤ 268) hk
    have hall : ∀ d : ℕ, algoRunSteps (runningOmega1 runningInitD) h β (7 + d) =
        { stopK := (233 : ℕ∞), uMax := (runningOmega1 runningInitD 6 : EReal), kMax := 6 } := by
      intro d
      induction d with
      | zero => exact hs7
      | succ d ih =>
        rw [← add_assoc, algoRunSteps_succ, ih, algoStep_def]
        split_ifs with hk hcond
        · exact absurd (EReal.coe_lt_coe_iff.mp hcond.2) (hstrict1 (7 + d) (by omega)).not_gt
        · rfl
        · rfl
    exact hall 227
  have halgo2 : algoRunSteps (runningOmega2 runningInitD) h β 317 =
      { stopK := 316, uMax := (runningOmega2 runningInitD 7 : EReal), kMax := 7 } := by
    have hp2 := (isUsefulPair_iff.mp huse2).1
    have hs1 : algoRunSteps (runningOmega2 runningInitD) h β 1 =
        { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, algoRunSteps_zero, algoStep_of_not_mem hres2_0]
    have hs2 : algoRunSteps (runningOmega2 runningInitD) h β 2 =
        { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, hs1, algoStep_of_not_mem hres2_1]
    have hs3 : algoRunSteps (runningOmega2 runningInitD) h β 3 =
        { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, hs2, algoStep_of_not_mem hres2_2]
    have hs4 : algoRunSteps (runningOmega2 runningInitD) h β 4 =
        { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, hs3, algoStep_of_not_mem hres2_3]
    have hs5 : algoRunSteps (runningOmega2 runningInitD) h β 5 =
        { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
      rw [algoRunSteps_succ, hs4, algoStep_of_not_mem hres2_4]
    have hs6 : algoRunSteps (runningOmega2 runningInitD) h β 6 =
        { stopK := (339 : ℕ∞), uMax := (runningOmega2 runningInitD 5 : EReal), kMax := 5 } := by
      rw [show (6 : ℕ) = 5 + 1 from rfl, algoRunSteps_succ, hs5, algoStep_def]
      split_ifs with hk hcond
      · rw [(stoppingBoundFu_eq_coe_of_mem hp2 hres2_5).1, erealFloorNat_coe, hfl25]
        rfl
      · exact absurd ⟨hres2_5, EReal.bot_lt_coe _⟩ hcond
      · exact absurd (le_top : (5 : ℕ∞) ≤ ⊤) hk
    have hs7 : algoRunSteps (runningOmega2 runningInitD) h β 7 =
        { stopK := (339 : ℕ∞), uMax := (runningOmega2 runningInitD 5 : EReal), kMax := 5 } := by
      rw [show (7 : ℕ) = 6 + 1 from rfl, algoRunSteps_succ, hs6, algoStep_def]
      split_ifs with hk hcond
      · exact absurd hcond.1 hres2_6
      · rfl
      · rfl
    have hs8 : algoRunSteps (runningOmega2 runningInitD) h β 8 =
        { stopK := (316 : ℕ∞), uMax := (runningOmega2 runningInitD 7 : EReal), kMax := 7 } := by
      rw [show (8 : ℕ) = 7 + 1 from rfl, algoRunSteps_succ, hs7, algoStep_def]
      split_ifs with hk hcond
      · rw [(stoppingBoundFu_eq_coe_of_mem hp2 hres2_7).1, erealFloorNat_coe, hfl27]
        rfl
      · exact absurd ⟨hres2_7, EReal.coe_lt_coe_iff.mpr (by linarith [hw2_5_b.2, hw2_7_b.1])⟩ hcond
      · exact absurd (by norm_num : (7 : ℕ∞) ≤ 339) hk
    have hall : ∀ d : ℕ, algoRunSteps (runningOmega2 runningInitD) h β (8 + d) =
        { stopK := (316 : ℕ∞), uMax := (runningOmega2 runningInitD 7 : EReal), kMax := 7 } := by
      intro d
      induction d with
      | zero => exact hs8
      | succ d ih =>
        rw [← add_assoc, algoRunSteps_succ, ih, algoStep_def]
        split_ifs with hk hcond
        · exact absurd (EReal.coe_lt_coe_iff.mp hcond.2) (hstrict2 (8 + d) (by omega)).not_gt
        · rfl
        · rfl
    exact hall 309
  exact ⟨halgo1, halgo2⟩

/-- Complete Lyapunov resolution for $\mathsf{X}_d$ (Section 5.3.3): stopping bounds at `k = 4`
(`268.45..268.48`, floor `268`) and `k = 6` (`233.32..233.35`, floor `233`) for $\omega_d^1$, and at
`k = 5` (`339.83..339.87`, floor `339`) and `k = 7` (`316.76..316.80`, floor `316`) for
$\omega_d^2$, maximizer sets `{6}` and `{7}`, optimal DPCP values and solutions `(z¹, 6)` and
`(z¹, 7)`, and exact `algoRunSteps` termination states. -/
theorem runningInitD_lyap_solution :
    let z1 := vec2 (-23 / 10) (-19 / 10)
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (89 / 10))
    let h := runningHLyapFun runningInitD
    let β := (posDefRatioOp runningH D runningV).toReal
    0 ∉ residualRanks (runningOmega1 runningInitD) h ∧
      1 ∉ residualRanks (runningOmega1 runningInitD) h ∧
      2 ∉ residualRanks (runningOmega1 runningInitD) h ∧
      3 ∉ residualRanks (runningOmega1 runningInitD) h ∧
      4 ∈ residualRanks (runningOmega1 runningInitD) h ∧
      6 ∈ residualRanks (runningOmega1 runningInitD) h ∧
      0 ∉ residualRanks (runningOmega2 runningInitD) h ∧
      1 ∉ residualRanks (runningOmega2 runningInitD) h ∧
      2 ∉ residualRanks (runningOmega2 runningInitD) h ∧
      3 ∉ residualRanks (runningOmega2 runningInitD) h ∧
      4 ∉ residualRanks (runningOmega2 runningInitD) h ∧
      5 ∈ residualRanks (runningOmega2 runningInitD) h ∧
      6 ∉ residualRanks (runningOmega2 runningInitD) h ∧
      7 ∈ residualRanks (runningOmega2 runningInitD) h ∧
      (26845 / 100 < stoppingBoundFuReal (runningOmega1 runningInitD) 4 h β ∧
        stoppingBoundFuReal (runningOmega1 runningInitD) 4 h β < 26848 / 100 ∧
        ⌊stoppingBoundFuReal (runningOmega1 runningInitD) 4 h β⌋₊ = 268) ∧
      (33983 / 100 < stoppingBoundFuReal (runningOmega2 runningInitD) 5 h β ∧
        stoppingBoundFuReal (runningOmega2 runningInitD) 5 h β < 33987 / 100 ∧
        ⌊stoppingBoundFuReal (runningOmega2 runningInitD) 5 h β⌋₊ = 339) ∧
      (23332 / 100 < stoppingBoundFuReal (runningOmega1 runningInitD) 6 h β ∧
        stoppingBoundFuReal (runningOmega1 runningInitD) 6 h β < 23335 / 100 ∧
        ⌊stoppingBoundFuReal (runningOmega1 runningInitD) 6 h β⌋₊ = 233) ∧
      (31676 / 100 < stoppingBoundFuReal (runningOmega2 runningInitD) 7 h β ∧
        stoppingBoundFuReal (runningOmega2 runningInitD) 7 h β < 31680 / 100 ∧
        ⌊stoppingBoundFuReal (runningOmega2 runningInitD) 7 h β⌋₊ = 316) ∧
      IsStoppingInteger runningInitD runningH coordProj1 268 ∧
      IsStoppingInteger runningInitD runningH coordProj1 233 ∧
      IsStoppingInteger runningInitD runningH coordProj2 339 ∧
      IsStoppingInteger runningInitD runningH coordProj2 316 ∧
      argmaxSeq (runningOmega1 runningInitD) = {6} ∧
      argmaxSeq (runningOmega2 runningInitD) = {7} ∧
      dpcpOptVal runningInitD runningH coordProj1 = coordProj1 (runningH^[6] z1) ∧
      dpcpOptVal runningInitD runningH coordProj2 = coordProj2 (runningH^[7] z1) ∧
      IsDPCPOptSol runningInitD runningH coordProj1 z1 6 ∧
      IsDPCPOptSol runningInitD runningH coordProj2 z1 7 ∧
      algoRunSteps (runningOmega1 runningInitD) h β 234 =
        { stopK := 233, uMax := (runningOmega1 runningInitD 6 : EReal), kMax := 6 } ∧
      algoRunSteps (runningOmega2 runningInitD) h β 317 =
        { stopK := 316, uMax := (runningOmega2 runningInitD 7 : EReal), kMax := 7 } := by
  intro z1 D h β
  rcases runningInitD_lyap_setup with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hmain1, hmain2, _, _, huse1, huse2, _⟩
  rcases runningInitD_iterates with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hw1_6_eq, _, _, _, _, _, _, _, _, _, hw2_7_eq, _⟩
  rcases xd_residual_ranks with
    ⟨⟨hres1_0, hres1_1, hres1_2, hres1_3, hres1_4, hres1_6⟩,
      ⟨hres2_0, hres2_1, hres2_2, hres2_3, hres2_4, hres2_5, hres2_6, hres2_7⟩⟩
  rcases xd_fu1_bounds with ⟨hb14, hb16⟩
  rcases xd_fu2_bounds with ⟨hb25, hb27⟩
  obtain ⟨hstrict1, hstrict2⟩ := xd_strict_max
  obtain ⟨halgo1, halgo2⟩ := xd_algo_runs
  have hstop1_268 : IsStoppingInteger runningInitD runningH coordProj1 268 := by
    rw [isStoppingInteger_iff, ← runningOmega1_def, ← hb14.2.2]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse1 hres1_4
  have hstop1_233 : IsStoppingInteger runningInitD runningH coordProj1 233 := by
    rw [isStoppingInteger_iff, ← runningOmega1_def, ← hb16.2.2]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse1 hres1_6
  have hstop2_339 : IsStoppingInteger runningInitD runningH coordProj2 339 := by
    rw [isStoppingInteger_iff, ← runningOmega2_def, ← hb25.2.2]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse2 hres2_5
  have hstop2_316 : IsStoppingInteger runningInitD runningH coordProj2 316 := by
    rw [isStoppingInteger_iff, ← runningOmega2_def, ← hb27.2.2]
    exact isSeqStoppingInteger_floor_stoppingBoundFu huse2 hres2_7
  have harg1 := argmaxSeq_eq_singleton_of_strictMax huse1.bddAbove hstrict1
  have harg2 := argmaxSeq_eq_singleton_of_strictMax huse2.bddAbove hstrict2
  have hopt1 : dpcpOptVal runningInitD runningH coordProj1 = coordProj1 (runningH^[6] z1) := by
    rw [dpcpOptVal_eq_seqSup, ← runningOmega1_def, harg1.1, hw1_6_eq]
  have hopt2 : dpcpOptVal runningInitD runningH coordProj2 = coordProj2 (runningH^[7] z1) := by
    rw [dpcpOptVal_eq_seqSup, ← runningOmega2_def, harg2.1, hw2_7_eq]
  have hsol1 : IsDPCPOptSol runningInitD runningH coordProj1 z1 6 := by
    refine isDPCPOptSol_of_argmaxSeq hmain1 ?_
      (by rw [runningInitD_def]; exact Set.mem_insert _ _) ?_
    · rw [← runningOmega1_def, harg1.2]; exact Set.mem_singleton 6
    · dsimp only [z1]; rw [← runningOmega1_def, hw1_6_eq]
  have hsol2 : IsDPCPOptSol runningInitD runningH coordProj2 z1 7 := by
    refine isDPCPOptSol_of_argmaxSeq hmain2 ?_
      (by rw [runningInitD_def]; exact Set.mem_insert _ _) ?_
    · rw [← runningOmega2_def, harg2.2]; exact Set.mem_singleton 7
    · dsimp only [z1]; rw [← runningOmega2_def, hw2_7_eq]
  exact ⟨hres1_0, hres1_1, hres1_2, hres1_3, hres1_4, hres1_6, hres2_0, hres2_1, hres2_2, hres2_3,
    hres2_4, hres2_5, hres2_6, hres2_7, hb14, hb25, hb16, hb27, hstop1_268, hstop1_233,
    hstop2_339, hstop2_316, harg1.2, harg2.2, hopt1, hopt2, hsol1, hsol2, halgo1, halgo2⟩

end CaseXd

end Papers.arxiv_2509_24689
