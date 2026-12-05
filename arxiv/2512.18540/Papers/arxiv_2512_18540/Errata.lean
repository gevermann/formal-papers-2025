module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cao, Luca Furieri, "Distributed
   Control of Network Systems in the Space of Stabilizing Graph Neural Network Policies",
   arXiv:2512.18540 (v2), https://arxiv.org/abs/2512.18540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18540.GNNPerturbation
public import Papers.arxiv_2512_18540.StabilizingGNNPolicy

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples (`arXiv:2512.18540v2`)

Formalizes four compiling mathematical counterexamples documenting the exact repairs recorded for
`arXiv:2512.18540v2` (Sections 1.3, 3.2, and 3.3):

1. **Failure for `p > 2` (`lemma_1_counterexample_p_gt_two`)**: Section 1.3 defines `ℓ_p` for all
   `p ∈ ℕ`, and Lemma 1 states the perturbation bound for the element-wise matrix `p`-norm without
   restricting `p ≤ 2`. Because element-wise matrix `p`-norm submultiplicativity
   `‖A B‖_p ≤ ‖A‖_p ‖B‖_p` fails for `p > 2` (by a sharp factor `k ^ (1 - 2 / p)`), at `p = 3` a
   `1`-layer, `2`-node linear GNN (`σ = id`, `L_σ = 1`) violates the stated Lemma 1 bound
   (`2 ^ (7 / 3) > 2 ^ (5 / 3)`).
2. **Failure without global Lipschitz continuity (`lemma_1_counterexample_non_lipschitz_act`)**:
   Section 3.2 specifies only `|σ(x)| ≤ L_σ |x|` and `σ(0) = 0` for the activation `σ`, whereas
   the proof of Lemma 1 uses `|σ(a) - σ(b)| ≤ L_σ |a - b|`. Even at `p = 2`, the piecewise linear
   function `σ(x) = x` for `x ≤ 1` and `σ(x) = -x` for `x > 1` satisfies `|σ(x)| ≤ 1 * |x|` and
   `σ(0) = 0` everywhere, yet violates Lemma 1 on a `1`-layer, `1`-node GNN (`3 > 1`).
3. **Failure under non-incremental plant `L_p`-gain**
   (`theorem_2_counterexample_non_incremental_plant`):
   Section 1.3 defines only the non-incremental `L_p`-gain `‖A(x)‖_p ≤ γ ‖x‖_p`, and Theorem 2
   states finite `L_p`-gain for the open-loop plant `𝓕`, whereas the proof of Theorem 2 uses
   incremental `L_p`-gain `‖𝓕(u, w) - 𝓕(u_hat, w)‖_p ≤ γ_𝓕 ‖u - u_hat‖_p`. Even at `p = 2` with
   `σ = id`, `LRU = id`, and `D = D_hat = 1`, a strictly causal scalar plant with state-dependent
   gain coefficient `nonIncrementalGainCoeff` has non-incremental `L_2`-gain `2` yet violates the
   Theorem 2 bound (`1 / 2 < 1 ≤ ‖x - x_hat‖_2`).
4. **Missing dimension exponent in PPO scalar Jacobian**
   (`ppo_scalar_jacobian_dim_two_counterexample`):
   Section 3.3 eqs. (24)–(25) write scalar scaling by `mag > 0` with factor `mag⁻¹` (`-log mag` in
   log-space) rather than `mag ^ (-m)` (`-m * log mag`) in dimension `m`. At `m = 2`, `mag = 2`,
   `g = id`, `p_D = 1`, `z = 0`, the true Jacobian determinant is `1 / 4 < 1 / 2` and the true
   log-density is `-2 * log 2 < -log 2`.

## Main declarations

- `lemma_1_counterexample_p_gt_two`: concrete `p = 3`, `L = 1`, `N = 2` counterexample refuting
  the unguarded Lemma 1 inequality for `p > 2`.
- `nonLipschitzBoundedAct`: activation `x ↦ if x ≤ 1 then x else -x` satisfying `|σ x| ≤ |x|`
  and `σ 0 = 0`.
- `lemma_1_counterexample_non_lipschitz_act`: concrete `p = 2`, `L = 1`, `N = 1` counterexample
  refuting Lemma 1 when `σ` is only assumed to satisfy `|σ(x)| ≤ L_σ |x|` and `σ(0) = 0`.
- `nonIncrementalGainCoeff`, `nonIncrementalGainCoeff_def`: continuous piecewise-linear gain
  coefficient bounded by `1 / 2` in absolute value with steep transition between `u = 1 / 20` and
  `u = 1 / 10`.
- `theorem_2_counterexample_non_incremental_plant`: concrete `p = 2`, `L = 1`, `N = 1`
  counterexample refuting Theorem 2 when the plant has only non-incremental `L_2`-gain `2`.
- `ppo_scalar_jacobian_dim_two_counterexample`: concrete `m = 2`, `mag = 2` counterexample
  refuting the missing dimension exponent `m` in eqs. (24)–(25).

## Source correspondence

- `arXiv:2512.18540v2`, Section 1.3 (*Notation*), Section 3.2 (*Lemma 1* and *Theorem 2*), and
  Section 3.3 (*Practical Implementation with PPO*).
-/

@[expose] public section

namespace Papers.arxiv_2512_18540

local instance instFactOneLeOfRealTwoErrata : Fact (1 ≤ ENNReal.ofReal 2) :=
  ⟨by norm_num⟩

section SourceErrataCounterexamples

/-- Layer width schedule `[2, 1]` for the `p = 3` counterexample. -/
abbrev counterexWidthPGtTwo (i : Fin 2) : ℕ :=
  2 - i.val

/-- **Counterexample 1 (`p = 3 > 2`)**: under all standing hypotheses of `arXiv:2512.18540v2`
(`p = 3 ∈ ℕ`, `L = 1`, `N = 2`, `σ = id` with `L_σ = 1` and `σ 0 = 0`), the unguarded Lemma 1
bound `‖Φ(X) - Φ_hat(X)‖_p ≤ L_σ ^ L * ‖X‖_p * Δ_0` fails because element-wise matrix `p`-norm
submultiplicativity fails for `p > 2`. -/
theorem lemma_1_counterexample_p_gt_two :
    let p : ℝ := 3
    let σ : ℝ → ℝ := id
    let L_σ : ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := 0
    let ΔS : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let θ : GNNParams 1 counterexWidthPGtTwo := ⟨fun _ ↦ 0, fun _ ↦ 0⟩
    let ΔW : (i : Fin 1) →
        Matrix (Fin (counterexWidthPGtTwo i.castSucc)) (Fin (counterexWidthPGtTwo i.succ)) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ 1
    let ΔB : (i : Fin 1) →
        Matrix (Fin (counterexWidthPGtTwo i.castSucc)) (Fin (counterexWidthPGtTwo i.succ)) ℝ :=
      fun _ ↦ 0
    let θ_hat : GNNParams 1 counterexWidthPGtTwo :=
      ⟨fun i ↦ θ.weights i + ΔW i, fun i ↦ θ.biases i + ΔB i⟩
    let X : Matrix (Fin 2) (Fin (counterexWidthPGtTwo 0)) ℝ := Matrix.of fun _ _ ↦ 1
    (∀ x y, |σ x - σ y| ≤ L_σ * |x - y|) ∧ σ 0 = 0 ∧
      L_σ ^ 1 * elemNorm p X * gnnLayerDelta p S ΔS (θ.weights 0) (ΔW 0) (ΔB 0) <
        elemNorm p (gnnForward σ S θ X - gnnForward σ (S + ΔS) θ_hat X) := by
  intro p σ L_σ S ΔS θ ΔW ΔB θ_hat X
  refine ⟨fun x y ↦ by simp [σ, L_σ], rfl, ?_⟩
  have hX : elemNorm p X = (4 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [elemNorm_def]
    congr 1
    simp [X, p]
    norm_num
  have hS0 : elemNorm p S = 0 := elemNorm_zero (by norm_num : p ≠ 0)
  have hW0 : elemNorm p (θ.weights 0) = 0 := elemNorm_zero (by norm_num : p ≠ 0)
  have hΔS : elemNorm p ΔS = (4 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [elemNorm_def]
    congr 1
    simp [ΔS, p]
    norm_num
  have hΔW : elemNorm p (ΔW 0) = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [elemNorm_def]
    congr 1
    simp [ΔW, p]
    norm_num
  have hDelta : gnnLayerDelta p S ΔS (θ.weights 0) (ΔW 0) (ΔB 0) =
      (4 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [gnnLayerDelta_def, hS0, hW0, hΔS, hΔW]
    ring
  have hdiff : elemNorm p (gnnForward σ S θ X - gnnForward σ (S + ΔS) θ_hat X) =
      (2 : ℝ) ^ ((7 : ℝ) / 3) := by
    have h0 : gnnForward σ S θ X = 0 := by
      ext i j
      rw [gnnForward_def]
      change gnnHidden σ S θ X (0 : Fin 1).succ i j =
        (0 : Matrix (Fin 2) (Fin (counterexWidthPGtTwo (Fin.last 1))) ℝ) i j
      rw [gnnHidden_succ]
      change gnnLayer σ S (θ.weights 0) (θ.biases 0) (gnnHidden σ S θ X 0) i j =
        (0 : Matrix (Fin 2) (Fin (counterexWidthPGtTwo (Fin.last 1))) ℝ) i j
      rw [gnnHidden_zero, gnnLayer_apply]
      simp [S, θ, σ]
    have hhat : gnnForward σ (S + ΔS) θ_hat X = Matrix.of fun _ _ ↦ (4 : ℝ) := by
      ext i j
      rw [gnnForward_def]
      change gnnHidden σ (S + ΔS) θ_hat X (0 : Fin 1).succ i j = _
      rw [gnnHidden_succ]
      change gnnLayer σ (S + ΔS) (θ_hat.weights 0) (θ_hat.biases 0)
        (gnnHidden σ (S + ΔS) θ_hat X 0) i j = _
      rw [gnnHidden_zero, gnnLayer_apply]
      fin_cases i <;> fin_cases j <;>
      simp [S, ΔS, θ_hat, θ, ΔW, ΔB, X, Matrix.mul_apply, σ] <;>
      norm_num
    rw [h0, hhat, elemNorm_def]
    have hsum : (∑ i : Fin 2, ∑ j : Fin (counterexWidthPGtTwo (Fin.last 1)),
        |((0 - Matrix.of fun _ _ ↦ (4 : ℝ)) :
          Matrix (Fin 2) (Fin (counterexWidthPGtTwo (Fin.last 1))) ℝ) i j| ^ p) =
        (2 : ℝ) ^ (7 : ℝ) := by
      simp [counterexWidthPGtTwo, p]
      norm_num
    rw [hsum, ← Real.rpow_mul (by norm_num)]
    have hexp : (7 : ℝ) * (1 / p) = (7 : ℝ) / 3 := by norm_num [p]
    rw [hexp]
  rw [hX, hDelta, hdiff, one_pow, one_mul]
  have h4_eq : (4 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrhs_eq : (4 : ℝ) ^ ((1 : ℝ) / 3) * ((4 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3)) =
      (2 : ℝ) ^ ((5 : ℝ) / 3) := by
    rw [h4_eq, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
  rw [hrhs_eq]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

/-- Piecewise linear activation `σ(x) = x` for `x ≤ 1` and `σ(x) = -x` for `x > 1`. It satisfies
`|σ(x)| ≤ 1 * |x|` and `σ(0) = 0` everywhere, yet is discontinuous at `x = 1`. -/
noncomputable def nonLipschitzBoundedAct (x : ℝ) : ℝ :=
  if x ≤ 1 then x else -x

/-- Constant width schedule `[1, 1]` for the `p = 2` non-Lipschitz activation counterexample. -/
abbrev counterexWidthOne (_ : Fin 2) : ℕ := 1

/-- **Counterexample 2 (activation satisfying `|σ(x)| ≤ L_σ |x|` and `σ(0) = 0` only)**: even
at `p = 2` (Frobenius norm), `nonLipschitzBoundedAct` satisfies `|σ(x)| ≤ 1 * |x|` and `σ(0) = 0`
for all `x ∈ ℝ`, yet refutes Lemma 1 on a `1`-layer, `1`-node GNN (`3 > 1`). -/
theorem lemma_1_counterexample_non_lipschitz_act :
    let p : ℝ := 2
    let σ : ℝ → ℝ := nonLipschitzBoundedAct
    let L_σ : ℝ := 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ΔS : Matrix (Fin 1) (Fin 1) ℝ := 0
    let θ : GNNParams 1 counterexWidthOne := ⟨fun _ ↦ 1, fun _ ↦ 0⟩
    let ΔW : (i : Fin 1) →
        Matrix (Fin (counterexWidthOne i.castSucc)) (Fin (counterexWidthOne i.succ)) ℝ :=
      fun _ ↦ 1
    let ΔB : (i : Fin 1) →
        Matrix (Fin (counterexWidthOne i.castSucc)) (Fin (counterexWidthOne i.succ)) ℝ :=
      fun _ ↦ 0
    let θ_hat : GNNParams 1 counterexWidthOne :=
      ⟨fun i ↦ θ.weights i + ΔW i, fun i ↦ θ.biases i + ΔB i⟩
    let X : Matrix (Fin 1) (Fin (counterexWidthOne 0)) ℝ := 1
    (∀ x, |σ x| ≤ L_σ * |x|) ∧ σ 0 = 0 ∧
      L_σ ^ 1 * elemNorm p X * gnnLayerDelta p S ΔS (θ.weights 0) (ΔW 0) (ΔB 0) <
        elemNorm p (gnnForward σ S θ X - gnnForward σ (S + ΔS) θ_hat X) := by
  intro p σ L_σ S ΔS θ ΔW ΔB θ_hat X
  refine ⟨fun x ↦ ?_, by simp [σ, nonLipschitzBoundedAct], ?_⟩
  · dsimp only [σ, nonLipschitzBoundedAct, L_σ]
    split_ifs <;> simp
  · have hX : elemNorm p X = 1 := by
      rw [elemNorm_def]
      simp [X, p]
    have hDelta : gnnLayerDelta p S ΔS (θ.weights 0) (ΔW 0) (ΔB 0) = 1 := by
      have hS : elemNorm p S = 1 := by rw [elemNorm_def]; simp [S, p]
      have hΔS : elemNorm p ΔS = 0 := elemNorm_zero (by norm_num : p ≠ 0)
      rw [gnnLayerDelta_def, hS, hΔS]
      ring
    have hdiff : elemNorm p (gnnForward σ S θ X - gnnForward σ (S + ΔS) θ_hat X) = 3 := by
      have h1 : gnnForward σ S θ X = Matrix.of fun _ _ ↦ (1 : ℝ) := by
        ext i j
        rw [gnnForward_def]
        change gnnHidden σ S θ X (0 : Fin 1).succ i j = _
        rw [gnnHidden_succ, Fin.castSucc_zero, gnnHidden_zero, gnnLayer_apply]
        fin_cases i; fin_cases j
        simp [S, θ, X, σ, nonLipschitzBoundedAct]
      have h2 : gnnForward σ (S + ΔS) θ_hat X = Matrix.of fun _ _ ↦ (-2 : ℝ) := by
        ext i j
        rw [gnnForward_def]
        change gnnHidden σ (S + ΔS) θ_hat X (0 : Fin 1).succ i j = _
        rw [gnnHidden_succ, Fin.castSucc_zero, gnnHidden_zero, gnnLayer_apply]
        fin_cases i; fin_cases j
        simp [S, ΔS, θ_hat, θ, ΔW, ΔB, X, σ, nonLipschitzBoundedAct]
        norm_num
      rw [h1, h2, elemNorm_def]
      have hsum : (∑ i : Fin 1, ∑ j : Fin (counterexWidthOne (Fin.last 1)),
          |((Matrix.of fun _ _ ↦ (1 : ℝ)) -
            (Matrix.of fun _ _ ↦ (-2 : ℝ)) :
              Matrix (Fin 1) (Fin (counterexWidthOne (Fin.last 1))) ℝ) i j| ^ p) =
          (3 : ℝ) ^ (2 : ℝ) := by
        simp [p]
        norm_num
      rw [hsum, ← Real.rpow_mul (by norm_num)]
      norm_num [p]
    rw [hX, hDelta, hdiff, one_pow, one_mul, one_mul]
    norm_num

/-- Continuous piecewise-linear gain coefficient bounded in magnitude by `1 / 2`, equal to
`-(1 / 2)` at `u = 1 / 20` and `1 / 2` at `u = 1 / 10`. -/
noncomputable def nonIncrementalGainCoeff (u : ℝ) : ℝ :=
  max (-(1 / 2 : ℝ)) (min (1 / 2 : ℝ) (20 * (u - 3 / 40)))

/-- Definitional equation for `nonIncrementalGainCoeff`. -/
theorem nonIncrementalGainCoeff_def (u : ℝ) :
    nonIncrementalGainCoeff u = max (-(1 / 2 : ℝ)) (min (1 / 2 : ℝ) (20 * (u - 3 / 40))) := rfl

private lemma abs_nonIncrementalGainCoeff_le (u : ℝ) :
    |nonIncrementalGainCoeff u| ≤ 1 / 2 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma hasLpGain_nonIncrementalPlant :
    let F_plant : (ℕ → MatLp 2 (Fin 1) (Fin 1)) → (ℕ → ℝ) → (ℕ → MatLp 2 (Fin 1) (Fin 1)) :=
      shiftDynamicsOp fun _ x u ↦ nonIncrementalGainCoeff u • x
    HasLpGain 2
      (fun uw : ℕ → ℝ × MatLp 2 (Fin 1) (Fin 1) ↦
        plantTrajectory F_plant (Prod.fst ∘ uw) (Prod.snd ∘ uw)) 2 := by
  intro F_plant
  have hF_sc : IsStrictlyCausalPlant F_plant := isStrictlyCausalPlant_shiftDynamicsOp _
  rw [hasLpGain_iff]
  refine ⟨isCausal_plantTrajectory hF_sc, by norm_num, fun uw huw ↦ ?_⟩
  let w : ℕ → MatLp 2 (Fin 1) (Fin 1) := Prod.snd ∘ uw
  let x : ℕ → MatLp 2 (Fin 1) (Fin 1) := plantTrajectory F_plant (Prod.fst ∘ uw) w
  obtain ⟨hw_mem, hw_norm⟩ := memℓp_and_lpNorm_le_of_pointwise (p := 2) (by norm_num) zero_le_one w
    huw fun t ↦ by
      rw [one_mul]
      exact (le_max_right _ _).trans_eq (Prod.norm_def (uw t)).symm
  rw [one_mul] at hw_norm
  have hbound : ∀ t : ℕ, ‖x t‖ ≤ ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) ^ (t - k) * ‖w k‖ := by
    intro t
    induction t with
    | zero =>
      have hx0 : x 0 = w 0 := by
        dsimp only [x]
        rw [plantTrajectory_eq hF_sc]
        dsimp only [F_plant]
        rw [shiftDynamicsOp_zero, zero_add]
      simp [hx0]
    | succ m ih =>
      have hxm : x (m + 1) = nonIncrementalGainCoeff (uw m).1 • x m + w (m + 1) := by
        dsimp only [x]
        rw [plantTrajectory_eq hF_sc]
        dsimp only [F_plant]
        rw [shiftDynamicsOp_succ]
        rfl
      have hstep : ‖x (m + 1)‖ ≤ (1 / 2 : ℝ) * ‖x m‖ + ‖w (m + 1)‖ := by
        rw [hxm]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_nonIncrementalGainCoeff_le _) (norm_nonneg _)
      have hsum_eq :
          (1 / 2 : ℝ) * (∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (m - k) * ‖w k‖) +
              ‖w (m + 1)‖ =
            ∑ k ∈ Finset.range (m + 1 + 1), (1 / 2 : ℝ) ^ (m + 1 - k) * ‖w k‖ := by
        symm
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [hsub, pow_succ']
        ring
      calc
        ‖x (m + 1)‖ ≤ (1 / 2 : ℝ) * ‖x m‖ + ‖w (m + 1)‖ := hstep
        _ ≤ (1 / 2 : ℝ) * (∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (m - k) * ‖w k‖) +
            ‖w (m + 1)‖ :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num)) le_rfl
        _ = ∑ k ∈ Finset.range (m + 1 + 1), (1 / 2 : ℝ) ^ (m + 1 - k) * ‖w k‖ := hsum_eq
  obtain ⟨hx_mem, hx_norm⟩ := lpNorm_causalGeomConv_le (p := 2) (by norm_num) (r := 1 / 2)
    (by norm_num) (by norm_num) hw_mem hbound
  have htwo : (1 : ℝ) / (1 - (1 / 2 : ℝ)) = 2 := by norm_num
  rw [htwo] at hx_norm
  exact ⟨hx_mem, hx_norm.trans (mul_le_mul_of_nonneg_left hw_norm (by norm_num))⟩

/-- **Counterexample 3 (plant with finite non-incremental `L_2`-gain only)**: under all standing
hypotheses of `arXiv:2512.18540v2` Section 1.3 and Theorem 2 (`p = 2`, `L = 1`, `N = 1`, `σ = id`
with `L_σ = 1` and `σ 0 = 0`, `LRU = id` with `HasLpGain 2 id 1` and `HasIncrementalLpGain 2 id 1`,
`D = D_hat = 1`, and a strictly causal plant `F_plant` with non-incremental `L_2`-gain `2`), the
stated Theorem 2 perturbation bound fails (`1 / 2 < 1 ≤ ‖x - x_hat‖_2`) because the plant lacks an
incremental `L_2`-gain bound of `2`. -/
theorem theorem_2_counterexample_non_incremental_plant :
    let p : ℝ := 2
    let σ : ℝ → ℝ := id
    let L_σ : ℝ := 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ΔS : Matrix (Fin 1) (Fin 1) ℝ := 0
    let θ : GNNParams 1 counterexWidthOne :=
      ⟨fun _ ↦ Matrix.of fun _ _ ↦ (1 / 20 : ℝ), fun _ ↦ 0⟩
    let ΔW : (i : Fin 1) →
        Matrix (Fin (counterexWidthOne i.castSucc)) (Fin (counterexWidthOne i.succ)) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ (1 / 20 : ℝ)
    let ΔB : (i : Fin 1) →
        Matrix (Fin (counterexWidthOne i.castSucc)) (Fin (counterexWidthOne i.succ)) ℝ :=
      fun _ ↦ 0
    let θ_hat : GNNParams 1 counterexWidthOne :=
      ⟨fun i ↦ θ.weights i + ΔW i, fun i ↦ θ.biases i + ΔB i⟩
    let F_plant : (ℕ → MatLp 2 (Fin 1) (Fin 1)) → (ℕ → ℝ) → (ℕ → MatLp 2 (Fin 1) (Fin 1)) :=
      shiftDynamicsOp fun _ x u ↦ nonIncrementalGainCoeff u • x
    let plantOp : (ℕ → ℝ × MatLp 2 (Fin 1) (Fin 1)) → (ℕ → MatLp 2 (Fin 1) (Fin 1)) :=
      fun uw ↦ plantTrajectory F_plant (Prod.fst ∘ uw) (Prod.snd ∘ uw)
    let lru : (ℕ → MatLp 2 (Fin 1) (Fin (counterexWidthOne (Fin.last 1)))) →
        (ℕ → MatLp 2 (Fin 1) (Fin (counterexWidthOne (Fin.last 1)))) := id
    let D : (ℕ → MatLp 2 (Fin 1) (Fin (counterexWidthOne 0))) → (ℕ → ℝ) :=
      fun _ _ ↦ (1 : ℝ)
    let w : ℕ → MatLp 2 (Fin 1) (Fin (counterexWidthOne 0)) :=
      fun t ↦ if t = 0 then matToLp 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0
    let u := polarControlNorm (lru ∘ gnnSeqOp (p := 2) σ S θ) D
    let u_hat := polarControlNorm (lru ∘ gnnSeqOp (p := 2) σ (S + ΔS) θ_hat) D
    let x := plantTrajectory F_plant (u w) w
    let x_hat := plantTrajectory F_plant (u_hat w) w
    (∀ a b, |σ a - σ b| ≤ L_σ * |a - b|) ∧ σ 0 = 0 ∧
      IsStrictlyCausalPlant F_plant ∧
      HasLpGain p plantOp 2 ∧
      HasLpGain p lru 1 ∧
      HasIncrementalLpGain p lru 1 ∧
      IsCausal D ∧
      (∀ w' t, ‖D w' t‖ ≤ 1) ∧
      Memℓp w (ENNReal.ofReal p) ∧
      2 * 1 * L_σ ^ 1 * lpNorm p w *
        (gnnPerturbSum p S ΔS (S + ΔS) θ θ_hat ΔW ΔB + 2 * gnnZetaProd p (S + ΔS) θ_hat) <
        lpNorm p (fun t ↦ x t - x_hat t) := by
  intro p σ L_σ S ΔS θ ΔW ΔB θ_hat F_plant plantOp lru D w u u_hat x x_hat
  have hF_sc : IsStrictlyCausalPlant F_plant := isStrictlyCausalPlant_shiftDynamicsOp _
  have hPlantGain : HasLpGain p plantOp 2 := hasLpGain_nonIncrementalPlant
  have hlru_causal : IsCausal lru := fun _ _ t h ↦ h t le_rfl
  have hlru_gain : HasLpGain p lru 1 :=
    (hasLpGain_iff p lru 1).mpr
      ⟨hlru_causal, zero_le_one, fun z hz ↦ ⟨hz, by rw [one_mul]; exact le_rfl⟩⟩
  have hlru_inc : HasIncrementalLpGain p lru 1 :=
    (hasIncrementalLpGain_iff p lru 1).mpr
      ⟨hlru_causal, zero_le_one, fun z₁ z₂ hz₁ hz₂ ↦ ⟨hz₁.sub hz₂, by rw [one_mul]; exact le_rfl⟩⟩
  have hD_causal : IsCausal D := fun _ _ _ _ ↦ rfl
  have hD_bd : ∀ w' t, ‖D w' t‖ ≤ 1 := fun _ _ ↦ by simp [D]
  have hmat1 : ‖matToLp 2 (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [norm_matToLp (by norm_num : (1 : ℝ) ≤ 2), elemNorm_def]
    simp
  have hw_norm_pt : ∀ t : ℕ, ‖w t‖ ^ (2 : ℝ) = if t = 0 then (1 : ℝ) else 0 := by
    intro t
    by_cases ht : t = 0
    · simp [w, ht, hmat1]
    · simp [w, ht]
  have hw_sum : Summable (fun t : ℕ ↦ ‖w t‖ ^ p) := by
    have hfin : ∀ t ∉ ({0} : Finset ℕ), ‖w t‖ ^ p = 0 := fun t ht ↦ by
      have ht0 : t ≠ 0 := by simpa using ht
      simp [p, hw_norm_pt, ht0]
    exact summable_of_ne_finset_zero hfin
  have hw_mem : Memℓp w (ENNReal.ofReal p) :=
    (memℓp_iff_summable_rpow (by norm_num : (0 : ℝ) < p) w).mpr hw_sum
  have hw_lpNorm : lpNorm p w = 1 := by
    rw [lpNorm_def]
    have htsum : (∑' t : ℕ, ‖w t‖ ^ p) = 1 := by
      rw [tsum_eq_single 0]
      · simp [p, hw_norm_pt]
      · intro t ht
        simp [p, hw_norm_pt, ht]
    rw [htsum]
    norm_num [p]
  have hS_norm : elemNorm p S = 1 := by
    rw [elemNorm_def]
    simp [S, p]
  have hΔS_norm : elemNorm p ΔS = 0 := elemNorm_zero (by norm_num : p ≠ 0)
  have hΔW_norm : elemNorm p (ΔW 0) = 1 / 20 := by
    rw [elemNorm_def]
    have hsum : (∑ i : Fin 1, ∑ j : Fin (counterexWidthOne (0 : Fin 1).succ),
        |ΔW 0 i j| ^ p) = (1 / 20 : ℝ) ^ (2 : ℝ) := by
      simp [ΔW, p]
    rw [hsum, ← Real.rpow_mul (by norm_num)]
    norm_num [p]
  have hΔB_norm : elemNorm p (ΔB 0) = 0 := elemNorm_zero (by norm_num : p ≠ 0)
  have hWhat_norm : elemNorm p (θ_hat.weights 0) = 1 / 10 := by
    rw [elemNorm_def]
    have hsum : (∑ i : Fin 1, ∑ j : Fin (counterexWidthOne (0 : Fin 1).succ),
        |θ_hat.weights 0 i j| ^ p) = (1 / 10 : ℝ) ^ (2 : ℝ) := by
      simp [θ_hat, θ, ΔW, p]
      norm_num
    rw [hsum, ← Real.rpow_mul (by norm_num)]
    norm_num [p]
  have hBhat_norm : elemNorm p (θ_hat.biases 0) = 0 := by
    have h0 : θ_hat.biases 0 = 0 := by simp [θ_hat, θ, ΔB]
    rw [h0]
    exact elemNorm_zero (by norm_num : p ≠ 0)
  have hShat_norm : elemNorm p (S + ΔS) = 1 := by
    simpa [ΔS] using hS_norm
  have hPerturb : gnnPerturbSum p S ΔS (S + ΔS) θ θ_hat ΔW ΔB = 1 / 20 := by
    rw [gnnPerturbSum_def]
    simp [gnnLayerDelta_def, hS_norm, hΔS_norm, hΔW_norm, hΔB_norm]
  have hZeta : gnnZetaProd p (S + ΔS) θ_hat = 1 / 10 := by
    rw [gnnZetaProd_def]
    simp [gnnLayerZeta_def, hShat_norm, hWhat_norm, hBhat_norm]
  have hrhs :
      2 * 1 * L_σ ^ 1 * lpNorm p w *
        (gnnPerturbSum p S ΔS (S + ΔS) θ θ_hat ΔW ΔB + 2 * gnnZetaProd p (S + ΔS) θ_hat) =
        1 / 2 := by
    rw [hw_lpNorm, hPerturb, hZeta]
    norm_num [L_σ]
  have hgnn0 : gnnForward σ S θ (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.of fun _ _ ↦ (1 / 20 : ℝ) := by
    ext i j
    rw [gnnForward_def]
    change gnnHidden σ S θ (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1).succ i j = _
    rw [gnnHidden_succ, Fin.castSucc_zero, gnnHidden_zero, gnnLayer_apply]
    fin_cases i; fin_cases j
    simp [S, θ, σ]
  have hgnnhat0 : gnnForward σ (S + ΔS) θ_hat (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.of fun _ _ ↦ (1 / 10 : ℝ) := by
    ext i j
    rw [gnnForward_def]
    change gnnHidden σ (S + ΔS) θ_hat (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1).succ i j = _
    rw [gnnHidden_succ, Fin.castSucc_zero, gnnHidden_zero, gnnLayer_apply]
    fin_cases i; fin_cases j
    simp [S, ΔS, θ_hat, θ, ΔW, ΔB, σ]
    norm_num
  have hu0 : u w 0 = 1 / 20 := by
    dsimp only [u, lru, D]
    rw [polarControlNorm_apply, Function.comp_apply, id_eq, gnnSeqOp_apply]
    have hw0 : lpToMat 2 (w 0) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [w]
    rw [hw0, hgnn0, norm_matToLp (by norm_num : (1 : ℝ) ≤ 2), elemNorm_def]
    have hsum : (∑ i : Fin 1, ∑ j : Fin (counterexWidthOne (Fin.last 1)),
        |(Matrix.of fun _ _ ↦ (1 / 20 : ℝ) :
          Matrix (Fin 1) (Fin (counterexWidthOne (Fin.last 1))) ℝ) i j| ^ (2 : ℝ)) =
        (1 / 20 : ℝ) ^ (2 : ℝ) := by
      simp
    rw [hsum, ← Real.rpow_mul (by norm_num)]
    norm_num
  have huhat0 : u_hat w 0 = 1 / 10 := by
    dsimp only [u_hat, lru, D]
    rw [polarControlNorm_apply, Function.comp_apply, id_eq, gnnSeqOp_apply]
    have hw0 : lpToMat 2 (w 0) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [w]
    rw [hw0, hgnnhat0, norm_matToLp (by norm_num : (1 : ℝ) ≤ 2), elemNorm_def]
    have hsum : (∑ i : Fin 1, ∑ j : Fin (counterexWidthOne (Fin.last 1)),
        |(Matrix.of fun _ _ ↦ (1 / 10 : ℝ) :
          Matrix (Fin 1) (Fin (counterexWidthOne (Fin.last 1))) ℝ) i j| ^ (2 : ℝ)) =
        (1 / 10 : ℝ) ^ (2 : ℝ) := by
      simp
    rw [hsum, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hx0 : x 0 = matToLp 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [x]
    rw [plantTrajectory_eq hF_sc]
    dsimp only [F_plant]
    rw [shiftDynamicsOp_zero, zero_add]
    simp [w]
  have hxhat0 : x_hat 0 = matToLp 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [x_hat]
    rw [plantTrajectory_eq hF_sc]
    dsimp only [F_plant]
    rw [shiftDynamicsOp_zero, zero_add]
    simp [w]
  have hx1 : x 1 = (-(1 / 2 : ℝ)) • matToLp 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [x]
    rw [plantTrajectory_eq hF_sc]
    dsimp only [F_plant]
    rw [shiftDynamicsOp_succ]
    change nonIncrementalGainCoeff (u w 0) • x 0 + w 1 = _
    rw [hu0, hx0]
    have hcoeff : nonIncrementalGainCoeff (1 / 20) = -(1 / 2) := by
      norm_num [nonIncrementalGainCoeff]
    rw [hcoeff]
    simp [w]
  have hxhat1 : x_hat 1 = (1 / 2 : ℝ) • matToLp 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [x_hat]
    rw [plantTrajectory_eq hF_sc]
    dsimp only [F_plant]
    rw [shiftDynamicsOp_succ]
    change nonIncrementalGainCoeff (u_hat w 0) • x_hat 0 + w 1 = _
    rw [huhat0, hxhat0]
    have hcoeff : nonIncrementalGainCoeff (1 / 10) = 1 / 2 := by
      norm_num [nonIncrementalGainCoeff]
    rw [hcoeff]
    simp [w]
  have hdiff1 : ‖x 1 - x_hat 1‖ = 1 := by
    rw [hx1, hxhat1, ← sub_smul]
    have hsub : (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) = -1 := by norm_num
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul, hmat1]
  have hu_mem : Memℓp (u w) (ENNReal.ofReal p) := by
    have hΦ : HasLpGain p (gnnSeqOp (p := 2) σ S θ) (L_σ ^ 1 * gnnRhoProd p S θ) :=
      hasLpGain_gnnSeqOp σ S θ (by norm_num : (2 : ℝ) ≤ 2) zero_le_one rfl
        (fun a b ↦ by simp [σ, L_σ])
    have hu_gain := hasLpGain_polarControlNorm (by norm_num : (1 : ℝ) ≤ p)
      (hlru_gain.comp hΦ) hD_causal hD_bd
    exact ((hasLpGain_iff p u _).mp hu_gain).2.2 w hw_mem |>.1
  have huhat_mem : Memℓp (u_hat w) (ENNReal.ofReal p) := by
    have hΦhat : HasLpGain p (gnnSeqOp (p := 2) σ (S + ΔS) θ_hat)
        (L_σ ^ 1 * gnnRhoProd p (S + ΔS) θ_hat) :=
      hasLpGain_gnnSeqOp σ (S + ΔS) θ_hat (by norm_num : (2 : ℝ) ≤ 2) zero_le_one rfl
        (fun a b ↦ by simp [σ, L_σ])
    have huhat_gain := hasLpGain_polarControlNorm (by norm_num : (1 : ℝ) ≤ p)
      (hlru_gain.comp hΦhat) hD_causal hD_bd
    exact ((hasLpGain_iff p u_hat _).mp huhat_gain).2.2 w hw_mem |>.1
  have hx_mem : Memℓp x (ENNReal.ofReal p) :=
    ((hasLpGain_iff p plantOp 2).mp hPlantGain).2.2 (fun s ↦ (u w s, w s))
      (memℓp_prod hu_mem hw_mem) |>.1
  have hxhat_mem : Memℓp x_hat (ENNReal.ofReal p) :=
    ((hasLpGain_iff p plantOp 2).mp hPlantGain).2.2 (fun s ↦ (u_hat w s, w s))
      (memℓp_prod huhat_mem hw_mem) |>.1
  have hdiff_sum : Summable (fun t : ℕ ↦ ‖x t - x_hat t‖ ^ p) :=
    (memℓp_iff_summable_rpow (by norm_num : (0 : ℝ) < p) _).mp (hx_mem.sub hxhat_mem)
  have hlp_ge_one : 1 ≤ lpNorm p (fun t ↦ x t - x_hat t) := by
    rw [lpNorm_def]
    have h1_le_tsum : (1 : ℝ) ≤ ∑' t : ℕ, ‖x t - x_hat t‖ ^ p := by
      have hle := hdiff_sum.le_tsum 1 fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      simpa [hdiff1, p] using hle
    have hrpow := Real.rpow_le_rpow zero_le_one h1_le_tsum (by norm_num : (0 : ℝ) ≤ 1 / p)
    simpa [p] using hrpow
  refine ⟨fun a b ↦ by simp [σ, L_σ], rfl, hF_sc, hPlantGain, hlru_gain, hlru_inc,
    hD_causal, hD_bd, hw_mem, ?_⟩
  rw [hrhs]
  linarith

/-- **Counterexample 4 (missing dimension exponent in PPO scalar Jacobian)**: in
`arXiv:2512.18540v2` Section 3.3 eqs. (24)–(25), scalar scaling by `mag > 0` on `ℝ^m` is written
with Jacobian factor `mag⁻¹` (`-log mag` in log-space) rather than `mag ^ (-m)` (`-m * log mag`).
At `m = 2`, `mag = 2`, `g = id`, `p_D = 1`, `z = 0`, the exact determinant `1 / 4` is strictly
smaller than `1 / 2`, and the exact log-density `-2 * log 2` is strictly smaller than `-log 2`. -/
theorem ppo_scalar_jacobian_dim_two_counterexample :
    let m : ℕ := 2
    let mag : ℝ := 2
    let DgInv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.id ℝ (Fin m → ℝ)
    let pD : (Fin m → ℝ) → ℝ := fun _ ↦ 1
    let z : Fin m → ℝ := 0
    0 < mag ∧ 0 < pD z ∧ DgInv.det ≠ 0 ∧
      |(mag⁻¹ • DgInv).det| < mag⁻¹ * |DgInv.det| ∧
      Real.log (pD z * |(mag⁻¹ • DgInv).det|) <
        Real.log (pD z) - Real.log mag + Real.log |DgInv.det| := by
  intro m mag DgInv pD z
  have hmag : (0 : ℝ) < mag := by norm_num [mag]
  have hpD : (0 : ℝ) < pD z := by norm_num [pD]
  have hdet_eq : DgInv.det = 1 := by
    change LinearMap.det (LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = 1
    exact LinearMap.det_id
  have hdet_ne : DgInv.det ≠ 0 := by rw [hdet_eq]; norm_num
  have hjac : |(mag⁻¹ • DgInv).det| = 1 / 4 := by
    rw [abs_det_fderiv_comp_ppoNormalizedDirection hmag DgInv, hdet_eq]
    norm_num [m, mag]
  have hlog : Real.log (pD z * |(mag⁻¹ • DgInv).det|) =
      Real.log (pD z) - (m : ℝ) * Real.log mag + Real.log |DgInv.det| :=
    ppoLogProb_eq (gInv := id) hpD hmag hdet_ne
  have hlog2_pos : 0 < Real.log mag := Real.log_pos (by norm_num [mag])
  refine ⟨hmag, hpD, hdet_ne, ?_, ?_⟩
  · rw [hjac, hdet_eq]
    norm_num [mag]
  · rw [hlog]
    norm_num [m]
    linarith

end SourceErrataCounterexamples

end Papers.arxiv_2512_18540
