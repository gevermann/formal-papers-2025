module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kusch, Steffen Schotthöfer, Alexandra
   Walter, "An Augmented Backward-Corrected Projector Splitting Integrator for Dynamical
   Low-Rank Training", arXiv:2502.03006, https://arxiv.org/abs/2502.03006, DOI:
   https://doi.org/10.1137/25m1730673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03006.ABCPSIRobustnessAndDescent
public import PaperLib.Optimization.FirstOrder.TelescopicStationarity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Convergence of the Augmented Backward-Corrected PSI (`arXiv:2502.03006`)

This module formalizes Section 5.7 (Theorem 5.7) of Jonas Kusch,
Steffen Schotthöfer, and Alexandra Walter, *"An Augmented Backward-Corrected Projector Splitting
Integrator for Dynamical Low-Rank Training"* (`arXiv:2502.03006`,
`Augmented_backward_corr_PSI.tex`):

* **Bounded-gradient Lipschitz loss bound** (`abs_loss_sub_le_norm_mul_of_norm_grad_le`,
  `loss_sub_le_norm_mul_of_norm_grad_le`): proves `|ℓ Z₁ - ℓ Z₂| ≤ B * ‖Z₁ - Z₂‖` under
  `TauCeti.HasLipschitzGrad c_l ℓ g` and `∀ W, ‖g W‖ ≤ B`, repairing the Lipschitz-constant slip
  `c_l` for `B` in the truncation difference bound.
* **Deterministic convergence** (`liminf_norm_lowRankTangentProj_grad_sq_eq_zero_det`): under
  `TauCeti.HasLipschitzGrad`, uniform gradient bound `B`, `0 ≤ ℓ`, a Robbins–Monro step-size
  schedule `h`, and uniformly bounded cumulative Frobenius truncation errors, the Riemannian
  projected gradient norm squared satisfies `Filter.liminf (fun t ↦ ‖P(Y_t) g(Y_t)‖ ^ 2) atTop = 0`.
* **Fixed-loss stochastic truncation convergence**
  (`liminf_integral_norm_lowRankTangentProj_grad_sq_eq_zero`): expected stationarity
  `Filter.liminf (fun t ↦ ∫ ω, ‖P(Y_t(ω)) g(Y_t(ω))‖ ^ 2 ∂μ) atTop = 0` under summable expected
  truncation defects on a probability space.
* **Vanishing-error stochastic gradient and empirical full-dataset convergence**
  (`liminf_integral_norm_lowRankTangentProj_stochasticGrad_sq_eq_zero`,
  `liminf_integral_norm_lowRankTangentProj_fullDatasetGrad_sq_eq_zero`): extends expected Riemannian
  stationarity to step-dependent stochastic gradients `g_stoch` (and specifically empirical
  mini-batch gradients `miniBatchGrad` relative to `fullDatasetGrad`) whose expected gradient error
  is `h`-weighted summable, repairing the paper's constant-batch i.i.d. stochastic variance gap.
* **Joint intended-domain non-vacuity witness** (`exists_intended_domain_convergence_witness`):
  explicit `2 × 2` rank-1 cosine loss and `polyStepSize (1 / 2) 1 1` trajectory remaining strictly
  rank-1 and non-stationary at every finite step with zero truncation error and `liminf = 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_03006

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Bounded-Gradient Smoothness Estimate & Auxiliary Helpers -/

/-- Under `TauCeti.HasLipschitzGrad c_l ℓ g` and a uniform gradient bound `∀ W, ‖g W‖ ≤ B`,
the loss `ℓ` is globally `B`-Lipschitz: `|ℓ Z₁ - ℓ Z₂| ≤ B * ‖Z₁ - Z₂‖`. -/
theorem abs_loss_sub_le_norm_mul_of_norm_grad_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c_l B : ℝ} {ℓ : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (hB : ∀ W, ‖g W‖ ≤ B) (Z₁ Z₂ : E) :
    |ℓ Z₁ - ℓ Z₂| ≤ B * ‖Z₁ - Z₂‖ := by
  let Z : ℝ → E := fun t ↦ Z₂ + t • (Z₁ - Z₂)
  have hZ : ∀ t : ℝ, HasDerivAt Z (Z₁ - Z₂) t := fun t ↦ by
    simpa only [Z, id_eq, one_smul] using ((hasDerivAt_id t).smul_const (Z₁ - Z₂)).const_add Z₂
  have hℓ : ∀ t : ℝ, HasDerivAt (fun s ↦ ℓ (Z s)) ⟪g (Z t), Z₁ - Z₂⟫ t := fun t ↦
    (hsmooth.hasFDerivAt (Z t)).comp_hasDerivAt t (hZ t)
  have hZ_cont : Continuous Z := continuous_const.add (continuous_id.smul continuous_const)
  have hcont : Continuous fun t ↦ ⟪g (Z t), Z₁ - Z₂⟫ :=
    (hsmooth.continuous_grad.comp hZ_cont).inner continuous_const
  have hftc : ℓ Z₁ - ℓ Z₂ = ∫ t in (0 : ℝ)..1, ⟪g (Z t), Z₁ - Z₂⟫ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hℓ t)
      (hcont.intervalIntegrable 0 1)
    simpa [Z] using h.symm
  rw [← Real.norm_eq_abs, hftc]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := B * ‖Z₁ - Z₂‖) fun t _ ↦ by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hB (Z t)) (norm_nonneg _))
  simpa using hbound

/-- One-sided bounded-gradient Lipschitz estimate `ℓ Z₁ - ℓ Z₂ ≤ B * ‖Z₁ - Z₂‖`. -/
theorem loss_sub_le_norm_mul_of_norm_grad_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c_l B : ℝ} {ℓ : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (hB : ∀ W, ‖g W‖ ≤ B) (Z₁ Z₂ : E) :
    ℓ Z₁ - ℓ Z₂ ≤ B * ‖Z₁ - Z₂‖ :=
  (le_abs_self _).trans (abs_loss_sub_le_norm_mul_of_norm_grad_le hsmooth hB Z₁ Z₂)

private theorem liminf_comp_add_eq {α : Type*} [ConditionallyCompleteLattice α]
    (u : ℕ → α) (N₀ : ℕ) :
    Filter.liminf (fun k ↦ u (k + N₀)) Filter.atTop = Filter.liminf u Filter.atTop := by
  rw [Filter.liminf_eq, Filter.liminf_eq]
  congr 1; ext a
  simp only [Set.mem_ofPred_eq, Filter.eventually_atTop]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨N + N₀, fun k hk ↦ ?_⟩,
    fun ⟨N, hN⟩ ↦ ⟨N, fun k hk ↦ hN (k + N₀) (by omega)⟩⟩
  simpa only [Nat.sub_add_cancel (show N₀ ≤ k by omega)] using hN (k - N₀) (by omega)

private theorem norm_lowRankTangentProj_le {m n : ℕ} (L H : Matrix (Fin m) (Fin n) ℝ) :
    ‖L.lowRankTangentProj H‖ ≤ ‖H‖ := by
  rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, ← Matrix.matrixFrobNorm_eq_frobenius_norm]
  exact Matrix.matrixFrobNorm_lowRankTangentProj_le L H

private theorem norm_lowRankTangentProj_sub_basisProj_aug_le {m n r r_hat : ℕ}
    (g_used g_true : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {h : ℝ} (hh : h ≠ 0) (K : Matrix (Fin m) (Fin r) ℝ)
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsOrthonormalCols)
    {U_hat : Matrix (Fin m) (Fin r_hat) ℝ}
    (haug : IsOrthoAugmentation K (abcEulerKStep g_used h K V) U_hat) :
    ‖(K * Vᵀ).lowRankTangentProj (g_true (K * Vᵀ)) -
        (K * Vᵀ).lowRankTangentProj (basisProj U_hat * g_true (K * Vᵀ))‖ ≤
      ‖g_used (K * Vᵀ) - g_true (K * Vᵀ)‖ := by
  set Y := K * Vᵀ
  have hzero : Y.lowRankTangentProj ((1 - basisProj U_hat) * g_used Y) = 0 := by
    have hsub : (1 - basisProj U_hat) * g_used Y = g_used Y - basisProj U_hat * g_used Y := by
      rw [Matrix.sub_mul, Matrix.one_mul]
    rw [hsub, Matrix.lowRankTangentProj_sub,
      lowRankTangentProj_basisProj_aug_eq g_used hh K hV haug, sub_self]
  have hid : Y.lowRankTangentProj (g_true Y) -
      Y.lowRankTangentProj (basisProj U_hat * g_true Y) =
      Y.lowRankTangentProj ((1 - basisProj U_hat) * (g_true Y - g_used Y)) := by
    rw [Matrix.mul_sub, Matrix.lowRankTangentProj_sub, hzero, sub_zero,
      ← Matrix.lowRankTangentProj_sub, Matrix.sub_mul, Matrix.one_mul]
  rw [hid]
  refine (norm_lowRankTangentProj_le Y _).trans ?_
  refine (norm_one_sub_basisProj_mul_le (isOrthoAugmentation_iff.mp haug).1 _).trans ?_
  rw [norm_sub_rev]

private theorem sq_le_sq_add_two_mul_of_le_add {a b e B : ℝ}
    (ha0 : 0 ≤ a) (haB : a ≤ B) (hb0 : 0 ≤ b)
    (he0 : 0 ≤ e) (hle : a ≤ b + e) :
    a ^ 2 ≤ b ^ 2 + 2 * B * e := by
  by_cases hab : a ≤ b
  · have hB0 : 0 ≤ B := ha0.trans haB
    linarith [pow_le_pow_left₀ ha0 hab 2, mul_nonneg (mul_nonneg zero_le_two hB0) he0]
  · have hba : 0 ≤ a - b := by linarith
    have hsum : a + b ≤ 2 * B := by linarith [haB]
    have hmul : (a - b) * (a + b) ≤ e * (2 * B) :=
      mul_le_mul (by linarith) hsum (by linarith) he0
    linarith [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]

private theorem sum_shift_range_le_of_sum_range_le {u : ℕ → ℝ} {D : ℝ}
    (hu : ∀ t, 0 ≤ u t) (hsum : ∀ T, ∑ t ∈ Finset.range T, u t ≤ D) (N₀ K : ℕ) :
    ∑ k ∈ Finset.range K, u (k + N₀) ≤ D := by
  calc ∑ k ∈ Finset.range K, u (k + N₀)
      = ∑ t ∈ Finset.Ico N₀ (N₀ + K), u t := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
    _ ≤ ∑ t ∈ Finset.Ico 0 (N₀ + K), u t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le N₀))
            fun t _ _ ↦ hu t
    _ = ∑ t ∈ Finset.range (N₀ + K), u t := by rw [Nat.Ico_zero_eq_range]
    _ ≤ D := hsum (N₀ + K)

private theorem frobenius_inner_smul_right_mat {m n : ℕ} (c : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) : ⟪A, c • B⟫ = c * ⟪A, B⟫ := by
  rw [frobenius_inner_eq_trace, frobenius_inner_eq_trace, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]

private theorem norm_smul_mat {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖c • A‖ = |c| * ‖A‖ := by
  rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, ← Matrix.matrixFrobNorm_eq_frobenius_norm,
    Matrix.matrixFrobNorm_smul, Real.norm_eq_abs]

private theorem one_step_perturbed_descent {m n : ℕ} {c_l B B_g : ℝ}
    {ℒ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {fullGrad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℒ fullGrad)
    (hB : ∀ W, ‖fullGrad W‖ ≤ B)
    (g_used : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hBg : ∀ W, ‖g_used W‖ ≤ B_g)
    {h : ℝ} (hh0 : 0 ≤ h) (hhc : c_l * h ≤ 2) (τ : ℝ) (st : ABCPSIState m n) :
    let step := abcPSIStep g_used h τ st
    let Y := st.eval
    let e := ‖g_used Y - fullGrad Y‖
    ℒ step.2.eval - ℒ Y ≤
      -h * (1 - c_l * h / 2) * ‖Y.lowRankTangentProj (fullGrad Y)‖ ^ 2 +
        (3 * B * h * e + B * ‖step.1 - step.2.eval‖) + ((c_l / 2) * B_g ^ 2) * h ^ 2 := by
  dsimp only
  set step := abcPSIStep g_used h τ st
  set Y := st.eval
  set e := ‖g_used Y - fullGrad Y‖
  have hB0 : 0 ≤ B := (norm_nonneg (fullGrad 0)).trans (hB 0)
  have htrunc : ℒ step.2.eval - ℒ step.1 ≤ B * ‖step.1 - step.2.eval‖ := by
    rw [norm_sub_rev]
    exact loss_sub_le_norm_mul_of_norm_grad_le hsmooth hB step.2.eval step.1
  set U_hat := canonicalOrthoAug st.K (abcEulerKStep g_used h st.K st.V)
  have haug : IsOrthoAugmentation st.K (abcEulerKStep g_used h st.K st.V) U_hat :=
    isOrthoAugmentation_canonicalOrthoAug st.K (abcEulerKStep g_used h st.K st.V)
  have hU_hat : U_hat.IsOrthonormalCols := (isOrthoAugmentation_iff.mp haug).1
  have hpre_sub : step.1 - Y = -(h • (basisProj U_hat * g_used Y)) := by
    dsimp only [step, Y, U_hat]
    rw [abcPSIStep_preTrunc_eq g_used h τ st]
    abel
  have hquad := loss_le_add_inner_add_half_mul_norm_sq hsmooth step.1 Y
  rw [hpre_sub, inner_neg_right, frobenius_inner_smul_right_mat, norm_neg, norm_smul_mat,
    mul_pow, sq_abs] at hquad
  have hquad_norm : ‖basisProj U_hat * g_used Y‖ ^ 2 ≤ B_g ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_basisProj_mul_le hU_hat _).trans (hBg Y)) 2
  have hquad_term : (c_l / 2) * (h ^ 2 * ‖basisProj U_hat * g_used Y‖ ^ 2) ≤
      ((c_l / 2) * B_g ^ 2) * h ^ 2 := by
    have hc2 : 0 ≤ c_l / 2 := div_nonneg hsmooth.nonneg zero_le_two
    calc (c_l / 2) * (h ^ 2 * ‖basisProj U_hat * g_used Y‖ ^ 2)
        = (c_l / 2) * ‖basisProj U_hat * g_used Y‖ ^ 2 * h ^ 2 := by ring
      _ ≤ (c_l / 2) * B_g ^ 2 * h ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad_norm hc2) (sq_nonneg h)
  have hsplit_g : basisProj U_hat * g_used Y =
      basisProj U_hat * fullGrad Y + basisProj U_hat * (g_used Y - fullGrad Y) := by
    rw [← Matrix.mul_add, add_sub_cancel]
  have hinner_split : ⟪fullGrad Y, basisProj U_hat * g_used Y⟫ =
      ‖basisProj U_hat * fullGrad Y‖ ^ 2 +
        ⟪fullGrad Y, basisProj U_hat * (g_used Y - fullGrad Y)⟫ := by
    rw [hsplit_g, inner_add_right, frobenius_inner_basisProj_eq_norm_sq hU_hat (fullGrad Y)]
  have herr_cs : -⟪fullGrad Y, basisProj U_hat * (g_used Y - fullGrad Y)⟫ ≤ B * e := by
    calc -⟪fullGrad Y, basisProj U_hat * (g_used Y - fullGrad Y)⟫
        ≤ |⟪fullGrad Y, basisProj U_hat * (g_used Y - fullGrad Y)⟫| := neg_le_abs _
      _ ≤ ‖fullGrad Y‖ * ‖basisProj U_hat * (g_used Y - fullGrad Y)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ B * e := mul_le_mul (hB Y) (norm_basisProj_mul_le hU_hat _) (norm_nonneg _) hB0
  have hpre_bound : ℒ step.1 - ℒ Y ≤
      -h * ‖basisProj U_hat * fullGrad Y‖ ^ 2 + B * h * e + ((c_l / 2) * B_g ^ 2) * h ^ 2 := by
    have hlin : -(h * ⟪fullGrad Y, basisProj U_hat * g_used Y⟫) ≤
        -h * ‖basisProj U_hat * fullGrad Y‖ ^ 2 + B * h * e := by
      rw [hinner_split]
      have hmul := mul_le_mul_of_nonneg_left herr_cs hh0
      linarith
    linarith
  have hcoef_nonneg : 0 ≤ 1 - c_l * h / 2 := by linarith
  have hcoef_le_one : 1 - c_l * h / 2 ≤ 1 := by
    linarith [mul_nonneg hsmooth.nonneg hh0]
  have htan_step : -h * ‖basisProj U_hat * fullGrad Y‖ ^ 2 ≤
      -h * (1 - c_l * h / 2) * ‖Y.lowRankTangentProj (fullGrad Y)‖ ^ 2 + 2 * B * h * e := by
    by_cases hh : h = 0
    · simp only [hh, neg_zero, zero_mul, mul_zero, zero_add, le_rfl]
    · have hproj_diff : ‖Y.lowRankTangentProj (fullGrad Y) -
          Y.lowRankTangentProj (basisProj U_hat * fullGrad Y)‖ ≤ e := by
        dsimp only [Y, e, U_hat]
        rw [ABCPSIState.eval_def]
        exact norm_lowRankTangentProj_sub_basisProj_aug_le g_used fullGrad hh st.K st.hV haug
      have ha_le : ‖Y.lowRankTangentProj (fullGrad Y)‖ ≤
          ‖basisProj U_hat * fullGrad Y‖ + e := by
        have htri : ‖Y.lowRankTangentProj (fullGrad Y)‖ ≤
            ‖Y.lowRankTangentProj (basisProj U_hat * fullGrad Y)‖ +
              ‖Y.lowRankTangentProj (fullGrad Y) -
                Y.lowRankTangentProj (basisProj U_hat * fullGrad Y)‖ := by
          calc ‖Y.lowRankTangentProj (fullGrad Y)‖
              = ‖Y.lowRankTangentProj (basisProj U_hat * fullGrad Y) +
                  (Y.lowRankTangentProj (fullGrad Y) -
                    Y.lowRankTangentProj (basisProj U_hat * fullGrad Y))‖ := by
                rw [add_sub_cancel]
            _ ≤ _ := norm_add_le _ _
        have hcontr : ‖Y.lowRankTangentProj (basisProj U_hat * fullGrad Y)‖ ≤
            ‖basisProj U_hat * fullGrad Y‖ := norm_lowRankTangentProj_le Y _
        linarith
      have hsq : ‖Y.lowRankTangentProj (fullGrad Y)‖ ^ 2 ≤
          ‖basisProj U_hat * fullGrad Y‖ ^ 2 + 2 * B * e :=
        sq_le_sq_add_two_mul_of_le_add (norm_nonneg _)
          ((norm_lowRankTangentProj_le Y _).trans (hB Y))
          (norm_nonneg _) (norm_nonneg _) ha_le
      have hw : 0 ≤ h * (1 - c_l * h / 2) := mul_nonneg hh0 hcoef_nonneg
      have h1 : h * (1 - c_l * h / 2) * ‖Y.lowRankTangentProj (fullGrad Y)‖ ^ 2 ≤
          h * (1 - c_l * h / 2) * ‖basisProj U_hat * fullGrad Y‖ ^ 2 +
            h * (1 - c_l * h / 2) * (2 * B * e) := by
        calc h * (1 - c_l * h / 2) * ‖Y.lowRankTangentProj (fullGrad Y)‖ ^ 2
            ≤ h * (1 - c_l * h / 2) * (‖basisProj U_hat * fullGrad Y‖ ^ 2 + 2 * B * e) :=
              mul_le_mul_of_nonneg_left hsq hw
          _ = _ := by ring
      have h2 : h * (1 - c_l * h / 2) * ‖basisProj U_hat * fullGrad Y‖ ^ 2 ≤
          h * ‖basisProj U_hat * fullGrad Y‖ ^ 2 := by
        have hle1 : h * (1 - c_l * h / 2) ≤ h := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hcoef_le_one hh0
        exact mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
      have h3 : h * (1 - c_l * h / 2) * (2 * B * e) ≤ 2 * B * h * e := by
        have hle1 : h * (1 - c_l * h / 2) ≤ h := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hcoef_le_one hh0
        have h2Be : 0 ≤ 2 * B * e := mul_nonneg (mul_nonneg zero_le_two hB0) (norm_nonneg _)
        calc h * (1 - c_l * h / 2) * (2 * B * e)
            ≤ h * (2 * B * e) := mul_le_mul_of_nonneg_right hle1 h2Be
          _ = 2 * B * h * e := by ring
      linarith
  linarith

/-! ### 2. Convergence Theorems (Deterministic, Fixed-Loss, Stochastic Gradient & Empirical) -/

/-- **Deterministic convergence of discrete Algorithm 1**: under `TauCeti.HasLipschitzGrad`,
a uniform gradient bound `∀ W, ‖g W‖ ≤ B`, nonnegative loss `0 ≤ ℓ`, a Robbins–Monro step-size
schedule `h`, and uniformly bounded cumulative Frobenius truncation errors, the Riemannian
projected gradient residual satisfies `Filter.liminf (fun t ↦ ‖P(Y_t) g(Y_t)‖ ^ 2) atTop = 0`. -/
theorem liminf_norm_lowRankTangentProj_grad_sq_eq_zero_det {m n : ℕ} {c_l B : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (hB : ∀ W, ‖g W‖ ≤ B)
    (hnonneg : ∀ W, 0 ≤ ℓ W) {h : ℕ → ℝ}
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize h) (τ : ℕ → ℝ) (st₀ : ABCPSIState m n)
    (htrunc : ∃ D : ℝ, ∀ T : ℕ, ∑ t ∈ Finset.range T,
      ‖(abcPSIStep g (h t) (τ t) (abcPSIIter (fun _ ↦ g) h τ st₀ t)).1 -
        (abcPSIIter (fun _ ↦ g) h τ st₀ (t + 1)).eval‖ ≤ D) :
    Filter.liminf (fun t ↦
      ‖(abcPSIIter (fun _ ↦ g) h τ st₀ t).eval.lowRankTangentProj
        (g (abcPSIIter (fun _ ↦ g) h τ st₀ t).eval)‖ ^ 2) Filter.atTop = 0 := by
  set st := abcPSIIter (fun _ ↦ g) h τ st₀
  rcases htrunc with ⟨D, hD⟩
  have htend : Tendsto (fun t ↦ c_l * h t) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.tendsto_zero.const_mul c_l
  rcases Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_two)) with ⟨N₀, hN₀⟩
  have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
  let u : ℕ → ℝ := fun t ↦ ‖(st t).eval.lowRankTangentProj (g (st t).eval)‖ ^ 2
  have hu_bdd : BddAbove (Set.range (fun k ↦ u (k + N₀))) := by
    refine ⟨B ^ 2, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_lowRankTangentProj_le _ _).trans (hB (st (k + N₀)).eval)) 2
  have hc₂ : 0 ≤ (c_l / 2) * B ^ 2 :=
    mul_nonneg (div_nonneg hsmooth.nonneg zero_le_two) (sq_nonneg B)
  have hdesc : ∀ k : ℕ, ℓ (st (k + 1 + N₀)).eval - ℓ (st (k + N₀)).eval ≤
      -h (k + N₀) * (1 - c_l * h (k + N₀) / 2) * u (k + N₀) +
        B * ‖(abcPSIStep g (h (k + N₀)) (τ (k + N₀)) (st (k + N₀))).1 -
          (st (k + N₀ + 1)).eval‖ +
        ((c_l / 2) * B ^ 2) * h (k + N₀) ^ 2 := fun k ↦ by
    have h1 := one_step_perturbed_descent hsmooth hB g hB (ha.nonneg (k + N₀))
      (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).le (τ (k + N₀)) (st (k + N₀))
    dsimp only at h1
    rw [sub_self, norm_zero, mul_zero, zero_add] at h1
    have hsucc : (abcPSIStep g (h (k + N₀)) (τ (k + N₀)) (st (k + N₀))).2 =
        st (k + N₀ + 1) := by
      simp only [st, abcPSIIter_succ]
    dsimp only [u]
    rw [Nat.add_right_comm k 1 N₀, ← hsucc]
    exact h1
  have hδ₁ : ∀ K : ℕ, ∑ k ∈ Finset.range K,
      B * ‖(abcPSIStep g (h (k + N₀)) (τ (k + N₀)) (st (k + N₀))).1 -
        (st (k + N₀ + 1)).eval‖ ≤ B * D := fun K ↦ by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_shift_range_le_of_sum_range_le (fun _ ↦ norm_nonneg _) hD N₀ K) hB0
  have hlim_shift : Filter.liminf (fun k ↦ u (k + N₀)) Filter.atTop = 0 :=
    Optimization.liminf_eq_zero_of_perturbed_descent (f := fun k ↦ ℓ (st (k + N₀)).eval)
      (ha.shift N₀) hc₂ (fun k ↦ hnonneg _) (fun k ↦ sq_nonneg _) hu_bdd hdesc hδ₁
  simpa only [liminf_comp_add_eq] using hlim_shift

/-- **Expected convergence under step-dependent vanishing-error stochastic gradients**: on a
probability space `(Ω, μ)`, if the true objective `(ℒ, fullGrad)` satisfies
`TauCeti.HasLipschitzGrad`, `0 ≤ ℒ`, `∀ W, ‖fullGrad W‖ ≤ B`, the stochastic gradient satisfies
`∀ ω t W, ‖g_stoch ω t W‖ ≤ B_g`, `h` is Robbins–Monro, and both the `h`-weighted expected
gradient error `h t * ∫ ω, ‖g_stoch ω t (Y_t(ω)) - fullGrad (Y_t(ω))‖ ∂μ` and expected truncation
errors have uniformly bounded partial sums, then
`Filter.liminf (fun t ↦ ∫ ω, ‖P(Y_t(ω)) fullGrad(Y_t(ω))‖ ^ 2 ∂μ) atTop = 0`. -/
theorem liminf_integral_norm_lowRankTangentProj_stochasticGrad_sq_eq_zero {m n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c_l B B_g : ℝ} {ℒ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {fullGrad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℒ fullGrad) (hB : ∀ W, ‖fullGrad W‖ ≤ B)
    (hnonneg : ∀ W, 0 ≤ ℒ W)
    (g_stoch : Ω → ℕ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hBg : ∀ ω t W, ‖g_stoch ω t W‖ ≤ B_g) {h : ℕ → ℝ}
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize h) (τ : Ω → ℕ → ℝ)
    (st₀ : Ω → ABCPSIState m n)
    (hℒ_int : ∀ t, Integrable (fun ω ↦ ℒ (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) t).eval) μ)
    (hproj_int : ∀ t, Integrable (fun ω ↦
      ‖(abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) t).eval.lowRankTangentProj
        (fullGrad (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) t).eval)‖ ^ 2) μ)
    (herr_int : ∀ t, Integrable (fun ω ↦
      ‖g_stoch ω t (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) t).eval -
        fullGrad (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) t).eval‖) μ)
    (htrunc_int : ∀ t, Integrable (fun ω ↦
      ‖(abcPSIStep (g_stoch ω t) (h t) (τ ω t)
          (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) t)).1 -
        (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) (t + 1)).eval‖) μ)
    (herr : ∃ E_err : ℝ, ∀ T : ℕ, ∑ t ∈ Finset.range T, h t * ∫ ω,
      ‖g_stoch ω t (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) t).eval -
        fullGrad (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) t).eval‖ ∂μ ≤ E_err)
    (htrunc : ∃ D : ℝ, ∀ T : ℕ, ∑ t ∈ Finset.range T, ∫ ω,
      ‖(abcPSIStep (g_stoch ω t) (h t) (τ ω t)
          (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) t)).1 -
        (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) (t + 1)).eval‖ ∂μ ≤ D) :
    Filter.liminf (fun t ↦ ∫ ω,
      ‖(abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) t).eval.lowRankTangentProj
        (fullGrad (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) t).eval)‖ ^ 2 ∂μ)
      Filter.atTop = 0 := by
  rcases herr with ⟨E_err, hE_err⟩
  rcases htrunc with ⟨D, hD⟩
  have htend : Tendsto (fun t ↦ c_l * h t) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.tendsto_zero.const_mul c_l
  rcases Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_two)) with ⟨N₀, hN₀⟩
  have hB0 : 0 ≤ B := (norm_nonneg (fullGrad 0)).trans (hB 0)
  let Y : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ :=
    fun t ω ↦ (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) t).eval
  let Y_hat : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ :=
    fun t ω ↦ (abcPSIStep (g_stoch ω t) (h t) (τ ω t)
      (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) t)).1
  let e : ℕ → Ω → ℝ := fun t ω ↦ ‖g_stoch ω t (Y t ω) - fullGrad (Y t ω)‖
  let F : ℕ → Ω → ℝ := fun k ω ↦ ℒ (Y (k + N₀) ω)
  let U : ℕ → Ω → ℝ := fun k ω ↦
    ‖(Y (k + N₀) ω).lowRankTangentProj (fullGrad (Y (k + N₀) ω))‖ ^ 2
  let Δ : ℕ → Ω → ℝ := fun k ω ↦
    3 * B * h (k + N₀) * e (k + N₀) ω + B * ‖Y_hat (k + N₀) ω - Y (k + N₀ + 1) ω‖
  have hΔ_int : ∀ k, Integrable (Δ k) μ := fun k ↦
    ((herr_int (k + N₀)).const_mul (3 * B * h (k + N₀))).add
      ((htrunc_int (k + N₀)).const_mul B)
  have hU_bdd : ∀ k, ∫ ω, U k ω ∂μ ≤ B ^ 2 := fun k ↦ by
    have hle : ∀ ω, U k ω ≤ B ^ 2 := fun ω ↦
      pow_le_pow_left₀ (norm_nonneg _)
        ((norm_lowRankTangentProj_le _ _).trans (hB (Y (k + N₀) ω))) 2
    calc ∫ ω, U k ω ∂μ ≤ ∫ _ : Ω, B ^ 2 ∂μ :=
          integral_mono (hproj_int (k + N₀)) (integrable_const (B ^ 2)) hle
      _ = B ^ 2 := by rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  have hdesc : ∀ k, ∀ᵐ ω ∂μ, F (k + 1) ω - F k ω ≤
      -h (k + N₀) * (1 - c_l * h (k + N₀) / 2) * U k ω + Δ k ω +
        ((c_l / 2) * B_g ^ 2) * h (k + N₀) ^ 2 := fun k ↦
    Filter.Eventually.of_forall fun ω ↦ by
      have h1 := one_step_perturbed_descent hsmooth hB (g_stoch ω (k + N₀)) (hBg ω (k + N₀))
        (ha.nonneg (k + N₀)) (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).le
        (τ ω (k + N₀)) (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) (k + N₀))
      have hsucc : (abcPSIStep (g_stoch ω (k + N₀)) (h (k + N₀)) (τ ω (k + N₀))
          (abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) (k + N₀))).2 =
          abcPSIIter (g_stoch ω) h (τ ω) (st₀ ω) (k + N₀ + 1) := by
        rw [abcPSIIter_succ]
      dsimp only [F, U, Δ, Y, Y_hat, e]
      rw [Nat.add_right_comm k 1 N₀, ← hsucc]
      exact h1
  have hΔ_sum : ∀ K, ∑ k ∈ Finset.range K, ∫ ω, Δ k ω ∂μ ≤ 3 * B * E_err + B * D := fun K ↦ by
    have hsplit : ∀ k, ∫ ω, Δ k ω ∂μ =
        3 * B * (h (k + N₀) * ∫ ω, e (k + N₀) ω ∂μ) +
          B * ∫ ω, ‖Y_hat (k + N₀) ω - Y (k + N₀ + 1) ω‖ ∂μ := fun k ↦ by
      dsimp only [Δ]
      rw [integral_add ((herr_int (k + N₀)).const_mul (3 * B * h (k + N₀)))
          ((htrunc_int (k + N₀)).const_mul B),
        integral_const_mul, integral_const_mul]
      ring
    rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have h1 : ∑ k ∈ Finset.range K, h (k + N₀) * ∫ ω, e (k + N₀) ω ∂μ ≤ E_err :=
      sum_shift_range_le_of_sum_range_le
        (fun t ↦ mul_nonneg (ha.nonneg t) (integral_nonneg fun _ ↦ norm_nonneg _)) hE_err N₀ K
    have h2 : ∑ k ∈ Finset.range K, ∫ ω, ‖Y_hat (k + N₀) ω - Y (k + N₀ + 1) ω‖ ∂μ ≤ D :=
      sum_shift_range_le_of_sum_range_le
        (fun t ↦ integral_nonneg fun _ ↦ norm_nonneg _) hD N₀ K
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
      (mul_le_mul_of_nonneg_left h2 hB0)
  have hc₂ : 0 ≤ (c_l / 2) * B_g ^ 2 :=
    mul_nonneg (div_nonneg hsmooth.nonneg zero_le_two) (sq_nonneg B_g)
  have hlim_shift : Filter.liminf (fun k ↦ ∫ ω, U k ω ∂μ) Filter.atTop = 0 :=
    Optimization.liminf_integral_eq_zero_of_ae_perturbed_descent
      (F := F) (U := U) (Δ := Δ) (c_l := c_l) (c₂ := (c_l / 2) * B_g ^ 2)
      (B := B ^ 2) (D := 3 * B * E_err + B * D)
      (ha.shift N₀) hc₂ (fun k ↦ hℒ_int (k + N₀)) (fun k ↦ hproj_int (k + N₀)) hΔ_int
      (fun k ω ↦ hnonneg _) (fun k ω ↦ sq_nonneg _) hU_bdd hdesc hΔ_sum
  let u : ℕ → ℝ := fun t ↦ ∫ ω, ‖(Y t ω).lowRankTangentProj (fullGrad (Y t ω))‖ ^ 2 ∂μ
  have hlim_u : Filter.liminf (fun k ↦ u (k + N₀)) Filter.atTop = 0 := hlim_shift
  rw [liminf_comp_add_eq] at hlim_u
  exact hlim_u

/-- **Expected convergence under random truncation schedules with exact gradient**: on a
probability space `(Ω, μ)`, if `(ℓ, g)` satisfies `TauCeti.HasLipschitzGrad`, `0 ≤ ℓ`,
`∀ W, ‖g W‖ ≤ B`, `h` is Robbins–Monro, and the expected truncation defects have uniformly bounded
partial sums, then
`Filter.liminf (fun t ↦ ∫ ω, ‖P(Y_t(ω)) g(Y_t(ω))‖ ^ 2 ∂μ) atTop = 0`. -/
theorem liminf_integral_norm_lowRankTangentProj_grad_sq_eq_zero {m n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c_l B : ℝ} {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (hB : ∀ W, ‖g W‖ ≤ B)
    (hnonneg : ∀ W, 0 ≤ ℓ W) {h : ℕ → ℝ}
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize h) (τ : Ω → ℕ → ℝ)
    (st₀ : Ω → ABCPSIState m n)
    (hℓ_int : ∀ t, Integrable (fun ω ↦ ℓ (abcPSIIter (fun _ ↦ g) h (τ ω) (st₀ ω) t).eval) μ)
    (hproj_int : ∀ t, Integrable (fun ω ↦
      ‖(abcPSIIter (fun _ ↦ g) h (τ ω) (st₀ ω) t).eval.lowRankTangentProj
        (g (abcPSIIter (fun _ ↦ g) h (τ ω) (st₀ ω) t).eval)‖ ^ 2) μ)
    (htrunc_int : ∀ t, Integrable (fun ω ↦
      ‖(abcPSIStep g (h t) (τ ω t) (abcPSIIter (fun _ ↦ g) h (τ ω) (st₀ ω) t)).1 -
        (abcPSIIter (fun _ ↦ g) h (τ ω) (st₀ ω) (t + 1)).eval‖) μ)
    (htrunc : ∃ D : ℝ, ∀ T : ℕ, ∑ t ∈ Finset.range T, ∫ ω,
      ‖(abcPSIStep g (h t) (τ ω t) (abcPSIIter (fun _ ↦ g) h (τ ω) (st₀ ω) t)).1 -
        (abcPSIIter (fun _ ↦ g) h (τ ω) (st₀ ω) (t + 1)).eval‖ ∂μ ≤ D) :
    Filter.liminf (fun t ↦ ∫ ω,
      ‖(abcPSIIter (fun _ ↦ g) h (τ ω) (st₀ ω) t).eval.lowRankTangentProj
        (g (abcPSIIter (fun _ ↦ g) h (τ ω) (st₀ ω) t).eval)‖ ^ 2 ∂μ)
      Filter.atTop = 0 :=
  liminf_integral_norm_lowRankTangentProj_stochasticGrad_sq_eq_zero hsmooth hB hnonneg
    (fun _ _ ↦ g) (fun _ _ W ↦ hB W) ha τ st₀ hℓ_int hproj_int
    (fun _ ↦ by simpa only [sub_self, norm_zero] using integrable_const (μ := μ) (0 : ℝ))
    htrunc_int ⟨0, fun T ↦ by simp⟩ htrunc

private theorem norm_miniBatchGrad_le {m n s b : ℕ} [NeZero s] {X_in Y_out : Type*}
    {sampleGrad : Matrix (Fin m) (Fin n) ℝ → X_in → Y_out → Matrix (Fin m) (Fin n) ℝ}
    {dataX : Fin s → X_in} {dataY : Fin s → Y_out} {B : ℝ}
    (hB_sample : ∀ W (j : Fin s), ‖sampleGrad W (dataX j) (dataY j)‖ ≤ B)
    (idx : Fin b → Fin s) (W : Matrix (Fin m) (Fin n) ℝ) :
    ‖miniBatchGrad sampleGrad dataX dataY idx W‖ ≤ B := by
  have j₀ : Fin s := ⟨0, Nat.pos_of_ne_zero (NeZero.ne s)⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB_sample W j₀)
  rw [miniBatchGrad_apply]
  by_cases hb : b = 0
  · subst hb
    simp [hB0]
  · have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    calc ‖(b : ℝ)⁻¹ • ∑ i : Fin b, sampleGrad W (dataX (idx i)) (dataY (idx i))‖
        = (b : ℝ)⁻¹ * ‖∑ i : Fin b, sampleGrad W (dataX (idx i)) (dataY (idx i))‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)]
      _ ≤ (b : ℝ)⁻¹ * ∑ i : Fin b, ‖sampleGrad W (dataX (idx i)) (dataY (idx i))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hb_pos.le)
      _ ≤ (b : ℝ)⁻¹ * ∑ _i : Fin b, B :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ hB_sample W (idx i)) (inv_nonneg.mpr hb_pos.le)
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hb_pos.ne']

/-- **Empirical full-dataset convergence under increasing-accuracy mini-batches**: for a nonempty
dataset `(dataX, dataY)` whose empirical full-dataset loss `fullDatasetLoss` is nonnegative with
`TauCeti.HasLipschitzGrad`, uniformly bounded per-sample gradients `‖sampleGrad W x_j y_j‖ ≤ B`,
a Robbins–Monro step-size schedule `h`, and `h`-weighted summable expected mini-batch gradient
deviation `‖miniBatchGrad ... (ξ ω t) (Y_t(ω)) - fullDatasetGrad ... (Y_t(ω))‖` alongside
summable expected truncation errors, the expected Riemannian gradient residual satisfies
`Filter.liminf (fun t ↦ ∫ ω, ‖P(Y_t(ω)) fullDatasetGrad(...)(Y_t(ω))‖ ^ 2 ∂μ) atTop = 0`. -/
theorem liminf_integral_norm_lowRankTangentProj_fullDatasetGrad_sq_eq_zero
    {m n s : ℕ} [NeZero s] {X_in Y_out : Type*}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c_l B : ℝ}
    (sampleLoss : Matrix (Fin m) (Fin n) ℝ → X_in → Y_out → ℝ)
    (sampleGrad : Matrix (Fin m) (Fin n) ℝ → X_in → Y_out → Matrix (Fin m) (Fin n) ℝ)
    (dataX : Fin s → X_in) (dataY : Fin s → Y_out)
    (hsmooth : TauCeti.HasLipschitzGrad c_l
      (fullDatasetLoss sampleLoss dataX dataY) (fullDatasetGrad sampleGrad dataX dataY))
    (hB_sample : ∀ W (j : Fin s), ‖sampleGrad W (dataX j) (dataY j)‖ ≤ B)
    (hnonneg : ∀ W, 0 ≤ fullDatasetLoss sampleLoss dataX dataY W)
    (b : ℕ → ℕ) (ξ : Ω → (t : ℕ) → Fin (b t) → Fin s)
    {h : ℕ → ℝ} (ha : ProbabilityTheory.IsRobbinsMonroStepSize h) (τ : Ω → ℕ → ℝ)
    (st₀ : Ω → ABCPSIState m n)
    (hℒ_int : ∀ t, Integrable (fun ω ↦ fullDatasetLoss sampleLoss dataX dataY
      (abcPSIIter (fun t' ↦ miniBatchGrad sampleGrad dataX dataY (ξ ω t'))
        h (τ ω) (st₀ ω) t).eval) μ)
    (hproj_int : ∀ t, Integrable (fun ω ↦
      ‖(abcPSIIter (fun t' ↦ miniBatchGrad sampleGrad dataX dataY (ξ ω t'))
          h (τ ω) (st₀ ω) t).eval.lowRankTangentProj
        (fullDatasetGrad sampleGrad dataX dataY
          (abcPSIIter (fun t' ↦ miniBatchGrad sampleGrad dataX dataY (ξ ω t'))
            h (τ ω) (st₀ ω) t).eval)‖ ^ 2) μ)
    (herr_int : ∀ t, Integrable (fun ω ↦
      ‖miniBatchGrad sampleGrad dataX dataY (ξ ω t)
          (abcPSIIter (fun t' ↦ miniBatchGrad sampleGrad dataX dataY (ξ ω t'))
            h (τ ω) (st₀ ω) t).eval -
        fullDatasetGrad sampleGrad dataX dataY
          (abcPSIIter (fun t' ↦ miniBatchGrad sampleGrad dataX dataY (ξ ω t'))
            h (τ ω) (st₀ ω) t).eval‖) μ)
    (htrunc_int : ∀ t, Integrable (fun ω ↦
      ‖(abcPSIStep (miniBatchGrad sampleGrad dataX dataY (ξ ω t)) (h t) (τ ω t)
          (abcPSIIter (fun t' ↦ miniBatchGrad sampleGrad dataX dataY (ξ ω t'))
            h (τ ω) (st₀ ω) t)).1 -
        (abcPSIIter (fun t' ↦ miniBatchGrad sampleGrad dataX dataY (ξ ω t'))
          h (τ ω) (st₀ ω) (t + 1)).eval‖) μ)
    (herr : ∃ E_err : ℝ, ∀ T : ℕ, ∑ t ∈ Finset.range T, h t * ∫ ω,
      ‖miniBatchGrad sampleGrad dataX dataY (ξ ω t)
          (abcPSIIter (fun t' ↦ miniBatchGrad sampleGrad dataX dataY (ξ ω t'))
            h (τ ω) (st₀ ω) t).eval -
        fullDatasetGrad sampleGrad dataX dataY
          (abcPSIIter (fun t' ↦ miniBatchGrad sampleGrad dataX dataY (ξ ω t'))
            h (τ ω) (st₀ ω) t).eval‖ ∂μ ≤ E_err)
    (htrunc : ∃ D : ℝ, ∀ T : ℕ, ∑ t ∈ Finset.range T, ∫ ω,
      ‖(abcPSIStep (miniBatchGrad sampleGrad dataX dataY (ξ ω t)) (h t) (τ ω t)
          (abcPSIIter (fun t' ↦ miniBatchGrad sampleGrad dataX dataY (ξ ω t'))
            h (τ ω) (st₀ ω) t)).1 -
        (abcPSIIter (fun t' ↦ miniBatchGrad sampleGrad dataX dataY (ξ ω t'))
          h (τ ω) (st₀ ω) (t + 1)).eval‖ ∂μ ≤ D) :
    Filter.liminf (fun t ↦ ∫ ω,
      ‖(abcPSIIter (fun t' ↦ miniBatchGrad sampleGrad dataX dataY (ξ ω t'))
          h (τ ω) (st₀ ω) t).eval.lowRankTangentProj
        (fullDatasetGrad sampleGrad dataX dataY
          (abcPSIIter (fun t' ↦ miniBatchGrad sampleGrad dataX dataY (ξ ω t'))
            h (τ ω) (st₀ ω) t).eval)‖ ^ 2 ∂μ) Filter.atTop = 0 :=
  liminf_integral_norm_lowRankTangentProj_stochasticGrad_sq_eq_zero hsmooth
    (fun W ↦ by
      have hfull : fullDatasetGrad sampleGrad dataX dataY W =
          miniBatchGrad sampleGrad dataX dataY id W := by
        rw [fullDatasetGrad_apply, miniBatchGrad_apply]; rfl
      rw [hfull]
      exact norm_miniBatchGrad_le hB_sample id W)
    hnonneg (fun ω t ↦ miniBatchGrad sampleGrad dataX dataY (ξ ω t))
    (fun ω t W ↦ norm_miniBatchGrad_le hB_sample (ξ ω t) W)
    ha τ st₀ hℒ_int hproj_int herr_int htrunc_int herr htrunc

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

private theorem isOrthonormalCols_fin2_e0_conv :
    (!![(1 : ℝ); (0 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]

private theorem rank_topLeft_fin2 {a : ℝ} (ha : a ≠ 0) :
    (!![a, (0 : ℝ); (0 : ℝ), (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
  have hfac : (!![a, (0 : ℝ); (0 : ℝ), (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![(1 : ℝ); (0 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ) * !![a] *
        (!![(1 : ℝ); (0 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hunit : IsUnit (!![a] : Matrix (Fin 1) (Fin 1) ℝ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by simpa using ha))
  rw [hfac]
  exact rank_factored_of_isUnit isOrthonormalCols_fin2_e0_conv isOrthonormalCols_fin2_e0_conv hunit

private theorem lowRankTangentProj_topLeft_fin2 {a b : ℝ} (ha : a ≠ 0) :
    (!![a, (0 : ℝ); (0 : ℝ), (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ).lowRankTangentProj
      !![b, 0; 0, 0] = !![b, 0; 0, 0] := by
  have hfac : (!![a, (0 : ℝ); (0 : ℝ), (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![(1 : ℝ); (0 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ) * !![a] *
        (!![(1 : ℝ); (0 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hunit : IsUnit (!![a] : Matrix (Fin 1) (Fin 1) ℝ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by simpa using ha))
  have hP : basisProj (!![(1 : ℝ); (0 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ) = !![1, 0; 0, 0] := by
    rw [basisProj_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [hfac, lowRankTangentProj_factored_of_isUnit isOrthonormalCols_fin2_e0_conv
    isOrthonormalCols_fin2_e0_conv hunit, factoredTangentProj_apply, hP]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem hasFDerivAt_one_sub_cos_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {E₀ : E} {g : E → E}
    (hg : ∀ W V : E, ⟪g W, V⟫ = Real.sin ⟪E₀, W⟫ * ⟪E₀, V⟫) (W : E) :
    HasFDerivAt (fun Z ↦ 1 - Real.cos ⟪E₀, Z⟫) (innerSL ℝ (g W)) W := by
  have hderiv_cos :
      HasDerivAt (fun x : ℝ ↦ 1 - Real.cos x) (Real.sin ⟪E₀, W⟫) ⟪E₀, W⟫ := by
    simpa using (Real.hasDerivAt_cos ⟪E₀, W⟫).const_sub 1
  refine (hderiv_cos.comp_hasFDerivAt W (innerSL ℝ E₀).hasFDerivAt).congr_fderiv ?_
  ext V
  simp [hg]

/-- Joint intended-domain non-vacuity witness for deterministic convergence on a `2 × 2` rank-1
cosine loss `ℓ(W) = 1 - cos (W 0 0)` with polynomial Robbins–Monro schedule `1 / (2 (t + 1))` and
tolerance `τ = 0`: every hypothesis of `liminf_norm_lowRankTangentProj_grad_sq_eq_zero_det` holds
jointly, every iterate `(st t).eval` stays strictly rank-1 and non-stationary, the cumulative
truncation error is `0`, and the stationarity `liminf` vanishes. -/
theorem exists_intended_domain_convergence_witness :
    ∃ (c_l B D : ℝ) (ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (h τ : ℕ → ℝ) (st₀ : ABCPSIState 2 2),
      0 < c_l ∧ 0 < B ∧ 0 ≤ D ∧
        TauCeti.HasLipschitzGrad c_l ℓ g ∧ (∀ W, ‖g W‖ ≤ B) ∧ (∀ W, 0 ≤ ℓ W) ∧
        ProbabilityTheory.IsRobbinsMonroStepSize h ∧ st₀.r = 1 ∧
        (let st := abcPSIIter (fun _ ↦ g) h τ st₀
         (∀ t, (st t).eval.rank = 1 ∧ 1 ≤ (st t).r) ∧
           (∀ t, 0 < ‖(st t).eval.lowRankTangentProj (g (st t).eval)‖) ∧
           (∀ T : ℕ, ∑ t ∈ Finset.range T,
             ‖(abcPSIStep g (h t) (τ t) (st t)).1 - (st (t + 1)).eval‖ ≤ D) ∧
           Filter.liminf (fun t ↦
             ‖(st t).eval.lowRankTangentProj (g (st t).eval)‖ ^ 2) Filter.atTop = 0) := by
  let E₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun W ↦ 1 - Real.cos (W 0 0)
  let g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun W ↦ !![Real.sin (W 0 0), 0; 0, 0]
  let h : ℕ → ℝ := ProbabilityTheory.polyStepSize (1 / 2) 1 1
  let τ : ℕ → ℝ := fun _ ↦ 0
  let st₀ : ABCPSIState 2 2 := ⟨1, !![1; 0], !![1; 0], isOrthonormalCols_fin2_e0_conv⟩
  have hE₀_inner : ∀ W : Matrix (Fin 2) (Fin 2) ℝ, ⟪E₀, W⟫ = W 0 0 := fun W ↦ by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp [E₀, Fin.sum_univ_two]
  have hE₀_norm : ‖E₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq, hE₀_inner]
    norm_num [E₀]
  have hg_eq : ∀ W : Matrix (Fin 2) (Fin 2) ℝ, g W = Real.sin ⟪E₀, W⟫ • E₀ := fun W ↦ by
    rw [hE₀_inner]
    ext i j; fin_cases i <;> fin_cases j <;> simp [g, E₀]
  have hg_inner : ∀ W V : Matrix (Fin 2) (Fin 2) ℝ,
      ⟪g W, V⟫ = Real.sin ⟪E₀, W⟫ * ⟪E₀, V⟫ := fun W V ↦ by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, hE₀_inner, hE₀_inner]
    simp [g, Fin.sum_univ_two]
  have hsmooth : TauCeti.HasLipschitzGrad 1 ℓ g := by
    refine ⟨zero_le_one, fun W ↦ ?_, fun W₁ W₂ ↦ ?_⟩
    · have hℓ_eq : ℓ = fun Z ↦ 1 - Real.cos ⟪E₀, Z⟫ := funext fun Z ↦ by
        rw [hE₀_inner]
      rw [hℓ_eq]
      exact hasFDerivAt_one_sub_cos_inner hg_inner W
    · rw [hg_eq W₁, hg_eq W₂, ← sub_smul, norm_smul_mat, hE₀_norm, mul_one, one_mul]
      calc |Real.sin ⟪E₀, W₁⟫ - Real.sin ⟪E₀, W₂⟫|
          ≤ |⟪E₀, W₁⟫ - ⟪E₀, W₂⟫| := Real.abs_sin_sub_sin_le _ _
        _ = |⟪E₀, W₁ - W₂⟫| := by rw [inner_sub_right]
        _ ≤ ‖E₀‖ * ‖W₁ - W₂‖ := abs_real_inner_le_norm _ _
        _ = ‖W₁ - W₂‖ := by rw [hE₀_norm, one_mul]
  have hB : ∀ W, ‖g W‖ ≤ 1 := fun W ↦ by
    rw [hg_eq W, norm_smul_mat, hE₀_norm, mul_one]
    exact Real.abs_sin_le_one _
  have hnonneg : ∀ W, 0 ≤ ℓ W := fun W ↦ sub_nonneg.mpr (Real.cos_le_one _)
  have ha : ProbabilityTheory.IsRobbinsMonroStepSize h :=
    ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_one (by norm_num) zero_lt_one
  let w : ℕ → ℝ := Nat.rec 1 (fun t wt ↦ wt - h t * Real.sin wt)
  have hw_bounds : ∀ t : ℕ, 0 < w t ∧ w t ≤ 1 := fun t ↦ by
    induction t with
    | zero => exact ⟨zero_lt_one, le_rfl⟩
    | succ t ih =>
      have ht_pos : 0 < h t := ProbabilityTheory.polyStepSize_pos (by norm_num) zero_lt_one t
      have ht_le : h t ≤ 1 / 2 := by
        dsimp only [h]
        rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_one]
        have hden : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
        exact div_le_self (by norm_num) hden
      have hsin_pos : 0 < Real.sin (w t) :=
        Real.sin_pos_of_pos_of_lt_pi ih.1 (ih.2.trans_lt (by linarith [Real.two_le_pi]))
      have hsin_le : Real.sin (w t) ≤ w t := Real.sin_le ih.1.le
      have hsub_le : h t * Real.sin (w t) ≤ (1 / 2) * w t :=
        mul_le_mul ht_le hsin_le hsin_pos.le (by norm_num)
      change 0 < w t - h t * Real.sin (w t) ∧ w t - h t * Real.sin (w t) ≤ 1
      exact ⟨by linarith, by linarith [mul_pos ht_pos hsin_pos]⟩
  set st := abcPSIIter (fun _ ↦ g) h τ st₀
  have htraj : ∀ t : ℕ, (st t).eval = !![w t, 0; 0, 0] ∧ 1 ≤ (st t).r := fun t ↦ by
    induction t with
    | zero =>
      dsimp only [st]
      rw [abcPSIIter_zero]
      refine ⟨?_, le_rfl⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [st₀, ABCPSIState.eval_def, Matrix.mul_apply, w]
    | succ t ih =>
      rcases ih with ⟨heval, hr_ge⟩
      set s := st t
      set K₁ := abcEulerKStep g (h t) s.K s.V
      set U_hat := canonicalOrthoAug s.K K₁
      have haug : IsOrthoAugmentation s.K K₁ U_hat := isOrthoAugmentation_canonicalOrthoAug s.K K₁
      have hmin : min 2 (s.r + s.r) = 2 := min_eq_left (by omega)
      have hcard : Fintype.card (Fin 2) = Fintype.card (Fin (min 2 (s.r + s.r))) := by
        simp [hmin]
      have hbasis : basisProj U_hat = 1 := by
        rw [basisProj_def]
        exact (Matrix.mul_eq_one_comm_of_card_eq (Fin 2) (Fin (min 2 (s.r + s.r))) ℝ
          hcard).mpr (Matrix.isOrthonormalCols_iff.mp (isOrthoAugmentation_iff.mp haug).1)
      have hfst : (abcPSIStep g (h t) (τ t) s).1 = !![w (t + 1), 0; 0, 0] := by
        rw [abcPSIStep_preTrunc_eq g (h t) (τ t) s]
        change s.eval - h t • (basisProj U_hat * g s.eval) = !![w (t + 1), 0; 0, 0]
        rw [hbasis, Matrix.one_mul, heval]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [g, w]
      have hzero : ‖(abcPSIStep g (h t) (τ t) s).1 - (abcPSIStep g (h t) (τ t) s).2.eval‖ = 0 :=
        le_antisymm (by
          simpa only [τ, zero_mul] using
            norm_abcPSIStep_trunc_le g (h t) (le_rfl : (0 : ℝ) ≤ 0) s)
          (norm_nonneg _)
      have heval_succ : (st (t + 1)).eval = !![w (t + 1), 0; 0, 0] := by
        have heq : (abcPSIStep g (h t) (τ t) s).1 = (abcPSIStep g (h t) (τ t) s).2.eval :=
          sub_eq_zero.mp (norm_eq_zero.mp hzero)
        simpa only [st, s, abcPSIIter_succ, ← heq] using hfst
      have hrank_succ : (st (t + 1)).eval.rank = 1 := by
        rw [heval_succ]
        exact rank_topLeft_fin2 (hw_bounds (t + 1)).1.ne'
      have hr_succ : 1 ≤ (st (t + 1)).r := by
        calc 1 = (st (t + 1)).eval.rank := hrank_succ.symm
          _ = ((st (t + 1)).K * (st (t + 1)).Vᵀ).rank := by rw [ABCPSIState.eval_def]
          _ ≤ (st (t + 1)).K.rank := Matrix.rank_mul_le_left _ _
          _ ≤ (st (t + 1)).r := Matrix.rank_le_width _
      exact ⟨heval_succ, hr_succ⟩
  have hrank : ∀ t, (st t).eval.rank = 1 ∧ 1 ≤ (st t).r := fun t ↦ by
    refine ⟨?_, (htraj t).2⟩
    rw [(htraj t).1]
    exact rank_topLeft_fin2 (hw_bounds t).1.ne'
  have hnonstat : ∀ t, 0 < ‖(st t).eval.lowRankTangentProj (g (st t).eval)‖ := fun t ↦ by
    rw [(htraj t).1]
    have hg0 : g !![w t, (0 : ℝ); (0 : ℝ), (0 : ℝ)] = !![Real.sin (w t), 0; 0, 0] := rfl
    rw [hg0, lowRankTangentProj_topLeft_fin2 (hw_bounds t).1.ne']
    have hnorm_sin : ‖(!![Real.sin (w t), (0 : ℝ); (0 : ℝ), (0 : ℝ)] :
        Matrix (Fin 2) (Fin 2) ℝ)‖ = |Real.sin (w t)| := by
      have heq : (!![Real.sin (w t), (0 : ℝ); (0 : ℝ), (0 : ℝ)] :
          Matrix (Fin 2) (Fin 2) ℝ) = Real.sin (w t) • E₀ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [E₀]
      rw [heq, norm_smul_mat, hE₀_norm, mul_one]
    rw [hnorm_sin]
    have hsin_pos : 0 < Real.sin (w t) :=
      Real.sin_pos_of_pos_of_lt_pi (hw_bounds t).1
        ((hw_bounds t).2.trans_lt (by linarith [Real.two_le_pi]))
    rwa [abs_of_pos hsin_pos]
  have htrunc : ∀ T : ℕ, ∑ t ∈ Finset.range T,
      ‖(abcPSIStep g (h t) (τ t) (st t)).1 - (st (t + 1)).eval‖ ≤ 0 := fun T ↦ by
    have hterm : ∀ t : ℕ, ‖(abcPSIStep g (h t) (τ t) (st t)).1 - (st (t + 1)).eval‖ = 0 :=
      fun t ↦ le_antisymm (by
        have hle := norm_abcPSIStep_trunc_le g (h t) (le_rfl : (0 : ℝ) ≤ 0) (st t)
        rw [zero_mul] at hle
        simpa only [st, τ, abcPSIIter_succ] using hle) (norm_nonneg _)
    simp only [hterm, Finset.sum_const_zero, le_rfl]
  exact ⟨1, 1, 0, ℓ, g, h, τ, st₀, zero_lt_one, zero_lt_one, le_rfl, hsmooth, hB, hnonneg, ha,
    rfl, hrank, hnonstat, htrunc,
    liminf_norm_lowRankTangentProj_grad_sq_eq_zero_det hsmooth hB hnonneg ha τ st₀ ⟨0, htrunc⟩⟩

end Papers.arxiv_2502_03006
