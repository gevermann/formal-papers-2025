module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, "Simple Convergence
Proof of Adam From a Sign-like Descent Perspective", arXiv:2507.05966 (v1),
https://arxiv.org/abs/2507.05966. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.Adam
public import PaperLib.Optimization.FirstOrder.GeneralizedSmoothness
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sign-Like Descent Formulation, Smoothness, Variance, and Conditions for Adam

Foundational definitions, smoothness and variance hierarchies, structural convergence conditions,
and nontriviality/separation witnesses for the sign-like descent analysis of Adam without bias
correction (`arXiv:2507.05966v1`, Section 2).

## Main declarations

- **Uncorrected Adam & effective constants**:
  `Papers.arxiv_2507_05966.adamUncorrectedStep`,
  `Papers.arxiv_2507_05966.adamUncorrectedRollout`,
  `Papers.arxiv_2507_05966.adamUpdateRatio`,
  `Papers.arxiv_2507_05966.adamRatioBound`,
  `Papers.arxiv_2507_05966.effectiveSmoothness`,
  `Papers.arxiv_2507_05966.effectiveNoise`,
  `Papers.arxiv_2507_05966.paperEffectiveNoise`.
- **Objective regularity & generalized smoothness hierarchy**:
  `Papers.arxiv_2507_05966.HasBoundedInfimum`,
  `Papers.arxiv_2507_05966.IsLSmooth`,
  `Papers.arxiv_2507_05966.IsAffineSmooth`,
  `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth`,
  `Papers.arxiv_2507_05966.IsLSmooth.isAffineSmooth`,
  `Papers.arxiv_2507_05966.IsAffineSmooth.isGeneralizedPowerSmooth`,
  `Papers.arxiv_2507_05966.IsLSmooth.isGeneralizedPowerSmooth`,
  `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth.isAffineSmooth_of_exponent_one`,
  `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth.isLSmooth_of_right_zero`,
  `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth.isLSmooth_of_exponent_zero`,
  `Papers.arxiv_2507_05966.isGeneralizedPowerSmooth_of_isPowerSmooth`,
  `Papers.arxiv_2507_05966.isGeneralizedPowerSmooth_of_isPowerSmooth_of_lp_zero`,
  `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth.isPowerSmooth`.
- **Stochastic gradients & variance hierarchy**:
  `Papers.arxiv_2507_05966.IsStochasticGradient`,
  `Papers.arxiv_2507_05966.HasBoundedVariance`,
  `Papers.arxiv_2507_05966.HasAffineVariance`,
  `Papers.arxiv_2507_05966.HasPAffineVariance`,
  `Papers.arxiv_2507_05966.HasBoundedVariance.hasAffineVariance`,
  `Papers.arxiv_2507_05966.HasAffineVariance.hasPAffineVariance`,
  `Papers.arxiv_2507_05966.HasBoundedVariance.hasPAffineVariance`,
  `Papers.arxiv_2507_05966.HasPAffineVariance.hasAffineVariance_of_exponent_two`,
  `Papers.arxiv_2507_05966.HasPAffineVariance.hasBoundedVariance_of_right_zero`,
  `Papers.arxiv_2507_05966.HasPAffineVariance.hasBoundedVariance_of_exponent_zero`.
- **Structural convergence conditions**:
  `Papers.arxiv_2507_05966.HasPathwiseGradNormRatioBound`,
  `Papers.arxiv_2507_05966.HasExpectedGradNormRatioBound`,
  `Papers.arxiv_2507_05966.HasPathwiseGradNormRatioBound.toExpected_of_deterministic`,
  `Papers.arxiv_2507_05966.HasIdenticallyDistributedCoords`,
  `Papers.arxiv_2507_05966.HasUncorrelatedUpdateGrad`,
  `Papers.arxiv_2507_05966.HasGradL1L2Ratio`.
- **Nontriviality & separation witnesses**:
  `Papers.arxiv_2507_05966.exists_isGeneralizedPowerSmooth_nontrivial`,
  `Papers.arxiv_2507_05966.exists_isPowerSmooth_not_isGeneralizedPowerSmooth`,
  `Papers.arxiv_2507_05966.exists_hasPAffineVariance_bool`,
  `Papers.arxiv_2507_05966.exists_conditions_one_two_three_nontrivial`.

## Source correspondence

Anchored to `Adam_simple_proof.tex` (`arXiv:2507.05966v1`):
- Section 1 & Section 2.2 (Eq. (1), lines 143–152 and 288): `adamUncorrectedStep`,
  `adamUncorrectedRollout`.
- Section 2.1 & Section 3 (lines 220 and 441): `EuclideanSpace.l1Norm`
  (`PaperLib.Optimization.SparseSphere.Basic`), `adamUpdateRatio`, `adamRatioBound`,
  `effectiveSmoothness`, `effectiveNoise`, `paperEffectiveNoise`.
- Section 2.3, Assumption A (line 294): `HasBoundedInfimum`.
- Section 2.3, Assumptions B.1–B.3 (lines 296–314): `IsLSmooth`, `IsAffineSmooth`,
  `IsGeneralizedPowerSmooth`, and hierarchy / PaperLib bridge theorems.
- Section 2.3, Assumptions C.1–C.3 (lines 317–336): `IsStochasticGradient`,
  `HasBoundedVariance`, `HasAffineVariance`, `HasPAffineVariance`, and hierarchy theorems.
- Section 2.3, Conditions 1–3 (lines 342–349) & Corollary 3.3 proof (lines 1044–1052):
  `HasPathwiseGradNormRatioBound`, `HasExpectedGradNormRatioBound`,
  `HasIdenticallyDistributedCoords`, `HasUncorrelatedUpdateGrad`, `HasGradL1L2Ratio`.

## Formalization Notes

1. **Effective noise constant $\hat{\sigma}$**: Section 3 Theorem 3.1 (line 441), Section 3
   Corollary 3.3 (line 475), and Section 4 Proof Sketch (line 580) write
   $\hat{\sigma} := \sigma_0 + \sqrt{(2-p)/2}$, omitting the factor $\sigma_1$ retained in
   Eq. (564), Eq. (S.15) (line 970), and Eq. (S.17) (line 981),
   $\sigma_0 + \sqrt{(2-p)/2}\,\sigma_1$. Both `effectiveNoise` (with $\sigma_1$) and
   `paperEffectiveNoise` (without $\sigma_1$) are provided.
2. **Nonnegativity vs. strict positivity in Assumptions B.3 and C.1**: Assumption B.3 (line 308)
   states $L_0, L_1 > 0$ while the immediately following remark (line 314) sets $L_1 = 0$ to
   recover Assumption B.1; similarly Assumption C.1 (line 317) states $\sigma_0 > 0$ while
   Assumptions C.2–C.3 state $\sigma_0, \sigma_1 \ge 0$. Requiring $0 \le L_0, L_1$ and
   $0 \le \sigma_0$ ensures the hierarchy reductions `B.1 → B.2 → B.3` and `C.1 → C.2 → C.3`
   hold unconditionally.
3. **Global first-order $(L_0, L_1, q)$-smoothness vs. Hessian-norm power smoothness**:
   Assumption B.3 (line 311) states the global gradient inequality
   $\|\nabla F(y) - \nabla F(x)\|_2 \le (L_0 + L_1 \|\nabla F(x)\|_2^q)\|x - y\|_2$ for all
   $x, y \in \mathbb{R}^d$ (requiring differentiability of $F$ so `gradient F` is non-totalized).
   While this implies PaperLib `Optimization.IsPowerSmooth` for $C^2$ functions with $q < 1$, the
   converse holds globally for $q = 0$ (or $L_1 = 0$) and fails for $0 < q < 1$ (witnessed by
   $F(x) = x_0^4 / 4 + x_0^2 / 2$ in `exists_isPowerSmooth_not_isGeneralizedPowerSmooth`).
4. **Conditions 1–3 formalization notes**: Condition 1 (line 342) omits expectations on random
   iterates (`HasPathwiseGradNormRatioBound` vs. `HasExpectedGradNormRatioBound`, linked on
   deterministic trajectories by `toExpected_of_deterministic`). Condition 3 (line 349) writes
   $\nabla F(\bm{x})$ on the right-hand side in place of $\nabla F(\bm{x}_t)$, and the proof of
   Corollary 3.3 (line 1049) only uses the lower bound
   $(\sqrt{d}/C_1)\|\nabla F(\bm{x}_t)\|_2 \le \|\nabla F(\bm{x}_t)\|_1$ (matching Figure 2's
   upper bound on $C_1$). Step `(i)` of Corollary 3.3 (line 1052) claims $u_t^{(j)}$ and
   $|\nabla F(\bm{x}_t^{(j)})|$ are independent, which does not hold automatically along Adam
   trajectories for $t \ge 1$ and is isolated explicitly as `HasUncorrelatedUpdateGrad`.
-/

@[expose] public section

open Optimization Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2507_05966

/-! ### Uncorrected Adam algorithm and effective problem constants -/

section UncorrectedAdam

/-- Single step of Algorithm 1 without bias correction (Section 2.2 of Peng et al.): updates
`firstMoment` (`m_t = β₁ m_{t-1} + (1 - β₁) g_t`), `secondMoment`
(`v_t = β₂ v_{t-1} + (1 - β₂) g_t^2`), and `params`
(`x_{t+1} = x_t - γ m_t / (√v_t + ε)`). -/
noncomputable def adamUncorrectedStep {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) : AdamState (Fin d) where
  step := st.step + 1
  params := fun j ↦ st.params j - cfg.lr *
    ((cfg.beta1 * st.firstMoment j + (1 - cfg.beta1) * g j) /
      (Real.sqrt (cfg.beta2 * st.secondMoment j + (1 - cfg.beta2) * (g j) ^ 2) + cfg.eps))
  firstMoment := fun j ↦ cfg.beta1 * st.firstMoment j + (1 - cfg.beta1) * g j
  secondMoment := fun j ↦ cfg.beta2 * st.secondMoment j + (1 - cfg.beta2) * (g j) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2507_05966.adamUncorrectedStep`. -/
theorem adamUncorrectedStep_def {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) :
    adamUncorrectedStep cfg st g =
      { step := st.step + 1
        params := fun j ↦ st.params j - cfg.lr *
          ((cfg.beta1 * st.firstMoment j + (1 - cfg.beta1) * g j) /
            (Real.sqrt (cfg.beta2 * st.secondMoment j + (1 - cfg.beta2) * (g j) ^ 2) +
              cfg.eps))
        firstMoment := fun j ↦ cfg.beta1 * st.firstMoment j + (1 - cfg.beta1) * g j
        secondMoment := fun j ↦ cfg.beta2 * st.secondMoment j + (1 - cfg.beta2) * (g j) ^ 2 } :=
  rfl

@[simp, grind =]
theorem adamUncorrectedStep_step {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) : (adamUncorrectedStep cfg st g).step = st.step + 1 := rfl

@[simp, grind =]
theorem adamUncorrectedStep_firstMoment {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (j : Fin d) : (adamUncorrectedStep cfg st g).firstMoment j =
    cfg.beta1 * st.firstMoment j + (1 - cfg.beta1) * g j := rfl

@[simp, grind =]
theorem adamUncorrectedStep_secondMoment {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (j : Fin d) : (adamUncorrectedStep cfg st g).secondMoment j =
    cfg.beta2 * st.secondMoment j + (1 - cfg.beta2) * (g j) ^ 2 := rfl

@[simp, grind =]
theorem adamUncorrectedStep_params {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (adamUncorrectedStep cfg st g).params j = st.params j - cfg.lr *
      ((cfg.beta1 * st.firstMoment j + (1 - cfg.beta1) * g j) /
        (Real.sqrt (cfg.beta2 * st.secondMoment j + (1 - cfg.beta2) * (g j) ^ 2) + cfg.eps)) :=
  rfl

/-- Single-step nonnegativity preservation of `secondMoment` for `adamUncorrectedStep` when
`0 ≤ cfg.beta2 ≤ 1`. -/
theorem adamUncorrectedStep_secondMoment_nonneg {d : ℕ} (cfg : AdamParams)
    (st : AdamState (Fin d)) (g : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1) (hv : 0 ≤ st.secondMoment j) :
    0 ≤ (adamUncorrectedStep cfg st g).secondMoment j :=
  add_nonneg (mul_nonneg hβ2_0 hv) (mul_nonneg (sub_nonneg.mpr hβ2_1) (sq_nonneg _))

/-- `n`-step rollout of Algorithm 1 without bias correction under a time-varying gradient oracle
`grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def adamUncorrectedRollout {d : ℕ} (cfg : AdamParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → AdamState (Fin d) → AdamState (Fin d)
  | 0, st => st
  | n + 1, st =>
    let s := adamUncorrectedRollout cfg grad n st
    adamUncorrectedStep cfg s (grad s.step (WithLp.toLp 2 s.params))

@[simp, grind =]
theorem adamUncorrectedRollout_zero {d : ℕ} (cfg : AdamParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (st : AdamState (Fin d)) :
    adamUncorrectedRollout cfg grad 0 st = st := rfl

@[simp, grind =]
theorem adamUncorrectedRollout_succ {d : ℕ} (cfg : AdamParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (st : AdamState (Fin d)) : adamUncorrectedRollout cfg grad (n + 1) st =
    adamUncorrectedStep cfg (adamUncorrectedRollout cfg grad n st)
      (grad (adamUncorrectedRollout cfg grad n st).step
        (WithLp.toLp 2 (adamUncorrectedRollout cfg grad n st).params)) := rfl

@[simp, grind =]
theorem adamUncorrectedRollout_step {d : ℕ} (cfg : AdamParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (st : AdamState (Fin d)) :
    (adamUncorrectedRollout cfg grad n st).step = st.step + n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [adamUncorrectedRollout_succ, adamUncorrectedStep_step, ih]; omega

/-- Semigroup composition law for `Papers.arxiv_2507_05966.adamUncorrectedRollout`. -/
theorem adamUncorrectedRollout_add {d : ℕ} (cfg : AdamParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m n : ℕ) (st : AdamState (Fin d)) : adamUncorrectedRollout cfg grad (m + n) st =
    adamUncorrectedRollout cfg grad n (adamUncorrectedRollout cfg grad m st) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, adamUncorrectedRollout_succ, adamUncorrectedRollout_succ, ih]

/-- Rollout invariance of coordinatewise second-moment nonnegativity when `0 ≤ cfg.beta2 ≤ 1`. -/
theorem adamUncorrectedRollout_secondMoment_nonneg {d : ℕ} (cfg : AdamParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (st : AdamState (Fin d)) (j : Fin d)
    (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1) (hv : 0 ≤ st.secondMoment j) :
    0 ≤ (adamUncorrectedRollout cfg grad n st).secondMoment j := by
  induction n with
  | zero => exact hv
  | succ n ih => exact adamUncorrectedStep_secondMoment_nonneg cfg _ _ j hβ2_0 hβ2_1 ih

/-- Coordinatewise sign-like update ratio `u_t^{(j)} = |m_t^{(j)}| / (√(v_t^{(j)}) + ε)`. -/
noncomputable def adamUpdateRatio {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (j : Fin d) : ℝ :=
  |st.firstMoment j| / (Real.sqrt (st.secondMoment j) + cfg.eps)

/-- Definitional unfolding of `Papers.arxiv_2507_05966.adamUpdateRatio`. -/
theorem adamUpdateRatio_def {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d)) (j : Fin d) :
    adamUpdateRatio cfg st j = |st.firstMoment j| / (Real.sqrt (st.secondMoment j) + cfg.eps) :=
  rfl

@[simp, grind =]
theorem adamUpdateRatio_apply {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d)) (j : Fin d) :
    adamUpdateRatio cfg st j = |st.firstMoment j| / (Real.sqrt (st.secondMoment j) + cfg.eps) :=
  rfl

/-- Nonnegativity of `adamUpdateRatio` when `0 ≤ cfg.eps`. -/
theorem adamUpdateRatio_nonneg {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (j : Fin d) (heps : 0 ≤ cfg.eps) : 0 ≤ adamUpdateRatio cfg st j :=
  div_nonneg (abs_nonneg _) (add_nonneg (Real.sqrt_nonneg _) heps)

/-- Parameter displacement identity in terms of `adamUpdateRatio` for `adamUncorrectedStep`. -/
theorem abs_adamUncorrectedStep_params_sub_eq {d : ℕ} (cfg : AdamParams)
    (st : AdamState (Fin d)) (g : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (hlr : 0 ≤ cfg.lr) (heps : 0 < cfg.eps) :
    |(adamUncorrectedStep cfg st g).params j - st.params j| =
      cfg.lr * adamUpdateRatio cfg (adamUncorrectedStep cfg st g) j := by
  have hden : 0 < Real.sqrt ((adamUncorrectedStep cfg st g).secondMoment j) + cfg.eps :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) heps
  rw [adamUncorrectedStep_secondMoment] at hden
  rw [adamUncorrectedStep_params, adamUpdateRatio_apply, adamUncorrectedStep_firstMoment,
    adamUncorrectedStep_secondMoment, sub_sub_cancel_left, abs_neg, abs_mul, abs_div,
    abs_of_nonneg hlr, abs_of_pos hden]

/-- Uniform coordinatewise upper bound `R = (1 - β₁) / (√(1 - β₂) √(1 - β₁² / β₂))` on the
uncorrected Adam update ratio when `β₁² < β₂`. -/
noncomputable def adamRatioBound (cfg : AdamParams) : ℝ :=
  (1 - cfg.beta1) / (Real.sqrt (1 - cfg.beta2) * Real.sqrt (1 - cfg.beta1 ^ 2 / cfg.beta2))

/-- Definitional unfolding of `Papers.arxiv_2507_05966.adamRatioBound`. -/
theorem adamRatioBound_def (cfg : AdamParams) : adamRatioBound cfg =
    (1 - cfg.beta1) / (Real.sqrt (1 - cfg.beta2) * Real.sqrt (1 - cfg.beta1 ^ 2 / cfg.beta2)) :=
  rfl

@[simp, grind =]
theorem adamRatioBound_apply (cfg : AdamParams) : adamRatioBound cfg =
    (1 - cfg.beta1) / (Real.sqrt (1 - cfg.beta2) * Real.sqrt (1 - cfg.beta1 ^ 2 / cfg.beta2)) :=
  rfl

/-- Strict positivity of `adamRatioBound cfg` when `cfg.beta1 < 1`, `0 < cfg.beta2 < 1`, and
`cfg.beta1 ^ 2 < cfg.beta2`. -/
theorem adamRatioBound_pos {cfg : AdamParams} (hβ1 : cfg.beta1 < 1) (hβ2_0 : 0 < cfg.beta2)
    (hβ2_1 : cfg.beta2 < 1) (hβ : cfg.beta1 ^ 2 < cfg.beta2) : 0 < adamRatioBound cfg := by
  rw [adamRatioBound_apply]
  exact div_pos (sub_pos.mpr hβ1)
    (mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hβ2_1))
      (Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hβ2_0).mpr hβ))))

/-- Effective smoothness constant `L̂ = L₀ + (1 - q) * L₁` appearing in Young-inequality
linearizations of `(L₀, L₁, q)`-smoothness. -/
def effectiveSmoothness (L₀ L₁ q : ℝ) : ℝ := L₀ + (1 - q) * L₁

/-- Definitional unfolding of `Papers.arxiv_2507_05966.effectiveSmoothness`. -/
theorem effectiveSmoothness_def (L₀ L₁ q : ℝ) :
    effectiveSmoothness L₀ L₁ q = L₀ + (1 - q) * L₁ := rfl

@[simp, grind =]
theorem effectiveSmoothness_apply (L₀ L₁ q : ℝ) :
    effectiveSmoothness L₀ L₁ q = L₀ + (1 - q) * L₁ := rfl

/-- Nonnegativity of `effectiveSmoothness L₀ L₁ q` when `0 ≤ L₀`, `0 ≤ L₁`, and `q ≤ 1`. -/
theorem effectiveSmoothness_nonneg {L₀ L₁ q : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hq : q ≤ 1) :
    0 ≤ effectiveSmoothness L₀ L₁ q :=
  add_nonneg hL₀ (mul_nonneg (sub_nonneg.mpr hq) hL₁)

/-- Effective noise constant `σ̂ = σ₀ + √((2 - p) / 2) * σ₁` from the Young-inequality
reduction of `p`-affine variance (Eq. (S.15) of Peng et al.). -/
noncomputable def effectiveNoise (σ₀ σ₁ p : ℝ) : ℝ :=
  σ₀ + Real.sqrt ((2 - p) / 2) * σ₁

/-- Definitional unfolding of `Papers.arxiv_2507_05966.effectiveNoise`. -/
theorem effectiveNoise_def (σ₀ σ₁ p : ℝ) :
    effectiveNoise σ₀ σ₁ p = σ₀ + Real.sqrt ((2 - p) / 2) * σ₁ := rfl

@[simp, grind =]
theorem effectiveNoise_apply (σ₀ σ₁ p : ℝ) :
    effectiveNoise σ₀ σ₁ p = σ₀ + Real.sqrt ((2 - p) / 2) * σ₁ := rfl

/-- Nonnegativity of `effectiveNoise σ₀ σ₁ p` when `0 ≤ σ₀` and `0 ≤ σ₁`. -/
theorem effectiveNoise_nonneg {σ₀ σ₁ p : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁) :
    0 ≤ effectiveNoise σ₀ σ₁ p :=
  add_nonneg hσ₀ (mul_nonneg (Real.sqrt_nonneg _) hσ₁)

/-- Literal preprint effective noise constant `σ₀ + √((2 - p) / 2)` from Theorem 3.1 / Eq. (S.17)
of Peng et al. (which omits the factor `σ₁`), provided for counterexamples. -/
noncomputable def paperEffectiveNoise (σ₀ p : ℝ) : ℝ :=
  σ₀ + Real.sqrt ((2 - p) / 2)

/-- Definitional unfolding of `Papers.arxiv_2507_05966.paperEffectiveNoise`. -/
theorem paperEffectiveNoise_def (σ₀ p : ℝ) :
    paperEffectiveNoise σ₀ p = σ₀ + Real.sqrt ((2 - p) / 2) := rfl

@[simp, grind =]
theorem paperEffectiveNoise_apply (σ₀ p : ℝ) :
    paperEffectiveNoise σ₀ p = σ₀ + Real.sqrt ((2 - p) / 2) := rfl

/-- Nonnegativity of `paperEffectiveNoise σ₀ p` when `0 ≤ σ₀`. -/
theorem paperEffectiveNoise_nonneg {σ₀ p : ℝ} (hσ₀ : 0 ≤ σ₀) :
    0 ≤ paperEffectiveNoise σ₀ p :=
  add_nonneg hσ₀ (Real.sqrt_nonneg _)

end UncorrectedAdam

/-! ### Objective regularity and generalized smoothness assumptions (Assumptions A & B.1–B.3) -/

section SmoothnessAssumptions

/-- **Assumption A (Bounded Infimum)**: there exists `FStar : ℝ` such that `FStar ≤ F x` for all
`x : EuclideanSpace ℝ (Fin d)`. -/
def HasBoundedInfimum {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ FStar : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), FStar ≤ F x

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasBoundedInfimum`. -/
theorem hasBoundedInfimum_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBoundedInfimum F = ∃ FStar : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), FStar ≤ F x := rfl

@[simp, grind =]
theorem hasBoundedInfimum_iff {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBoundedInfimum F ↔ ∃ FStar : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), FStar ≤ F x := Iff.rfl

/-- **Assumption B.1 ($L$-Smoothness)**: `0 ≤ L`, `F` is differentiable everywhere, and
`‖gradient F y - gradient F x‖ ≤ L * ‖x - y‖` for all `x, y : EuclideanSpace ℝ (Fin d)`. -/
def IsLSmooth {d : ℕ} (L : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ L ∧ Differentiable ℝ F ∧
    ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient F y - gradient F x‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `Papers.arxiv_2507_05966.IsLSmooth`. -/
theorem isLSmooth_def {d : ℕ} (L : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : IsLSmooth L F =
    (0 ≤ L ∧ Differentiable ℝ F ∧
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient F y - gradient F x‖ ≤ L * ‖x - y‖) := rfl

@[simp, grind =]
theorem isLSmooth_iff {d : ℕ} (L : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : IsLSmooth L F ↔
    (0 ≤ L ∧ Differentiable ℝ F ∧
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient F y - gradient F x‖ ≤ L * ‖x - y‖) := Iff.rfl

theorem IsLSmooth.nonneg {d : ℕ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsLSmooth L F) : 0 ≤ L := h.1

theorem IsLSmooth.differentiable {d : ℕ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsLSmooth L F) : Differentiable ℝ F := h.2.1

theorem IsLSmooth.norm_gradient_sub_le {d : ℕ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsLSmooth L F) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient F y - gradient F x‖ ≤ L * ‖x - y‖ := h.2.2 x y

/-- **Assumption B.2 ($(L₀, L₁)$-Smoothness)**: `0 ≤ L₀`, `0 ≤ L₁`, `F` is differentiable
everywhere, and `‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖) * ‖x - y‖` for all
`x, y : EuclideanSpace ℝ (Fin d)`. -/
def IsAffineSmooth {d : ℕ} (L₀ L₁ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ F ∧
    ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖) * ‖x - y‖

/-- Definitional unfolding of `Papers.arxiv_2507_05966.IsAffineSmooth`. -/
theorem isAffineSmooth_def {d : ℕ} (L₀ L₁ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAffineSmooth L₀ L₁ F = (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ F ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖) * ‖x - y‖) := rfl

@[simp, grind =]
theorem isAffineSmooth_iff {d : ℕ} (L₀ L₁ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAffineSmooth L₀ L₁ F ↔ (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ F ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖) * ‖x - y‖) := Iff.rfl

theorem IsAffineSmooth.nonneg_left {d : ℕ} {L₀ L₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsAffineSmooth L₀ L₁ F) : 0 ≤ L₀ := h.1

theorem IsAffineSmooth.nonneg_right {d : ℕ} {L₀ L₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsAffineSmooth L₀ L₁ F) : 0 ≤ L₁ := h.2.1

theorem IsAffineSmooth.differentiable {d : ℕ} {L₀ L₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsAffineSmooth L₀ L₁ F) : Differentiable ℝ F := h.2.2.1

theorem IsAffineSmooth.norm_gradient_sub_le {d : ℕ} {L₀ L₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsAffineSmooth L₀ L₁ F) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖) * ‖x - y‖ := h.2.2.2 x y

/-- **Assumption B.3 (Generalized $(L₀, L₁, q)$-Smoothness)**: `0 ≤ L₀`, `0 ≤ L₁`, `0 ≤ q ≤ 1`,
`F` is differentiable everywhere, and
`‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖ ^ q) * ‖x - y‖` for all
`x, y : EuclideanSpace ℝ (Fin d)`. -/
def IsGeneralizedPowerSmooth {d : ℕ} (L₀ L₁ q : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 ≤ q ∧ q ≤ 1 ∧ Differentiable ℝ F ∧
    ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖ ^ q) * ‖x - y‖

/-- Definitional unfolding of `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth`. -/
theorem isGeneralizedPowerSmooth_def {d : ℕ} (L₀ L₁ q : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGeneralizedPowerSmooth L₀ L₁ q F = (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 ≤ q ∧ q ≤ 1 ∧ Differentiable ℝ F ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖ ^ q) * ‖x - y‖) := rfl

@[simp, grind =]
theorem isGeneralizedPowerSmooth_iff {d : ℕ} (L₀ L₁ q : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGeneralizedPowerSmooth L₀ L₁ q F ↔ (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 ≤ q ∧ q ≤ 1 ∧ Differentiable ℝ F ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖ ^ q) * ‖x - y‖) := Iff.rfl

theorem IsGeneralizedPowerSmooth.nonneg_left {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ q F) : 0 ≤ L₀ := h.1

theorem IsGeneralizedPowerSmooth.nonneg_right {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ q F) : 0 ≤ L₁ := h.2.1

theorem IsGeneralizedPowerSmooth.exponent_nonneg {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ q F) :
    0 ≤ q := h.2.2.1

theorem IsGeneralizedPowerSmooth.exponent_le_one {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ q F) :
    q ≤ 1 := h.2.2.2.1

theorem IsGeneralizedPowerSmooth.differentiable {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ q F) :
    Differentiable ℝ F := h.2.2.2.2.1

theorem IsGeneralizedPowerSmooth.norm_gradient_sub_le {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖ ^ q) * ‖x - y‖ :=
  h.2.2.2.2.2 x y

/-- Classical $L$-smoothness implies $(L, 0)$-affine smoothness. -/
theorem IsLSmooth.isAffineSmooth {d : ℕ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsLSmooth L F) : IsAffineSmooth L 0 F :=
  ⟨h.nonneg, le_refl 0, h.differentiable, fun x y ↦ by
    simpa only [zero_mul, add_zero] using h.norm_gradient_sub_le x y⟩

/-- Affine $(L₀, L₁)$-smoothness implies generalized $(L₀, L₁, 1)$-power smoothness. -/
theorem IsAffineSmooth.isGeneralizedPowerSmooth {d : ℕ} {L₀ L₁ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsAffineSmooth L₀ L₁ F) :
    IsGeneralizedPowerSmooth L₀ L₁ 1 F :=
  ⟨h.nonneg_left, h.nonneg_right, zero_le_one, le_refl 1, h.differentiable, fun x y ↦ by
    simpa only [Real.rpow_one] using h.norm_gradient_sub_le x y⟩

/-- Classical $L$-smoothness implies generalized $(L, 0, 1)$-power smoothness. -/
theorem IsLSmooth.isGeneralizedPowerSmooth {d : ℕ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsLSmooth L F) : IsGeneralizedPowerSmooth L 0 1 F :=
  h.isAffineSmooth.isGeneralizedPowerSmooth

/-- Classical $L$-smoothness implies generalized $(L, 0, 0)$-power smoothness. -/
theorem IsLSmooth.isGeneralizedPowerSmooth_zero {d : ℕ} {L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsLSmooth L F) :
    IsGeneralizedPowerSmooth L 0 0 F :=
  ⟨h.nonneg, le_refl 0, le_refl 0, zero_le_one, h.differentiable, fun x y ↦ by
    simpa only [zero_mul, add_zero] using h.norm_gradient_sub_le x y⟩

/-- Generalized $(L₀, L₁, 1)$-power smoothness reduces to affine $(L₀, L₁)$-smoothness. -/
theorem IsGeneralizedPowerSmooth.isAffineSmooth_of_exponent_one {d : ℕ} {L₀ L₁ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ 1 F) :
    IsAffineSmooth L₀ L₁ F :=
  ⟨h.nonneg_left, h.nonneg_right, h.differentiable, fun x y ↦ by
    simpa only [Real.rpow_one] using h.norm_gradient_sub_le x y⟩

/-- Generalized $(L₀, 0, q)$-power smoothness reduces to classical $L₀$-smoothness. -/
theorem IsGeneralizedPowerSmooth.isLSmooth_of_right_zero {d : ℕ} {L₀ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ 0 q F) :
    IsLSmooth L₀ F :=
  ⟨h.nonneg_left, h.differentiable, fun x y ↦ by
    simpa only [zero_mul, add_zero] using h.norm_gradient_sub_le x y⟩

/-- Generalized $(L₀, L₁, 0)$-power smoothness reduces to classical $(L₀ + L₁)$-smoothness. -/
theorem IsGeneralizedPowerSmooth.isLSmooth_of_exponent_zero {d : ℕ} {L₀ L₁ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ 0 F) :
    IsLSmooth (L₀ + L₁) F :=
  ⟨add_nonneg h.nonneg_left h.nonneg_right, h.differentiable, fun x y ↦ by
    simpa only [Real.rpow_zero, mul_one] using h.norm_gradient_sub_le x y⟩

private lemma differentiable_gradient_of_contDiff_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) :=
  ((InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))).differentiable (by norm_num)

/-- Bridge from PaperLib `Optimization.IsPowerSmooth` (at $q = 0$) to
`Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth`. -/
theorem isGeneralizedPowerSmooth_of_isPowerSmooth {d : ℕ}
    {L₀ L₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : Optimization.IsPowerSmooth 0 L₀ L₁ F) : IsGeneralizedPowerSmooth L₀ L₁ 0 F := by
  have hgen := h.isGeneralizedSmooth
  have hcont : ContDiff ℝ 2 F := hgen.contDiff
  have hdiff_grad : Differentiable ℝ (gradient F) := differentiable_gradient_of_contDiff_two hcont
  refine ⟨h.2.2.1, h.2.2.2.1, le_refl 0, zero_le_one, hcont.differentiable (by norm_num),
    fun x y ↦ ?_⟩
  have hbound : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (gradient F) z‖ ≤ L₀ + L₁ := fun z ↦ by
    have hz := hgen.norm_fderiv_gradient_le z
    rwa [Optimization.powerModulus_apply, Real.rpow_zero, mul_one] at hz
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff_grad z) (fun z _ ↦ hbound z) (Set.mem_univ x) (Set.mem_univ y)
  rwa [Real.rpow_zero, mul_one, norm_sub_rev x y]

/-- Bridge from PaperLib `Optimization.IsPowerSmooth` (when `L₁ = 0`) to
`Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth`. -/
theorem isGeneralizedPowerSmooth_of_isPowerSmooth_of_lp_zero {d : ℕ}
    {q L₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : Optimization.IsPowerSmooth q L₀ 0 F) : IsGeneralizedPowerSmooth L₀ 0 q F := by
  have hgen := h.isGeneralizedSmooth
  have hcont : ContDiff ℝ 2 F := hgen.contDiff
  have hdiff_grad : Differentiable ℝ (gradient F) := differentiable_gradient_of_contDiff_two hcont
  refine ⟨h.2.2.1, le_refl 0, h.1, h.2.1.le, hcont.differentiable (by norm_num), fun x y ↦ ?_⟩
  have hbound : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (gradient F) z‖ ≤ L₀ := fun z ↦ by
    have hz := hgen.norm_fderiv_gradient_le z
    rwa [Optimization.powerModulus_apply, zero_mul, add_zero] at hz
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff_grad z) (fun z _ ↦ hbound z) (Set.mem_univ x) (Set.mem_univ y)
  rwa [zero_mul, add_zero, norm_sub_rev x y]

/-- Converse bridge: any $C^2$ objective satisfying global $(L₀, L₁, q)$-smoothness with $q < 1$
satisfies PaperLib Hessian-norm power smoothness `Optimization.IsPowerSmooth q L₀ L₁ F`. -/
theorem IsGeneralizedPowerSmooth.isPowerSmooth {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hq : q < 1) (hF : ContDiff ℝ 2 F) : Optimization.IsPowerSmooth q L₀ L₁ F := by
  rw [Optimization.isPowerSmooth_iff]
  refine ⟨h.exponent_nonneg, hq, h.nonneg_left, h.nonneg_right,
    (Optimization.isGeneralizedSmooth_iff _ _).mpr ⟨hF, fun x ↦ ?_⟩⟩
  rw [Optimization.powerModulus_apply]
  have hC_nonneg : 0 ≤ L₀ + L₁ * ‖gradient F x‖ ^ q :=
    add_nonneg h.nonneg_left (mul_nonneg h.nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun v ↦ ?_
  have hgrad_diff : DifferentiableAt ℝ (gradient F) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (differentiable_gradient_of_contDiff_two hF) x
  have hray : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hderiv : HasDerivAt (gradient F ∘ fun t : ℝ ↦ x + t • v)
      (fderiv ℝ (gradient F) (x + (0 : ℝ) • v) v) 0 :=
    hgrad_diff.hasFDerivAt.comp_hasDerivAt 0 hray
  have hderiv' : HasDerivAt (fun t : ℝ ↦ gradient F (x + t • v)) (fderiv ℝ (gradient F) x v) 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero] using hderiv
  have htend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (gradient F (x + t • v) - gradient F x)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖fderiv ℝ (gradient F) x v‖) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hderiv').mono_left
      (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)))
    simpa only [slope_def_module, sub_zero, zero_smul, add_zero] using hs.norm
  refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have hstep := h.norm_gradient_sub_le x (x + t • v)
  have hdist : ‖x - (x + t • v)‖ = t * ‖v‖ := by
    rw [show x - (x + t • v) = -(t • v) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos]
  rw [hdist] at hstep
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
  calc t⁻¹ * ‖gradient F (x + t • v) - gradient F x‖
      ≤ t⁻¹ * ((L₀ + L₁ * ‖gradient F x‖ ^ q) * (t * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hstep (inv_pos.mpr ht_pos).le
    _ = (L₀ + L₁ * ‖gradient F x‖ ^ q) * ‖v‖ := by
        rw [mul_left_comm, inv_mul_cancel_left₀ ht_pos.ne']

end SmoothnessAssumptions

/-! ### Stochastic gradients and variance assumptions (Assumptions C.1–C.3) -/

section VarianceAssumptions

/-- A stochastic gradient sequence `g : ℕ → Ω → EuclideanSpace ℝ (Fin d)` along iterates
`x : ℕ → Ω → EuclideanSpace ℝ (Fin d)` adapted to a filtration `ℱ`: `x` is `ℱ`-adapted, each
`g t` is `ℱ (t + 1)`-measurable and square-integrable (`MemLp (g t) 2 ℙ`), and
`ℙ[g t | ℱ t] =ᵐ[ℙ] (fun ω ↦ gradient F (x t ω))`. -/
def IsStochasticGradient {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℕ ms.toMeasurableSpace) : Prop :=
  StronglyAdapted ℱ x ∧ (∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (g t)) ∧
    (∀ t : ℕ, MemLp (g t) 2 ℙ) ∧ ∀ t : ℕ, ℙ[g t | ℱ t] =ᵐ[ℙ] (fun ω ↦ gradient F (x t ω))

/-- Definitional unfolding of `Papers.arxiv_2507_05966.IsStochasticGradient`. -/
theorem isStochasticGradient_def {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℕ ms.toMeasurableSpace) :
    IsStochasticGradient F x g ℱ = (StronglyAdapted ℱ x ∧
      (∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (g t)) ∧ (∀ t : ℕ, MemLp (g t) 2 ℙ) ∧
      ∀ t : ℕ, ℙ[g t | ℱ t] =ᵐ[ℙ] (fun ω ↦ gradient F (x t ω))) := rfl

@[simp, grind =]
theorem isStochasticGradient_iff {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℕ ms.toMeasurableSpace) :
    IsStochasticGradient F x g ℱ ↔ (StronglyAdapted ℱ x ∧
      (∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (g t)) ∧ (∀ t : ℕ, MemLp (g t) 2 ℙ) ∧
      ∀ t : ℕ, ℙ[g t | ℱ t] =ᵐ[ℙ] (fun ω ↦ gradient F (x t ω))) := Iff.rfl

theorem IsStochasticGradient.stronglyAdapted {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : IsStochasticGradient F x g ℱ) :
    StronglyAdapted ℱ x := h.1

theorem IsStochasticGradient.stronglyMeasurable_succ {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : IsStochasticGradient F x g ℱ) (t : ℕ) :
    StronglyMeasurable[ℱ (t + 1)] (g t) := h.2.1 t

theorem IsStochasticGradient.memLp {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : IsStochasticGradient F x g ℱ) (t : ℕ) :
    MemLp (g t) 2 ℙ := h.2.2.1 t

theorem IsStochasticGradient.condExp_ae_eq {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : IsStochasticGradient F x g ℱ) (t : ℕ) :
    ℙ[g t | ℱ t] =ᵐ[ℙ] (fun ω ↦ gradient F (x t ω)) := h.2.2.2 t

/-- **Assumption C.1 (Bounded Variance)**: `0 ≤ σ₀` and
`∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤ σ₀ ^ 2` for all `t : ℕ`. -/
def HasBoundedVariance {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ σ₀ ∧ ∀ t : ℕ, ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤ σ₀ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasBoundedVariance`. -/
theorem hasBoundedVariance_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasBoundedVariance σ₀ F x g =
      (0 ≤ σ₀ ∧ ∀ t : ℕ, ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤ σ₀ ^ 2) := rfl

@[simp, grind =]
theorem hasBoundedVariance_iff {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasBoundedVariance σ₀ F x g ↔
      (0 ≤ σ₀ ∧ ∀ t : ℕ, ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤ σ₀ ^ 2) := Iff.rfl

theorem HasBoundedVariance.nonneg {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasBoundedVariance σ₀ F x g) : 0 ≤ σ₀ := h.1

theorem HasBoundedVariance.integral_sq_le {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasBoundedVariance σ₀ F x g) (t : ℕ) :
    ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤ σ₀ ^ 2 := h.2 t

/-- **Assumption C.2 (Affine Variance)**: `0 ≤ σ₀`, `0 ≤ σ₁`, and
`∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤ σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ`
for all `t : ℕ`. -/
def HasAffineVariance {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ σ₁ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧ ∀ t : ℕ, ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
    σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasAffineVariance`. -/
theorem hasAffineVariance_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ σ₁ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasAffineVariance σ₀ σ₁ F x g = (0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧ ∀ t : ℕ,
      ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
        σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ) := rfl

@[simp, grind =]
theorem hasAffineVariance_iff {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ σ₁ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasAffineVariance σ₀ σ₁ F x g ↔ (0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧ ∀ t : ℕ,
      ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
        σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ) := Iff.rfl

theorem HasAffineVariance.nonneg_left {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasAffineVariance σ₀ σ₁ F x g) : 0 ≤ σ₀ := h.1

theorem HasAffineVariance.nonneg_right {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasAffineVariance σ₀ σ₁ F x g) : 0 ≤ σ₁ := h.2.1

theorem HasAffineVariance.integral_sq_le {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasAffineVariance σ₀ σ₁ F x g) (t : ℕ) :
    ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
      σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ := h.2.2 t

/-- **Assumption C.3 ($p$-Affine Variance)**: `0 ≤ σ₀`, `0 ≤ σ₁`, `0 ≤ p ≤ 2`, and
`∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤ σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ p ∂ℙ`
for all `t : ℕ`. -/
def HasPAffineVariance {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ σ₁ p : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧ 0 ≤ p ∧ p ≤ 2 ∧ ∀ t : ℕ, ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
    σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ p ∂ℙ

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasPAffineVariance`. -/
theorem hasPAffineVariance_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ σ₁ p : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasPAffineVariance σ₀ σ₁ p F x g = (0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧ 0 ≤ p ∧ p ≤ 2 ∧ ∀ t : ℕ,
      ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
        σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ p ∂ℙ) := rfl

@[simp, grind =]
theorem hasPAffineVariance_iff {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ σ₁ p : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasPAffineVariance σ₀ σ₁ p F x g ↔ (0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧ 0 ≤ p ∧ p ≤ 2 ∧ ∀ t : ℕ,
      ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
        σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ p ∂ℙ) := Iff.rfl

theorem HasPAffineVariance.nonneg_left {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPAffineVariance σ₀ σ₁ p F x g) : 0 ≤ σ₀ := h.1

theorem HasPAffineVariance.nonneg_right {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPAffineVariance σ₀ σ₁ p F x g) : 0 ≤ σ₁ := h.2.1

theorem HasPAffineVariance.exponent_nonneg {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPAffineVariance σ₀ σ₁ p F x g) : 0 ≤ p := h.2.2.1

theorem HasPAffineVariance.exponent_le_two {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPAffineVariance σ₀ σ₁ p F x g) : p ≤ 2 := h.2.2.2.1

theorem HasPAffineVariance.integral_sq_le {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPAffineVariance σ₀ σ₁ p F x g) (t : ℕ) :
    ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
      σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ p ∂ℙ := h.2.2.2.2 t

/-- Bounded variance (`σ₀`) implies affine variance (`σ₀, 0`). -/
theorem HasBoundedVariance.hasAffineVariance {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasBoundedVariance σ₀ F x g) : HasAffineVariance σ₀ 0 F x g :=
  ⟨h.nonneg, le_refl 0, fun t ↦ by simpa only [sq, zero_mul, add_zero] using h.integral_sq_le t⟩

/-- Affine variance (`σ₀, σ₁`) implies $2$-affine variance (`σ₀, σ₁, 2`). -/
theorem HasAffineVariance.hasPAffineVariance {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasAffineVariance σ₀ σ₁ F x g) : HasPAffineVariance σ₀ σ₁ 2 F x g :=
  ⟨h.nonneg_left, h.nonneg_right, zero_le_two, le_refl 2, fun t ↦ by
    simpa only [Real.rpow_two] using h.integral_sq_le t⟩

/-- Bounded variance (`σ₀`) implies $2$-affine variance (`σ₀, 0, 2`). -/
theorem HasBoundedVariance.hasPAffineVariance {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasBoundedVariance σ₀ F x g) : HasPAffineVariance σ₀ 0 2 F x g :=
  h.hasAffineVariance.hasPAffineVariance

/-- Bounded variance (`σ₀`) implies $0$-affine variance (`σ₀, 0, 0`). -/
theorem HasBoundedVariance.hasPAffineVariance_zero {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasBoundedVariance σ₀ F x g) : HasPAffineVariance σ₀ 0 0 F x g :=
  ⟨h.nonneg, le_refl 0, le_refl 0, zero_le_two, fun t ↦ by
    simpa only [sq, zero_mul, add_zero] using h.integral_sq_le t⟩

/-- $2$-affine variance (`σ₀, σ₁, 2`) reduces to affine variance (`σ₀, σ₁`). -/
theorem HasPAffineVariance.hasAffineVariance_of_exponent_two {d : ℕ} {Ω : Type*}
    [MeasureSpace Ω] {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (h : HasPAffineVariance σ₀ σ₁ 2 F x g) :
    HasAffineVariance σ₀ σ₁ F x g :=
  ⟨h.nonneg_left, h.nonneg_right, fun t ↦ by
    simpa only [Real.rpow_two] using h.integral_sq_le t⟩

/-- $p$-affine variance (`σ₀, 0, p`) reduces to bounded variance (`σ₀`). -/
theorem HasPAffineVariance.hasBoundedVariance_of_right_zero {d : ℕ} {Ω : Type*}
    [MeasureSpace Ω] {σ₀ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (h : HasPAffineVariance σ₀ 0 p F x g) :
    HasBoundedVariance σ₀ F x g :=
  ⟨h.nonneg_left, fun t ↦ by
    simpa only [sq, zero_mul, add_zero] using h.integral_sq_le t⟩

/-- $0$-affine variance (`σ₀, σ₁, 0`) on a probability space reduces to bounded variance
(`√(σ₀ ^ 2 + σ₁ ^ 2)`). -/
theorem HasPAffineVariance.hasBoundedVariance_of_exponent_zero {d : ℕ} {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] {σ₀ σ₁ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPAffineVariance σ₀ σ₁ 0 F x g) :
    HasBoundedVariance (Real.sqrt (σ₀ ^ 2 + σ₁ ^ 2)) F x g := by
  refine ⟨Real.sqrt_nonneg _, fun t ↦ ?_⟩
  have ht := h.integral_sq_le t
  simp only [Real.rpow_zero, integral_const, probReal_univ, one_smul, mul_one] at ht
  rwa [Real.sq_sqrt (add_nonneg (sq_nonneg σ₀) (sq_nonneg σ₁))]

end VarianceAssumptions

/-! ### Structural convergence conditions (Conditions 1–3) -/

section ConvergenceConditions

/-- **Condition 1 (Pathwise Gradient-Norm Ratio Bound)**: `1 ≤ C₀` and along every sample path `ω`,
`√((∑ t ∈ range T, ‖gradient F (x t ω)‖ ^ 2) / T) ≤`
`C₀ * (∑ t ∈ range T, ‖gradient F (x t ω)‖) / T`. -/
def HasPathwiseGradNormRatioBound {d : ℕ} {Ω : Type*}
    (C₀ : ℝ) (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  1 ≤ C₀ ∧ ∀ ω : Ω, Real.sqrt ((∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ^ 2) / T) ≤
    C₀ * (∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖) / T

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasPathwiseGradNormRatioBound`. -/
theorem hasPathwiseGradNormRatioBound_def {d : ℕ} {Ω : Type*}
    (C₀ : ℝ) (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasPathwiseGradNormRatioBound C₀ T F x = (1 ≤ C₀ ∧ ∀ ω : Ω,
      Real.sqrt ((∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ^ 2) / T) ≤
        C₀ * (∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖) / T) := rfl

@[simp, grind =]
theorem hasPathwiseGradNormRatioBound_iff {d : ℕ} {Ω : Type*}
    (C₀ : ℝ) (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasPathwiseGradNormRatioBound C₀ T F x ↔ (1 ≤ C₀ ∧ ∀ ω : Ω,
      Real.sqrt ((∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ^ 2) / T) ≤
        C₀ * (∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖) / T) := Iff.rfl

theorem HasPathwiseGradNormRatioBound.one_le {d : ℕ} {Ω : Type*}
    {C₀ : ℝ} {T : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPathwiseGradNormRatioBound C₀ T F x) : 1 ≤ C₀ := h.1

theorem HasPathwiseGradNormRatioBound.bound {d : ℕ} {Ω : Type*}
    {C₀ : ℝ} {T : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPathwiseGradNormRatioBound C₀ T F x) (ω : Ω) :
    Real.sqrt ((∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ^ 2) / T) ≤
      C₀ * (∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖) / T := h.2 ω

/-- **Condition 1 (Expected Gradient-Norm Ratio Bound)**: `1 ≤ C₀` and in expectation,
`√((∑ t ∈ range T, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ) / T) ≤`
`C₀ * (∑ t ∈ range T, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ) / T`. -/
def HasExpectedGradNormRatioBound {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (C₀ : ℝ) (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  1 ≤ C₀ ∧ Real.sqrt ((∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ) / T) ≤
    C₀ * (∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ) / T

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasExpectedGradNormRatioBound`. -/
theorem hasExpectedGradNormRatioBound_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (C₀ : ℝ) (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasExpectedGradNormRatioBound C₀ T F x = (1 ≤ C₀ ∧
      Real.sqrt ((∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ) / T) ≤
        C₀ * (∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ) / T) := rfl

@[simp, grind =]
theorem hasExpectedGradNormRatioBound_iff {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (C₀ : ℝ) (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasExpectedGradNormRatioBound C₀ T F x ↔ (1 ≤ C₀ ∧
      Real.sqrt ((∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ) / T) ≤
        C₀ * (∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ) / T) := Iff.rfl

theorem HasExpectedGradNormRatioBound.one_le {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {C₀ : ℝ} {T : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasExpectedGradNormRatioBound C₀ T F x) : 1 ≤ C₀ := h.1

theorem HasExpectedGradNormRatioBound.bound {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {C₀ : ℝ} {T : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasExpectedGradNormRatioBound C₀ T F x) :
    Real.sqrt ((∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ) / T) ≤
      C₀ * (∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ) / T := h.2

/-- On a probability space, pathwise Condition 1 implies expected Condition 1 whenever the
iterate trajectory `x` is deterministic (`∀ t ω₁ ω₂, x t ω₁ = x t ω₂`). -/
theorem HasPathwiseGradNormRatioBound.toExpected_of_deterministic {d : ℕ} {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {C₀ : ℝ} {T : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPathwiseGradNormRatioBound C₀ T F x) (hdet : ∀ t ω₁ ω₂, x t ω₁ = x t ω₂) :
    HasExpectedGradNormRatioBound C₀ T F x := by
  have hne : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have huniv := measure_univ (μ := (ℙ : Measure Ω))
    rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at huniv
    exact zero_ne_one huniv
  obtain ⟨ω₀⟩ := hne
  refine ⟨h.one_le, ?_⟩
  have hint2 : ∀ t, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ = ‖gradient F (x t ω₀)‖ ^ 2 := fun t ↦ by
    have hfn : (fun ω ↦ ‖gradient F (x t ω)‖ ^ 2) = fun _ ↦ ‖gradient F (x t ω₀)‖ ^ 2 :=
      funext fun ω ↦ by rw [hdet t ω ω₀]
    rw [hfn, integral_const, probReal_univ, one_smul]
  have hint1 : ∀ t, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ = ‖gradient F (x t ω₀)‖ := fun t ↦ by
    have hfn : (fun ω ↦ ‖gradient F (x t ω)‖) = fun _ ↦ ‖gradient F (x t ω₀)‖ :=
      funext fun ω ↦ by rw [hdet t ω ω₀]
    rw [hfn, integral_const, probReal_univ, one_smul]
  simp_rw [hint2, hint1]
  exact h.bound ω₀

/-- **Condition 2 (Identically Distributed Update Coordinates)**: at every iteration `t < T`, all
coordinates `j, k : Fin d` of the update ratio `u t · j` have the same law under `ℙ`. -/
def HasIdenticallyDistributedCoords {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (T : ℕ) (u : ℕ → Ω → Fin d → ℝ) : Prop :=
  ∀ t < T, ∀ j k : Fin d, IdentDistrib (fun ω ↦ u t ω j) (fun ω ↦ u t ω k) ℙ ℙ

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasIdenticallyDistributedCoords`. -/
theorem hasIdenticallyDistributedCoords_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (T : ℕ) (u : ℕ → Ω → Fin d → ℝ) : HasIdenticallyDistributedCoords T u =
      (∀ t < T, ∀ j k : Fin d, IdentDistrib (fun ω ↦ u t ω j) (fun ω ↦ u t ω k) ℙ ℙ) := rfl

@[simp, grind =]
theorem hasIdenticallyDistributedCoords_iff {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (T : ℕ) (u : ℕ → Ω → Fin d → ℝ) : HasIdenticallyDistributedCoords T u ↔
      (∀ t < T, ∀ j k : Fin d, IdentDistrib (fun ω ↦ u t ω j) (fun ω ↦ u t ω k) ℙ ℙ) := Iff.rfl

theorem HasIdenticallyDistributedCoords.identDistrib {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {T : ℕ} {u : ℕ → Ω → Fin d → ℝ} (h : HasIdenticallyDistributedCoords T u) {t : ℕ}
    (ht : t < T) (j k : Fin d) :
    IdentDistrib (fun ω ↦ u t ω j) (fun ω ↦ u t ω k) ℙ ℙ := h t ht j k

/-- Under Condition 2, all coordinates `j, k : Fin d` of `u t` have equal expectation for
`t < T`. -/
theorem HasIdenticallyDistributedCoords.integral_eq {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {T : ℕ} {u : ℕ → Ω → Fin d → ℝ} (h : HasIdenticallyDistributedCoords T u) {t : ℕ}
    (ht : t < T) (j k : Fin d) :
    ∫ ω, u t ω j ∂ℙ = ∫ ω, u t ω k ∂ℙ :=
  (h.identDistrib ht j k).integral_eq

/-- Nonnegative correlation between the coordinatewise update ratio `u t · j` and the coordinatewise
gradient magnitude `|gradient F (x t ·) j|` over `t < T` (the exact expectation inequality used in
step `(i)` of Corollary 3.3). -/
def HasUncorrelatedUpdateGrad {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (u : ℕ → Ω → Fin d → ℝ) : Prop :=
  ∀ t < T, ∀ j : Fin d, (∫ ω, u t ω j ∂ℙ) * (∫ ω, |gradient F (x t ω) j| ∂ℙ) ≤
    ∫ ω, u t ω j * |gradient F (x t ω) j| ∂ℙ

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasUncorrelatedUpdateGrad`. -/
theorem hasUncorrelatedUpdateGrad_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → Fin d → ℝ) : HasUncorrelatedUpdateGrad T F x u = (∀ t < T, ∀ j : Fin d,
      (∫ ω, u t ω j ∂ℙ) * (∫ ω, |gradient F (x t ω) j| ∂ℙ) ≤
        ∫ ω, u t ω j * |gradient F (x t ω) j| ∂ℙ) := rfl

@[simp, grind =]
theorem hasUncorrelatedUpdateGrad_iff {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → Fin d → ℝ) : HasUncorrelatedUpdateGrad T F x u ↔ (∀ t < T, ∀ j : Fin d,
      (∫ ω, u t ω j ∂ℙ) * (∫ ω, |gradient F (x t ω) j| ∂ℙ) ≤
        ∫ ω, u t ω j * |gradient F (x t ω) j| ∂ℙ) := Iff.rfl

theorem HasUncorrelatedUpdateGrad.bound {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {T : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → Fin d → ℝ} (h : HasUncorrelatedUpdateGrad T F x u) {t : ℕ} (ht : t < T)
    (j : Fin d) : (∫ ω, u t ω j ∂ℙ) * (∫ ω, |gradient F (x t ω) j| ∂ℙ) ≤
      ∫ ω, u t ω j * |gradient F (x t ω) j| ∂ℙ := h t ht j

/-- **Condition 3 (Gradient $\ell_1 / \ell_2$ Ratio Bound)**: `1 ≤ C₁` and for all `t < T` and
`ω : Ω`,
`(Real.sqrt d / C₁) * ‖gradient F (x t ω)‖ ≤ EuclideanSpace.l1Norm (gradient F (x t ω))`. -/
def HasGradL1L2Ratio {d : ℕ} {Ω : Type*} (C₁ : ℝ) (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  1 ≤ C₁ ∧ ∀ t < T, ∀ ω : Ω,
    (Real.sqrt d / C₁) * ‖gradient F (x t ω)‖ ≤ EuclideanSpace.l1Norm (gradient F (x t ω))

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasGradL1L2Ratio`. -/
theorem hasGradL1L2Ratio_def {d : ℕ} {Ω : Type*} (C₁ : ℝ) (T : ℕ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasGradL1L2Ratio C₁ T F x = (1 ≤ C₁ ∧ ∀ t < T, ∀ ω : Ω,
      (Real.sqrt d / C₁) * ‖gradient F (x t ω)‖ ≤ EuclideanSpace.l1Norm (gradient F (x t ω))) :=
  rfl

@[simp, grind =]
theorem hasGradL1L2Ratio_iff {d : ℕ} {Ω : Type*} (C₁ : ℝ) (T : ℕ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasGradL1L2Ratio C₁ T F x ↔ (1 ≤ C₁ ∧ ∀ t < T, ∀ ω : Ω,
      (Real.sqrt d / C₁) * ‖gradient F (x t ω)‖ ≤ EuclideanSpace.l1Norm (gradient F (x t ω))) :=
  Iff.rfl

theorem HasGradL1L2Ratio.one_le {d : ℕ} {Ω : Type*} {C₁ : ℝ} {T : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasGradL1L2Ratio C₁ T F x) : 1 ≤ C₁ := h.1

theorem HasGradL1L2Ratio.bound {d : ℕ} {Ω : Type*} {C₁ : ℝ} {T : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasGradL1L2Ratio C₁ T F x) {t : ℕ} (ht : t < T) (ω : Ω) :
    (Real.sqrt d / C₁) * ‖gradient F (x t ω)‖ ≤ EuclideanSpace.l1Norm (gradient F (x t ω)) :=
  h.2 t ht ω

end ConvergenceConditions

end Papers.arxiv_2507_05966
