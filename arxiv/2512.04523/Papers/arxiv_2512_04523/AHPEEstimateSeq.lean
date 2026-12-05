module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Thomas Madden, Yang Zheng,
   "An accelerated proximal bundle method for convex optimization", arXiv:2512.04523 (v2),
   https://arxiv.org/abs/2512.04523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04523.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Simplified A-HPE Weights and Estimate-Sequence Convergence

Weight sequence identities (`lemma:seq-relation`, `eq:a-k-bound`, `eq:A-k-recur`, `eq:key-1`) and
the Appendix B estimate-sequence convergence proof (`eq:Gamma-k-def`, `eq:beta-k-def`,
`lemma:affine-maps`, `lemma:inexact-lem`, `eq:key-2`, `thm:monteiro-conv-apx`) for Simplified A-HPE
(`alg:A-HPE-simplified`) from Feng-Yi Liao, Thomas Madden, and Yang Zheng, *An accelerated proximal
bundle method for convex optimization* (`arXiv:2512.04523v2`), following Monteiro and Svaiter
(2013).
-/

public section

noncomputable section

open Finset Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_04523

section WeightSeq

/-- Initial step weight `ahpeStepA 0 = 1`. -/
@[simp]
theorem ahpeStepA_zero : ahpeStepA 0 = 1 := by
  rw [ahpeStepA_def, ahpeCumA_zero]
  norm_num

/-- Nonnegativity `0 ≤ ahpeCumA k` for all `k : ℕ`. -/
theorem ahpeCumA_nonneg (k : ℕ) : 0 ≤ ahpeCumA k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ahpeCumA_succ, ahpeStepA_def]
    have hsqrt : 0 ≤ Real.sqrt (1 + 4 * ahpeCumA k) := Real.sqrt_nonneg _
    linarith

/-- Lower bound `1 ≤ ahpeStepA k` for all `k : ℕ`. -/
theorem one_le_ahpeStepA (k : ℕ) : 1 ≤ ahpeStepA k := by
  rw [ahpeStepA_def]
  have h1 : (1 : ℝ) ≤ 1 + 4 * ahpeCumA k := by linarith [ahpeCumA_nonneg k]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (1 + 4 * ahpeCumA k) := by
    simpa using Real.sqrt_le_sqrt h1
  linarith

/-- Strict positivity `0 < ahpeStepA k` for all `k : ℕ`. -/
theorem ahpeStepA_pos (k : ℕ) : 0 < ahpeStepA k :=
  zero_lt_one.trans_le (one_le_ahpeStepA k)

/-- Strict positivity `0 < ahpeCumA (k + 1)` for all `k : ℕ`. -/
theorem ahpeCumA_succ_pos (k : ℕ) : 0 < ahpeCumA (k + 1) := by
  rw [ahpeCumA_succ]
  linarith [ahpeCumA_nonneg k, ahpeStepA_pos k]

/-- Exact quadratic identity `A_{k+1} = a_k^2` (`lemma:seq-relation`). -/
theorem ahpeCumA_succ_eq_sq (k : ℕ) : ahpeCumA (k + 1) = ahpeStepA k ^ 2 := by
  rw [ahpeCumA_succ, ahpeStepA_def]
  have hrad : 0 ≤ 1 + 4 * ahpeCumA k := by linarith [ahpeCumA_nonneg k]
  set s := Real.sqrt (1 + 4 * ahpeCumA k)
  have hsq : s ^ 2 = 1 + 4 * ahpeCumA k := Real.sq_sqrt hrad
  linarith [show ((1 + s) / 2) ^ 2 = (s ^ 2 + 2 * s + 1) / 4 by ring]

/-- Step-weight lower bound `1 / 2 + √(A_k) ≤ a_k` (`eq:a-k-bound`). -/
theorem half_add_sqrt_ahpeCumA_le_ahpeStepA (k : ℕ) :
    1 / 2 + Real.sqrt (ahpeCumA k) ≤ ahpeStepA k := by
  rw [ahpeStepA_def]
  have hsqrt : 2 * Real.sqrt (ahpeCumA k) ≤ Real.sqrt (1 + 4 * ahpeCumA k) := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * Real.sqrt (ahpeCumA k) by positivity), mul_pow,
      Real.sq_sqrt (ahpeCumA_nonneg k)]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Square-root recurrence `√(A_k) + 1 / 2 ≤ √(A_{k+1})` (`eq:A-k-recur`). -/
theorem sqrt_ahpeCumA_add_half_le (k : ℕ) :
    Real.sqrt (ahpeCumA k) + 1 / 2 ≤ Real.sqrt (ahpeCumA (k + 1)) := by
  rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt (ahpeCumA k) + 1 / 2 by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [add_sq, Real.sq_sqrt (ahpeCumA_nonneg k), ahpeCumA_succ]
  linarith [half_add_sqrt_ahpeCumA_le_ahpeStepA k]

/-- Linear lower bound `k / 2 ≤ √(A_k)` (`eq:A-k-recur`). -/
theorem half_mul_le_sqrt_ahpeCumA (k : ℕ) : (k : ℝ) / 2 ≤ Real.sqrt (ahpeCumA k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := sqrt_ahpeCumA_add_half_le k
    rw [Nat.cast_add, Nat.cast_one]
    linarith

/-- Quadratic growth lower bound `k^2 / 4 ≤ A_k` (`eq:key-1`). -/
theorem sq_div_four_le_ahpeCumA (k : ℕ) : (k : ℝ) ^ 2 / 4 ≤ ahpeCumA k := by
  have h := half_mul_le_sqrt_ahpeCumA k
  have hsq : ((k : ℝ) / 2) ^ 2 ≤ Real.sqrt (ahpeCumA k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  rw [Real.sq_sqrt (ahpeCumA_nonneg k)] at hsq
  linarith [show ((k : ℝ) / 2) ^ 2 = (k : ℝ) ^ 2 / 4 by ring]

end WeightSeq

section EstimateSeq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Individual affine lower bound $\gamma_{k+1}(u)$ (`eq:Gamma-k-def`). -/
@[expose] def ahpeLinearMinorant (f : E → ℝ) (x v : ℕ → E) (eps : ℕ → ℝ) (k : ℕ) (u : E) : ℝ :=
  f (x (k + 1)) + ⟪v k, u - x (k + 1)⟫ - eps (k + 1)

/-- Definitional unfolding of `ahpeLinearMinorant`. -/
theorem ahpeLinearMinorant_def (f : E → ℝ) (x v : ℕ → E) (eps : ℕ → ℝ) (k : ℕ) (u : E) :
    ahpeLinearMinorant f x v eps k u = f (x (k + 1)) + ⟪v k, u - x (k + 1)⟫ - eps (k + 1) := rfl

/-- Aggregated affine model $\Gamma_k$ (`eq:Gamma-k-def`). -/
@[expose] def ahpeAggModel (f : E → ℝ) (x v : ℕ → E) (eps : ℕ → ℝ) : ℕ → E → ℝ
  | 0, _ => 0
  | k + 1, u =>
    (ahpeCumA k / ahpeCumA (k + 1)) * ahpeAggModel f x v eps k u +
      (ahpeStepA k / ahpeCumA (k + 1)) * ahpeLinearMinorant f x v eps k u

/-- Base case `ahpeAggModel f x v eps 0 u = 0`. -/
@[simp]
theorem ahpeAggModel_zero (f : E → ℝ) (x v : ℕ → E) (eps : ℕ → ℝ) (u : E) :
    ahpeAggModel f x v eps 0 u = 0 := rfl

/-- Recursive step of `ahpeAggModel`. -/
theorem ahpeAggModel_succ (f : E → ℝ) (x v : ℕ → E) (eps : ℕ → ℝ) (k : ℕ) (u : E) :
    ahpeAggModel f x v eps (k + 1) u =
      (ahpeCumA k / ahpeCumA (k + 1)) * ahpeAggModel f x v eps k u +
        (ahpeStepA k / ahpeCumA (k + 1)) * ahpeLinearMinorant f x v eps k u := rfl

/-- Accumulated slope vector $s_k = \sum_{i < k} a_i v_i$. -/
@[expose] def ahpeSlopeSum (v : ℕ → E) (k : ℕ) : E :=
  ∑ i ∈ range k, ahpeStepA i • v i

/-- Base case `ahpeSlopeSum v 0 = 0`. -/
@[simp]
theorem ahpeSlopeSum_zero (v : ℕ → E) : ahpeSlopeSum v 0 = 0 := by
  simp [ahpeSlopeSum]

/-- Inductive step `ahpeSlopeSum v (k + 1) = ahpeSlopeSum v k + ahpeStepA k • v k`. -/
theorem ahpeSlopeSum_succ (v : ℕ → E) (k : ℕ) :
    ahpeSlopeSum v (k + 1) = ahpeSlopeSum v k + ahpeStepA k • v k := by
  simp [ahpeSlopeSum, sum_range_succ]

/-- Accumulated scalar intercept $c_k$. -/
@[expose] def ahpeConstSum (f : E → ℝ) (x v : ℕ → E) (eps : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, ahpeStepA i * (f (x (i + 1)) - ⟪v i, x (i + 1)⟫ - eps (i + 1))

/-- Base case `ahpeConstSum f x v eps 0 = 0`. -/
@[simp]
theorem ahpeConstSum_zero (f : E → ℝ) (x v : ℕ → E) (eps : ℕ → ℝ) :
    ahpeConstSum f x v eps 0 = 0 := by
  simp [ahpeConstSum]

/-- Inductive step `ahpeConstSum f x v eps (k + 1)`. -/
theorem ahpeConstSum_succ (f : E → ℝ) (x v : ℕ → E) (eps : ℕ → ℝ) (k : ℕ) :
    ahpeConstSum f x v eps (k + 1) =
      ahpeConstSum f x v eps k +
        ahpeStepA k * (f (x (k + 1)) - ⟪v k, x (k + 1)⟫ - eps (k + 1)) := by
  simp [ahpeConstSum, sum_range_succ]

/-- Estimate-sequence gap $\beta_k$ (`eq:beta-k-def`). -/
@[expose] def ahpeGapBeta (f : E → ℝ) (ρ : ℝ) (x z v : ℕ → E) (eps : ℕ → ℝ) (k : ℕ) : ℝ :=
  (ahpeCumA k * ahpeAggModel f x v eps k (z k) + ρ / 2 * ‖z k - z 0‖ ^ 2) - ahpeCumA k * f (x k)

/-- Definitional unfolding of `ahpeGapBeta`. -/
theorem ahpeGapBeta_def (f : E → ℝ) (ρ : ℝ) (x z v : ℕ → E) (eps : ℕ → ℝ) (k : ℕ) :
    ahpeGapBeta f ρ x z v eps k =
      (ahpeCumA k * ahpeAggModel f x v eps k (z k) + ρ / 2 * ‖z k - z 0‖ ^ 2) -
        ahpeCumA k * f (x k) := rfl

/-- `lemma:affine-maps`(a): $\gamma_{k+1}(u) \le f(u)$ for all $u \in E$. -/
theorem ahpeLinearMinorant_le {f : E → ℝ} {ρ : ℝ} {x y z v : ℕ → E} {eps : ℕ → ℝ}
    (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) (k : ℕ) (u : E) :
    ahpeLinearMinorant f x v eps k u ≤ f u :=
  mem_realEpsSubdiff_iff.mp (hseq.v_mem_epsSubdiff k) u

/-- `lemma:affine-maps`(b): $A_k \Gamma_k(u) \le A_k f(u)$ for all $k \ge 0$ and $u \in E$. -/
theorem ahpeCumA_mul_ahpeAggModel_le {f : E → ℝ} {ρ : ℝ} {x y z v : ℕ → E} {eps : ℕ → ℝ}
    (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) (k : ℕ) (u : E) :
    ahpeCumA k * ahpeAggModel f x v eps k u ≤ ahpeCumA k * f u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hApos := (ahpeCumA_succ_pos k).ne'
    have hstep : ahpeCumA (k + 1) * ahpeAggModel f x v eps (k + 1) u =
        ahpeCumA k * ahpeAggModel f x v eps k u +
          ahpeStepA k * ahpeLinearMinorant f x v eps k u := by
      rw [ahpeAggModel_succ]
      calc ahpeCumA (k + 1) * ((ahpeCumA k / ahpeCumA (k + 1)) * ahpeAggModel f x v eps k u +
              (ahpeStepA k / ahpeCumA (k + 1)) * ahpeLinearMinorant f x v eps k u)
          = (ahpeCumA (k + 1) * (ahpeCumA k / ahpeCumA (k + 1))) * ahpeAggModel f x v eps k u +
              (ahpeCumA (k + 1) * (ahpeStepA k / ahpeCumA (k + 1))) *
                ahpeLinearMinorant f x v eps k u := by ring
        _ = ahpeCumA k * ahpeAggModel f x v eps k u +
              ahpeStepA k * ahpeLinearMinorant f x v eps k u := by
            rw [mul_div_cancel₀ _ hApos, mul_div_cancel₀ _ hApos]
    rw [hstep, ahpeCumA_succ, add_mul]
    exact add_le_add ih (mul_le_mul_of_nonneg_left (ahpeLinearMinorant_le hseq k u)
      (ahpeStepA_pos k).le)

/-- `lemma:affine-maps`(b): $\Gamma_k(u) \le f(u)$ for all $k \ge 1$ and $u \in E$. -/
theorem ahpeAggModel_le {f : E → ℝ} {ρ : ℝ} {x y z v : ℕ → E} {eps : ℕ → ℝ}
    (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) {k : ℕ} (hk : 1 ≤ k) (u : E) :
    ahpeAggModel f x v eps k u ≤ f u := by
  have hAk_pos : 0 < ahpeCumA k := by
    cases k with
    | zero => omega
    | succ m => exact ahpeCumA_succ_pos m
  exact le_of_mul_le_mul_left (ahpeCumA_mul_ahpeAggModel_le hseq k u) hAk_pos

/-- Affine decomposition $A_k \Gamma_k(u) = \langle s_k, u \rangle + c_k$ (`eq:Gamma-k-affine`). -/
theorem ahpeCumA_mul_ahpeAggModel_eq (f : E → ℝ) (x v : ℕ → E) (eps : ℕ → ℝ) (k : ℕ) (u : E) :
    ahpeCumA k * ahpeAggModel f x v eps k u =
      ⟪ahpeSlopeSum v k, u⟫ + ahpeConstSum f x v eps k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hApos := (ahpeCumA_succ_pos k).ne'
    have hstep : ahpeCumA (k + 1) * ahpeAggModel f x v eps (k + 1) u =
        ahpeCumA k * ahpeAggModel f x v eps k u +
          ahpeStepA k * ahpeLinearMinorant f x v eps k u := by
      rw [ahpeAggModel_succ]
      calc ahpeCumA (k + 1) * ((ahpeCumA k / ahpeCumA (k + 1)) * ahpeAggModel f x v eps k u +
              (ahpeStepA k / ahpeCumA (k + 1)) * ahpeLinearMinorant f x v eps k u)
          = (ahpeCumA (k + 1) * (ahpeCumA k / ahpeCumA (k + 1))) * ahpeAggModel f x v eps k u +
              (ahpeCumA (k + 1) * (ahpeStepA k / ahpeCumA (k + 1))) *
                ahpeLinearMinorant f x v eps k u := by ring
        _ = ahpeCumA k * ahpeAggModel f x v eps k u +
              ahpeStepA k * ahpeLinearMinorant f x v eps k u := by
            rw [mul_div_cancel₀ _ hApos, mul_div_cancel₀ _ hApos]
    rw [hstep, ih]
    simp only [ahpeSlopeSum_succ, ahpeConstSum_succ, inner_add_left,
      real_inner_smul_left, ahpeLinearMinorant_def, inner_sub_right]
    ring

/-- Unwrapped mirror representation $z_k = z_0 - \rho^{-1} s_k$ (`eq:unwrap`). -/
theorem ahpe_z_eq_sub_smul_slopeSum {f : E → ℝ} {ρ : ℝ} {x y z v : ℕ → E} {eps : ℕ → ℝ}
    (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) (k : ℕ) :
    z k = z 0 - ρ⁻¹ • ahpeSlopeSum v k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hyx : y k - x (k + 1) = ρ⁻¹ • v k := by
      rw [hseq.x_succ_eq k]
      abel
    rw [hseq.z_succ_eq k, ih, hyx]
    simp only [ahpeSlopeSum_succ, smul_add, smul_smul, mul_comm (ahpeStepA k) ρ⁻¹]
    abel

/-- `lemma:affine-maps`(c) & (d): quadratic identity around the minimizer $z_k$:
$A_k \Gamma_k(u) + \frac{\rho}{2}\|u - z_0\|^2 =
\bigl(A_k \Gamma_k(z_k) + \frac{\rho}{2}\|z_k - z_0\|^2\bigr) + \frac{\rho}{2}\|u - z_k\|^2$. -/
theorem ahpe_aggModel_quad_identity {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {x y z v : ℕ → E}
    {eps : ℕ → ℝ} (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) (k : ℕ) (u : E) :
    ahpeCumA k * ahpeAggModel f x v eps k u + ρ / 2 * ‖u - z 0‖ ^ 2 =
      (ahpeCumA k * ahpeAggModel f x v eps k (z k) + ρ / 2 * ‖z k - z 0‖ ^ 2) +
        ρ / 2 * ‖u - z k‖ ^ 2 := by
  rw [ahpeCumA_mul_ahpeAggModel_eq f x v eps k u,
    ahpeCumA_mul_ahpeAggModel_eq f x v eps k (z k)]
  have hz : ahpeSlopeSum v k = ρ • (z 0 - z k) := by
    rw [ahpe_z_eq_sub_smul_slopeSum hseq k, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hρ.ne',
      one_smul]
  have hlin : ⟪ahpeSlopeSum v k, u⟫ - ⟪ahpeSlopeSum v k, z k⟫ = -ρ * ⟪z k - z 0, u - z k⟫ := by
    rw [← inner_sub_right, hz]
    have hneg : z 0 - z k = -(z k - z 0) := by abel
    rw [hneg, smul_neg, inner_neg_left, real_inner_smul_left]
    ring
  have hnorm := norm_sub_sq_expand u (z k) (z 0)
  linear_combination hlin + ρ / 2 * hnorm

/-- `lemma:affine-maps`(c): $z_k$ minimizes
$u \mapsto A_k \Gamma_k(u) + \frac{\rho}{2}\|u - z_0\|^2$ over $E$. -/
theorem ahpe_aggModel_isMinOn {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {x y z v : ℕ → E}
    {eps : ℕ → ℝ} (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) (k : ℕ) :
    IsMinOn (fun u : E ↦ ahpeCumA k * ahpeAggModel f x v eps k u + ρ / 2 * ‖u - z 0‖ ^ 2)
      univ (z k) := by
  intro u _
  dsimp only [IsMinOn, mem_ofPred_eq]
  rw [ahpe_aggModel_quad_identity hρ hseq k u]
  exact le_add_of_nonneg_right (by positivity)

/-- Infimum characterization of the estimate-sequence gap (`eq:beta-k-def`):
$\beta_k = \inf_{u \in E}\bigl(A_k \Gamma_k(u) + \frac{\rho}{2}\|u - z_0\|^2\bigr) - A_k f(x_k)$. -/
theorem ahpeGapBeta_eq_sInf {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {x y z v : ℕ → E}
    {eps : ℕ → ℝ} (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) (k : ℕ) :
    ahpeGapBeta f ρ x z v eps k =
      sInf (range fun u : E ↦ ahpeCumA k * ahpeAggModel f x v eps k u + ρ / 2 * ‖u - z 0‖ ^ 2) -
        ahpeCumA k * f (x k) := by
  have hmin := ahpe_aggModel_isMinOn hρ hseq k
  have hb : BddBelow (range fun u : E ↦
      ahpeCumA k * ahpeAggModel f x v eps k u + ρ / 2 * ‖u - z 0‖ ^ 2) :=
    ⟨_, fun _ ⟨u, hu⟩ ↦ by rw [← hu]; exact hmin (mem_univ u)⟩
  have hinf : sInf (range fun u : E ↦
      ahpeCumA k * ahpeAggModel f x v eps k u + ρ / 2 * ‖u - z 0‖ ^ 2) =
      ahpeCumA k * ahpeAggModel f x v eps k (z k) + ρ / 2 * ‖z k - z 0‖ ^ 2 :=
    le_antisymm (csInf_le hb ⟨z k, rfl⟩)
      (le_csInf (range_nonempty _) fun _ ⟨u, hu⟩ ↦ by rw [← hu]; exact hmin (mem_univ u))
  rw [ahpeGapBeta_def, hinf]

/-- `lemma:inexact-lem` (Monteiro–Svaiter Lemma 3.3): equivalence between the relative error bound
`‖ρ⁻¹ g + ỹ - x̃‖^2 + (2 / ρ) ε ≤ ‖x̃ - ỹ‖^2` and nonnegativity of the regularized linear
form `⟪g, u - ỹ⟫ - ε + (ρ / 2) ‖u - x̃‖^2 ≥ 0` for all `u ∈ E`. -/
theorem inexact_subdiff_quadratic_iff {xTilde yTilde g : E} {ρ eps : ℝ} (hρ : 0 < ρ) :
    ‖ρ⁻¹ • g + yTilde - xTilde‖ ^ 2 + 2 / ρ * eps ≤ ‖xTilde - yTilde‖ ^ 2 ↔
      ∀ u : E, 0 ≤ ⟪g, u - yTilde⟫ - eps + ρ / 2 * ‖u - xTilde‖ ^ 2 := by
  have hquad (u : E) :
      ⟪g, u - yTilde⟫ - eps + ρ / 2 * ‖u - xTilde‖ ^ 2 =
        ρ / 2 * ‖u - (xTilde - ρ⁻¹ • g)‖ ^ 2 +
          ρ / 2 * (‖xTilde - yTilde‖ ^ 2 - ‖ρ⁻¹ • g + yTilde - xTilde‖ ^ 2 - 2 / ρ * eps) := by
    have hv1 : u - xTilde = (u - (xTilde - ρ⁻¹ • g)) - ρ⁻¹ • g := by abel
    have hv2 : ρ⁻¹ • g + yTilde - xTilde = -(xTilde - yTilde) + ρ⁻¹ • g := by abel
    have hgu : ⟪g, u - yTilde⟫ = ⟪g, u - xTilde⟫ + ⟪g, xTilde - yTilde⟫ := by
      have : u - yTilde = (u - xTilde) + (xTilde - yTilde) := by abel
      rw [this, inner_add_right]
    rw [hgu, hv1, hv2, norm_sub_sq_real, norm_add_sq_real, norm_neg, inner_sub_right,
      inner_neg_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (xTilde - yTilde) g, real_inner_comm (u - (xTilde - ρ⁻¹ • g)) g,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
    have hinv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
    have hinv2 : ρ * (ρ⁻¹ ^ 2) = ρ⁻¹ := by
      calc ρ * (ρ⁻¹ ^ 2) = (ρ * ρ⁻¹) * ρ⁻¹ := by ring
        _ = ρ⁻¹ := by rw [hinv, one_mul]
    have hinv3 : ρ * (2 / ρ * eps) = 2 * eps := by
      calc ρ * (2 / ρ * eps) = (ρ / ρ) * (2 * eps) := by ring
        _ = 2 * eps := by rw [div_self hρ.ne', one_mul]
    linear_combination (-⟪u - (xTilde - ρ⁻¹ • g), g⟫ +
      (ρ⁻¹ - 1) * ⟪xTilde - yTilde, g⟫) * hinv +
      (‖g‖ ^ 2 - ⟪xTilde - yTilde, g⟫) * hinv2 + (1 / 2) * hinv3
  constructor
  · intro hle u
    rw [hquad u]
    have h1 : 0 ≤ ρ / 2 * ‖u - (xTilde - ρ⁻¹ • g)‖ ^ 2 := by positivity
    have h2 : 0 ≤ ρ / 2 *
        (‖xTilde - yTilde‖ ^ 2 - ‖ρ⁻¹ • g + yTilde - xTilde‖ ^ 2 - 2 / ρ * eps) := by
      apply mul_nonneg (by positivity)
      linarith
    linarith
  · intro hall
    have h0 := hall (xTilde - ρ⁻¹ • g)
    rw [hquad (xTilde - ρ⁻¹ • g), sub_self, norm_zero] at h0
    have hpos : 0 < ρ / 2 := by positivity
    have hnonneg : 0 ≤ ‖xTilde - yTilde‖ ^ 2 - ‖ρ⁻¹ • g + yTilde - xTilde‖ ^ 2 - 2 / ρ * eps := by
      nlinarith
    linarith

/-- `lemma:inexact-lem` (`eq:inexact-equiv`): equivalence between nonnegativity of the infimum
`0 ≤ sInf (range fun u : E ↦ ⟪g, u - yTilde⟫ - eps + ρ / 2 * ‖u - xTilde‖ ^ 2)` and pointwise
nonnegativity for all `u : E`. -/
theorem inexact_subdiff_sInf_nonneg_iff {xTilde yTilde g : E} {ρ eps : ℝ} (hρ : 0 < ρ) :
    0 ≤ sInf (range fun u : E ↦ ⟪g, u - yTilde⟫ - eps + ρ / 2 * ‖u - xTilde‖ ^ 2) ↔
      ∀ u : E, 0 ≤ ⟪g, u - yTilde⟫ - eps + ρ / 2 * ‖u - xTilde‖ ^ 2 := by
  let c : ℝ := ρ / 2 * (‖xTilde - yTilde‖ ^ 2 - ‖ρ⁻¹ • g + yTilde - xTilde‖ ^ 2) - eps
  have hbound :
      ‖ρ⁻¹ • g + yTilde - xTilde‖ ^ 2 + 2 / ρ * (eps + c) ≤ ‖xTilde - yTilde‖ ^ 2 := by
    have hmul : 2 / ρ * (eps + c) = ‖xTilde - yTilde‖ ^ 2 - ‖ρ⁻¹ • g + yTilde - xTilde‖ ^ 2 := by
      have heps : eps + c = ρ / 2 * (‖xTilde - yTilde‖ ^ 2 - ‖ρ⁻¹ • g + yTilde - xTilde‖ ^ 2) := by
        dsimp [c]
        ring
      rw [heps]
      field_simp [hρ.ne']
    linarith
  have hlow : ∀ u : E, c ≤ ⟪g, u - yTilde⟫ - eps + ρ / 2 * ‖u - xTilde‖ ^ 2 := by
    intro u
    have hu := (inexact_subdiff_quadratic_iff (eps := eps + c) hρ).mp hbound u
    linarith
  have hb : BddBelow (range fun u : E ↦ ⟪g, u - yTilde⟫ - eps + ρ / 2 * ‖u - xTilde‖ ^ 2) :=
    ⟨c, by rintro _ ⟨u, rfl⟩; exact hlow u⟩
  constructor
  · intro hinf u
    exact hinf.trans (csInf_le hb (mem_range_self u))
  · intro hall
    exact le_csInf (range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact hall u)

/-- `lemma:inexact-lem` (`eq:inexact-crit` ↔ `eq:inexact-equiv`): equivalence between the relative
error bound and nonnegativity of the infimum. -/
theorem inexact_subdiff_quadratic_sInf_iff {xTilde yTilde g : E} {ρ eps : ℝ} (hρ : 0 < ρ) :
    ‖ρ⁻¹ • g + yTilde - xTilde‖ ^ 2 + 2 / ρ * eps ≤ ‖xTilde - yTilde‖ ^ 2 ↔
      0 ≤ sInf (range fun u : E ↦ ⟪g, u - yTilde⟫ - eps + ρ / 2 * ‖u - xTilde‖ ^ 2) :=
  (inexact_subdiff_quadratic_iff hρ).trans (inexact_subdiff_sInf_nonneg_iff hρ).symm

/-- Consequence of `lemma:inexact-lem` along Simplified A-HPE iterates (`eq:nonnegative`):
`0 ≤ ⟪v_k, u - x_{k+1}⟫ - ε_{k+1} + (ρ / 2) ‖u - y_k‖^2` for all `u : E`. -/
theorem ahpe_inexact_step_nonneg {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {x y z v : ℕ → E}
    {eps : ℕ → ℝ} (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) (k : ℕ) (u : E) :
    0 ≤ ⟪v k, u - x (k + 1)⟫ - eps (k + 1) + ρ / 2 * ‖u - y k‖ ^ 2 := by
  refine (inexact_subdiff_quadratic_iff hρ).mp ?_ u
  have hzero : ρ⁻¹ • v k + x (k + 1) - y k = 0 := by
    rw [hseq.x_succ_eq k]
    abel
  rw [hzero, norm_zero]
  have heps := hseq.eps_bound k
  have hinv : 2 / ρ * eps (k + 1) ≤ ‖x (k + 1) - y k‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ]
    linarith
  have hsym : ‖x (k + 1) - y k‖ ^ 2 = ‖y k - x (k + 1)‖ ^ 2 := by rw [norm_sub_rev]
  linarith

/-- Initial estimate-sequence gap `ahpeGapBeta f ρ x z v eps 0 = 0`. -/
theorem ahpeGapBeta_zero {f : E → ℝ} {ρ : ℝ} {x y z v : ℕ → E} {eps : ℕ → ℝ}
    (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) :
    ahpeGapBeta f ρ x z v eps 0 = 0 := by
  simp [ahpeGapBeta_def, hseq.z_zero]

/-- Monotonicity `β_k ≤ β_{k+1}` of the estimate-sequence gap (`Appendix B.2`). -/
theorem ahpeGapBeta_mono {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {x y z v : ℕ → E} {eps : ℕ → ℝ}
    (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) (k : ℕ) :
    ahpeGapBeta f ρ x z v eps k ≤ ahpeGapBeta f ρ x z v eps (k + 1) := by
  have hApos := (ahpeCumA_succ_pos k).ne'
  set u := z (k + 1)
  set uTilde := (ahpeCumA k / ahpeCumA (k + 1)) • x k + (ahpeStepA k / ahpeCumA (k + 1)) • u
  have huDiff : uTilde - y k = (ahpeStepA k / ahpeCumA (k + 1)) • (u - z k) := by
    dsimp [uTilde]
    rw [hseq.y_eq k]
    calc (ahpeCumA k / ahpeCumA (k + 1)) • x k + (ahpeStepA k / ahpeCumA (k + 1)) • u -
          ((ahpeCumA k / ahpeCumA (k + 1)) • x k + (ahpeStepA k / ahpeCumA (k + 1)) • z k)
        = (ahpeStepA k / ahpeCumA (k + 1)) • u - (ahpeStepA k / ahpeCumA (k + 1)) • z k := by
          abel
      _ = (ahpeStepA k / ahpeCumA (k + 1)) • (u - z k) := by
          rw [smul_sub]
  have hlinComb : ahpeStepA k * ahpeLinearMinorant f x v eps k u +
      ahpeCumA k * ahpeLinearMinorant f x v eps k (x k) =
        ahpeCumA (k + 1) * ahpeLinearMinorant f x v eps k uTilde := by
    have hvec : ahpeStepA k • (u - x (k + 1)) + ahpeCumA k • (x k - x (k + 1)) =
        ahpeCumA (k + 1) • (uTilde - x (k + 1)) := by
      dsimp [uTilde]
      have hsum : ahpeCumA k + ahpeStepA k = ahpeCumA (k + 1) := (ahpeCumA_succ k).symm
      calc ahpeStepA k • (u - x (k + 1)) + ahpeCumA k • (x k - x (k + 1))
          = ahpeCumA k • x k + ahpeStepA k • u - (ahpeCumA k + ahpeStepA k) • x (k + 1) := by
              module
        _ = ahpeCumA (k + 1) •
              ((ahpeCumA k / ahpeCumA (k + 1)) • x k + (ahpeStepA k / ahpeCumA (k + 1)) • u -
                x (k + 1)) := by
              rw [hsum, smul_sub, smul_add, smul_smul, smul_smul,
                mul_div_cancel₀ _ hApos, mul_div_cancel₀ _ hApos]
    simp only [ahpeLinearMinorant_def]
    calc ahpeStepA k * (f (x (k + 1)) + ⟪v k, u - x (k + 1)⟫ - eps (k + 1)) +
          ahpeCumA k * (f (x (k + 1)) + ⟪v k, x k - x (k + 1)⟫ - eps (k + 1))
        = (ahpeCumA k + ahpeStepA k) * (f (x (k + 1)) - eps (k + 1)) +
            ⟪v k, ahpeStepA k • (u - x (k + 1)) + ahpeCumA k • (x k - x (k + 1))⟫ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          ring
      _ = ahpeCumA (k + 1) * (f (x (k + 1)) + ⟪v k, uTilde - x (k + 1)⟫ - eps (k + 1)) := by
          rw [hvec, real_inner_smul_right, ← ahpeCumA_succ]
          ring
  have hnormRel : ρ / 2 * ‖u - z k‖ ^ 2 = ρ * ahpeCumA (k + 1) / 2 * ‖uTilde - y k‖ ^ 2 := by
    rw [huDiff, norm_smul,
      Real.norm_of_nonneg (div_nonneg (ahpeStepA_pos k).le (ahpeCumA_succ_pos k).le),
      mul_pow, div_pow, ahpeCumA_succ_eq_sq k]
    have haNe : ahpeStepA k ≠ 0 := (ahpeStepA_pos k).ne'
    have haSqNe : ahpeStepA k ^ 2 ≠ 0 := pow_ne_zero 2 haNe
    field_simp
  have hmodelStep : ahpeCumA (k + 1) * ahpeAggModel f x v eps (k + 1) u + ρ / 2 * ‖u - z 0‖ ^ 2 =
      ahpeStepA k * ahpeLinearMinorant f x v eps k u +
        (ahpeCumA k * ahpeAggModel f x v eps k u + ρ / 2 * ‖u - z 0‖ ^ 2) := by
    rw [ahpeAggModel_succ]
    calc ahpeCumA (k + 1) * ((ahpeCumA k / ahpeCumA (k + 1)) * ahpeAggModel f x v eps k u +
            (ahpeStepA k / ahpeCumA (k + 1)) * ahpeLinearMinorant f x v eps k u) +
          ρ / 2 * ‖u - z 0‖ ^ 2
        = ahpeStepA k * ahpeLinearMinorant f x v eps k u +
            ((ahpeCumA (k + 1) * (ahpeCumA k / ahpeCumA (k + 1))) *
              ahpeAggModel f x v eps k u + ρ / 2 * ‖u - z 0‖ ^ 2) := by
          have : ahpeCumA (k + 1) * (ahpeStepA k / ahpeCumA (k + 1)) = ahpeStepA k :=
            mul_div_cancel₀ _ hApos
          linear_combination ahpeLinearMinorant f x v eps k u * this
      _ = ahpeStepA k * ahpeLinearMinorant f x v eps k u +
            (ahpeCumA k * ahpeAggModel f x v eps k u + ρ / 2 * ‖u - z 0‖ ^ 2) := by
          rw [mul_div_cancel₀ _ hApos]
  have hmin_xk : ahpeLinearMinorant f x v eps k (x k) ≤ f (x k) :=
    ahpeLinearMinorant_le hseq k (x k)
  have hstep_pos :
      f (x (k + 1)) ≤ ahpeLinearMinorant f x v eps k uTilde + ρ / 2 * ‖uTilde - y k‖ ^ 2 := by
    have h0 := ahpe_inexact_step_nonneg hρ hseq k uTilde
    rw [ahpeLinearMinorant_def]
    linarith
  have hquad := ahpe_aggModel_quad_identity hρ hseq k u
  have hA_nonneg := ahpeCumA_nonneg k
  have hA1_nonneg := (ahpeCumA_succ_pos k).le
  simp only [ahpeGapBeta_def, u] at hmodelStep hquad ⊢
  nlinarith

/-- Nonnegativity `0 ≤ β_k` for all `k : ℕ`. -/
theorem ahpeGapBeta_nonneg {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {x y z v : ℕ → E} {eps : ℕ → ℝ}
    (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) (k : ℕ) :
    0 ≤ ahpeGapBeta f ρ x z v eps k := by
  induction k with
  | zero => simp [ahpeGapBeta_zero hseq]
  | succ k ih => exact ih.trans (ahpeGapBeta_mono hρ hseq k)

/-- Key estimate-sequence inequality (`eq:key-2`):
`A_k f(x_k) + (ρ / 2) ‖u - z_k‖^2 ≤ A_k f(u) + (ρ / 2) ‖u - z_0‖^2` for all `u : E`. -/
theorem ahpe_estimate_seq_bound {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {x y z v : ℕ → E}
    {eps : ℕ → ℝ} (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) (k : ℕ) (u : E) :
    ahpeCumA k * f (x k) + ρ / 2 * ‖u - z k‖ ^ 2 ≤
      ahpeCumA k * f u + ρ / 2 * ‖u - z 0‖ ^ 2 := by
  have hbeta := ahpeGapBeta_nonneg hρ hseq k
  have hquad := ahpe_aggModel_quad_identity hρ hseq k u
  have hub := ahpeCumA_mul_ahpeAggModel_le hseq k u
  rw [ahpeGapBeta_def] at hbeta
  linarith

/-- **Convergence of Simplified A-HPE via Estimate Sequences** (`thm:monteiro-conv-apx`,
Appendix B): direct derivation of `f (x k) - optVal f ≤ 2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2
/ k ^ 2` from the key estimate-sequence bound `ahpe_estimate_seq_bound` (`eq:key-2`) and
`sq_div_four_le_ahpeCumA` (`eq:key-1`). -/
theorem simplified_ahpe_convergence_of_estimate_seq {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hS : (optSet f).Nonempty) {x y z v : ℕ → E} {eps : ℕ → ℝ}
    (hseq : IsSimplifiedAHPESeq f ρ x y z v eps) {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - optVal f ≤ 2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hk)
  have ⟨x₀Star, hx₀Star⟩ := hS
  have hsub : 0 ≤ f (x k) - optVal f := sub_nonneg.mpr (optVal_le_of_mem_optSet hx₀Star (x k))
  have hpt : ∀ xStar ∈ optSet f,
      (f (x k) - optVal f) * (k : ℝ) ^ 2 ≤ 2 * ρ * dist (x 0) xStar ^ 2 := by
    intro xStar hxStar
    have hest := ahpe_estimate_seq_bound hρ hseq k xStar
    rw [eq_optVal_of_mem_optSet hxStar, hseq.z_zero] at hest
    have hnorm_nonneg : 0 ≤ ρ / 2 * ‖xStar - z k‖ ^ 2 := by positivity
    have hA_bound : ahpeCumA k * (f (x k) - optVal f) ≤ ρ / 2 * dist (x 0) xStar ^ 2 := by
      rw [dist_comm, dist_eq_norm]
      linarith
    have hmul : ((k : ℝ) ^ 2 / 4) * (f (x k) - optVal f) ≤ ahpeCumA k * (f (x k) - optVal f) :=
      mul_le_mul_of_nonneg_right (sq_div_four_le_ahpeCumA k) hsub
    linarith
  exact (le_div_iff₀ hk_pos).mpr
    (le_mul_infDist_sq_of_forall_mem hS (x 0) (by positivity) (by positivity) hpt)

end EstimateSeq

end Papers.arxiv_2512_04523
