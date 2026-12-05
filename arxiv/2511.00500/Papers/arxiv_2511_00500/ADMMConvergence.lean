module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Karl Henrik Johansson, Johan
   Karlsson, "Optimization of continuous-flow over traffic networks with fundamental diagram
   constraints", arXiv:2511.00500, https://arxiv.org/abs/2511.00500. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.DynamicNetworkTransport.KineticAction
public import PaperLib.Optimization.DynamicNetworkTransport.NetworkIncidence
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2511_00500.ADMMAlgorithm
public import Papers.arxiv_2511_00500.ADMMDensitySubproblem
public import Papers.arxiv_2511_00500.DiscreteFormulation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Section 4.1 (Continued): Dual Updates, Algorithm 1, and Fixed-Point KKT Global Optimality

First half of the completion of Section 4.1 (`\label{sec:optimization}`, lines 453–472) of Anqi
Dong, Karl Henrik Johansson, and Johan Karlsson, *"Optimization of continuous-flow over traffic
networks with fundamental diagram constraints"* (`arXiv:2511.00500`):

1. **Dual ascent updates (`\label{eq:update-dual}`, lines 453–458) and Algorithm 1
   (`\label{alg:admm}`, lines 460–471)**:
   - Multipliers `admmLambdaUpdate`, `admmPhiUpdate`, bridge
     `admmSplitDual_updates_eq_admmDualUpdate` to `ADMM.admmDualUpdate`, and Algorithm 1 step
     relation `IsPaperADMMIter`.
2. **Joint convexity and fixed-point KKT global optimality**:
   - Joint convexity `jointConvexOn_discreteKineticEnergy` and
     `convex_discreteFDSlackFeasibleSet`.
   - Global optimality at Algorithm 1 fixed points
     (`isMinOn_discreteFDPosFeasibleSet_of_fixedPoint`, `isDiscreteFDOpt_of_fixedPoint`,
     `isDiscreteFDSlackOpt_of_fixedPoint`).

## Main declarations

- `Papers.«arxiv-2511.00500».admmLambdaUpdate`, `admmPhiUpdate`,
  `admmSplitDual_updates_eq_admmDualUpdate`, `IsPaperADMMIter`, `isPaperADMMIter_iff`.
- `Papers.«arxiv-2511.00500».jointConvexOn_discreteKineticEnergy`,
  `convex_discreteFDSlackFeasibleSet`, `isMinOn_discreteFDPosFeasibleSet_of_fixedPoint`,
  `isDiscreteFDOpt_of_fixedPoint`, `isDiscreteFDSlackOpt_of_fixedPoint`.

## Source correspondence

- `main.tex`, Section 4.1 (`\label{sec:optimization}`,
  lines 453–472): dual updates `\label{eq:update-dual}` (lines 453–458) and Algorithm 1
  `\label{alg:admm}` (lines 460–471).
-/

@[expose] public section

noncomputable section

open Finset Matrix Set Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2511_00500

/-! ### 1. Differential Calculus Helpers for Joint Kinetic Energy and Density Subproblem -/

private lemma fullDensityTrajectory_combo {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ₁ ρ₂ : Fin (k - 1) → V → ℝ) {a b : ℝ} (hab : a + b = 1) (s : Fin (k + 1)) (v : V) :
    Optimization.fullDensityTrajectory k ρ₀ ρK (a • ρ₁ + b • ρ₂) s v =
      a * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₁ s v +
        b * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₂ s v := by
  simp only [Optimization.fullDensityTrajectory_def]
  split_ifs with h0 hk
  · calc ρ₀ v = (a + b) * ρ₀ v := by rw [hab, one_mul]
      _ = a * ρ₀ v + b * ρ₀ v := by ring
  · calc ρK v = (a + b) * ρK v := by rw [hab, one_mul]
      _ = a * ρK v + b * ρK v := by ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma timeStepDiff_sub_eq_linear {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ₁ ρ₂ : Fin (k - 1) → V → ℝ) :
    Optimization.timeStepDiff k ρ₀ ρK ρ₁ - Optimization.timeStepDiff k ρ₀ ρK ρ₂ =
      Optimization.timeStepDiffLinear k (ρ₁ - ρ₂) := by
  rw [Optimization.timeStepDiff_eq_linear_add, Optimization.timeStepDiff_eq_linear_add, map_sub]
  abel

private lemma fullDensityTrajectory_add_smul {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ dρ : Fin (k - 1) → V → ℝ) (t : ℝ) (s : Fin (k + 1)) (v : V) :
    Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) s v =
      Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v +
        t * Optimization.fullDensityTrajectory k 0 0 dρ s v := by
  simp only [Optimization.fullDensityTrajectory_def]
  split_ifs
  · simp
  · simp
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma sum_kineticRhoGrad_eq {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ)
    (m : Fin k → E → ℝ) (ρ dρ : Fin (k - 1) → V → ℝ) :
    (∑ j : Fin (k - 1), dotProduct (kineticRhoGrad k tail head m ρ j) (dρ j)) =
      -(1 / 2 : ℝ) * ∑ i : Fin k, ∑ e : E,
        (k : ℝ) * (m i e) ^ 2 *
          (Optimization.fullDensityTrajectory k 0 0 dρ i.castSucc (tail e) /
              (2 * (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e)) ^ 2) +
            Optimization.fullDensityTrajectory k 0 0 dρ i.succ (head e) /
              (2 * (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) ^ 2)) := by
  rcases k with _ | _ | n
  · simp
  · rw [Fin.sum_univ_one]
    simp [Optimization.fullDensityTrajectory_def]
  · have hcast :
        (∑ i : Fin (n + 2), ∑ e : E,
          ((n + 2 : ℕ) : ℝ) * (m i e) ^ 2 *
            (Optimization.fullDensityTrajectory (n + 2) 0 0 dρ i.castSucc (tail e) /
              (2 * (Optimization.fullDensityTrajectory (n + 2) ρ₀ ρK ρ
                i.castSucc (tail e)) ^ 2))) =
        ∑ j : Fin (n + 1), ∑ v : V,
          ((n + 2 : ℕ) : ℝ) * (∑ e : E with tail e = v, m ⟨j.1 + 1, by omega⟩ e ^ 2) *
            (dρ j v / (2 * (ρ j v) ^ 2)) := by
      rw [Fin.sum_univ_succ]
      have h0 :
          (∑ e : E, ((n + 2 : ℕ) : ℝ) * (m 0 e) ^ 2 *
            (Optimization.fullDensityTrajectory (n + 2) 0 0 dρ (0 : Fin (n + 2)).castSucc (tail e) /
              (2 * (Optimization.fullDensityTrajectory (n + 2) ρ₀ ρK ρ
                (0 : Fin (n + 2)).castSucc (tail e)) ^ 2))) = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [show (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) from rfl,
          Optimization.fullDensityTrajectory_zero]
        simp
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : (j.succ.castSucc : Fin (n + 3)) = ⟨j.1 + 1, by omega⟩ := rfl
      simp_rw [hidx, Optimization.fullDensityTrajectory_succ_cast]
      rw [← Finset.sum_fiberwise_of_maps_to (g := tail) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hterm :
          (∑ e : E with tail e = v, ((n + 2 : ℕ) : ℝ) * (m j.succ e) ^ 2 *
            (dρ j (tail e) / (2 * (ρ j (tail e)) ^ 2))) =
          ∑ e : E with tail e = v,
            (((n + 2 : ℕ) : ℝ) * (dρ j v / (2 * (ρ j v) ^ 2))) * (m ⟨j.1 + 1, by omega⟩ e ^ 2) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [(Finset.mem_filter.mp he).2, show j.succ = ⟨j.1 + 1, by omega⟩ from rfl]
        ring
      rw [hterm, ← Finset.mul_sum]
      ring
    have hsucc :
        (∑ i : Fin (n + 2), ∑ e : E,
          ((n + 2 : ℕ) : ℝ) * (m i e) ^ 2 *
            (Optimization.fullDensityTrajectory (n + 2) 0 0 dρ i.succ (head e) /
              (2 * (Optimization.fullDensityTrajectory (n + 2) ρ₀ ρK ρ
                i.succ (head e)) ^ 2))) =
        ∑ j : Fin (n + 1), ∑ v : V,
          ((n + 2 : ℕ) : ℝ) * (∑ e : E with head e = v, m ⟨j.1, by omega⟩ e ^ 2) *
            (dρ j v / (2 * (ρ j v) ^ 2)) := by
      rw [Fin.sum_univ_castSucc]
      have hlast :
          (∑ e : E, ((n + 2 : ℕ) : ℝ) * (m (Fin.last (n + 1)) e) ^ 2 *
            (Optimization.fullDensityTrajectory (n + 2) 0 0 dρ
              (Fin.last (n + 1)).succ (head e) /
              (2 * (Optimization.fullDensityTrajectory (n + 2) ρ₀ ρK ρ
                (Fin.last (n + 1)).succ (head e)) ^ 2))) = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [show (Fin.last (n + 1)).succ = Fin.last (n + 2) from rfl,
          Optimization.fullDensityTrajectory_last]
        simp
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : (j.castSucc.succ : Fin (n + 3)) = ⟨j.1 + 1, by omega⟩ := rfl
      simp_rw [hidx, Optimization.fullDensityTrajectory_succ_cast]
      rw [← Finset.sum_fiberwise_of_maps_to (g := head) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hterm :
          (∑ e : E with head e = v, ((n + 2 : ℕ) : ℝ) * (m j.castSucc e) ^ 2 *
            (dρ j (head e) / (2 * (ρ j (head e)) ^ 2))) =
          ∑ e : E with head e = v,
            (((n + 2 : ℕ) : ℝ) * (dρ j v / (2 * (ρ j v) ^ 2))) * (m ⟨j.1, by omega⟩ e ^ 2) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [(Finset.mem_filter.mp he).2, show j.castSucc = ⟨j.1, by omega⟩ from rfl]
        ring
      rw [hterm, ← Finset.mul_sum]
      ring
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hcast, hsucc, ← Finset.sum_add_distrib]
    simp only [dotProduct, kineticRhoGrad_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hρjv : ρ j v = 0
    · simp [hρjv]
    · field_simp [hρjv]
      simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      refine congrArg Neg.neg ?_
      congr 1
      · exact Finset.sum_congr rfl fun e _ ↦ by ring
      · exact Finset.sum_congr rfl fun e _ ↦ by ring

private lemma hasDerivAt_sq_affine (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (x + t * y) ^ 2) (2 * x * y) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ x + t * y) y 0 :=
    ((hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).mul_const y)).congr_deriv
      (by simp)
  have hmul : HasDerivAt (fun t : ℝ ↦ (x + t * y) * (x + t * y))
      (y * (x + 0 * y) + (x + 0 * y) * y) 0 := hlin.mul hlin
  have heq : (fun t : ℝ ↦ (x + t * y) ^ 2) = fun t ↦ (x + t * y) * (x + t * y) :=
    funext fun t ↦ sq (x + t * y)
  rw [heq]
  exact hmul.congr_deriv (by ring)

private lemma hasDerivAt_inv_two_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (2 * (a + t * b))⁻¹) (-(2 * b) / (2 * a) ^ 2) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * a + 2 * b * t) (2 * b) 0 :=
    ((hasDerivAt_const (0 : ℝ) (2 * a)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * b))).congr_deriv (by simp)
  have hinv := hlin.inv (by simpa using mul_ne_zero two_ne_zero ha)
  have heq : (fun t : ℝ ↦ (2 * (a + t * b))⁻¹) = fun t ↦ (2 * a + 2 * b * t)⁻¹ :=
    funext fun t ↦ by ring
  rw [heq]
  exact hinv.congr_deriv (by simp)

private lemma hasDerivAt_discreteKineticEnergy_joint {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ}
    {ρ : Fin (k - 1) → V → ℝ} (hρ : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    (dρ : Fin (k - 1) → V → ℝ) (m dm : Fin k → E → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ discreteKineticEnergy k tail head ρ₀ ρK (ρ + t • dρ) (m + t • dm))
      ((∑ i : Fin k, dotProduct (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) (dm i)) +
        (∑ j : Fin (k - 1), dotProduct (kineticRhoGrad k tail head m ρ j) (dρ j)))
      0 := by
  have hterm (i : Fin k) (e : E) :
      HasDerivAt
        (fun t : ℝ ↦
          (1 / 2 : ℝ) * ((k : ℝ) * (((m + t • dm) i e) ^ 2 *
            ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.castSucc (tail e))⁻¹ +
              (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.succ (head e))⁻¹))))
        ((1 / 2 : ℝ) * ((k : ℝ) * (2 * m i e * dm i e *
            ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
              (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹) +
          (m i e) ^ 2 *
            (-(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.castSucc (tail e)) /
                (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e)) ^ 2 +
              -(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.succ (head e)) /
                (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) ^ 2))))
        0 := by
    have hm_sq : HasDerivAt (fun t : ℝ ↦ ((m + t • dm) i e) ^ 2) (2 * m i e * dm i e) 0 := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        hasDerivAt_sq_affine (m i e) (dm i e)
    have hinv₁ : HasDerivAt
        (fun t : ℝ ↦
          (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.castSucc (tail e))⁻¹)
        (-(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.castSucc (tail e)) /
          (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e)) ^ 2) 0 := by
      have heq :
          (fun t : ℝ ↦
            (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.castSucc (tail e))⁻¹) =
          fun t : ℝ ↦
            (2 * (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e) +
              t * Optimization.fullDensityTrajectory k 0 0 dρ i.castSucc (tail e)))⁻¹ :=
        funext fun t ↦ by rw [fullDensityTrajectory_add_smul]
      rw [heq]
      exact hasDerivAt_inv_two_affine (hρ i.castSucc (tail e)).ne' _
    have hinv₂ : HasDerivAt
        (fun t : ℝ ↦
          (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.succ (head e))⁻¹)
        (-(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.succ (head e)) /
          (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) ^ 2) 0 := by
      have heq :
          (fun t : ℝ ↦
            (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.succ (head e))⁻¹) =
          fun t : ℝ ↦
            (2 * (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e) +
              t * Optimization.fullDensityTrajectory k 0 0 dρ i.succ (head e)))⁻¹ :=
        funext fun t ↦ by rw [fullDensityTrajectory_add_smul]
      rw [heq]
      exact hasDerivAt_inv_two_affine (hρ i.succ (head e)).ne' _
    have hsum_inv := hinv₁.fun_add hinv₂
    have hmul_prod := hm_sq.fun_mul hsum_inv
    have hprod := (hmul_prod.const_mul (k : ℝ)).const_mul (1 / 2 : ℝ)
    exact hprod.congr_deriv (by simp only [zero_smul, add_zero])
  have hsum_i (i : Fin k) :
      HasDerivAt
        (fun t : ℝ ↦ ∑ e : E,
          (1 / 2 : ℝ) * ((k : ℝ) * (((m + t • dm) i e) ^ 2 *
            ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.castSucc (tail e))⁻¹ +
              (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.succ (head e))⁻¹))))
        (∑ e : E,
          (1 / 2 : ℝ) * ((k : ℝ) * (2 * m i e * dm i e *
              ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
                (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹) +
            (m i e) ^ 2 *
              (-(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.castSucc (tail e)) /
                  (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e)) ^ 2 +
                -(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.succ (head e)) /
                  (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) ^ 2))))
        0 := HasDerivAt.fun_sum (u := Finset.univ) fun e _ ↦ hterm i e
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hsum_i i
  have hfun_eq :
      (fun t : ℝ ↦ discreteKineticEnergy k tail head ρ₀ ρK (ρ + t • dρ) (m + t • dm)) =
      fun t : ℝ ↦ ∑ i : Fin k, ∑ e : E,
        (1 / 2 : ℝ) * ((k : ℝ) * (((m + t • dm) i e) ^ 2 *
          ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.castSucc (tail e))⁻¹ +
            (2 * Optimization.fullDensityTrajectory k ρ₀ ρK (ρ + t • dρ) i.succ (head e))⁻¹))) := by
    ext t
    rw [discreteKineticEnergy_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hfun_eq]
  refine hsum.congr_deriv ?_
  have hsplit :
      (∑ i : Fin k, ∑ e : E,
        (1 / 2 : ℝ) * ((k : ℝ) * (2 * m i e * dm i e *
            ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
              (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹) +
          (m i e) ^ 2 *
            (-(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.castSucc (tail e)) /
                (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e)) ^ 2 +
              -(2 * Optimization.fullDensityTrajectory k 0 0 dρ i.succ (head e)) /
                (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) ^ 2)))) =
      (∑ i : Fin k, dotProduct (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) (dm i)) +
        (-(1 / 2 : ℝ) * ∑ i : Fin k, ∑ e : E,
          (k : ℝ) * (m i e) ^ 2 *
            (Optimization.fullDensityTrajectory k 0 0 dρ i.castSucc (tail e) /
                (2 * (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e)) ^ 2) +
              Optimization.fullDensityTrajectory k 0 0 dρ i.succ (head e) /
                (2 * (Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e)) ^ 2))) := by
    simp only [dotProduct, Matrix.mulVec, stepKineticWeight_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hsplit, sum_kineticRhoGrad_eq]

private lemma hasDerivAt_quad_poly (A₀ A₁ A₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ A₀ + A₁ * t + A₂ * t ^ 2) A₁ 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ A₀ + A₁ * t) A₁ 0 :=
    ((hasDerivAt_const (0 : ℝ) A₀).add ((hasDerivAt_id (0 : ℝ)).const_mul A₁)).congr_deriv
      (by simp)
  have h2 : HasDerivAt (fun t : ℝ ↦ A₂ * t ^ 2) 0 0 :=
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul A₂).congr_deriv (by simp)
  exact (h1.add h2).congr_deriv (by simp)

private lemma hasDerivAt_rhoSubproblemObj {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ} (β : ℝ)
    (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    (dρ : Fin (k - 1) → V → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ))
      (∑ j : Fin (k - 1), dotProduct (blockTridiagonalRhoGrad k tail head ρ₀ ρK β m lam ρ j) (dρ j))
      0 := by
  have hkin := hasDerivAt_discreteKineticEnergy_joint k tail head hρ dρ m 0
  simp only [smul_zero, add_zero, Pi.zero_apply, dotProduct_zero, Finset.sum_const_zero] at hkin
  let r₀ : Fin k → V → ℝ :=
    Optimization.blockDivergence k tail head m - Optimization.timeStepDiff k ρ₀ ρK ρ
  let L : Fin k → V → ℝ := Optimization.timeStepDiffLinear k dρ
  have hdiff_t (t : ℝ) :
      Optimization.timeStepDiff k ρ₀ ρK (ρ + t • dρ) =
        Optimization.timeStepDiff k ρ₀ ρK ρ + t • L := by
    ext i v
    simp only [Optimization.timeStepDiff_apply, Optimization.timeStepDiffLinear_apply,
      fullDensityTrajectory_add_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, L]
    ring
  let A₀ : ℝ := -(∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
    (β / 2) * (∑ i : Fin k, dotProduct (r₀ i) (r₀ i))
  let A₁ : ℝ := -(∑ i : Fin k, dotProduct (lam i) (L i)) -
    β * (∑ i : Fin k, dotProduct (r₀ i) (L i))
  let A₂ : ℝ := (β / 2) * (∑ i : Fin k, dotProduct (L i) (L i))
  have htot :
      HasDerivAt (fun t : ℝ ↦ rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ))
        ((∑ j : Fin (k - 1), dotProduct (kineticRhoGrad k tail head m ρ j) (dρ j)) + A₁) 0 := by
    have hfun : (fun t : ℝ ↦ rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ)) =
        fun t : ℝ ↦ discreteKineticEnergy k tail head ρ₀ ρK (ρ + t • dρ) m +
          (A₀ + A₁ * t + A₂ * t ^ 2) := by
      ext t
      rw [rhoSubproblemObj_def, hdiff_t t]
      dsimp only [A₀, A₁, A₂, r₀]
      have hlam_t :
          (∑ i : Fin k, dotProduct (lam i) ((Optimization.timeStepDiff k ρ₀ ρK ρ + t • L) i)) =
          (∑ i : Fin k, dotProduct (lam i) (Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
            t * (∑ i : Fin k, dotProduct (lam i) (L i)) := by
        simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
      have hr_t :
          (∑ i : Fin k, dotProduct
            (Optimization.blockDivergence k tail head m i -
              (Optimization.timeStepDiff k ρ₀ ρK ρ + t • L) i)
            (Optimization.blockDivergence k tail head m i -
              (Optimization.timeStepDiff k ρ₀ ρK ρ + t • L) i)) =
          (∑ i : Fin k, dotProduct (r₀ i) (r₀ i)) -
            2 * t * (∑ i : Fin k, dotProduct (r₀ i) (L i)) +
            t ^ 2 * (∑ i : Fin k, dotProduct (L i) (L i)) := by
        have hstep : ∀ i : Fin k,
            dotProduct
              (Optimization.blockDivergence k tail head m i -
                (Optimization.timeStepDiff k ρ₀ ρK ρ + t • L) i)
              (Optimization.blockDivergence k tail head m i -
                (Optimization.timeStepDiff k ρ₀ ρK ρ + t • L) i) =
            dotProduct (r₀ i) (r₀ i) - 2 * t * dotProduct (r₀ i) (L i) +
              t ^ 2 * dotProduct (L i) (L i) := fun i ↦ by
          dsimp only [r₀]
          simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hlam_t, hr_t]
      ring
    rw [hfun]
    exact (hkin.add (hasDerivAt_quad_poly A₀ A₁ A₂)).congr_deriv (by simp)
  refine htot.congr_deriv ?_
  have hadj_dot (y : Fin k → V → ℝ) :
      (∑ i : Fin k, dotProduct (y i) (L i)) =
        ∑ j : Fin (k - 1), dotProduct (Optimization.timeStepDiffAdjoint k y j) (dρ j) := by
    have hc : (∑ i : Fin k, dotProduct (y i) (L i)) = ∑ i : Fin k, dotProduct (L i) (y i) :=
      Finset.sum_congr rfl fun i _ ↦ dotProduct_comm _ _
    rw [hc, Optimization.sum_dotProduct_timeStepDiffLinear]
    exact Finset.sum_congr rfl fun j _ ↦ dotProduct_comm _ _
  dsimp only [A₁]
  rw [hadj_dot lam, hadj_dot r₀]
  simp only [blockTridiagonalRhoGrad_apply, dotProduct, sub_eq_add_neg,
    Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [r₀]
  simp only [map_sub, Pi.sub_apply]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

/-! ### 2. Dual Ascent Updates (`\label{eq:update-dual}`) and Algorithm 1 (`\label{alg:admm}`) -/

section DualAndAlgorithm1

/-- Dual ascent update for the discrete continuity multiplier $\lambda$ (`\label{eq:update-dual}`):
$\lambda^{t+1} = \lambda^t + \beta (\mathbf{D}\mathbf{m}^{t+1} - \Delta\boldsymbol{\rho}^{t+1})$. -/
def admmLambdaUpdate {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (β : ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) :
    Fin k → V → ℝ :=
  lam + β • (Optimization.blockDivergence k tail head m - Optimization.timeStepDiff k ρ₀ ρK ρ)

/-- Definitional unfolding of `admmLambdaUpdate`. -/
theorem admmLambdaUpdate_def {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (β : ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ) :
    admmLambdaUpdate k tail head ρ₀ ρK β ρ m lam =
      lam + β • (Optimization.blockDivergence k tail head m -
        Optimization.timeStepDiff k ρ₀ ρK ρ) :=
  rfl

/-- Pointwise evaluation of `admmLambdaUpdate`. -/
@[simp, grind =]
theorem admmLambdaUpdate_apply {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) (β : ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) (lam : Fin k → V → ℝ)
    (i : Fin k) (v : V) :
    admmLambdaUpdate k tail head ρ₀ ρK β ρ m lam i v =
      lam i v + β * (Optimization.blockDivergence k tail head m i v -
        Optimization.timeStepDiff k ρ₀ ρK ρ i v) :=
  rfl

/-- Dual ascent update for the consensus slack multiplier $\phi$ (`\label{eq:update-dual}`):
$\phi^{t+1} = \phi^t + \gamma (\mathbf{m}^{t+1} - \mathbf{q}^{t+1})$. -/
def admmPhiUpdate {E : Type*} (k : ℕ) (γ : ℝ)
    (m q phi : Fin k → E → ℝ) : Fin k → E → ℝ :=
  phi + γ • (m - q)

/-- Definitional unfolding of `admmPhiUpdate`. -/
theorem admmPhiUpdate_def {E : Type*} (k : ℕ) (γ : ℝ)
    (m q phi : Fin k → E → ℝ) :
    admmPhiUpdate k γ m q phi = phi + γ • (m - q) :=
  rfl

/-- Pointwise evaluation of `admmPhiUpdate`. -/
@[simp, grind =]
theorem admmPhiUpdate_apply {E : Type*} (k : ℕ) (γ : ℝ)
    (m q phi : Fin k → E → ℝ) (i : Fin k) (e : E) :
    admmPhiUpdate k γ m q phi i e = phi i e + γ * (m i e - q i e) :=
  rfl

/-- Exact bridge between `(admmLambdaUpdate, admmPhiUpdate)` and `ADMM.admmDualUpdate` on
`EuclideanSpace ℝ ((Fin k × V) ⊕ (Fin k × E))` when `0 < β` and `0 < γ`. -/
theorem admmSplitDual_updates_eq_admmDualUpdate {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (ρ : Fin (k - 1) → V → ℝ)
    (m q : Fin k → E → ℝ) (lam : Fin k → V → ℝ) (phi : Fin k → E → ℝ) :
    admmSplitDual k
        (admmLambdaUpdate k tail head ρ₀ ρK β ρ m lam)
        (admmPhiUpdate k γ m q phi) β γ =
      ADMM.admmDualUpdate
        (admmSplitOpA k tail head β γ)
        (admmSplitOpB k γ)
        (admmSplitRhs k ρ₀ ρK ρ β)
        1
        (WithLp.toLp 2 (Function.uncurry m))
        (WithLp.toLp 2 (Function.uncurry q))
        (admmSplitDual k lam phi β γ) := by
  have hsβ : √β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hsγ : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hcurry_m : Function.curry (WithLp.ofLp (WithLp.toLp 2 (Function.uncurry m))) = m :=
    Function.curry_uncurry m
  ext x
  rcases x with ⟨i, v⟩ | ⟨i, e⟩
  · simp only [ADMM.admmDualUpdate_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, one_mul, admmSplitDual_apply, admmLambdaUpdate_apply, admmSplitOpA_apply,
      admmSplitOpB_apply, admmSplitRhs_apply, Sum.elim_inl, hcurry_m]
    calc
      (√β)⁻¹ * (lam i v + β * (Optimization.blockDivergence k tail head m i v -
          Optimization.timeStepDiff k ρ₀ ρK ρ i v))
        = (√β)⁻¹ * lam i v + ((√β)⁻¹ * (√β * √β)) *
            (Optimization.blockDivergence k tail head m i v -
              Optimization.timeStepDiff k ρ₀ ρK ρ i v) := by
          rw [Real.mul_self_sqrt hβ.le]; ring
      _ = (√β)⁻¹ * lam i v + (√β * Optimization.blockDivergence k tail head m i v + 0 -
            √β * Optimization.timeStepDiff k ρ₀ ρK ρ i v) := by
          field_simp [hsβ]; ring
  · simp only [ADMM.admmDualUpdate_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, one_mul, admmSplitDual_apply, admmPhiUpdate_apply, admmSplitOpA_apply,
      admmSplitOpB_apply, admmSplitRhs_apply, Sum.elim_inr]
    calc
      (√γ)⁻¹ * (phi i e + γ * (m i e - q i e))
        = (√γ)⁻¹ * phi i e + ((√γ)⁻¹ * (√γ * √γ)) * (m i e - q i e) := by
          rw [Real.mul_self_sqrt hγ.le]; ring
      _ = (√γ)⁻¹ * phi i e + (√γ * m i e + -(√γ * q i e) - 0) := by
          field_simp [hsγ]; ring

/-- Single iteration relation of Algorithm 1 (`\label{alg:admm}`, lines 460–471):
given state `(ρ, m, q, lam, phi)`, the successor `(ρ', m', q', lam', phi')` performs:
1. momentum update `m' = admmMomentumUpdate ... q lam phi` (`\label{eq:update-m}`),
2. fundamental-diagram clamping `q' = fdClamp ... (m' + phi / γ)` (`\label{eq:update-q}`),
3. density subproblem minimization `IsMinOn (rhoSubproblemObj ... m' lam) {r | ∀ j v, 0 ≤ r j v} ρ'`
   with `∀ j v, 0 ≤ ρ' j v` (`\label{eq:update-rho}`),
4. dual ascent `lam' = admmLambdaUpdate ... ρ' m' lam` and `phi' = admmPhiUpdate ... m' q' phi`
   (`\label{eq:update-dual}`). -/
def IsPaperADMMIter {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ) (β γ : ℝ)
    (s s' : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) × (Fin k → E → ℝ) ×
      (Fin k → V → ℝ) × (Fin k → E → ℝ)) : Prop :=
  s'.2.1 = admmMomentumUpdate k tail head ρ₀ ρK s.1 β γ s.2.2.1 s.2.2.2.1 s.2.2.2.2 ∧
    s'.2.2.1 = fdClamp k tail head v₀ rhoHat ρ₀ ρK s.1
      (fun i e ↦ s'.2.1 i e + s.2.2.2.2 i e / γ) ∧
    (∀ j v, 0 ≤ s'.1 j v) ∧
    IsMinOn (fun r ↦ rhoSubproblemObj k tail head ρ₀ ρK β s'.2.1 s.2.2.2.1 r)
      {r : Fin (k - 1) → V → ℝ | ∀ j v, 0 ≤ r j v} s'.1 ∧
    s'.2.2.2.1 = admmLambdaUpdate k tail head ρ₀ ρK β s'.1 s'.2.1 s.2.2.2.1 ∧
    s'.2.2.2.2 = admmPhiUpdate k γ s'.2.1 s'.2.2.1 s.2.2.2.2

/-- Definitional unfolding of `IsPaperADMMIter`. -/
theorem isPaperADMMIter_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ) (β γ : ℝ)
    (ρ ρ' : Fin (k - 1) → V → ℝ) (m m' q q' : Fin k → E → ℝ)
    (lam lam' : Fin k → V → ℝ) (phi phi' : Fin k → E → ℝ) :
    IsPaperADMMIter k tail head v₀ rhoHat ρ₀ ρK β γ (ρ, m, q, lam, phi) (ρ', m', q', lam', phi') ↔
      m' = admmMomentumUpdate k tail head ρ₀ ρK ρ β γ q lam phi ∧
        q' = fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ (fun i e ↦ m' i e + phi i e / γ) ∧
        (∀ j v, 0 ≤ ρ' j v) ∧
        IsMinOn (fun r ↦ rhoSubproblemObj k tail head ρ₀ ρK β m' lam r)
          {r : Fin (k - 1) → V → ℝ | ∀ j v, 0 ≤ r j v} ρ' ∧
        lam' = admmLambdaUpdate k tail head ρ₀ ρK β ρ' m' lam ∧
        phi' = admmPhiUpdate k γ m' q' phi :=
  Iff.rfl

/-- Logical characterization of `IsPaperADMMIter` on explicit state tuples. -/
@[simp, grind =]
theorem isPaperADMMIter_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρK : V → ℝ) (β γ : ℝ)
    (ρ ρ' : Fin (k - 1) → V → ℝ) (m m' q q' : Fin k → E → ℝ)
    (lam lam' : Fin k → V → ℝ) (phi phi' : Fin k → E → ℝ) :
    IsPaperADMMIter k tail head v₀ rhoHat ρ₀ ρK β γ (ρ, m, q, lam, phi) (ρ', m', q', lam', phi') ↔
      m' = admmMomentumUpdate k tail head ρ₀ ρK ρ β γ q lam phi ∧
        q' = fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ (fun i e ↦ m' i e + phi i e / γ) ∧
        (∀ j v, 0 ≤ ρ' j v) ∧
        IsMinOn (fun r ↦ rhoSubproblemObj k tail head ρ₀ ρK β m' lam r)
          {r : Fin (k - 1) → V → ℝ | ∀ j v, 0 ≤ r j v} ρ' ∧
        lam' = admmLambdaUpdate k tail head ρ₀ ρK β ρ' m' lam ∧
        phi' = admmPhiUpdate k γ m' q' phi :=
  Iff.rfl

end DualAndAlgorithm1

/-! ### 3. Joint Convexity and Fixed-Point KKT Global Optimality -/

section FixedPointOptimality

private lemma perspective_quad_le_local {x₁ x₂ y₁ y₂ a b : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x₁ + b * x₂) ^ 2 / (a * y₁ + b * y₂) ≤ a * (x₁ ^ 2 / y₁) + b * (x₂ ^ 2 / y₂) := by
  have hy_pos : 0 < a * y₁ + b * y₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hy₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hy₁) (mul_nonneg hb hy₂.le)
  rw [← sub_nonneg]
  have hdiff :
      (a * (x₁ ^ 2 / y₁) + b * (x₂ ^ 2 / y₂)) - (a * x₁ + b * x₂) ^ 2 / (a * y₁ + b * y₂) =
        a * b * (x₁ * y₂ - x₂ * y₁) ^ 2 / (y₁ * y₂ * (a * y₁ + b * y₂)) := by
    obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
    field_simp [hy₁.ne', hy₂.ne', hy_pos.ne']
    ring
  rw [hdiff]
  positivity

/-- Joint convexity of `discreteKineticEnergy` in `(ρ, m)` on the open cone where all density
trajectory slices are strictly positive. -/
theorem jointConvexOn_discreteKineticEnergy {V E : Type*} [Fintype E] [DecidableEq E]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) :
    ConvexOn ℝ
      {p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) |
        ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK p.1 s v}
      (fun p ↦ discreteKineticEnergy k tail head ρ₀ ρK p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ρ₁, m₁⟩ h₁ ⟨ρ₂, m₂⟩ h₂ a b ha hb hab s v
    change 0 < Optimization.fullDensityTrajectory k ρ₀ ρK (a • ρ₁ + b • ρ₂) s v
    rw [fullDensityTrajectory_combo k ρ₀ ρK ρ₁ ρ₂ hab s v]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]; exact h₂ s v
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (h₁ s v)) (mul_nonneg hb (h₂ s v).le)
  · rintro ⟨ρ₁, m₁⟩ h₁ ⟨ρ₂, m₂⟩ h₂ a b ha hb hab
    simp only [smul_eq_mul, discreteKineticEnergy_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hc1 :
        2 * Optimization.fullDensityTrajectory k ρ₀ ρK ((a • (ρ₁, m₁) + b • (ρ₂, m₂)).1)
            i.castSucc (tail e) =
          a * (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₁ i.castSucc (tail e)) +
            b * (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₂ i.castSucc (tail e)) := by
      change 2 * Optimization.fullDensityTrajectory k ρ₀ ρK (a • ρ₁ + b • ρ₂)
          i.castSucc (tail e) = _
      rw [fullDensityTrajectory_combo k ρ₀ ρK ρ₁ ρ₂ hab]; ring
    have hc2 :
        2 * Optimization.fullDensityTrajectory k ρ₀ ρK ((a • (ρ₁, m₁) + b • (ρ₂, m₂)).1)
            i.succ (head e) =
          a * (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₁ i.succ (head e)) +
            b * (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ₂ i.succ (head e)) := by
      change 2 * Optimization.fullDensityTrajectory k ρ₀ ρK (a • ρ₁ + b • ρ₂)
          i.succ (head e) = _
      rw [fullDensityTrajectory_combo k ρ₀ ρK ρ₁ ρ₂ hab]; ring
    have hm : (a • (ρ₁, m₁) + b • (ρ₂, m₂)).2 i e = a * m₁ i e + b * m₂ i e := rfl
    have hp1 := perspective_quad_le_local (x₁ := m₁ i e) (x₂ := m₂ i e)
      (mul_pos two_pos (h₁ i.castSucc (tail e)))
      (mul_pos two_pos (h₂ i.castSucc (tail e))) ha hb hab
    have hp2 := perspective_quad_le_local (x₁ := m₁ i e) (x₂ := m₂ i e)
      (mul_pos two_pos (h₁ i.succ (head e)))
      (mul_pos two_pos (h₂ i.succ (head e))) ha hb hab
    dsimp only at hp1 hp2
    rw [hc1, hc2, hm]
    simp only [div_eq_mul_inv] at hp1 hp2
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (Nat.cast_nonneg k)
    linarith

/-- Joint convexity of `discreteFDSlackFeasibleSet` in `(ρ, m, q)` when `0 ≤ v₀ e` and
`0 < rhoHat e` for all `e`. -/
theorem convex_discreteFDSlackFeasibleSet {V E : Type*} [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ} (hv₀ : ∀ e, 0 ≤ v₀ e)
    (hrhoHat : ∀ e, 0 < rhoHat e) (ρ₀ ρK : V → ℝ) :
    Convex ℝ (discreteFDSlackFeasibleSet k tail head v₀ rhoHat ρ₀ ρK) := by
  rintro ⟨ρ₁, m₁, q₁⟩ h₁ ⟨ρ₂, m₂, q₂⟩ h₂ a b ha hb hab
  rw [mem_discreteFDSlackFeasibleSet_iff_mem_discreteFDFeasibleSet] at h₁ h₂ ⊢
  refine ⟨?_, convex_discreteFDFeasibleSet k tail head hv₀ hrhoHat ρ₀ ρK h₁.2 h₂.2 ha hb hab⟩
  ext i e
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, h₁.1, h₂.1]

private lemma fixedPoint_cont_and_eq {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {k : ℕ} {tail head : E → V} {v₀ rhoHat : E → ℝ} {ρ₀ ρK : V → ℝ}
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {ρ : Fin (k - 1) → V → ℝ} {m q : Fin k → E → ℝ} {lam : Fin k → V → ℝ} {phi : Fin k → E → ℝ}
    (hfp : IsPaperADMMIter k tail head v₀ rhoHat ρ₀ ρK β γ
      (ρ, m, q, lam, phi) (ρ, m, q, lam, phi)) :
    Optimization.blockDivergence k tail head m = Optimization.timeStepDiff k ρ₀ ρK ρ ∧ m = q := by
  obtain ⟨_, _, _, _, hlam_upd, hphi_upd⟩ :=
    (isPaperADMMIter_iff k tail head v₀ rhoHat ρ₀ ρK β γ ρ ρ m m q q lam lam phi phi).1 hfp
  refine ⟨?_, ?_⟩
  · have hsub : β • (Optimization.blockDivergence k tail head m -
        Optimization.timeStepDiff k ρ₀ ρK ρ) = 0 := by
      have h := congrArg (fun x ↦ x - lam) hlam_upd
      simpa [admmLambdaUpdate_def] using h.symm
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hβ.ne')
  · have hsub : γ • (m - q) = 0 := by
      have h := congrArg (fun x ↦ x - phi) hphi_upd
      simpa [admmPhiUpdate_def] using h.symm
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hγ.ne')

private lemma momentum_first_order_eq_zero {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ}
    {ρ : Fin (k - 1) → V → ℝ} (hρ : ∀ s v, 0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {m q : Fin k → E → ℝ} {lam : Fin k → V → ℝ} {phi : Fin k → E → ℝ}
    (hcont : Optimization.blockDivergence k tail head m = Optimization.timeStepDiff k ρ₀ ρK ρ)
    (hmq : m = q)
    (hm_upd : m = admmMomentumUpdate k tail head ρ₀ ρK ρ β γ q lam phi)
    (dm : Fin k → E → ℝ) :
    (∑ i : Fin k, dotProduct (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) (dm i)) +
      (∑ i : Fin k, dotProduct (lam i) (Optimization.blockDivergence k tail head dm i)) +
      (∑ i : Fin k, dotProduct (phi i) (dm i)) = 0 := by
  have hmin : IsMinOn (fun m' ↦ paperAugLagrangian k tail head ρ₀ ρK β γ ρ m' q lam phi)
      Set.univ m :=
    (isMinOn_paperAugLagrangian_m_iff_update k tail head hρ hβ.le hγ m q lam phi).2 hm_upd
  have hderiv_kin :
      HasDerivAt (fun t : ℝ ↦ discreteKineticEnergy k tail head ρ₀ ρK ρ (m + t • dm))
        (∑ i : Fin k, dotProduct (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) (dm i)) 0 := by
    have hfun : (fun t : ℝ ↦ discreteKineticEnergy k tail head ρ₀ ρK ρ (m + t • dm)) =
        fun t : ℝ ↦ ∑ i : Fin k, ∑ e : E,
          (1 / 2 : ℝ) * ((k : ℝ) * (((m + t • dm) i e) ^ 2 *
            ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
              (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹))) := by
      ext t
      rw [discreteKineticEnergy_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hfun]
    have hterm (i : Fin k) (e : E) :
        HasDerivAt
          (fun t : ℝ ↦
            (1 / 2 : ℝ) * ((k : ℝ) * (((m + t • dm) i e) ^ 2 *
              ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
                (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹))))
          ((1 / 2 : ℝ) * ((k : ℝ) * (2 * m i e * dm i e *
              ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
                (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹)))) 0 := by
      have hm_sq : HasDerivAt (fun t : ℝ ↦ ((m + t • dm) i e) ^ 2) (2 * m i e * dm i e) 0 := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          hasDerivAt_sq_affine (m i e) (dm i e)
      exact ((hm_sq.mul_const _).const_mul (k : ℝ)).const_mul (1 / 2 : ℝ)
    have hsum_i (i : Fin k) :
        HasDerivAt
          (fun t : ℝ ↦ ∑ e : E,
            (1 / 2 : ℝ) * ((k : ℝ) * (((m + t • dm) i e) ^ 2 *
              ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
                (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹))))
          (∑ e : E,
            (1 / 2 : ℝ) * ((k : ℝ) * (2 * m i e * dm i e *
              ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
                (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹))))
          0 := HasDerivAt.fun_sum (u := Finset.univ) fun e _ ↦ hterm i e
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hsum_i i
    refine hsum.congr_deriv ?_
    simp only [dotProduct, Matrix.mulVec, stepKineticWeight_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  let B₀ : ℝ :=
    (∑ i : Fin k, dotProduct (lam i) (Optimization.blockDivergence k tail head dm i)) +
      (∑ i : Fin k, dotProduct (phi i) (dm i))
  let B₂ : ℝ :=
    (β / 2) * (∑ i : Fin k, dotProduct
        (Optimization.blockDivergence k tail head dm i)
        (Optimization.blockDivergence k tail head dm i)) +
      (γ / 2) * (∑ i : Fin k, dotProduct (dm i) (dm i))
  have hlag_eq :
      (fun t : ℝ ↦ paperAugLagrangian k tail head ρ₀ ρK β γ ρ (m + t • dm) q lam phi) =
      fun t : ℝ ↦ discreteKineticEnergy k tail head ρ₀ ρK ρ (m + t • dm) +
        (0 + B₀ * t + B₂ * t ^ 2) := by
    ext t
    rw [paperAugLagrangian_def, map_add, map_smul, hcont, ← hmq]
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 :
        (∑ i : Fin k, ∑ v : V, lam i v *
          (Optimization.timeStepDiff k ρ₀ ρK ρ i v +
            t * Optimization.blockDivergence k tail head dm i v -
            Optimization.timeStepDiff k ρ₀ ρK ρ i v)) =
        (∑ i : Fin k, ∑ v : V, lam i v * Optimization.blockDivergence k tail head dm i v) * t := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ ↦ by ring
    have h2 :
        (∑ i : Fin k, ∑ v : V,
          (Optimization.timeStepDiff k ρ₀ ρK ρ i v +
            t * Optimization.blockDivergence k tail head dm i v -
            Optimization.timeStepDiff k ρ₀ ρK ρ i v) *
          (Optimization.timeStepDiff k ρ₀ ρK ρ i v +
            t * Optimization.blockDivergence k tail head dm i v -
            Optimization.timeStepDiff k ρ₀ ρK ρ i v)) =
        (∑ i : Fin k, ∑ v : V,
          Optimization.blockDivergence k tail head dm i v *
            Optimization.blockDivergence k tail head dm i v) * t ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ ↦ by ring
    have h3 :
        (∑ i : Fin k, ∑ e : E, phi i e * (m i e + t * dm i e - m i e)) =
        (∑ i : Fin k, ∑ e : E, phi i e * dm i e) * t := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun e _ ↦ by ring
    have h4 :
        (∑ i : Fin k, ∑ e : E,
          (m i e + t * dm i e - m i e) * (m i e + t * dm i e - m i e)) =
        (∑ i : Fin k, ∑ e : E, dm i e * dm i e) * t ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [h1, h2, h3, h4]
    dsimp only [B₀, B₂]
    simp only [dotProduct]
    ring
  have hloc : IsLocalMin
      (fun t : ℝ ↦ paperAugLagrangian k tail head ρ₀ ρK β γ ρ (m + t • dm) q lam phi) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hmin (Set.mem_univ (m + t • dm))
  have hderiv_lag :
      HasDerivAt (fun t : ℝ ↦ paperAugLagrangian k tail head ρ₀ ρK β γ ρ (m + t • dm) q lam phi)
        ((∑ i : Fin k, dotProduct (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) (dm i)) + B₀)
        0 := by
    rw [hlag_eq]
    exact hderiv_kin.add (hasDerivAt_quad_poly 0 B₀ B₂)
  have hzero := hloc.hasDerivAt_eq_zero hderiv_lag
  dsimp only [B₀] at hzero
  linarith

private lemma joint_discreteKineticEnergy_subgradient_le {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ}
    {ρ ρ' : Fin (k - 1) → V → ℝ}
    (hρ : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    (hρ' : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ' s v)
    (m m' : Fin k → E → ℝ) :
    (∑ i : Fin k, dotProduct (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) (m' i - m i)) +
      (∑ j : Fin (k - 1), dotProduct (kineticRhoGrad k tail head m ρ j) (ρ' j - ρ j)) ≤
      discreteKineticEnergy k tail head ρ₀ ρK ρ' m' -
        discreteKineticEnergy k tail head ρ₀ ρK ρ m := by
  let dρ : Fin (k - 1) → V → ℝ := ρ' - ρ
  let dm : Fin k → E → ℝ := m' - m
  have htend :=
    (hasDerivAt_discreteKineticEnergy_joint k tail head hρ dρ m dm).tendsto_slope_zero_right
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at htend
  have hconv_joint := jointConvexOn_discreteKineticEnergy k tail head ρ₀ ρK
  have hmem₁ : (ρ, m) ∈ {p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) |
      ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK p.1 s v} := hρ
  have hmem₂ : (ρ', m') ∈ {p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) |
      ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK p.1 s v} := hρ'
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ * (discreteKineticEnergy k tail head ρ₀ ρK (ρ + t • dρ) (m + t • dm) -
        discreteKineticEnergy k tail head ρ₀ ρK ρ m) ≤
      discreteKineticEnergy k tail head ρ₀ ρK ρ' m' -
        discreteKineticEnergy k tail head ρ₀ ρK ρ m := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hconv := hconv_joint.2 hmem₁ hmem₂ (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le
      (by ring : (1 - t) + t = 1)
    have hcomb1 : ((1 - t) • (ρ, m) + t • (ρ', m')).1 = ρ + t • dρ := by
      ext j v
      simp only [Prod.fst_add, Prod.smul_fst, dρ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    have hcomb2 : ((1 - t) • (ρ, m) + t • (ρ', m')).2 = m + t • dm := by
      ext i e
      simp only [Prod.snd_add, Prod.smul_snd, dm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    dsimp only at hconv
    rw [hcomb1, hcomb2] at hconv
    simp only [smul_eq_mul] at hconv
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  exact le_of_tendsto htend hle_ev

/-- Global optimality over positive-density feasible trajectories at any strictly slack fixed
point of Algorithm 1 (`IsPaperADMMIter`). -/
theorem isMinOn_discreteFDPosFeasibleSet_of_fixedPoint {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ}
    {ρ₀ ρK : V → ℝ} {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {ρ : Fin (k - 1) → V → ℝ} {m q : Fin k → E → ℝ} {lam : Fin k → V → ℝ} {phi : Fin k → E → ℝ}
    (hpos : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    (hcap : ∀ i e, 0 ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e)
    (hslack : ∀ i e, q i e < edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e)
    (hfp : IsPaperADMMIter k tail head v₀ rhoHat ρ₀ ρK β γ
      (ρ, m, q, lam, phi) (ρ, m, q, lam, phi)) :
    IsMinOn (fun p ↦ discreteKineticEnergy k tail head ρ₀ ρK p.1 p.2)
      {p ∈ discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK |
        ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK p.1 s v}
      (ρ, m) := by
  obtain ⟨hm_upd, hq_upd, hρ_nn, hρ_min, _, _⟩ :=
    (isPaperADMMIter_iff k tail head v₀ rhoHat ρ₀ ρK β γ ρ ρ m m q q lam lam phi phi).1 hfp
  obtain ⟨hcont, hmq⟩ := fixedPoint_cont_and_eq hβ hγ hfp
  have hq_mem : q ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ :=
    hq_upd ▸ fdClamp_mem_admissibleFDSet k tail head hcap _
  have htraj_nn : ∀ s v, 0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v :=
    fun s v ↦ (hpos s v).le
  have hphi_nonpos : ∀ i e, phi i e ≤ 0 := by
    intro i e
    have hcomp := fdClamp_complementarity k tail head hγ hmq hq_upd i e (hslack i e)
    rcases eq_or_lt_of_le (hq_mem i e).1 with hzero | hq_pos
    · exact hcomp.2 hzero.symm
    · exact (hcomp.1 hq_pos).le
  rintro ⟨ρ', m'⟩ ⟨hfeas', hpos'⟩
  rw [mem_discreteFDFeasibleSet_iff, mem_admissibleFDSet_iff] at hfeas'
  change discreteKineticEnergy k tail head ρ₀ ρK ρ m ≤
    discreteKineticEnergy k tail head ρ₀ ρK ρ' m'
  have hρ'_nn : ρ' ∈ {r : Fin (k - 1) → V → ℝ | ∀ j v, 0 ≤ r j v} := by
    intro j v
    have hp := hpos' ⟨j.1 + 1, by omega⟩ v
    rw [Optimization.fullDensityTrajectory_succ_cast] at hp
    exact hp.le
  let dρ : Fin (k - 1) → V → ℝ := ρ' - ρ
  have hρ_dir_nonneg :
      0 ≤ ∑ j : Fin (k - 1),
        dotProduct (blockTridiagonalRhoGrad k tail head ρ₀ ρK β m lam ρ j) (dρ j) := by
    have htend := (hasDerivAt_rhoSubproblemObj k tail head β m lam hpos dρ).tendsto_slope_zero_right
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at htend
    have hnonneg_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ t⁻¹ * (rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ) -
          rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hmem_t : (ρ + t • dρ) ∈ {r : Fin (k - 1) → V → ℝ | ∀ j v, 0 ≤ r j v} := by
        intro j v
        simp only [dρ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hρ_nn j v, hρ'_nn j v, ht.1, ht.2]
      have hmin_t : rhoSubproblemObj k tail head ρ₀ ρK β m lam ρ ≤
          rhoSubproblemObj k tail head ρ₀ ρK β m lam (ρ + t • dρ) := hρ_min hmem_t
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hmin_t)
    exact ge_of_tendsto htend hnonneg_ev
  have hρ_grad_simplify :
      (∑ j : Fin (k - 1),
        dotProduct (blockTridiagonalRhoGrad k tail head ρ₀ ρK β m lam ρ j) (dρ j)) =
      (∑ j : Fin (k - 1), dotProduct (kineticRhoGrad k tail head m ρ j) (ρ' j - ρ j)) -
        (∑ i : Fin k, dotProduct (lam i)
          (Optimization.timeStepDiff k ρ₀ ρK ρ' i - Optimization.timeStepDiff k ρ₀ ρK ρ i)) := by
    have hgrad_pt (j : Fin (k - 1)) :
        blockTridiagonalRhoGrad k tail head ρ₀ ρK β m lam ρ j =
          -Optimization.timeStepDiffAdjoint k lam j + kineticRhoGrad k tail head m ρ j := by
      ext v
      simp only [blockTridiagonalRhoGrad_apply, hcont, sub_self, Pi.add_apply, Pi.neg_apply]
      ring
    simp_rw [hgrad_pt]
    have hadj :
        (∑ j : Fin (k - 1), dotProduct (Optimization.timeStepDiffAdjoint k lam j) (dρ j)) =
        ∑ i : Fin k, dotProduct (lam i)
          (Optimization.timeStepDiff k ρ₀ ρK ρ' i - Optimization.timeStepDiff k ρ₀ ρK ρ i) := by
      have hc :
          (∑ j : Fin (k - 1), dotProduct (Optimization.timeStepDiffAdjoint k lam j) (dρ j)) =
          ∑ j : Fin (k - 1), dotProduct (dρ j) (Optimization.timeStepDiffAdjoint k lam j) :=
        Finset.sum_congr rfl fun j _ ↦ dotProduct_comm _ _
      rw [hc, ← Optimization.sum_dotProduct_timeStepDiffLinear]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dotProduct_comm]
      have hi := congrFun (timeStepDiff_sub_eq_linear k ρ₀ ρK ρ' ρ) i
      simp only [Pi.sub_apply] at hi
      rw [hi]
    rw [← hadj]
    simp only [dotProduct, Pi.add_apply, Pi.neg_apply]
    refine eq_sub_of_add_eq ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by dsimp only [dρ]; simp only [Pi.sub_apply]; ring
  have hm_fo := momentum_first_order_eq_zero k tail head htraj_nn hβ hγ hcont hmq hm_upd (m' - m)
  have hphi_ge : 0 ≤ ∑ i : Fin k, dotProduct (phi i) (m i - m' i) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun e _ ↦ ?_
    simp only [Pi.sub_apply]
    have hm'_nn : 0 ≤ m' i e := (hfeas'.2 i e).1
    rcases eq_or_lt_of_le (hq_mem i e).1 with hzero | hq_pos
    · rw [hmq, ← hzero, zero_sub, mul_neg, ← neg_mul]
      exact mul_nonneg (neg_nonneg.mpr (hphi_nonpos i e)) hm'_nn
    · have hphi0 := (fdClamp_complementarity k tail head hγ hmq hq_upd i e (hslack i e)).1 hq_pos
      simp [hphi0]
  have hdiv_eq :
      (∑ i : Fin k, dotProduct (lam i) (Optimization.blockDivergence k tail head (m' - m) i)) =
      ∑ i : Fin k, dotProduct (lam i)
        (Optimization.timeStepDiff k ρ₀ ρK ρ' i - Optimization.timeStepDiff k ρ₀ ρK ρ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrFun (map_sub (Optimization.blockDivergence k tail head) m' m) i
    simp only [Pi.sub_apply, hcont, hfeas'.1] at hi
    rw [hi]
  have hphi_split :
      (∑ i : Fin k, dotProduct (phi i) ((m' - m) i)) =
      -(∑ i : Fin k, dotProduct (phi i) (m i - m' i)) := by
    simp only [dotProduct, Pi.sub_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  have hsubg := joint_discreteKineticEnergy_subgradient_le k tail head hpos hpos' m m'
  have hsubg' :
      (∑ i : Fin k, dotProduct (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) (m' i - m i)) +
        (∑ j : Fin (k - 1), dotProduct (kineticRhoGrad k tail head m ρ j) (ρ' j - ρ j)) ≤
      discreteKineticEnergy k tail head ρ₀ ρK ρ' m' -
        discreteKineticEnergy k tail head ρ₀ ρK ρ m := hsubg
  have hfo' :
      (∑ i : Fin k, dotProduct (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) (m' i - m i)) +
        (∑ i : Fin k, dotProduct (lam i)
          (Optimization.timeStepDiff k ρ₀ ρK ρ' i - Optimization.timeStepDiff k ρ₀ ρK ρ i)) -
        (∑ i : Fin k, dotProduct (phi i) (m i - m' i)) = 0 := by
    rw [sub_eq_add_neg, ← hdiv_eq, ← hphi_split]
    change (∑ i : Fin k,
        dotProduct (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) ((m' - m) i)) +
      (∑ i : Fin k, dotProduct (lam i) (Optimization.blockDivergence k tail head (m' - m) i)) +
      (∑ i : Fin k, dotProduct (phi i) ((m' - m) i)) = 0 at hm_fo
    exact hm_fo
  rw [hρ_grad_simplify] at hρ_dir_nonneg
  linarith

/-- Global optimality `IsDiscreteFDOpt` at any strictly slack fixed point of Algorithm 1 when all
feasible trajectories in `discreteFDFeasibleSet` have strictly positive densities. -/
theorem isDiscreteFDOpt_of_fixedPoint {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ} {ρ₀ ρK : V → ℝ}
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {ρ : Fin (k - 1) → V → ℝ} {m q : Fin k → E → ℝ} {lam : Fin k → V → ℝ} {phi : Fin k → E → ℝ}
    (hpos : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    (hpos_feas : ∀ p ∈ discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK,
      ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK p.1 s v)
    (hcap : ∀ i e, 0 ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e)
    (hslack : ∀ i e, q i e < edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e)
    (hfp : IsPaperADMMIter k tail head v₀ rhoHat ρ₀ ρK β γ
      (ρ, m, q, lam, phi) (ρ, m, q, lam, phi)) :
    IsDiscreteFDOpt k tail head v₀ rhoHat ρ₀ ρK ρ m := by
  obtain ⟨_, hq_upd, _, _, _, _⟩ :=
    (isPaperADMMIter_iff k tail head v₀ rhoHat ρ₀ ρK β γ ρ ρ m m q q lam lam phi phi).1 hfp
  obtain ⟨hcont, hmq⟩ := fixedPoint_cont_and_eq hβ hγ hfp
  have hfeas : (ρ, m) ∈ discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK := by
    rw [mem_discreteFDFeasibleSet_iff, hmq]
    exact ⟨by rw [← hmq, hcont], hq_upd ▸ fdClamp_mem_admissibleFDSet k tail head hcap _⟩
  refine ⟨hfeas, fun p hp ↦ ?_⟩
  exact isMinOn_discreteFDPosFeasibleSet_of_fixedPoint k tail head hβ hγ hpos hcap hslack hfp
    ⟨hp, hpos_feas p hp⟩

/-- Global consensus-slack optimality `IsDiscreteFDSlackOpt` at any strictly slack fixed point of
Algorithm 1 when all feasible trajectories in `discreteFDFeasibleSet` have strictly positive
densities. -/
theorem isDiscreteFDSlackOpt_of_fixedPoint {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ} {ρ₀ ρK : V → ℝ}
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {ρ : Fin (k - 1) → V → ℝ} {m q : Fin k → E → ℝ} {lam : Fin k → V → ℝ} {phi : Fin k → E → ℝ}
    (hpos : ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    (hpos_feas : ∀ p ∈ discreteFDFeasibleSet k tail head v₀ rhoHat ρ₀ ρK,
      ∀ s v, 0 < Optimization.fullDensityTrajectory k ρ₀ ρK p.1 s v)
    (hcap : ∀ i e, 0 ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e)
    (hslack : ∀ i e, q i e < edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e)
    (hfp : IsPaperADMMIter k tail head v₀ rhoHat ρ₀ ρK β γ
      (ρ, m, q, lam, phi) (ρ, m, q, lam, phi)) :
    IsDiscreteFDSlackOpt k tail head v₀ rhoHat ρ₀ ρK ρ m q := by
  obtain ⟨_, hmq⟩ := fixedPoint_cont_and_eq hβ hγ hfp
  rw [← hmq]
  exact (isDiscreteFDOpt_iff_isDiscreteFDSlackOpt k tail head v₀ rhoHat ρ₀ ρK ρ m).1
    (isDiscreteFDOpt_of_fixedPoint k tail head hβ hγ hpos hpos_feas hcap hslack hfp)

end FixedPointOptimality

end Papers.arxiv_2511_00500
