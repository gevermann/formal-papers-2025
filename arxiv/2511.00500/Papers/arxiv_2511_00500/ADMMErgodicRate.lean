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
public import PaperLib.Optimization.ADMM.Convergence
public import PaperLib.Optimization.DynamicNetworkTransport.NetworkIncidence
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2511_00500.ADMMAlgorithm
public import Papers.arxiv_2511_00500.ADMMConvergence
public import Papers.arxiv_2511_00500.ADMMDensitySubproblem
public import Papers.arxiv_2511_00500.DiscreteFormulation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Section 4.1 (Continued): ADMM Saddle-Point Characterization and Ergodic Convergence Rate

Second half of the completion of Section 4.1 (`\label{sec:optimization}`, lines 453–472) of Anqi
Dong, Karl Henrik Johansson, and Johan Karlsson, *"Optimization of continuous-flow over traffic
networks with fundamental diagram constraints"* (`arXiv:2511.00500`):

1. **ADMM saddle-point characterization**:
   - Fixed-point primal feasibility and Lagrangian saddle-point theorem
     `fixedPoint_primal_feasible_and_saddle`.
2. **Fixed-density ADMM trajectory and $O(1/N)$ ergodic convergence rate**:
   - Fixed-density ADMM trajectory embedding `fixedDensity_isInexactAdmmTraj` and $O(1/N)$ ergodic
     convergence rate `admm_fixedDensity_ergodic_rate`.
3. **Concrete non-vacuity witness**:
   - Explicit fixed-point, saddle-point, and global-optimality witness
     `path3_admm_fixedPoint_nonvacuity` on the 3-vertex path graph
     (`Optimization.path3Tail`, `Optimization.path3Head`, $k = 2$).

## Main declarations

- `Papers.«arxiv-2511.00500».fixedPoint_primal_feasible_and_saddle`,
  `fixedDensity_isInexactAdmmTraj`, `admm_fixedDensity_ergodic_rate`,
  `path3_admm_fixedPoint_nonvacuity`.

## Source correspondence

- `main.tex`, Section 4.1 (`\label{sec:optimization}`,
  lines 453–472): dual updates `\label{eq:update-dual}` (lines 453–458) and Algorithm 1
  `\label{alg:admm}` (lines 460–471).
-/

public section

noncomputable section

open Finset Matrix Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2511_00500

/-! ### 1. Local First-Order and Subgradient Helpers -/

private lemma scalar_box_proj_ineq_local {a b z y : ℝ} (ha : a ≤ y) (hy : y ≤ b) :
    (max a (min b z) - z) * (y - max a (min b z)) ≥ 0 := by
  rcases le_total z a with hza | haz
  · rw [min_eq_right (hza.trans (ha.trans hy)), max_eq_left hza]; nlinarith
  · rcases le_total z b with hzb | hbz
    · rw [min_eq_right hzb, max_eq_right haz]; ring_nf; norm_num
    · rw [min_eq_left hbz, max_eq_right (ha.trans hy)]; nlinarith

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

private lemma sum_dotProduct_phi_sub_ge_zero_same_rho {V E : Type*} [Fintype E]
    (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ} {ρ₀ ρK : V → ℝ}
    {ρ : Fin (k - 1) → V → ℝ} {γ : ℝ} (hγ : 0 < γ)
    {m q phi : Fin k → E → ℝ} (hmq : m = q)
    (hq : q = fdClamp k tail head v₀ rhoHat ρ₀ ρK ρ (fun i e ↦ m i e + phi i e / γ))
    {q' : Fin k → E → ℝ} (hq' : q' ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) :
    0 ≤ ∑ i : Fin k, dotProduct (phi i) (m i - q' i) := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun e _ ↦ ?_
  have hpt : q i e = max 0 (min (edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e)
      (q i e + phi i e / γ)) := by
    have h0 := congr_fun (congr_fun hq i) e
    simpa [fdClamp_apply, hmq] using h0
  have hineq := scalar_box_proj_ineq_local (hq' i e).1 (hq' i e).2 (z := q i e + phi i e / γ)
  rw [← hpt] at hineq
  have hsimpl : (q i e - (q i e + phi i e / γ)) * (q' i e - q i e) =
      (phi i e * (q i e - q' i e)) / γ := by
    field_simp [hγ.ne']; ring
  rw [hsimpl] at hineq
  have hmul := mul_nonneg hineq hγ.le
  rw [div_mul_cancel₀ _ hγ.ne'] at hmul
  simpa [Pi.sub_apply, hmq] using hmul

private lemma hasDerivAt_sq_affine_local (x y : ℝ) :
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

private lemma hasDerivAt_quad_poly_local (A₀ A₁ A₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ A₀ + A₁ * t + A₂ * t ^ 2) A₁ 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ A₀ + A₁ * t) A₁ 0 :=
    ((hasDerivAt_const (0 : ℝ) A₀).add ((hasDerivAt_id (0 : ℝ)).const_mul A₁)).congr_deriv
      (by simp)
  have h2 : HasDerivAt (fun t : ℝ ↦ A₂ * t ^ 2) 0 0 :=
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul A₂).congr_deriv (by simp)
  exact (h1.add h2).congr_deriv (by simp)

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
          hasDerivAt_sq_affine_local (m i e) (dm i e)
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
    exact hderiv_kin.add (hasDerivAt_quad_poly_local 0 B₀ B₂)
  have hzero := hloc.hasDerivAt_eq_zero hderiv_lag
  dsimp only [B₀] at hzero
  linarith

private lemma discreteKineticEnergy_m_subgradient_le {V E : Type*} [Fintype E] [DecidableEq E]
    (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ} {ρ : Fin (k - 1) → V → ℝ}
    (hρ : ∀ s v, 0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v)
    (m m' : Fin k → E → ℝ) :
    (∑ i : Fin k, dotProduct (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i) (m' i - m i)) ≤
      discreteKineticEnergy k tail head ρ₀ ρK ρ m' -
        discreteKineticEnergy k tail head ρ₀ ρK ρ m := by
  rw [discreteKineticEnergy_eq_sum, discreteKineticEnergy_eq_sum, ← mul_sub,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, stepKineticWeight_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.sub_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have h1 := hρ i.castSucc (tail e)
  have h2 := hρ i.succ (head e)
  have hw : 0 ≤ (k : ℝ) *
      ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
        (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹) := by positivity
  have hsq : 0 ≤ (1 / 2 : ℝ) * ((k : ℝ) *
      ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
        (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹)) *
      (m' i e - m i e) ^ 2 := by positivity
  linarith [show (1 / 2 : ℝ) * ((k : ℝ) * (m' i e) ^ 2 *
      ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
        (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹) -
      (k : ℝ) * (m i e) ^ 2 *
      ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
        (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹)) -
    (k : ℝ) * ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
      (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹) *
      m i e * (m' i e - m i e) =
    (1 / 2 : ℝ) * ((k : ℝ) *
      ((2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.castSucc (tail e))⁻¹ +
        (2 * Optimization.fullDensityTrajectory k ρ₀ ρK ρ i.succ (head e))⁻¹)) *
      (m' i e - m i e) ^ 2 by ring]

/-! ### 2. ADMM Saddle-Point, $O(1/N)$ Ergodic Convergence Rate, and Non-Vacuity Witness -/

section SaddlePointAndErgodicRate

/-- Any fixed point `(ρ, m, q, lam, phi)` of Algorithm 1 (`IsPaperADMMIter`) with `0 < β` and
`0 < γ` is primally feasible (`D m = Δρ`, `m = q`, `q ∈ K_FD(ρ)`) and yields an
`ADMM.IsAdmmSaddlePoint` at fixed `ρ`. -/
theorem fixedPoint_primal_feasible_and_saddle {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ} {ρ₀ ρK : V → ℝ}
    (hρ₀ : ∀ v, 0 ≤ ρ₀ v) (hρK : ∀ v, 0 ≤ ρK v)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {ρ : Fin (k - 1) → V → ℝ} {m q : Fin k → E → ℝ} {lam : Fin k → V → ℝ} {phi : Fin k → E → ℝ}
    (hcap : ∀ i e, 0 ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e)
    (hfp : IsPaperADMMIter k tail head v₀ rhoHat ρ₀ ρK β γ
      (ρ, m, q, lam, phi) (ρ, m, q, lam, phi)) :
    Optimization.blockDivergence k tail head m = Optimization.timeStepDiff k ρ₀ ρK ρ ∧
      m = q ∧
      q ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ ∧
      ADMM.IsAdmmSaddlePoint
        (fun u : EuclideanSpace ℝ (Fin k × E) ↦
          (discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry (WithLp.ofLp u)) : EReal))
        (fun w : EuclideanSpace ℝ (Fin k × E) ↦
          VariationalAnalysis.charIndicator
            (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) (Function.curry (WithLp.ofLp w)))
        (admmSplitOpA k tail head β γ)
        (admmSplitOpB k γ)
        (admmSplitRhs k ρ₀ ρK ρ β)
        (WithLp.toLp 2 (Function.uncurry m))
        (WithLp.toLp 2 (Function.uncurry q))
        (admmSplitDual k lam phi β γ) := by
  obtain ⟨hm_upd, hq_upd, hρ_nn, _, _, _⟩ :=
    (isPaperADMMIter_iff k tail head v₀ rhoHat ρ₀ ρK β γ ρ ρ m m q q lam lam phi phi).1 hfp
  obtain ⟨hcont, hmq⟩ := fixedPoint_cont_and_eq hβ hγ hfp
  have hq_mem : q ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ :=
    hq_upd ▸ fdClamp_mem_admissibleFDSet k tail head hcap _
  have htraj_nn : ∀ s v, 0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v := by
    intro s v
    simp only [Optimization.fullDensityTrajectory_def]
    split_ifs
    · exact hρ₀ v
    · exact hρK v
    · exact hρ_nn _ v
  let f : EuclideanSpace ℝ (Fin k × E) → EReal := fun u ↦
    (discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry (WithLp.ofLp u)) : EReal)
  let g : EuclideanSpace ℝ (Fin k × E) → EReal := fun w ↦
    VariationalAnalysis.charIndicator
      (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) (Function.curry (WithLp.ofLp w))
  let A : EuclideanSpace ℝ (Fin k × E) →L[ℝ] EuclideanSpace ℝ ((Fin k × V) ⊕ (Fin k × E)) :=
    admmSplitOpA k tail head β γ
  let B : EuclideanSpace ℝ (Fin k × E) →L[ℝ] EuclideanSpace ℝ ((Fin k × V) ⊕ (Fin k × E)) :=
    admmSplitOpB (V := V) k γ
  let c : EuclideanSpace ℝ ((Fin k × V) ⊕ (Fin k × E)) := admmSplitRhs k ρ₀ ρK ρ β
  let xStar : EuclideanSpace ℝ (Fin k × E) := WithLp.toLp 2 (Function.uncurry m)
  let zStar : EuclideanSpace ℝ (Fin k × E) := WithLp.toLp 2 (Function.uncurry q)
  let lamStar : EuclideanSpace ℝ ((Fin k × V) ⊕ (Fin k × E)) := admmSplitDual k lam phi β γ
  have hfeas : A xStar + B zStar = c := by
    have hcurry_m : Function.curry (WithLp.ofLp xStar) = m := Function.curry_uncurry m
    ext x
    rcases x with ⟨i, v⟩ | ⟨i, e⟩
    · simp only [A, B, c, xStar, zStar, PiLp.add_apply, admmSplitOpA_apply, admmSplitOpB_apply,
        admmSplitRhs_apply, Sum.elim_inl, hcurry_m, hcont, add_zero]
    · simp only [A, B, c, xStar, zStar, PiLp.add_apply, admmSplitOpA_apply, admmSplitOpB_apply,
        admmSplitRhs_apply, Sum.elim_inr, hmq]
      change √γ * q i e + -(√γ * q i e) = 0; ring
  refine ⟨hcont, hmq, hq_mem, fun μ ↦ ?_, fun u w ↦ ?_⟩
  · rw [ADMM.admmLagrangian_of_feasible (f := f) (g := g) hfeas,
      ADMM.admmLagrangian_of_feasible (f := f) (g := g) hfeas]
  · let m' := Function.curry (WithLp.ofLp u)
    let q' := Function.curry (WithLp.ofLp w)
    have hstar_val : ADMM.admmLagrangian f g A B c xStar zStar lamStar =
        (discreteKineticEnergy k tail head ρ₀ ρK ρ m : EReal) := by
      rw [ADMM.admmLagrangian_of_feasible (f := f) (g := g) hfeas]
      have hgz : g zStar = 0 := by
        dsimp only [g, zStar]; rw [Function.curry_uncurry]
        exact VariationalAnalysis.charIndicator_of_mem hq_mem
      rw [hgz, add_zero]
      dsimp only [f, xStar]
      rw [Function.curry_uncurry]
    change ADMM.admmLagrangian f g A B c xStar zStar lamStar ≤
      ADMM.admmLagrangian f g A B c u w lamStar
    rw [hstar_val]
    by_cases hq' : q' ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ
    · have hgw : g w = 0 := VariationalAnalysis.charIndicator_of_mem hq'
      have h_inner : ⟪lamStar, A u + B w - c⟫_ℝ =
          (∑ i : Fin k, dotProduct (lam i)
            (Optimization.blockDivergence k tail head m' i -
              Optimization.timeStepDiff k ρ₀ ρK ρ i)) +
          (∑ i : Fin k, dotProduct (phi i) (m' i - q' i)) := by
        have hsβ : √β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
        have hsγ : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
        rw [PiLp.inner_apply, Fintype.sum_sum_type]
        simp only [RCLike.inner_apply, RCLike.conj_to_real, Fintype.sum_prod_type, dotProduct,
          Pi.sub_apply, lamStar, A, B, c, PiLp.add_apply, PiLp.sub_apply, admmSplitDual_apply,
          admmSplitOpA_apply, admmSplitOpB_apply, admmSplitRhs_apply, Sum.elim_inl, Sum.elim_inr]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          dsimp only [m']
          field_simp [hsβ]; ring
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
          dsimp only [m', q']
          change (√γ * u.ofLp (i, e) + -(√γ * w.ofLp (i, e)) - 0) * ((√γ)⁻¹ * phi i e) =
            phi i e * (u.ofLp (i, e) - w.ofLp (i, e))
          field_simp [hsγ]; ring
      rw [ADMM.admmLagrangian_def, hgw, add_zero]
      dsimp only [f]
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, h_inner]
      have hm_fo := momentum_first_order_eq_zero k tail head htraj_nn hβ hγ hcont hmq hm_upd
        (m' - m)
      have hm_subg := discreteKineticEnergy_m_subgradient_le k tail head htraj_nn m m'
      have hphi_ge := sum_dotProduct_phi_sub_ge_zero_same_rho k tail head hγ hmq hq_upd hq'
      have hdiv_lin :
          (∑ i : Fin k, dotProduct (lam i) (Optimization.blockDivergence k tail head (m' - m) i)) =
          (∑ i : Fin k, dotProduct (lam i)
            (Optimization.blockDivergence k tail head m' i -
              Optimization.timeStepDiff k ρ₀ ρK ρ i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := congrFun (map_sub (Optimization.blockDivergence k tail head) m' m) i
        simp only [Pi.sub_apply, hcont] at hi
        rw [hi]
      have hphi_split :
          (∑ i : Fin k, dotProduct (phi i) (m' i - q' i)) =
          (∑ i : Fin k, dotProduct (phi i) ((m' - m) i)) +
            (∑ i : Fin k, dotProduct (phi i) (m i - q' i)) := by
        simp only [dotProduct, Pi.sub_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
      rw [hdiv_lin] at hm_fo
      rw [hphi_split]
      change (∑ i : Fin k, dotProduct (stepKineticWeight k tail head ρ₀ ρK ρ i *ᵥ m i)
          ((m' - m) i)) ≤
        discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry u.ofLp) -
          discreteKineticEnergy k tail head ρ₀ ρK ρ m at hm_subg
      linarith
    · have hgw_top : g w = ⊤ := VariationalAnalysis.charIndicator_of_notMem hq'
      rw [ADMM.admmLagrangian_def, hgw_top]
      dsimp only [f]
      rw [EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- When the density trajectory `ρ` is held fixed along Algorithm 1 iterations, the lifted
`(m, q, lam, phi)` sequence forms an exact `ADMM.IsInexactAdmmTraj` (with zero error `e = 0`). -/
theorem fixedDensity_isInexactAdmmTraj {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ} {ρ₀ ρK : V → ℝ}
    (hρ₀ : ∀ v, 0 ≤ ρ₀ v) (hρK : ∀ v, 0 ≤ ρK v)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {ρ : Fin (k - 1) → V → ℝ} (hρ_nn : ∀ j v, 0 ≤ ρ j v)
    (hcap : ∀ i e, 0 ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e)
    (mSeq qSeq : ℕ → Fin k → E → ℝ) (lamSeq : ℕ → Fin k → V → ℝ) (phiSeq : ℕ → Fin k → E → ℝ)
    (hiter : ∀ n : ℕ, IsPaperADMMIter k tail head v₀ rhoHat ρ₀ ρK β γ
      (ρ, mSeq n, qSeq n, lamSeq n, phiSeq n)
      (ρ, mSeq (n + 1), qSeq (n + 1), lamSeq (n + 1), phiSeq (n + 1))) :
    ADMM.IsInexactAdmmTraj
      (fun u : EuclideanSpace ℝ (Fin k × E) ↦
        discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry (WithLp.ofLp u)))
      (fun w : EuclideanSpace ℝ (Fin k × E) ↦
        VariationalAnalysis.charIndicator
          (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) (Function.curry (WithLp.ofLp w)))
      (admmSplitOpA k tail head β γ)
      (admmSplitOpB k γ)
      (admmSplitRhs k ρ₀ ρK ρ β)
      1
      (fun n ↦ WithLp.toLp 2 (Function.uncurry (mSeq n)))
      (fun n ↦ WithLp.toLp 2 (Function.uncurry (qSeq n)))
      (fun n ↦ WithLp.toLp 2 (Function.uncurry (qSeq n)))
      (fun _ ↦ 0)
      (fun n ↦ admmSplitDual k (lamSeq n) (phiSeq n) β γ) := by
  have htraj_nn : ∀ s v, 0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v := by
    intro s v
    simp only [Optimization.fullDensityTrajectory_def]
    split_ifs
    · exact hρ₀ v
    · exact hρK v
    · exact hρ_nn _ v
  intro n
  obtain ⟨hm_upd, hq_upd, _, _, hlam_upd, hphi_upd⟩ :=
    (isPaperADMMIter_iff k tail head v₀ rhoHat ρ₀ ρK β γ ρ ρ
      (mSeq n) (mSeq (n + 1)) (qSeq n) (qSeq (n + 1))
      (lamSeq n) (lamSeq (n + 1)) (phiSeq n) (phiSeq (n + 1))).1 (hiter n)
  refine ⟨?_, ?_, ?_⟩
  · rw [isAdmmXMin_iff_isMinOn_paperAugLagrangian_m k tail head ρ₀ ρK hβ hγ,
      isMinOn_paperAugLagrangian_m_iff_update k tail head htraj_nn hβ.le hγ]
    exact hm_upd
  · rw [ADMM.isInexactZUpdate_zero_err]
    refine ⟨?_, rfl⟩
    rw [isAdmmZMin_admissibleFDSet_iff_eq_fdClamp k tail head hcap hβ hγ]
    exact hq_upd
  · dsimp only
    rw [hlam_upd, hphi_upd]
    exact admmSplitDual_updates_eq_admmDualUpdate k tail head ρ₀ ρK hβ hγ ρ
      (mSeq (n + 1)) (qSeq (n + 1)) (lamSeq n) (phiSeq n)

/-- Ergodic $O(1/N)$ convergence rate of Algorithm 1 when the density trajectory `ρ` is held
fixed, obtained directly from `ADMM.exact_admm_ergodic_rate`. -/
theorem admm_fixedDensity_ergodic_rate {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (k : ℕ) (tail head : E → V) {v₀ rhoHat : E → ℝ} {ρ₀ ρK : V → ℝ}
    (hρ₀ : ∀ v, 0 ≤ ρ₀ v) (hρK : ∀ v, 0 ≤ ρK v)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {ρ : Fin (k - 1) → V → ℝ} (hρ_nn : ∀ j v, 0 ≤ ρ j v)
    (hcap : ∀ i e, 0 ≤ edgeStepCap k tail head v₀ rhoHat ρ₀ ρK ρ i e)
    (mSeq qSeq : ℕ → Fin k → E → ℝ) (lamSeq : ℕ → Fin k → V → ℝ) (phiSeq : ℕ → Fin k → E → ℝ)
    (hiter : ∀ n : ℕ, IsPaperADMMIter k tail head v₀ rhoHat ρ₀ ρK β γ
      (ρ, mSeq n, qSeq n, lamSeq n, phiSeq n)
      (ρ, mSeq (n + 1), qSeq (n + 1), lamSeq (n + 1), phiSeq (n + 1)))
    {mStar qStar : Fin k → E → ℝ} {lamStar : Fin k → V → ℝ} {phiStar : Fin k → E → ℝ}
    (hsad : ADMM.IsAdmmSaddlePoint
      (fun u : EuclideanSpace ℝ (Fin k × E) ↦
        (discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry (WithLp.ofLp u)) : EReal))
      (fun w : EuclideanSpace ℝ (Fin k × E) ↦
        VariationalAnalysis.charIndicator
          (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) (Function.curry (WithLp.ofLp w)))
      (admmSplitOpA k tail head β γ)
      (admmSplitOpB k γ)
      (admmSplitRhs k ρ₀ ρK ρ β)
      (WithLp.toLp 2 (Function.uncurry mStar))
      (WithLp.toLp 2 (Function.uncurry qStar))
      (admmSplitDual k lamStar phiStar β γ))
    {N : ℕ} (hN : 0 < N) :
    let A := admmSplitOpA k tail head β γ
    let B := admmSplitOpB k γ
    let c := admmSplitRhs k ρ₀ ρK ρ β
    let f : EuclideanSpace ℝ (Fin k × E) → ℝ := fun u ↦
      discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry (WithLp.ofLp u))
    let g : EuclideanSpace ℝ (Fin k × E) → EReal := fun w ↦
      VariationalAnalysis.charIndicator
        (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ) (Function.curry (WithLp.ofLp w))
    let xSeq : ℕ → EuclideanSpace ℝ (Fin k × E) := fun n ↦
      WithLp.toLp 2 (Function.uncurry (mSeq n))
    let zSeq : ℕ → EuclideanSpace ℝ (Fin k × E) := fun n ↦
      WithLp.toLp 2 (Function.uncurry (qSeq n))
    let xStar := WithLp.toLp 2 (Function.uncurry mStar)
    let zStar := WithLp.toLp 2 (Function.uncurry qStar)
    let dual₀ := admmSplitDual k (lamSeq 0) (phiSeq 0) β γ
    let dualStar := admmSplitDual k lamStar phiStar β γ
    let D₀ : ℝ := (1 / 2 : ℝ) * ‖dual₀ - dualStar‖ ^ 2 + (1 / 2 : ℝ) * ‖B (zSeq 0 - zStar)‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / 2 : ℝ) * (‖dual₀ - dualStar‖ + 1) ^ 2 + (1 / 2 : ℝ) * ‖B (zSeq 0 - zStar)‖ ^ 2
    let gap : ℝ :=
      f (ADMM.ergodicAvg xSeq N) + (g (ADMM.ergodicAvg zSeq N)).toReal +
        ⟪dualStar, A (ADMM.ergodicAvg xSeq N) + B (ADMM.ergodicAvg zSeq N) - c⟫_ℝ -
        (f xStar + (g zStar).toReal)
    g (ADMM.ergodicAvg zSeq N) ≠ ⊤ ∧
      (0 ≤ gap ∧ gap ≤ D₀ / (N : ℝ)) ∧
      ‖A (ADMM.ergodicAvg xSeq N) + B (ADMM.ergodicAvg zSeq N) - c‖ ≤ D₀Plus / (N : ℝ) ∧
      |f (ADMM.ergodicAvg xSeq N) + (g (ADMM.ergodicAvg zSeq N)).toReal -
          f xStar - (g zStar).toReal| ≤
        (D₀ + ‖dualStar‖ * D₀Plus) / (N : ℝ) := by
  have htraj_nn : ∀ s v, 0 ≤ Optimization.fullDensityTrajectory k ρ₀ ρK ρ s v := by
    intro s v
    simp only [Optimization.fullDensityTrajectory_def]
    split_ifs
    · exact hρ₀ v
    · exact hρK v
    · exact hρ_nn _ v
  have hf_conv : ConvexOn ℝ Set.univ
      (fun u : EuclideanSpace ℝ (Fin k × E) ↦
        discreteKineticEnergy k tail head ρ₀ ρK ρ (Function.curry (WithLp.ofLp u))) :=
    ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦
      (convexOn_discreteKineticEnergy_m k tail head htraj_nn).2
        (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  have hg_conv : Convex ℝ
      {p : EuclideanSpace ℝ (Fin k × E) × ℝ |
        VariationalAnalysis.charIndicator
          (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ)
          (Function.curry (WithLp.ofLp p.1)) ≤ (p.2 : EReal)} := by
    have heq :
        {p : EuclideanSpace ℝ (Fin k × E) × ℝ |
          VariationalAnalysis.charIndicator
            (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ)
            (Function.curry (WithLp.ofLp p.1)) ≤ (p.2 : EReal)} =
        euclideanAdmissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ ×ˢ Set.Ici (0 : ℝ) := by
      ext ⟨w, r⟩
      simp only [Set.mem_prod, Set.mem_ofPred_eq, mem_euclideanAdmissibleFDSet_iff, Set.mem_Ici]
      by_cases hw : Function.curry (WithLp.ofLp w) ∈ admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ
      · rw [VariationalAnalysis.charIndicator_of_mem
          (show Function.curry (WithLp.ofLp w) ∈ _ from hw)]
        simp only [EReal.coe_nonneg]
        exact ⟨fun hr ↦ ⟨fun i e ↦ hw i e, hr⟩, fun h ↦ h.2⟩
      · rw [VariationalAnalysis.charIndicator_of_notMem
          (show Function.curry (WithLp.ofLp w) ∉ _ from hw)]
        simp only [top_le_iff, EReal.coe_ne_top, false_iff, not_and]
        exact fun hmem _ ↦ hw fun i e ↦ hmem i e
    rw [heq]
    exact (convex_euclideanAdmissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ).prod (convex_Ici 0)
  have hg_dom : ∃ z₀ : EuclideanSpace ℝ (Fin k × E),
      VariationalAnalysis.charIndicator
        (admissibleFDSet k tail head v₀ rhoHat ρ₀ ρK ρ)
        (Function.curry (WithLp.ofLp z₀)) ≠ ⊤ := by
    refine ⟨0, ?_⟩
    rw [VariationalAnalysis.charIndicator_of_mem (fun i e ↦ ⟨le_rfl, hcap i e⟩)]
    exact EReal.coe_ne_top 0
  have hrate := ADMM.exact_admm_ergodic_rate (ρ := 1) zero_lt_one hf_conv hg_conv
    (fun _ ↦ VariationalAnalysis.charIndicator_ne_bot _ _) hg_dom
    (fixedDensity_isInexactAdmmTraj k tail head hρ₀ hρK hβ hγ hρ_nn hcap
      mSeq qSeq lamSeq phiSeq hiter)
    (fun _ ↦ rfl) hsad hN
  simpa only [one_mul, mul_one] using hrate

/-- Concrete non-vacuity witness on the connected 3-vertex path graph (`Optimization.path3Tail`,
`Optimization.path3Head`, $k = 2$), exhibiting a strictly positive probability trajectory and
momentum-multiplier state that simultaneously is a fixed point of `IsPaperADMMIter`, a saddle
point of the ADMM Lagrangian, and a global minimizer (`IsDiscreteFDOpt` and
`IsDiscreteFDSlackOpt`). -/
theorem path3_admm_fixedPoint_nonvacuity :
    let ρ₀ : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let ρMid : Fin 1 → Fin 3 → ℝ := fun _ _ ↦ 1 / 3
    let ρK : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let m : Fin 2 → Fin 4 → ℝ := fun _ _ ↦ 0
    let q : Fin 2 → Fin 4 → ℝ := fun _ _ ↦ 0
    let lam : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 0
    let phi : Fin 2 → Fin 4 → ℝ := fun _ _ ↦ 0
    let v₀ : Fin 4 → ℝ := fun _ ↦ 1 / 2
    let rhoHat : Fin 4 → ℝ := fun _ ↦ 1
    (∀ s v, 0 < Optimization.fullDensityTrajectory 2 ρ₀ ρK ρMid s v) ∧
      IsPaperADMMIter 2 Optimization.path3Tail Optimization.path3Head v₀ rhoHat ρ₀ ρK 1 1
        (ρMid, m, q, lam, phi) (ρMid, m, q, lam, phi) ∧
      IsDiscreteFDOpt 2 Optimization.path3Tail Optimization.path3Head v₀ rhoHat ρ₀ ρK ρMid m ∧
      IsDiscreteFDSlackOpt 2 Optimization.path3Tail Optimization.path3Head
        v₀ rhoHat ρ₀ ρK ρMid m q := by
  intro ρ₀ ρMid ρK m q lam phi v₀ rhoHat
  have hpos : ∀ (s : Fin 3) (v : Fin 3),
      0 < Optimization.fullDensityTrajectory 2 ρ₀ ρK ρMid s v := by
    intro s v
    fin_cases s <;> fin_cases v <;>
      norm_num [Optimization.fullDensityTrajectory_def, ρ₀, ρMid, ρK]
  have htraj_nn : ∀ (s : Fin 3) (v : Fin 3),
      0 ≤ Optimization.fullDensityTrajectory 2 ρ₀ ρK ρMid s v :=
    fun s v ↦ (hpos s v).le
  have hdiff0 : Optimization.timeStepDiff 2 ρ₀ ρK ρMid = 0 := by
    ext i v
    have hi0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hi1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    fin_cases i <;> fin_cases v <;> simp only [hi0, hi1] <;>
      norm_num [Optimization.timeStepDiff_apply, Optimization.fullDensityTrajectory_def,
        ρ₀, ρMid, ρK]
  have hdiv0 :
      Optimization.blockDivergence 2 Optimization.path3Tail Optimization.path3Head m = 0 := by
    ext i v
    simp only [Optimization.blockDivergence_apply, Optimization.networkDivergence_apply, m,
      Pi.zero_apply, Finset.sum_const_zero, sub_self]
  have hm_upd : m = admmMomentumUpdate 2 Optimization.path3Tail Optimization.path3Head
      ρ₀ ρK ρMid 1 1 q lam phi := by
    rw [← isMinOn_paperAugLagrangian_m_iff_update 2 Optimization.path3Tail Optimization.path3Head
        htraj_nn zero_le_one zero_lt_one m q lam phi,
      isMinOn_paperAugLagrangian_m_iff_eq 2 Optimization.path3Tail Optimization.path3Head
        htraj_nn zero_le_one zero_lt_one]
    ext i e
    rw [admmMomentumApply_apply, admmMomentumRHS_apply, hdiff0, hdiv0]
    simp [m, q, lam, phi, stepKineticWeight_apply, Optimization.networkGradient_apply,
      Matrix.mulVec, dotProduct]
  have hq_upd : q = fdClamp 2 Optimization.path3Tail Optimization.path3Head v₀ rhoHat
      ρ₀ ρK ρMid (fun i e ↦ m i e + phi i e / 1) := by
    ext i e
    rw [fdClamp_apply, edgeStepCap_apply, greenshieldsFlux_def, midpointStepDensity_apply]
    have hi0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hi1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    fin_cases i <;> fin_cases e <;> simp only [hi0, hi1] <;>
      norm_num [v₀, rhoHat, Optimization.fullDensityTrajectory_def,
        Optimization.path3Tail_apply, Optimization.path3Head_apply, ρ₀, ρMid, ρK, m, q, phi]
  have hρ_nn : ∀ (j : Fin 1) (v : Fin 3), 0 ≤ ρMid j v := fun _ _ ↦ by norm_num [ρMid]
  have hρ_min : IsMinOn (fun r ↦ rhoSubproblemObj 2 Optimization.path3Tail Optimization.path3Head
      ρ₀ ρK 1 m lam r) {r : Fin 1 → Fin 3 → ℝ | ∀ j v, 0 ≤ r j v} ρMid := by
    intro r _
    change rhoSubproblemObj 2 Optimization.path3Tail Optimization.path3Head ρ₀ ρK 1 m lam ρMid ≤
      rhoSubproblemObj 2 Optimization.path3Tail Optimization.path3Head ρ₀ ρK 1 m lam r
    rw [rhoSubproblemObj_def, rhoSubproblemObj_def, discreteKineticEnergy_eq_sum,
      discreteKineticEnergy_eq_sum]
    simp only [hdiv0, hdiff0, m, lam, dotProduct, Pi.zero_apply, Pi.neg_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      Finset.sum_const_zero, sub_self, zero_sub, zero_add]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun v _ ↦ mul_self_nonneg _)
  have hfp : IsPaperADMMIter 2 Optimization.path3Tail Optimization.path3Head v₀ rhoHat ρ₀ ρK 1 1
      (ρMid, m, q, lam, phi) (ρMid, m, q, lam, phi) :=
    ⟨hm_upd, hq_upd, hρ_nn, hρ_min,
      by rw [admmLambdaUpdate_def, hdiv0, hdiff0]; simp [lam],
      by rw [admmPhiUpdate_def]; simp [m, q, phi]⟩
  have hcap : ∀ (i : Fin 2) (e : Fin 4),
      0 ≤ edgeStepCap 2 Optimization.path3Tail Optimization.path3Head v₀ rhoHat ρ₀ ρK ρMid i e := by
    intro i e
    rw [edgeStepCap_apply, greenshieldsFlux_def, midpointStepDensity_apply]
    have hi0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hi1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    fin_cases i <;> fin_cases e <;> simp only [hi0, hi1] <;>
      norm_num [v₀, rhoHat, Optimization.fullDensityTrajectory_def,
        Optimization.path3Tail_apply, Optimization.path3Head_apply, ρ₀, ρMid, ρK]
  have hslack : ∀ (i : Fin 2) (e : Fin 4),
      q i e <
        edgeStepCap 2 Optimization.path3Tail Optimization.path3Head v₀ rhoHat ρ₀ ρK ρMid i e := by
    intro i e
    rw [edgeStepCap_apply, greenshieldsFlux_def, midpointStepDensity_apply]
    have hi0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hi1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    fin_cases i <;> fin_cases e <;> simp only [hi0, hi1] <;>
      norm_num [v₀, rhoHat, Optimization.fullDensityTrajectory_def,
        Optimization.path3Tail_apply, Optimization.path3Head_apply, ρ₀, ρMid, ρK, q]
  have hpos_feas : ∀ p ∈ discreteFDFeasibleSet 2 Optimization.path3Tail Optimization.path3Head
      v₀ rhoHat ρ₀ ρK, ∀ (s : Fin 3) (v : Fin 3),
      0 < Optimization.fullDensityTrajectory 2 ρ₀ ρK p.1 s v := by
    rintro ⟨ρ', m'⟩ hfeas' s v
    rw [mem_discreteFDFeasibleSet_iff, mem_admissibleFDSet_iff] at hfeas'
    have h0v (w : Fin 3) : Optimization.fullDensityTrajectory 2 ρ₀ ρK ρ' 0 w = 1 / 3 := by
      fin_cases w <;> norm_num [Optimization.fullDensityTrajectory_def, ρ₀]
    have h2v (w : Fin 3) : Optimization.fullDensityTrajectory 2 ρ₀ ρK ρ' 2 w = 1 / 3 := by
      fin_cases w <;> norm_num [Optimization.fullDensityTrajectory_def, ρK]
    have hm_le (i : Fin 2) (e : Fin 4) : m' i e ≤ 1 / 8 := by
      have hcap_ie := (hfeas'.2 i e).2
      rw [edgeStepCap_apply, greenshieldsFlux_def] at hcap_ie
      simp only [v₀, rhoHat, div_one] at hcap_ie
      set u := midpointStepDensity 2 Optimization.path3Tail Optimization.path3Head ρ₀ ρK ρ' i e
      nlinarith [sq_nonneg (u - 1 / 2)]
    have hcont00 := congrFun (congrFun hfeas'.1 0) 0
    have hcont01 := congrFun (congrFun hfeas'.1 0) 1
    have hcont02 := congrFun (congrFun hfeas'.1 0) 2
    simp only [Optimization.blockDivergence_apply, Optimization.networkDivergence_apply,
      Optimization.timeStepDiff_apply, Finset.sum_filter, Fin.sum_univ_four]
      at hcont00 hcont01 hcont02
    norm_num [Optimization.path3Tail_apply, Optimization.path3Head_apply,
      Optimization.fullDensityTrajectory_def, ρ₀] at hcont00 hcont01 hcont02
    have hm00_nn : 0 ≤ m' 0 0 := (hfeas'.2 0 0).1
    have hm01_nn : 0 ≤ m' 0 1 := (hfeas'.2 0 1).1
    have hm02_nn : 0 ≤ m' 0 2 := (hfeas'.2 0 2).1
    have hm03_nn : 0 ≤ m' 0 3 := (hfeas'.2 0 3).1
    have hm00_le := hm_le 0 0
    have hm01_le := hm_le 0 1
    have hm02_le := hm_le 0 2
    have hm03_le := hm_le 0 3
    fin_cases s <;> fin_cases v
    · change 0 < Optimization.fullDensityTrajectory 2 ρ₀ ρK ρ' 0 0; rw [h0v]; norm_num
    · change 0 < Optimization.fullDensityTrajectory 2 ρ₀ ρK ρ' 0 1; rw [h0v]; norm_num
    · change 0 < Optimization.fullDensityTrajectory 2 ρ₀ ρK ρ' 0 2; rw [h0v]; norm_num
    · change 0 < Optimization.fullDensityTrajectory 2 ρ₀ ρK ρ' 1 0
      norm_num [Optimization.fullDensityTrajectory_def]; linarith
    · change 0 < Optimization.fullDensityTrajectory 2 ρ₀ ρK ρ' 1 1
      norm_num [Optimization.fullDensityTrajectory_def]; linarith
    · change 0 < Optimization.fullDensityTrajectory 2 ρ₀ ρK ρ' 1 2
      norm_num [Optimization.fullDensityTrajectory_def]; linarith
    · change 0 < Optimization.fullDensityTrajectory 2 ρ₀ ρK ρ' 2 0; rw [h2v]; norm_num
    · change 0 < Optimization.fullDensityTrajectory 2 ρ₀ ρK ρ' 2 1; rw [h2v]; norm_num
    · change 0 < Optimization.fullDensityTrajectory 2 ρ₀ ρK ρ' 2 2; rw [h2v]; norm_num
  have hopt := isDiscreteFDOpt_of_fixedPoint 2 Optimization.path3Tail Optimization.path3Head
    zero_lt_one zero_lt_one hpos hpos_feas hcap hslack hfp
  have hslack_opt := isDiscreteFDSlackOpt_of_fixedPoint 2 Optimization.path3Tail
    Optimization.path3Head zero_lt_one zero_lt_one hpos hpos_feas hcap hslack hfp
  exact ⟨hpos, hfp, hopt, hslack_opt⟩

end SaddlePointAndErgodicRate

end Papers.arxiv_2511_00500
