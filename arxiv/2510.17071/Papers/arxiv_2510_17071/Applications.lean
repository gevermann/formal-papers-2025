module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Talkington, Daniel Turizo, Sergio A.
   Dorado-Rojas, Rahul K. Gupta, Daniel K. Molzahn, "Differentiating Through Power Flow
   Solutions for Admittance and Topology Control", arXiv:2510.17071 (v1),
   https://arxiv.org/abs/2510.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.ImplicitSensitivity
public import Papers.arxiv_2510_17071.Defs
public import Papers.arxiv_2510_17071.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Admittance Linearization, Voltage Regulation, and Discrete Topology Control

Formalization of Section IV (`sec:application`, Eqs. (29)--(34)) and `sections/switch_v2.tex`
(Eqs. (35)--(37), Algorithm 1 `alg:switchfast` `QuickSwitch`, Bernoulli rounding) of Talkington,
Turizo, Dorado-Rojas, Gupta, and Molzahn (`arXiv:2510.17071v1`), under standard Lean axioms.

## Main declarations

- **Section IV-A (Eq. (29))**: `linearizedVoltageMag`, `linearizedCurrentMag`,
  `linearizedPredictor`, `linearizedPredictor_self`, `linearizedPredictor_midpoint_error_le`,
  `linearizedPredictor_midpoint_eighth_error_le`.
- **Section IV-B-1 (Eqs. (30)--(34))**: `vregActivePower`, `vregReactivePower`,
  `vregConductance`, `vregSusceptance`, `VRegProblem`, `VRegFeasible`, `vregObjective`,
  `vregFeasible_isCompact`, `vreg_exists_maximizer`, `vreg_monotonicity`, `vreg_twoBus_witness`.
- **Section IV-B-2 (`sections/switch_v2.tex`, Eqs. (35)--(37), Alg. 1)**: `lineCongestionMetric`,
  `congestionObjective`, `deriv_normSq_current_eq`, `IsBinaryVector`, `KnapsackFeasible`,
  `knapsack_lp_exact_binary_minimizer`, `DiscreteTopologyProblem`, `quickSwitchStep`,
  `quickSwitchIter`, `quickSwitchIter_sound`, `quickSwitch_twoBus_witness`, `bernoulliWeight`,
  `bernoulliProdProb`, `bernoulliRoundingExpectation`.
-/

public section

open Filter Matrix Topology
open scoped ContDiff

namespace Papers.arxiv_2510_17071

/-! ### 1. Power Flow Solution Prediction (Section IV-A, Eq. (29)) -/

section SolutionPrediction

/-- Linearized voltage-magnitude predictor around nominal admittance `(gBase, bBase)`. -/
def linearizedVoltageMag {pCard : ℕ} {R : Type*} [Fintype R] (vPBase : Fin pCard → ℝ)
    (Kvg Kvb : Matrix (Fin pCard) R ℝ) (gBase bBase g b : R → ℝ) : Fin pCard → ℝ :=
  vPBase + Kvg *ᵥ (g - gBase) + Kvb *ᵥ (b - bBase)
theorem linearizedVoltageMag_def {pCard : ℕ} {R : Type*} [Fintype R] (vPBase : Fin pCard → ℝ)
    (Kvg Kvb : Matrix (Fin pCard) R ℝ) (gBase bBase g b : R → ℝ) :
    linearizedVoltageMag vPBase Kvg Kvb gBase bBase g b =
      vPBase + Kvg *ᵥ (g - gBase) + Kvb *ᵥ (b - bBase) := by rfl
@[simp, grind =] theorem linearizedVoltageMag_apply {pCard : ℕ} {R : Type*} [Fintype R]
    (vPBase : Fin pCard → ℝ) (Kvg Kvb : Matrix (Fin pCard) R ℝ) (gBase bBase g b : R → ℝ)
    (i : Fin pCard) : linearizedVoltageMag vPBase Kvg Kvb gBase bBase g b i =
      vPBase i + (Kvg *ᵥ (g - gBase)) i + (Kvb *ᵥ (b - bBase)) i := by rfl

/-- Linearized branch-current-magnitude predictor around nominal admittance `(gBase, bBase)`. -/
def linearizedCurrentMag {m : ℕ} {R : Type*} [Fintype R] (lBase : Fin m → ℝ)
    (Klg Klb : Matrix (Fin m) R ℝ) (gBase bBase g b : R → ℝ) : Fin m → ℝ :=
  lBase + Klg *ᵥ (g - gBase) + Klb *ᵥ (b - bBase)
theorem linearizedCurrentMag_def {m : ℕ} {R : Type*} [Fintype R] (lBase : Fin m → ℝ)
    (Klg Klb : Matrix (Fin m) R ℝ) (gBase bBase g b : R → ℝ) :
    linearizedCurrentMag lBase Klg Klb gBase bBase g b =
      lBase + Klg *ᵥ (g - gBase) + Klb *ᵥ (b - bBase) := by rfl
@[simp, grind =] theorem linearizedCurrentMag_apply {m : ℕ} {R : Type*} [Fintype R]
    (lBase : Fin m → ℝ) (Klg Klb : Matrix (Fin m) R ℝ) (gBase bBase g b : R → ℝ) (e : Fin m) :
    linearizedCurrentMag lBase Klg Klb gBase bBase g b e =
      lBase e + (Klg *ᵥ (g - gBase)) e + (Klb *ᵥ (b - bBase)) e := by rfl

/-- First-order admittance-parameterized predictor `[v̂(g, b); ℓ̂(g, b)]` from Eq. (29). -/
def linearizedPredictor {pCard m : ℕ} {R : Type*} [Fintype R] (vPBase : Fin pCard → ℝ)
    (lBase : Fin m → ℝ) (Kvg Kvb : Matrix (Fin pCard) R ℝ) (Klg Klb : Matrix (Fin m) R ℝ)
    (gBase bBase g b : R → ℝ) : Fin (pCard + m) → ℝ :=
  Sum.elim (linearizedVoltageMag vPBase Kvg Kvb gBase bBase g b)
    (linearizedCurrentMag lBase Klg Klb gBase bBase g b) ∘ finSumFinEquiv.symm
theorem linearizedPredictor_def {pCard m : ℕ} {R : Type*} [Fintype R] (vPBase : Fin pCard → ℝ)
    (lBase : Fin m → ℝ) (Kvg Kvb : Matrix (Fin pCard) R ℝ) (Klg Klb : Matrix (Fin m) R ℝ)
    (gBase bBase g b : R → ℝ) :
    linearizedPredictor vPBase lBase Kvg Kvb Klg Klb gBase bBase g b =
      Sum.elim (linearizedVoltageMag vPBase Kvg Kvb gBase bBase g b)
        (linearizedCurrentMag lBase Klg Klb gBase bBase g b) ∘ finSumFinEquiv.symm := by rfl
@[simp, grind =] theorem linearizedPredictor_apply {pCard m : ℕ} {R : Type*} [Fintype R]
    (vPBase : Fin pCard → ℝ) (lBase : Fin m → ℝ) (Kvg Kvb : Matrix (Fin pCard) R ℝ)
    (Klg Klb : Matrix (Fin m) R ℝ) (gBase bBase g b : R → ℝ) (k : Fin (pCard + m)) :
    linearizedPredictor vPBase lBase Kvg Kvb Klg Klb gBase bBase g b k =
      Sum.elim (linearizedVoltageMag vPBase Kvg Kvb gBase bBase g b)
        (linearizedCurrentMag lBase Klg Klb gBase bBase g b) (finSumFinEquiv.symm k) := by rfl

/-- At `(gBase, bBase)`, `linearizedPredictor` matches `[vPBase; lBase]` exactly. -/
@[simp] theorem linearizedPredictor_self {pCard m : ℕ} {R : Type*} [Fintype R]
    (vPBase : Fin pCard → ℝ) (lBase : Fin m → ℝ) (Kvg Kvb : Matrix (Fin pCard) R ℝ)
    (Klg Klb : Matrix (Fin m) R ℝ) (gBase bBase : R → ℝ) :
    linearizedPredictor vPBase lBase Kvg Kvb Klg Klb gBase bBase gBase bBase =
      Sum.elim vPBase lBase ∘ finSumFinEquiv.symm := by
  ext k; obtain ⟨i | e, rfl⟩ := finSumFinEquiv.surjective k <;> simp

private lemma seg_sub_midpoint {R : Type*} (xMin xMax : R → ℝ) (t : ℝ) :
    ((1 - t) • xMin + t • xMax) - (xMin + xMax) / 2 = (t - 1 / 2) • (xMax - xMin) := by
  ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
    smul_eq_mul]; ring

/-- Along `t ↦ ((1 - t) • gMin + t • gMax, (1 - t) • bMin + t • bMax)`, the midpoint-centered
`linearizedPredictor` is affine in `t - 1 / 2`. -/
theorem linearizedPredictor_segment_eq {pCard m : ℕ} {R : Type*} [Fintype R]
    (vPBase : Fin pCard → ℝ) (lBase : Fin m → ℝ) (Kvg Kvb : Matrix (Fin pCard) R ℝ)
    (Klg Klb : Matrix (Fin m) R ℝ) (gMin gMax bMin bMax : R → ℝ) (t : ℝ) :
    linearizedPredictor vPBase lBase Kvg Kvb Klg Klb ((gMin + gMax) / 2) ((bMin + bMax) / 2)
        ((1 - t) • gMin + t • gMax) ((1 - t) • bMin + t • bMax) =
      (Sum.elim vPBase lBase ∘ finSumFinEquiv.symm) +
        (t - 1 / 2) • (Sum.elim (Kvg *ᵥ (gMax - gMin) + Kvb *ᵥ (bMax - bMin))
          (Klg *ᵥ (gMax - gMin) + Klb *ᵥ (bMax - bMin)) ∘ finSumFinEquiv.symm) := by
  ext k; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨i | e, rfl⟩ := finSumFinEquiv.surjective k <;>
    · simp only [linearizedPredictor_apply, Function.comp_apply, Equiv.symm_apply_apply,
        Sum.elim_inl, Sum.elim_inr, linearizedVoltageMag_apply, linearizedCurrentMag_apply]
      rw [seg_sub_midpoint gMin gMax t, seg_sub_midpoint bMin bMax t,
        Matrix.mulVec_smul, Matrix.mulVec_smul]; simp [Pi.smul_apply, smul_eq_mul]; ring

section MidpointBounds
variable {pCard m : ℕ} {R : Type*} [Fintype R] (vPBase : Fin pCard → ℝ) (lBase : Fin m → ℝ)
  (Kvg Kvb : Matrix (Fin pCard) R ℝ) (Klg Klb : Matrix (Fin m) R ℝ) (gMin gMax bMin bMax : R → ℝ)

private lemma midpoint_predictor_eq_taylor {φ : ℝ → Fin (pCard + m) → ℝ}
    (hval : φ (1 / 2) = linearizedPredictor vPBase lBase Kvg Kvb Klg Klb
      ((gMin + gMax) / 2) ((bMin + bMax) / 2) ((gMin + gMax) / 2) ((bMin + bMax) / 2))
    (hder : deriv φ (1 / 2) = deriv (fun s : ℝ ↦ linearizedPredictor vPBase lBase Kvg Kvb Klg Klb
      ((gMin + gMax) / 2) ((bMin + bMax) / 2)
      ((1 - s) • gMin + s • gMax) ((1 - s) • bMin + s • bMax)) (1 / 2)) (t : ℝ) :
    φ (1 / 2) + (t - 1 / 2) • deriv φ (1 / 2) =
      linearizedPredictor vPBase lBase Kvg Kvb Klg Klb ((gMin + gMax) / 2) ((bMin + bMax) / 2)
        ((1 - t) • gMin + t • gMax) ((1 - t) • bMin + t • bMax) := by
  let dir := Sum.elim (Kvg *ᵥ (gMax - gMin) + Kvb *ᵥ (bMax - bMin))
    (Klg *ᵥ (gMax - gMin) + Klb *ᵥ (bMax - bMin)) ∘ finSumFinEquiv.symm
  have hd : deriv (fun s : ℝ ↦ linearizedPredictor vPBase lBase Kvg Kvb Klg Klb
      ((gMin + gMax) / 2) ((bMin + bMax) / 2)
      ((1 - s) • gMin + s • gMax) ((1 - s) • bMin + s • bMax)) (1 / 2) = dir := by
    rw [show (fun s : ℝ ↦ linearizedPredictor vPBase lBase Kvg Kvb Klg Klb
        ((gMin + gMax) / 2) ((bMin + bMax) / 2)
        ((1 - s) • gMin + s • gMax) ((1 - s) • bMin + s • bMax)) =
        fun s : ℝ ↦ (Sum.elim vPBase lBase ∘ finSumFinEquiv.symm) + (s - 1 / 2) • dir from
      funext (linearizedPredictor_segment_eq vPBase lBase Kvg Kvb Klg Klb gMin gMax bMin bMax)]
    simpa using ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).smul_const dir).const_add
      (Sum.elim vPBase lBase ∘ finSumFinEquiv.symm)).deriv
  rw [hval, hder, hd, linearizedPredictor_self,
    linearizedPredictor_segment_eq vPBase lBase Kvg Kvb Klg Klb gMin gMax bMin bMax t]

/-- Quadratic midpoint error bound for `linearizedPredictor` on `[0, 1]`. -/
theorem linearizedPredictor_midpoint_error_le {φ : ℝ → Fin (pCard + m) → ℝ} {M : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc 0 1)) (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv 2 φ t‖ ≤ M)
    (hval : φ (1 / 2) = linearizedPredictor vPBase lBase Kvg Kvb Klg Klb
      ((gMin + gMax) / 2) ((bMin + bMax) / 2) ((gMin + gMax) / 2) ((bMin + bMax) / 2))
    (hder : deriv φ (1 / 2) = deriv (fun s : ℝ ↦ linearizedPredictor vPBase lBase Kvg Kvb Klg Klb
      ((gMin + gMax) / 2) ((bMin + bMax) / 2)
      ((1 - s) • gMin + s • gMax) ((1 - s) • bMin + s • bMax)) (1 / 2)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ t - linearizedPredictor vPBase lBase Kvg Kvb Klg Klb
      ((gMin + gMax) / 2) ((bMin + bMax) / 2)
      ((1 - t) • gMin + t • gMax) ((1 - t) • bMin + t • bMax)‖ ≤ (M / 2) * |t - 1 / 2| ^ 2 := by
  intro t ht
  have hb := Analysis.norm_sub_midpoint_taylor_le (by norm_num : (0 : ℝ) ≤ 1) hφ hM t ht
  rwa [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num,
    midpoint_predictor_eq_taylor vPBase lBase Kvg Kvb Klg Klb gMin gMax bMin bMax hval hder t] at hb

/-- Uniform eighth-diameter midpoint error bound `M / 8` for `linearizedPredictor` on `[0, 1]`. -/
theorem linearizedPredictor_midpoint_eighth_error_le {φ : ℝ → Fin (pCard + m) → ℝ} {M : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc 0 1)) (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv 2 φ t‖ ≤ M)
    (hval : φ (1 / 2) = linearizedPredictor vPBase lBase Kvg Kvb Klg Klb
      ((gMin + gMax) / 2) ((bMin + bMax) / 2) ((gMin + gMax) / 2) ((bMin + bMax) / 2))
    (hder : deriv φ (1 / 2) = deriv (fun s : ℝ ↦ linearizedPredictor vPBase lBase Kvg Kvb Klg Klb
      ((gMin + gMax) / 2) ((bMin + bMax) / 2)
      ((1 - s) • gMin + s • gMax) ((1 - s) • bMin + s • bMax)) (1 / 2)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ t - linearizedPredictor vPBase lBase Kvg Kvb Klg Klb
      ((gMin + gMax) / 2) ((bMin + bMax) / 2)
      ((1 - t) • gMin + t • gMax) ((1 - t) • bMin + t • bMax)‖ ≤ M / 8 := by
  intro t ht
  have hb := Analysis.norm_sub_midpoint_taylor_le_eighth (by norm_num : (0 : ℝ) ≤ 1) hφ hM t ht
  rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num,
    midpoint_predictor_eq_taylor vPBase lBase Kvg Kvb Klg Klb gMin gMax bMin bMax hval hder t] at hb
  simpa using hb

end MidpointBounds

end SolutionPrediction

/-! ### 2. Continuous Admittance Control for Voltage Regulation (Section IV-B-1, Eqs. (30)--(34)) -/

section VoltageRegulation

/-- Extracts active power injection vector `p : Fin n → ℝ` from `z = [p; qP; g; b]`. -/
def vregActivePower {n pCard m : ℕ} (z : Fin (n + pCard + 2 * m) → ℝ) : Fin n → ℝ :=
  fun i ↦ z ⟨i.1, by omega⟩
theorem vregActivePower_def {n pCard m : ℕ} (z : Fin (n + pCard + 2 * m) → ℝ) :
    vregActivePower z = fun i : Fin n ↦ z ⟨i.1, by omega⟩ := by rfl
@[simp, grind =] theorem vregActivePower_apply {n pCard m : ℕ} (z : Fin (n + pCard + 2 * m) → ℝ)
    (i : Fin n) : vregActivePower z i = z ⟨i.1, by omega⟩ := by rfl

/-- Extracts PQ reactive power injection vector `qP : Fin pCard → ℝ` from `z`. -/
def vregReactivePower {n pCard m : ℕ} (z : Fin (n + pCard + 2 * m) → ℝ) : Fin pCard → ℝ :=
  fun j ↦ z ⟨n + j.1, by omega⟩
@[simp, grind =] theorem vregReactivePower_apply {n pCard m : ℕ} (z : Fin (n + pCard + 2 * m) → ℝ)
    (j : Fin pCard) : vregReactivePower z j = z ⟨n + j.1, by omega⟩ := by rfl

/-- Extracts branch conductance vector `g : Fin m → ℝ` from `z = [p; qP; g; b]`. -/
def vregConductance {n pCard m : ℕ} (z : Fin (n + pCard + 2 * m) → ℝ) : Fin m → ℝ :=
  fun e ↦ z ⟨n + pCard + e.1, by omega⟩
@[simp, grind =] theorem vregConductance_apply {n pCard m : ℕ} (z : Fin (n + pCard + 2 * m) → ℝ)
    (e : Fin m) : vregConductance z e = z ⟨n + pCard + e.1, by omega⟩ := by rfl

/-- Extracts branch susceptance vector `b : Fin m → ℝ` from `z = [p; qP; g; b]`. -/
def vregSusceptance {n pCard m : ℕ} (z : Fin (n + pCard + 2 * m) → ℝ) : Fin m → ℝ :=
  fun e ↦ z ⟨n + pCard + m + e.1, by omega⟩
@[simp, grind =] theorem vregSusceptance_apply {n pCard m : ℕ} (z : Fin (n + pCard + 2 * m) → ℝ)
    (e : Fin m) : vregSusceptance z e = z ⟨n + pCard + m + e.1, by omega⟩ := by rfl

/-- Linearized voltage-regulation continuous admittance control problem from Eq. (34). -/
structure VRegProblem (n pCard m : ℕ) where
  /-- Sensitivity matrix `K` mapping `[p; q_P; g; b]` perturbations to `[v; ℓ]`. -/
  K : Matrix (Fin (n + m)) (Fin (n + pCard + 2 * m)) ℝ
  /-- Nominal decision vector `zBase = [pBase; qPBase; gBase; bBase]`. -/
  zBase : Fin (n + pCard + 2 * m) → ℝ
  /-- Nominal output vector `yBase = [vBase; ℓBase]`. -/
  yBase : Fin (n + m) → ℝ
  /-- Nominal branch conductances `gBase`. -/
  gBase : Fin m → ℝ
  /-- Nominal branch susceptances `bBase`. -/
  bBase : Fin m → ℝ
  /-- Componentwise lower bound `zMin` on decision variables. -/
  zMin : Fin (n + pCard + 2 * m) → ℝ
  /-- Componentwise upper bound `zMax` on decision variables. -/
  zMax : Fin (n + pCard + 2 * m) → ℝ
  /-- Ordering `zMin ≤ zMax` of decision variable bounds. -/
  hzBounds : zMin ≤ zMax
  /-- Componentwise lower bound `yMin` on linearized voltage and current magnitudes. -/
  yMin : Fin (n + m) → ℝ
  /-- Componentwise upper bound `yMax` on linearized voltage and current magnitudes. -/
  yMax : Fin (n + m) → ℝ
  /-- Ordering `yMin ≤ yMax` of output bounds. -/
  hyBounds : yMin ≤ yMax
  /-- Scalar lower bound `γMin ∈ [0, 1]` on admittance multipliers. -/
  γMin : ℝ
  /-- Scalar upper bound `γMax ∈ [0, 1]` on admittance multipliers. -/
  γMax : ℝ
  /-- Nonnegativity `0 ≤ γMin` of the lower admittance multiplier bound. -/
  hγMin_nonneg : 0 ≤ γMin
  /-- Upper bound `γMax ≤ 1` on the upper admittance multiplier bound. -/
  hγMax_le_one : γMax ≤ 1
  /-- Ordering `γMin ≤ γMax` of admittance multiplier bounds. -/
  hγBounds : γMin ≤ γMax

/-- Feasibility predicate of the linearized voltage-regulation LP (Eq. (34)). -/
def VRegFeasible {n pCard m : ℕ} (prob : VRegProblem n pCard m)
    (z : Fin (n + pCard + 2 * m) → ℝ) (γ : Fin m → ℝ) : Prop :=
  (prob.yMin ≤ prob.yBase + prob.K *ᵥ (z - prob.zBase)) ∧
    (prob.yBase + prob.K *ᵥ (z - prob.zBase) ≤ prob.yMax) ∧ (prob.zMin ≤ z) ∧ (z ≤ prob.zMax) ∧
    (∀ e : Fin m, prob.γMin ≤ γ e ∧ γ e ≤ prob.γMax) ∧
    (∀ e : Fin m, vregConductance z e = γ e * prob.gBase e) ∧
    (∀ e : Fin m, vregSusceptance z e = γ e * prob.bBase e)
theorem vregFeasible_def {n pCard m : ℕ} (prob : VRegProblem n pCard m)
    (z : Fin (n + pCard + 2 * m) → ℝ) (γ : Fin m → ℝ) :
    VRegFeasible prob z γ =
      ((prob.yMin ≤ prob.yBase + prob.K *ᵥ (z - prob.zBase)) ∧
        (prob.yBase + prob.K *ᵥ (z - prob.zBase) ≤ prob.yMax) ∧ (prob.zMin ≤ z) ∧ (z ≤ prob.zMax) ∧
        (∀ e : Fin m, prob.γMin ≤ γ e ∧ γ e ≤ prob.γMax) ∧
        (∀ e : Fin m, vregConductance z e = γ e * prob.gBase e) ∧
        (∀ e : Fin m, vregSusceptance z e = γ e * prob.bBase e)) := by rfl
@[simp, grind =] theorem vregFeasible_iff {n pCard m : ℕ} (prob : VRegProblem n pCard m)
    (z : Fin (n + pCard + 2 * m) → ℝ) (γ : Fin m → ℝ) :
    VRegFeasible prob z γ ↔
      (prob.yMin ≤ prob.yBase + prob.K *ᵥ (z - prob.zBase)) ∧
        (prob.yBase + prob.K *ᵥ (z - prob.zBase) ≤ prob.yMax) ∧ (prob.zMin ≤ z) ∧ (z ≤ prob.zMax) ∧
        (∀ e : Fin m, prob.γMin ≤ γ e ∧ γ e ≤ prob.γMax) ∧
        (∀ e : Fin m, vregConductance z e = γ e * prob.gBase e) ∧
        (∀ e : Fin m, vregSusceptance z e = γ e * prob.bBase e) := by rfl

/-- Total active power injection objective `1ᵀ p` of Eq. (34). -/
def vregObjective {n : ℕ} (p : Fin n → ℝ) : ℝ := ∑ i : Fin n, p i
theorem vregObjective_def {n : ℕ} (p : Fin n → ℝ) : vregObjective p = ∑ i : Fin n, p i := by rfl
@[simp, grind =] theorem vregObjective_apply {n : ℕ} (p : Fin n → ℝ) :
    vregObjective p = ∑ i : Fin n, p i := by rfl

private lemma continuous_mulVec_sub {r c : ℕ} (K : Matrix (Fin r) (Fin c) ℝ)
    (yBase : Fin r → ℝ) (zBase : Fin c → ℝ) (i : Fin r) :
    Continuous fun z : Fin c → ℝ ↦ (yBase + K *ᵥ (z - zBase)) i := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.sub_apply]; fun_prop

/-- The feasible set `{(z, γ) | VRegFeasible prob z γ}` of Eq. (34) is compact. -/
theorem vregFeasible_isCompact {n pCard m : ℕ} (prob : VRegProblem n pCard m) :
    IsCompact {q : (Fin (n + pCard + 2 * m) → ℝ) × (Fin m → ℝ) | VRegFeasible prob q.1 q.2} := by
  have hbox : IsCompact ((Set.pi Set.univ fun k ↦ Set.Icc (prob.zMin k) (prob.zMax k)) ×ˢ
      (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc prob.γMin prob.γMax)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hcy : Continuous fun q : (Fin (n + pCard + 2 * m) → ℝ) × (Fin m → ℝ) ↦
      prob.yBase + prob.K *ᵥ (q.1 - prob.zBase) :=
    continuous_pi fun r ↦ (continuous_mulVec_sub prob.K prob.yBase prob.zBase r).comp continuous_fst
  have hclosed : IsClosed
      {q : (Fin (n + pCard + 2 * m) → ℝ) × (Fin m → ℝ) | VRegFeasible prob q.1 q.2} := by
    dsimp only [VRegFeasible, vregConductance, vregSusceptance]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_le (continuous_const (y := prob.yMin)) hcy) <|
      IsClosed.inter (isClosed_le hcy (continuous_const (y := prob.yMax))) <|
      IsClosed.inter (isClosed_le (continuous_const (y := prob.zMin)) continuous_fst) <|
      IsClosed.inter (isClosed_le continuous_fst (continuous_const (y := prob.zMax))) <|
      IsClosed.inter (isClosed_iInter fun e ↦ (isClosed_le (continuous_const (y := prob.γMin))
        ((continuous_apply e).comp continuous_snd)).inter (isClosed_le
        ((continuous_apply e).comp continuous_snd) (continuous_const (y := prob.γMax)))) <|
      IsClosed.inter (isClosed_iInter fun e ↦ isClosed_eq ((continuous_apply
        (ι := Fin (n + pCard + 2 * m)) ⟨n + pCard + e.1, by omega⟩).comp continuous_fst)
        (((continuous_apply e).comp continuous_snd).mul
          (continuous_const (y := prob.gBase e)))) <|
      isClosed_iInter fun e ↦ isClosed_eq ((continuous_apply (ι := Fin (n + pCard + 2 * m))
        ⟨n + pCard + m + e.1, by omega⟩).comp continuous_fst)
        (((continuous_apply e).comp continuous_snd).mul
          (continuous_const (y := prob.bBase e)))
  exact hbox.of_isClosed_subset hclosed fun q ⟨_, _, hzmin, hzmax, hγ, _, _⟩ ↦
    ⟨fun k _ ↦ ⟨hzmin k, hzmax k⟩, fun e _ ↦ hγ e⟩

/-- Every nonempty feasible voltage-regulation problem (Eq. (34)) attains its maximum active power
injection objective. -/
theorem vreg_exists_maximizer {n pCard m : ℕ} (prob : VRegProblem n pCard m)
    (hne : ∃ z γ, VRegFeasible prob z γ) :
    ∃ zStar γStar, VRegFeasible prob zStar γStar ∧
      ∀ z γ, VRegFeasible prob z γ →
        vregObjective (vregActivePower z) ≤ vregObjective (vregActivePower zStar) := by
  let S : Set ((Fin (n + pCard + 2 * m) → ℝ) × (Fin m → ℝ)) := {q | VRegFeasible prob q.1 q.2}
  obtain ⟨z₀, γ₀, hfeas₀⟩ := hne
  have hcont : Continuous fun q : (Fin (n + pCard + 2 * m) → ℝ) × (Fin m → ℝ) ↦
      vregObjective (vregActivePower q.1) := by simp only [vregObjective, vregActivePower]; fun_prop
  obtain ⟨⟨zStar, γStar⟩, hmem, hmax⟩ :=
    (vregFeasible_isCompact prob).exists_isMaxOn ⟨(z₀, γ₀), hfeas₀⟩ hcont.continuousOn
  exact ⟨zStar, γStar, hmem, fun z γ hfeas ↦ hmax (show (z, γ) ∈ S from hfeas)⟩

/-- Widening `[γMin, γMax]` preserves feasibility of every `(z, γ)`. -/
theorem vregFeasible_mono {n pCard m : ℕ} (prob prob' : VRegProblem n pCard m)
    (hK : prob'.K = prob.K) (hzB : prob'.zBase = prob.zBase) (hyB : prob'.yBase = prob.yBase)
    (hgB : prob'.gBase = prob.gBase) (hbB : prob'.bBase = prob.bBase)
    (hzMin : prob'.zMin = prob.zMin) (hzMax : prob'.zMax = prob.zMax)
    (hyMin : prob'.yMin = prob.yMin) (hyMax : prob'.yMax = prob.yMax)
    (hγMin : prob'.γMin ≤ prob.γMin) (hγMax : prob.γMax ≤ prob'.γMax)
    {z : Fin (n + pCard + 2 * m) → ℝ} {γ : Fin m → ℝ}
    (hfeas : VRegFeasible prob z γ) : VRegFeasible prob' z γ := by
  rcases hfeas with ⟨hy1, hy2, hz1, hz2, hγ, hg, hb⟩
  exact ⟨by simpa [hK, hzB, hyB, hyMin] using hy1, by simpa [hK, hzB, hyB, hyMax] using hy2,
    by simpa [hzMin] using hz1, by simpa [hzMax] using hz2,
    fun e ↦ ⟨hγMin.trans (hγ e).1, (hγ e).2.trans hγMax⟩,
    fun e ↦ by simpa [hgB] using hg e, fun e ↦ by simpa [hbB] using hb e⟩

/-- Widening `[γMin, γMax]` to `[γMin', γMax']` preserves feasibility and weakly increases the
optimal active power injection capacity. -/
theorem vreg_monotonicity {n pCard m : ℕ} (prob prob' : VRegProblem n pCard m)
    (hK : prob'.K = prob.K) (hzB : prob'.zBase = prob.zBase) (hyB : prob'.yBase = prob.yBase)
    (hgB : prob'.gBase = prob.gBase) (hbB : prob'.bBase = prob.bBase)
    (hzMin : prob'.zMin = prob.zMin) (hzMax : prob'.zMax = prob.zMax)
    (hyMin : prob'.yMin = prob.yMin) (hyMax : prob'.yMax = prob.yMax)
    (hγMin : prob'.γMin ≤ prob.γMin) (hγMax : prob.γMax ≤ prob'.γMax)
    (hne : ∃ z γ, VRegFeasible prob z γ) :
    (∀ z γ, VRegFeasible prob z γ → VRegFeasible prob' z γ) ∧
      ∃ zStar γStar zStar' γStar', VRegFeasible prob zStar γStar ∧
        (∀ z γ, VRegFeasible prob z γ →
          vregObjective (vregActivePower z) ≤ vregObjective (vregActivePower zStar)) ∧
        VRegFeasible prob' zStar' γStar' ∧
        (∀ z γ, VRegFeasible prob' z γ →
          vregObjective (vregActivePower z) ≤ vregObjective (vregActivePower zStar')) ∧
        vregObjective (vregActivePower zStar) ≤ vregObjective (vregActivePower zStar') := by
  have hmono : ∀ z γ, VRegFeasible prob z γ → VRegFeasible prob' z γ := fun z γ h ↦
    vregFeasible_mono prob prob' hK hzB hyB hgB hbB hzMin hzMax hyMin hyMax hγMin hγMax h
  obtain ⟨zStar, γStar, hfeas, hmax⟩ := vreg_exists_maximizer prob hne
  obtain ⟨zStar', γStar', hfeas', hmax'⟩ :=
    vreg_exists_maximizer prob' ⟨zStar, γStar, hmono zStar γStar hfeas⟩
  exact ⟨hmono, zStar, γStar, zStar', γStar', hfeas, hmax, hfeas', hmax',
    hmax' zStar γStar (hmono zStar γStar hfeas)⟩

/-- Explicit two-bus distribution voltage-regulation problem (`n = 2`, `pCard = 1`, `m = 1`). -/
noncomputable def twoBusVRegProblem : VRegProblem 2 1 1 where
  K := Matrix.of ![![0, 0, 0, 0, 0], ![0, 1 / 2, 1 / 2, 1 / 10, -1 / 10], ![0, 1, 0, 0, 0]]
  zBase := ![0, 0, 0, 1, -1]; yBase := ![1, 1, 0]; gBase := ![1]; bBase := ![-1]
  zMin := ![-2, 0, -1 / 10, 0, -2]; zMax := ![0, 2, 1 / 10, 2, 0]
  hzBounds := by intro i; fin_cases i <;> norm_num
  yMin := ![1, 9 / 10, 0]; yMax := ![1, 11 / 10, 1]
  hyBounds := by intro i; fin_cases i <;> norm_num
  γMin := 1 / 2
  γMax := 1
  hγMin_nonneg := by norm_num
  hγMax_le_one := by norm_num
  hγBounds := by norm_num

/-- Non-vacuous two-bus distribution voltage-regulation witness: `VRegFeasible` is nonempty and
achieves optimal active injection capacity `1 / 2` at `γ* = ![1 / 2]`. -/
theorem vreg_twoBus_witness :
    let zStar : Fin (2 + 1 + 2 * 1) → ℝ := ![0, 1 / 2, -1 / 10, 1 / 2, -1 / 2]
    let γStar : Fin 1 → ℝ := ![1 / 2]
    VRegFeasible twoBusVRegProblem zStar γStar ∧
      vregObjective (vregActivePower zStar) = 1 / 2 ∧
      ∀ z γ, VRegFeasible twoBusVRegProblem z γ →
        vregObjective (vregActivePower z) ≤ vregObjective (vregActivePower zStar) := by
  intro zStar γStar
  have hfeas : VRegFeasible twoBusVRegProblem zStar γStar :=
    ⟨fun r ↦ by fin_cases r <;> simp [twoBusVRegProblem, zStar]; norm_num,
     fun r ↦ by fin_cases r <;> simp [twoBusVRegProblem, zStar] <;> norm_num,
     fun k ↦ by fin_cases k <;> simp [twoBusVRegProblem, zStar]; norm_num,
     fun k ↦ by fin_cases k <;> simp [twoBusVRegProblem, zStar] <;> norm_num,
     fun e ↦ by fin_cases e; simp [twoBusVRegProblem, γStar]; norm_num,
     fun e ↦ by fin_cases e; simp [twoBusVRegProblem, zStar, γStar],
     fun e ↦ by fin_cases e; simp [twoBusVRegProblem, zStar, γStar]; norm_num⟩
  have hobj : vregObjective (vregActivePower zStar) = 1 / 2 := by
    simp [vregObjective, vregActivePower, zStar, Fin.sum_univ_two]
  refine ⟨hfeas, hobj, fun z γ ⟨_, hyMax, hzMin, hzMax, hγ, hg, hb⟩ ↦ ?_⟩
  have hg0 : z 3 = γ 0 := by simpa [twoBusVRegProblem, vregConductance] using hg 0
  have hb0 : z 4 = -γ 0 := by simpa [twoBusVRegProblem, vregSusceptance] using hb 0
  have hz0 : z 0 ≤ 0 := by simpa [twoBusVRegProblem] using hzMax 0
  have hq2 : -1 / 10 ≤ z 2 := by simpa [twoBusVRegProblem] using hzMin 2
  have hγ0 : 1 / 2 ≤ γ 0 := by simpa [twoBusVRegProblem] using (hγ 0).1
  have hv1 := hyMax 1
  dsimp only [twoBusVRegProblem, Pi.add_apply, Matrix.mulVec, dotProduct, Pi.sub_apply,
    Matrix.of_apply] at hv1
  rw [Fin.sum_univ_five] at hv1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hv1
  rw [hobj, show vregObjective (vregActivePower z) = z 0 + z 1 by
    simp [vregObjective, vregActivePower, Fin.sum_univ_two]]
  linarith [hz0, hq2, hγ0]

end VoltageRegulation

/-! ### 3. Discrete Topology Control (Section IV-B-2 & `switch_v2.tex`) -/

section DiscreteTopologyControl

/-- Line congestion ratio `‖u‖^2 / uMax^2` from Eq. (35). -/
noncomputable def lineCongestionMetric (u : ℂ) (uMax : ℝ) : ℝ := ‖u‖ ^ 2 / uMax ^ 2
theorem lineCongestionMetric_def (u : ℂ) (uMax : ℝ) :
    lineCongestionMetric u uMax = ‖u‖ ^ 2 / uMax ^ 2 := by rfl
theorem lineCongestionMetric_nonneg (u : ℂ) (uMax : ℝ) : 0 ≤ lineCongestionMetric u uMax := by
  rw [lineCongestionMetric_def]; positivity

/-- Under `0 < uMax`, `lineCongestionMetric u uMax ≤ 1` holds iff `‖u‖ ≤ uMax`. -/
theorem lineCongestionMetric_le_one_iff {u : ℂ} {uMax : ℝ} (hu : 0 < uMax) :
    lineCongestionMetric u uMax ≤ 1 ↔ ‖u‖ ≤ uMax := by
  rw [lineCongestionMetric_def, div_le_one (sq_pos_of_pos hu)]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg u], fun h ↦ sq_le_sq' (by linarith [norm_nonneg u]) h⟩

/-- Total congestion objective `C(x; z) = ∑ e, z e * (‖u e‖^2 / (uMax e)^2)` of Eq. (35). -/
noncomputable def congestionObjective {m : ℕ} (z : Fin m → ℝ) (u : Fin m → ℂ)
    (uMax : Fin m → ℝ) : ℝ := ∑ e : Fin m, z e * lineCongestionMetric (u e) (uMax e)
theorem congestionObjective_def {m : ℕ} (z : Fin m → ℝ) (u : Fin m → ℂ) (uMax : Fin m → ℝ) :
    congestionObjective z u uMax = ∑ e : Fin m, z e * lineCongestionMetric (u e) (uMax e) := by
  rfl
@[simp, grind =] theorem congestionObjective_apply {m : ℕ} (z : Fin m → ℝ) (u : Fin m → ℂ)
    (uMax : Fin m → ℝ) :
    congestionObjective z u uMax = ∑ e : Fin m, z e * lineCongestionMetric (u e) (uMax e) := by
  rfl
theorem congestionObjective_nonneg {m : ℕ} {z : Fin m → ℝ} (hz : ∀ e, 0 ≤ z e)
    (u : Fin m → ℂ) (uMax : Fin m → ℝ) : 0 ≤ congestionObjective z u uMax := by
  rw [congestionObjective_def]
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hz e) (lineCongestionMetric_nonneg (u e) (uMax e))

/-- Derivative identity for squared branch current magnitude (Eq. (36)):
`(‖u‖^2)'(γ) = 2 * ‖u γ‖ * (‖u‖)'(γ)` whenever `u` is real-differentiable at `γ` and
`u γ ≠ 0`. -/
theorem deriv_normSq_current_eq {u : ℝ → ℂ} {γ : ℝ}
    (hu : DifferentiableAt ℝ u γ) (hne : u γ ≠ 0) :
    deriv (fun t ↦ ‖u t‖ ^ 2) γ = 2 * ‖u γ‖ * deriv (fun t ↦ ‖u t‖) γ := by
  have hpow : HasDerivAt (fun t ↦ ‖u t‖ ^ 2)
      (((2 : ℕ) : ℝ) * ‖u γ‖ ^ (2 - 1) * deriv (fun t ↦ ‖u t‖) γ) γ :=
    (hu.norm ℂ hne).hasDerivAt.pow 2
  simpa using hpow.deriv

/-- Binary switching-vector predicate `z ∈ {0, 1}^m`. -/
def IsBinaryVector {m : ℕ} (z : Fin m → ℝ) : Prop := ∀ e : Fin m, z e = 0 ∨ z e = 1
theorem isBinaryVector_def {m : ℕ} (z : Fin m → ℝ) :
    IsBinaryVector z = ∀ e : Fin m, z e = 0 ∨ z e = 1 := by rfl
@[simp, grind =] theorem isBinaryVector_iff {m : ℕ} (z : Fin m → ℝ) :
    IsBinaryVector z ↔ ∀ e : Fin m, z e = 0 ∨ z e = 1 := by rfl

/-- Continuous knapsack LP feasible set `{γ ∈ [0, 1]^m | ∑ e, γ e ≤ K}` from Eq. (37). -/
def KnapsackFeasible (m K : ℕ) (γ : Fin m → ℝ) : Prop :=
  (∀ e : Fin m, 0 ≤ γ e ∧ γ e ≤ 1) ∧ ∑ e : Fin m, γ e ≤ (K : ℝ)
theorem knapsackFeasible_def (m K : ℕ) (γ : Fin m → ℝ) :
    KnapsackFeasible m K γ = ((∀ e : Fin m, 0 ≤ γ e ∧ γ e ≤ 1) ∧ ∑ e : Fin m, γ e ≤ (K : ℝ)) :=
  by rfl
@[simp, grind =] theorem knapsackFeasible_iff (m K : ℕ) (γ : Fin m → ℝ) :
    KnapsackFeasible m K γ ↔ (∀ e : Fin m, 0 ≤ γ e ∧ γ e ≤ 1) ∧ ∑ e : Fin m, γ e ≤ (K : ℝ) :=
  by rfl

private def costOrder {m : ℕ} (c : Fin m → ℝ) (e₁ e₂ : Fin m) : Prop :=
  c e₁ < c e₂ ∨ (c e₁ = c e₂ ∧ e₁ ≤ e₂)
private lemma costOrder_isTrans {m : ℕ} (c : Fin m → ℝ) : IsTrans (Fin m) (costOrder c) where
  trans _ _ _ h1 h2 := by
    rcases h1 with a | ⟨e1, l1⟩ <;> rcases h2 with b | ⟨e2, l2⟩ <;>
      first | exact Or.inl (a.trans b) | exact Or.inl (e2 ▸ a) | exact Or.inl (e1 ▸ b) |
        exact Or.inr ⟨e1.trans e2, l1.trans l2⟩
private lemma costOrder_antisymm {m : ℕ} (c : Fin m → ℝ) : Std.Antisymm (costOrder c) where
  antisymm _ _ h1 h2 := by
    rcases h1 with a | ⟨_, l1⟩ <;> rcases h2 with b | ⟨_, l2⟩ <;>
      first | exact absurd a (lt_asymm b) | linarith | exact le_antisymm l1 l2
private lemma costOrder_total {m : ℕ} (c : Fin m → ℝ) : Std.Total (costOrder c) where
  total a b := by
    rcases lt_trichotomy (c a) (c b) with h | h | h
    · exact .inl (.inl h)
    · rcases le_total a b with l | l <;> [exact .inl (.inr ⟨h, l⟩); exact .inr (.inr ⟨h.symm, l⟩)]
    · exact .inr (.inl h)
private lemma costOrder_le {m : ℕ} {c : Fin m → ℝ} {a b : Fin m} (h : costOrder c a b) :
    c a ≤ c b := by rcases h with hlt | ⟨heq, _⟩ <;> linarith

/-- Exact binary integrality of the continuous knapsack LP (Eq. (37)): for any cost vector
`c : Fin m → ℝ` and budget `K : ℕ`, there exists a binary vector `γ* ∈ {0, 1}^m` in
`KnapsackFeasible m K` minimizing `∑ e, c e * γ e` over `KnapsackFeasible m K`. -/
theorem knapsack_lp_exact_binary_minimizer {m K : ℕ} (c : Fin m → ℝ) :
    ∃ γStar : Fin m → ℝ, IsBinaryVector γStar ∧ KnapsackFeasible m K γStar ∧
      ∀ γ : Fin m → ℝ, KnapsackFeasible m K γ →
        ∑ e : Fin m, c e * γStar e ≤ ∑ e : Fin m, c e * γ e := by
  classical
  let _ := costOrder_isTrans c; let _ := costOrder_antisymm c; let _ := costOrder_total c
  let negSet : Finset (Fin m) := Finset.univ.filter fun e ↦ c e < 0
  let L : List (Fin m) := negSet.sort (costOrder c)
  let S : Finset (Fin m) := (L.take K).toFinset
  let γStar : Fin m → ℝ := fun e ↦ if e ∈ S then 1 else 0
  have hL_pair : L.Pairwise (costOrder c) := negSet.pairwise_sort (costOrder c)
  have hsum_card : ∑ e : Fin m, γStar e = (S.card : ℝ) := by simp [γStar]
  refine ⟨γStar, fun e ↦ by by_cases he : e ∈ S <;> simp [γStar, he],
    ⟨fun e ↦ by by_cases he : e ∈ S <;> simp [γStar, he], by
      rw [hsum_card]
      exact Nat.cast_le.mpr ((List.toFinset_card_le _).trans (List.length_take_le K L))⟩,
    fun γ ⟨hγbox, hγsum⟩ ↦ ?_⟩
  by_cases hcard : negSet.card ≤ K
  · have hlen_le : L.length ≤ K := by
      dsimp only [L]
      rw [Finset.length_sort]
      exact hcard
    have hS_neg : S = negSet := by
      dsimp only [S]
      rw [List.take_of_length_le hlen_le]
      exact negSet.sort_toFinset (costOrder c)
    refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases he : e ∈ S
    · have he_neg : e ∈ negSet := hS_neg ▸ he
      have hc : c e < 0 := (Finset.mem_filter.mp he_neg).2
      simpa [γStar, he] using mul_le_mul_of_nonpos_left (hγbox e).2 hc.le
    · have hnot : e ∉ negSet := hS_neg ▸ he
      simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      simpa [γStar, he] using mul_nonneg hnot (hγbox e).1
  · have hK_lt : K < L.length := by rw [Finset.length_sort]; omega
    have hS_card : S.card = K := by
      rw [List.toFinset_card_of_nodup (negSet.sort_nodup (costOrder c)).take,
        List.length_take_of_le hK_lt.le]
    let θ : ℝ := c (L[K]'hK_lt)
    have hθ_neg : θ < 0 :=
      (Finset.mem_filter.mp ((Finset.mem_sort (costOrder c)).mp (List.getElem_mem hK_lt))).2
    have hS_le : ∀ e ∈ S, c e ≤ θ := fun e he ↦ by
      obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he)
      have hi_len : i < K := by rwa [List.length_take_of_le hK_lt.le] at hi
      rw [← show L[i]'(hi_len.trans hK_lt) = e by simpa [List.getElem_take] using hi_eq]
      exact costOrder_le ((List.pairwise_iff_getElem.mp hL_pair) i K _ hK_lt hi_len)
    have hnotS_ge : ∀ e, e ∉ S → θ ≤ c e := fun e he ↦ by
      by_cases he_neg : e ∈ negSet
      · obtain ⟨j, hj, hj_eq⟩ :=
          List.mem_iff_getElem.mp ((Finset.mem_sort (costOrder c)).mpr he_neg)
        have hKj : K ≤ j := by
          by_contra hlt; apply he; rw [List.mem_toFinset]
          exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take_of_le hK_lt.le]; omega,
            by simpa [List.getElem_take] using hj_eq⟩
        rcases eq_or_lt_of_le hKj with rfl | hK_lt_j
        · rw [← hj_eq]
        · exact hj_eq ▸ costOrder_le ((List.pairwise_iff_getElem.mp hL_pair) K j hK_lt hj hK_lt_j)
      · simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at he_neg; linarith
    have hterm : ∑ e : Fin m, (c e - θ) * (γStar e - γ e) ≤ 0 := Finset.sum_nonpos fun e _ ↦ by
      by_cases he : e ∈ S
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hS_le e he))
          (by simp [γStar, he, sub_nonneg.mpr (hγbox e).2])
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hnotS_ge e he))
          (by simp [γStar, he, (hγbox e).1])
    have hsumStar : ∑ e : Fin m, γStar e = (K : ℝ) := by simp [γStar, hS_card]
    have hbudget : θ * (∑ e : Fin m, γStar e - ∑ e : Fin m, γ e) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hθ_neg.le (by linarith)
    rw [← sub_nonpos, show ∑ e : Fin m, c e * γStar e - ∑ e : Fin m, c e * γ e =
        ∑ e : Fin m, (c e - θ) * (γStar e - γ e) +
          θ * (∑ e : Fin m, γStar e - ∑ e : Fin m, γ e) by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; ring]
    linarith

/-- Discrete topology control problem for `QuickSwitch` (Eq. (35), Algorithm 1). -/
structure DiscreteTopologyProblem (n m : ℕ) where
  /-- Bus partition into PV/slack and PQ buses. -/
  bp : BusPartition n
  /-- Sending bus index of each controllable line. -/
  fromNode : Fin m → Fin n
  /-- Receiving bus index of each controllable line. -/
  toNode : Fin m → Fin n
  /-- Sending-end complex transformer tap ratio on each controllable line. -/
  tapFrom : Fin m → ℂ
  /-- Receiving-end complex transformer tap ratio on each controllable line. -/
  tapTo : Fin m → ℂ
  /-- Nominal series complex admittance on each controllable line. -/
  yBrNom : Fin m → ℂ
  /-- Fixed nodal shunt complex admittances. -/
  ySh : Fin n → ℂ
  /-- Specified voltage magnitudes at voltage-controlled buses. -/
  vV : Fin bp.vSet.card → ℝ
  /-- Reference phase angle at the slack bus. -/
  δSlack : ℝ
  /-- Specified active power injections at non-slack buses. -/
  pSpec : Fin (n - 1) → ℝ
  /-- Specified reactive power injections at PQ buses. -/
  qSpec : Fin bp.pSet.card → ℝ
  /-- Thermal current magnitude limits on controllable lines. -/
  uMax : Fin m → ℝ
  /-- Positivity of thermal current magnitude limits. -/
  huMax : ∀ e : Fin m, 0 < uMax e
  /-- Discrete switching constraint set `Z`. -/
  Z : Set (Fin m → ℝ)
  /-- Engineering feasibility predicate on switching configuration and voltage state. -/
  engConstr : (Fin m → ℝ) → (Fin n → ℂ) → Prop

/-- Parameterized branch-and-shunt admittance weights induced by switching vector `z`. -/
def discreteBranchWeight {n m : ℕ} (prob : DiscreteTopologyProblem n m)
    (z : Fin m → ℝ) : Fin m ⊕ Fin n → ℂ :=
  Sum.elim (fun e ↦ (z e : ℂ) * prob.yBrNom e) prob.ySh
@[simp, grind =] theorem discreteBranchWeight_apply_inl {n m : ℕ}
    (prob : DiscreteTopologyProblem n m) (z : Fin m → ℝ) (e : Fin m) :
    discreteBranchWeight prob z (Sum.inl e) = (z e : ℂ) * prob.yBrNom e := by rfl
@[simp, grind =] theorem discreteBranchWeight_apply_inr {n m : ℕ}
    (prob : DiscreteTopologyProblem n m) (z : Fin m → ℝ) (i : Fin n) :
    discreteBranchWeight prob z (Sum.inr i) = prob.ySh i := by rfl

/-- On switchable branches, `discreteBranchWeight` coincides with `paramBranchAdmittance`. -/
theorem discreteBranchWeight_inl_eq_paramBranchAdmittance {n m : ℕ}
    (prob : DiscreteTopologyProblem n m) (z : Fin m → ℝ) (e : Fin m) :
    discreteBranchWeight prob z (Sum.inl e) =
      paramBranchAdmittance Finset.univ prob.yBrNom (fun i ↦ (z i : ℂ)) e := by
  rw [discreteBranchWeight_apply_inl, paramBranchAdmittance_mem _ _ _ (Finset.mem_univ e)]

/-- Augmented branch-and-shunt incidence matrix for a `DiscreteTopologyProblem`. -/
def discreteIncidence {n m : ℕ} (prob : DiscreteTopologyProblem n m) :
    Matrix (Fin m ⊕ Fin n) (Fin n) ℂ :=
  ElectricalNetwork.augmentedIncidenceMatrix prob.fromNode prob.toNode prob.tapFrom prob.tapTo

/-- Slack-reduced AC power flow equations for switching vector `z`. -/
def discreteACPFReduced {n m : ℕ} (prob : DiscreteTopologyProblem n m)
    (z : Fin m → ℝ) (vP : Fin prob.bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) : Prop :=
  reducedKappa (discreteIncidence prob) prob.bp prob.vV prob.δSlack prob.pSpec prob.qSpec
    vP δRed (fun r ↦ (discreteBranchWeight prob z r).re)
    (fun r ↦ (discreteBranchWeight prob z r).im) = 0

/-- AC power flow solution relation `ACPF(z, x)` linking `z` and complex nodal voltage `x`. -/
def discreteACPFState {n m : ℕ} (prob : DiscreteTopologyProblem n m)
    (z : Fin m → ℝ) (x : Fin n → ℂ) : Prop :=
  ∃ vP δRed, discreteACPFReduced prob z vP δRed ∧
    x = ElectricalNetwork.polarVoltage (assembleVoltageMag prob.bp vP prob.vV)
      (assembleAngle prob.bp prob.δSlack δRed)

/-- Branch current vector induced by `(z, x)` on a `DiscreteTopologyProblem`. -/
noncomputable def discreteBranchCurrent {n m : ℕ} (prob : DiscreteTopologyProblem n m)
    (z : Fin m → ℝ) (x : Fin n → ℂ) (e : Fin m) : ℂ :=
  ElectricalNetwork.branchShuntCurrent (discreteIncidence prob)
    (discreteBranchWeight prob z) x (Sum.inl e)

/-- Full feasibility predicate for the discrete topology program (Eq. (35)). -/
def DiscreteTopologyFeasible {n m : ℕ} (prob : DiscreteTopologyProblem n m)
    (z : Fin m → ℝ) (x : Fin n → ℂ) : Prop :=
  IsBinaryVector z ∧ z ∈ prob.Z ∧ discreteACPFState prob z x ∧ prob.engConstr z x

private noncomputable def quickSwitchGrad {n m : ℕ} (prob : DiscreteTopologyProblem n m)
    (z : Fin m → ℝ) (x : Fin n → ℂ) : Fin m → ℝ :=
  fun e ↦ lineCongestionMetric (discreteBranchCurrent prob z x e) (prob.uMax e)

/-- Exact binary minimization subproblem `arg min_{z ∈ Z ∩ {0, 1}^m} ⟨g, z⟩` in Algorithm 1. -/
noncomputable def quickSwitchSelect {n m : ℕ} (prob : DiscreteTopologyProblem n m)
    (g : Fin m → ℝ) : Option (Fin m → ℝ) :=
  let cand : Finset (Fin m → Bool) :=
    @Finset.filter (Fin m → Bool) (fun b ↦ (fun e ↦ if b e then (1 : ℝ) else 0) ∈ prob.Z)
      (fun _ ↦ Classical.propDecidable _) Finset.univ
  @dite _ cand.Nonempty (Classical.propDecidable _)
    (fun h ↦ let bStar := (Finset.exists_min_image cand
        (fun b ↦ ∑ e : Fin m, g e * (if b e then (1 : ℝ) else 0)) h).choose
      some (fun e ↦ if bStar e then 1 else 0)) (fun _ ↦ none)

private lemma quickSwitchSelect_sound {n m : ℕ} (prob : DiscreteTopologyProblem n m)
    (g zStar : Fin m → ℝ) (h : quickSwitchSelect prob g = some zStar) :
    IsBinaryVector zStar ∧ zStar ∈ prob.Z ∧
      ∀ z ∈ prob.Z, IsBinaryVector z → ∑ e : Fin m, g e * zStar e ≤ ∑ e : Fin m, g e * z e := by
  classical
  dsimp only [quickSwitchSelect] at h; split_ifs at h with hne
  simp only [Option.some.injEq] at h; subst h
  set cand := @Finset.filter (Fin m → Bool)
    (fun b ↦ (fun e ↦ if b e then (1 : ℝ) else 0) ∈ prob.Z)
    (fun _ ↦ Classical.propDecidable _) Finset.univ
  set bStar := (Finset.exists_min_image cand
    (fun b ↦ ∑ e : Fin m, g e * (if b e then (1 : ℝ) else 0)) hne).choose
  have hbStar := (Finset.exists_min_image cand
    (fun b ↦ ∑ e : Fin m, g e * (if b e then (1 : ℝ) else 0)) hne).choose_spec
  refine ⟨fun e ↦ by cases bStar e <;> simp, (Finset.mem_filter.mp hbStar.1).2,
    fun z hz hbin ↦ ?_⟩
  let bz : Fin m → Bool := fun e ↦ decide (z e = 1)
  have hbz_eq : (fun e ↦ if bz e then (1 : ℝ) else 0) = z := by
    ext e; rcases hbin e with h0 | h1 <;> simp [bz, *]
  exact (hbStar.2 bz (Finset.mem_filter.mpr ⟨Finset.mem_univ bz, hbz_eq ▸ hz⟩)).trans_eq
    (Finset.sum_congr rfl fun e _ ↦ by rw [congrFun hbz_eq e])

/-- AC power-flow solver step `ACPF(z)` returning a nodal voltage `x` when solvable. -/
noncomputable def quickSwitchACPF {n m : ℕ} (prob : DiscreteTopologyProblem n m)
    (z : Fin m → ℝ) : Option (Fin n → ℂ) :=
  @dite _ (∃ vP δRed, discreteACPFReduced prob z vP δRed) (Classical.propDecidable _)
    (fun h ↦ some (ElectricalNetwork.polarVoltage (assembleVoltageMag prob.bp h.choose prob.vV)
      (assembleAngle prob.bp prob.δSlack h.choose_spec.choose))) (fun _ ↦ none)

private lemma quickSwitchACPF_sound {n m : ℕ} (prob : DiscreteTopologyProblem n m)
    (z : Fin m → ℝ) (x : Fin n → ℂ) (h : quickSwitchACPF prob z = some x) :
    discreteACPFState prob z x := by
  dsimp only [quickSwitchACPF] at h; split_ifs at h with hex
  exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec,
    (Option.some.injEq _ _ |>.mp h).symm⟩

/-- Single iteration of Algorithm 1 (`QuickSwitch`). -/
noncomputable def quickSwitchStep {n m : ℕ} (prob : DiscreteTopologyProblem n m)
    (state : (Fin m → ℝ) × (Fin n → ℂ)) : Option ((Fin m → ℝ) × (Fin n → ℂ)) :=
  @ite _ (DiscreteTopologyFeasible prob state.1 state.2) (Classical.propDecidable _) (some state)
    (match quickSwitchSelect prob (quickSwitchGrad prob state.1 state.2) with
      | none => none
      | some zNext => match quickSwitchACPF prob zNext with
        | none => none | some xNext => some (zNext, xNext))

private noncomputable def quickSwitchLoop {n m : ℕ} (prob : DiscreteTopologyProblem n m) :
    ℕ → (Fin m → ℝ) × (Fin n → ℂ) → Option ((Fin m → ℝ) × (Fin n → ℂ))
  | 0, state => @ite _ (DiscreteTopologyFeasible prob state.1 state.2)
      (Classical.propDecidable _) (some state) none
  | k + 1, state => @ite _ (DiscreteTopologyFeasible prob state.1 state.2)
      (Classical.propDecidable _) (some state)
      (match quickSwitchStep prob state with
        | none => none | some nextState => quickSwitchLoop prob k nextState)

/-- Fuel-bounded execution of Algorithm 1 (`QuickSwitch(G, Z, z⁰)`). -/
noncomputable def quickSwitchIter {n m : ℕ} (prob : DiscreteTopologyProblem n m)
    (fuel : ℕ) (z₀ : Fin m → ℝ) : Option ((Fin m → ℝ) × (Fin n → ℂ)) :=
  match quickSwitchACPF prob z₀ with
  | none => none | some x₀ => quickSwitchLoop prob fuel (z₀, x₀)

private lemma quickSwitchLoop_sound {n m : ℕ} (prob : DiscreteTopologyProblem n m) :
    ∀ (fuel : ℕ) (state : (Fin m → ℝ) × (Fin n → ℂ)) (zStar : Fin m → ℝ) (xStar : Fin n → ℂ),
      quickSwitchLoop prob fuel state = some (zStar, xStar) →
      DiscreteTopologyFeasible prob zStar xStar := by
  intro fuel; induction fuel with
  | zero =>
    intro state zStar xStar h; dsimp only [quickSwitchLoop] at h; split_ifs at h with hfeas
    simp only [Option.some.injEq] at h; cases h; exact hfeas
  | succ k ih =>
    intro state zStar xStar h; dsimp only [quickSwitchLoop] at h; split_ifs at h with hfeas
    · simp only [Option.some.injEq] at h; cases h; exact hfeas
    · cases hstep : quickSwitchStep prob state with
      | none => rw [hstep] at h; simp at h
      | some nextState => rw [hstep] at h; exact ih nextState zStar xStar h

/-- Soundness of `QuickSwitch` (Algorithm 1): whenever `quickSwitchIter` terminates at an
iterate `(z*, x*)`, it satisfies `z* ∈ {0, 1}^m`, `z* ∈ Z`, `ACPF(z*, x*)`, and the
engineering constraints. -/
theorem quickSwitchIter_sound {n m : ℕ} (prob : DiscreteTopologyProblem n m)
    (fuel : ℕ) (z₀ zStar : Fin m → ℝ) (xStar : Fin n → ℂ)
    (hTerm : quickSwitchIter prob fuel z₀ = some (zStar, xStar)) :
    IsBinaryVector zStar ∧ zStar ∈ prob.Z ∧
      discreteACPFState prob zStar xStar ∧ prob.engConstr zStar xStar := by
  dsimp only [quickSwitchIter] at hTerm
  cases hacpf : quickSwitchACPF prob z₀ with
  | none => rw [hacpf] at hTerm; simp at hTerm
  | some x₀ => rw [hacpf] at hTerm; exact quickSwitchLoop_sound prob fuel (z₀, x₀) zStar xStar hTerm

private noncomputable def twoBusPartition : BusPartition 2 where
  vSet := {0}; pSet := {1}; disjoint := (by decide); union_univ := (by decide)
  slack := 0; slack_mem := (by decide)
  vOrder := ⟨fun _ ↦ ⟨0, by decide⟩, fun _ ↦ ⟨0, by simp⟩, fun i ↦ by fin_cases i; rfl,
    fun ⟨_, hx⟩ ↦ by simp only [Fin.isValue, Finset.mem_singleton] at hx; subst hx; rfl⟩
  pOrder := ⟨fun _ ↦ ⟨1, by decide⟩, fun _ ↦ ⟨0, by simp⟩, fun i ↦ by fin_cases i; rfl,
    fun ⟨_, hx⟩ ↦ by simp only [Fin.isValue, Finset.mem_singleton] at hx; subst hx; rfl⟩
  nonSlackOrder := ⟨fun _ ↦ ⟨1, by decide⟩, fun _ ↦ 0, fun i ↦ by fin_cases i; rfl,
    fun ⟨x, hx⟩ ↦ by fin_cases x <;> [exact absurd rfl hx; rfl]⟩

/-- Two-bus discrete topology control instance with one switchable branch (`Z = {z | z 0 = 1}`). -/
noncomputable def twoBusSwitchProblem : DiscreteTopologyProblem 2 1 where
  bp := twoBusPartition; fromNode := fun _ ↦ 0; toNode := fun _ ↦ 1
  tapFrom := fun _ ↦ 1; tapTo := fun _ ↦ 1; yBrNom := fun _ ↦ 1; ySh := 0
  vV := fun _ ↦ 1; δSlack := 0; pSpec := 0; qSpec := 0; uMax := ![1]
  huMax := fun e ↦ by fin_cases e; norm_num
  Z := {z | z 0 = 1}
  engConstr := fun z x ↦ ∀ e : Fin 1,
    ‖ElectricalNetwork.branchShuntCurrent
      (ElectricalNetwork.augmentedIncidenceMatrix (fun _ : Fin 1 ↦ (0 : Fin 2))
        (fun _ ↦ 1) 1 1) (Sum.elim (fun e' ↦ (z e' : ℂ)) 0) x (Sum.inl e)‖ ≤ 1

/-- Non-vacuity witness for `quickSwitchIter`: starting from open infeasible configuration
`z₀ = ![0]`, `QuickSwitch` terminates in one step at a feasible closed configuration `(z*, x*)`. -/
theorem quickSwitch_twoBus_witness :
    ∃ zStar xStar, quickSwitchIter twoBusSwitchProblem 1 ![0] = some (zStar, xStar) ∧
      IsBinaryVector zStar ∧ zStar ∈ twoBusSwitchProblem.Z ∧
      discreteACPFState twoBusSwitchProblem zStar xStar ∧
      twoBusSwitchProblem.engConstr zStar xStar := by
  classical
  have hs0 : (0 : Fin 2) = twoBusSwitchProblem.bp.slack := rfl
  have hflat : ∀ z : Fin 1 → ℝ, discreteACPFReduced twoBusSwitchProblem z (fun _ ↦ 1) ![0] := by
    intro z; ext k
    have hv0 : assembleVoltageMag twoBusSwitchProblem.bp (fun _ ↦ (1 : ℝ))
        twoBusSwitchProblem.vV 0 = 1 := assembleVoltageMag_apply_mem_vSet _ _ _
      (by decide : (0 : Fin 2) ∈ twoBusSwitchProblem.bp.vSet)
    have hv1 : assembleVoltageMag twoBusSwitchProblem.bp (fun _ ↦ (1 : ℝ))
        twoBusSwitchProblem.vV 1 = 1 := assembleVoltageMag_apply_mem_pSet _ _ _
      (by decide : (1 : Fin 2) ∈ twoBusSwitchProblem.bp.pSet)
    have hpolar : ElectricalNetwork.polarVoltage
        (assembleVoltageMag twoBusSwitchProblem.bp (fun _ ↦ 1) twoBusSwitchProblem.vV)
        (assembleAngle twoBusSwitchProblem.bp twoBusSwitchProblem.δSlack ![0]) = fun _ ↦ 1 := by
      ext i; rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl
      · rw [ElectricalNetwork.polarVoltage_apply, hv0, hs0, assembleAngle_slack]
        simp [twoBusSwitchProblem]
      · rw [ElectricalNetwork.polarVoltage_apply, hv1, assembleAngle_of_ne _ _ _
          (by decide : (1 : Fin 2) ≠ twoBusSwitchProblem.bp.slack)]; simp [twoBusSwitchProblem]
    have hmul : (discreteIncidence twoBusSwitchProblem *ᵥ (fun _ : Fin 2 ↦ (1 : ℂ)))
        (Sum.inl 0) = 0 := by simp [discreteIncidence, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, twoBusSwitchProblem, ElectricalNetwork.generalizedIncidenceMatrix_apply]
    have hsConj : ElectricalNetwork.powerFlowMatrix (discreteIncidence twoBusSwitchProblem)
        (fun _ : Fin 2 ↦ (1 : ℂ)) *ᵥ complexWeightOfReal
          (fun r ↦ (discreteBranchWeight twoBusSwitchProblem z r).re)
          (fun r ↦ (discreteBranchWeight twoBusSwitchProblem z r).im) = 0 := by
      ext i; rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [Fin.default_eq_zero, ElectricalNetwork.powerFlowMatrix_apply, hmul, mul_zero]
      rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl <;>
        simp [discreteIncidence, twoBusSwitchProblem, complexWeightOfReal_apply]
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · fin_cases i; dsimp only [discreteACPFReduced]
      rw [reducedKappa_apply_inl, hpolar, hsConj]; simp [twoBusSwitchProblem]
    · fin_cases j; dsimp only [discreteACPFReduced]
      rw [reducedKappa_apply_inr, hpolar, hsConj]; simp [twoBusSwitchProblem]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, quickSwitchACPF twoBusSwitchProblem ![0] = some x₀ := by
    dsimp only [quickSwitchACPF]; split_ifs with h
    · exact ⟨_, rfl⟩
    · exact absurd ⟨fun _ ↦ 1, ![0], hflat ![0]⟩ h
  have hnf0 : ¬ DiscreteTopologyFeasible twoBusSwitchProblem ![0] x₀ := by
    rintro ⟨_, h01, _, _⟩; have : (![0] : Fin 1 → ℝ) 0 = 1 := h01; norm_num at this
  have hcand : (@Finset.filter (Fin 1 → Bool)
      (fun b ↦ (fun e ↦ if b e then (1 : ℝ) else 0) ∈ twoBusSwitchProblem.Z)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).Nonempty :=
    ⟨fun _ ↦ true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨z₁, hz₁⟩ : ∃ z₁, quickSwitchSelect twoBusSwitchProblem
      (quickSwitchGrad twoBusSwitchProblem ![0] x₀) = some z₁ := by
    dsimp only [quickSwitchSelect]; split_ifs; exact ⟨_, rfl⟩
  obtain ⟨hz₁_bin, hz₁_mem, _⟩ := quickSwitchSelect_sound _ _ _ hz₁
  have hz₁_eq : z₁ = ![1] := by ext e; fin_cases e; exact hz₁_mem
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, quickSwitchACPF twoBusSwitchProblem z₁ = some x₁ := by
    dsimp only [quickSwitchACPF]; split_ifs with h
    · exact ⟨_, rfl⟩
    · exact absurd ⟨fun _ ↦ 1, ![0], hflat z₁⟩ h
  have hx₁_state := quickSwitchACPF_sound _ z₁ x₁ hx₁
  have hx₁_eng : twoBusSwitchProblem.engConstr z₁ x₁ := by
    intro e; fin_cases e; rcases hx₁_state with ⟨vP, δRed, hred, rfl⟩
    set x := ElectricalNetwork.polarVoltage (assembleVoltageMag twoBusSwitchProblem.bp vP
      twoBusSwitchProblem.vV) (assembleAngle twoBusSwitchProblem.bp twoBusSwitchProblem.δSlack δRed)
    have hv0 : assembleVoltageMag twoBusSwitchProblem.bp vP twoBusSwitchProblem.vV 0 = 1 :=
      assembleVoltageMag_apply_mem_vSet _ _ _
        (by decide : (0 : Fin 2) ∈ twoBusSwitchProblem.bp.vSet)
    have hx0 : x 0 = 1 := by
      dsimp only [x]; rw [ElectricalNetwork.polarVoltage_apply, hv0, hs0, assembleAngle_slack]
      simp [twoBusSwitchProblem]
    have hmul0 : (discreteIncidence twoBusSwitchProblem *ᵥ x) (Sum.inl 0) = 1 - x 1 := by
      simp [discreteIncidence, Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoBusSwitchProblem,
        ElectricalNetwork.generalizedIncidenceMatrix_apply, hx0]; ring
    have hre := congrFun hred (finSumFinEquiv (Sum.inl 0))
    dsimp only [discreteACPFReduced, Pi.zero_apply] at hre; rw [reducedKappa_apply_inl] at hre
    have hdot : ((ElectricalNetwork.powerFlowMatrix (discreteIncidence twoBusSwitchProblem) x *ᵥ
        complexWeightOfReal (fun r ↦ (discreteBranchWeight twoBusSwitchProblem z₁ r).re)
          (fun r ↦ (discreteBranchWeight twoBusSwitchProblem z₁ r).im))
        (twoBusSwitchProblem.bp.nonSlackOrder 0).1).re - twoBusSwitchProblem.pSpec 0 =
        (star (x 1) * (x 1 - 1)).re := by
      rw [show (twoBusSwitchProblem.bp.nonSlackOrder 0).1 = 1 from rfl,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [Fin.default_eq_zero, ElectricalNetwork.powerFlowMatrix_apply, hmul0,
        complexWeightOfReal_apply, discreteBranchWeight_apply_inl, discreteBranchWeight_apply_inr]
      simp [discreteIncidence, twoBusSwitchProblem, hz₁_eq,
        ElectricalNetwork.generalizedIncidenceMatrix_apply]; ring_nf
    rw [hdot] at hre
    have hre_sq : (x 1).re = (x 1).re ^ 2 + (x 1).im ^ 2 := by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at hre; linarith
    have hcurr : ElectricalNetwork.branchShuntCurrent
        (ElectricalNetwork.augmentedIncidenceMatrix (fun _ : Fin 1 ↦ (0 : Fin 2))
          (fun _ ↦ 1) 1 1) (Sum.elim (fun e' ↦ (z₁ e' : ℂ)) 0) x (Sum.inl 0) = 1 - x 1 := by
      simp [ElectricalNetwork.branchShuntCurrent_apply, hz₁_eq, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, ElectricalNetwork.generalizedIncidenceMatrix_apply, hx0]; ring
    change ‖ElectricalNetwork.branchShuntCurrent _ _ x (Sum.inl 0)‖ ≤ 1; rw [hcurr]
    have hnsq : ‖1 - x 1‖ ^ 2 = 1 - ((x 1).re ^ 2 + (x 1).im ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]; nlinarith
    nlinarith [norm_nonneg (1 - x 1), sq_nonneg (x 1).re, sq_nonneg (x 1).im]
  have hfeas₁ : DiscreteTopologyFeasible twoBusSwitchProblem z₁ x₁ :=
    ⟨hz₁_bin, hz₁_mem, hx₁_state, hx₁_eng⟩
  refine ⟨z₁, x₁, ?_, hz₁_bin, hz₁_mem, hx₁_state, hx₁_eng⟩
  dsimp only [quickSwitchIter]; rw [hx₀]; dsimp only [quickSwitchLoop, quickSwitchStep]
  split_ifs; simp only [hz₁, hx₁]; split_ifs; rfl

end DiscreteTopologyControl

/-! ### 4. Bernoulli Rounding Expectation (`sections/switch_v2.tex`, line 73) -/

section BernoulliRounding

/-- Single-coordinate Bernoulli weight `p` for `b = true` and `1 - p` for `b = false`. -/
def bernoulliWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p
theorem bernoulliWeight_def (p : ℝ) (b : Bool) :
    bernoulliWeight p b = if b then p else 1 - p := by rfl
@[simp, grind =] theorem bernoulliWeight_true (p : ℝ) : bernoulliWeight p true = p := by rfl
@[simp, grind =] theorem bernoulliWeight_false (p : ℝ) : bernoulliWeight p false = 1 - p := by rfl
private lemma bernoulliWeight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) :
    0 ≤ bernoulliWeight p b := by cases b <;> simp [bernoulliWeight] <;> linarith
private lemma bernoulliWeight_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) :
    bernoulliWeight p b ≤ 1 := by cases b <;> simp [bernoulliWeight] <;> linarith

/-- Independent product Bernoulli probability mass `∏ e, Ber(γ e)` over `{0, 1}^m`. -/
def bernoulliProdProb {m : ℕ} (γ : Fin m → ℝ) (z : Fin m → Bool) : ℝ :=
  ∏ e : Fin m, bernoulliWeight (γ e) (z e)
theorem bernoulliProdProb_def {m : ℕ} (γ : Fin m → ℝ) (z : Fin m → Bool) :
    bernoulliProdProb γ z = ∏ e : Fin m, bernoulliWeight (γ e) (z e) := by rfl
@[simp, grind =] theorem bernoulliProdProb_apply {m : ℕ} (γ : Fin m → ℝ) (z : Fin m → Bool) :
    bernoulliProdProb γ z = ∏ e : Fin m, bernoulliWeight (γ e) (z e) := by rfl

theorem bernoulliProdProb_nonneg {m : ℕ} {γ : Fin m → ℝ}
    (hγ : ∀ e : Fin m, 0 ≤ γ e ∧ γ e ≤ 1) (z : Fin m → Bool) : 0 ≤ bernoulliProdProb γ z :=
  Finset.prod_nonneg fun e _ ↦ bernoulliWeight_nonneg (hγ e).1 (hγ e).2 (z e)

theorem bernoulliProdProb_le_one {m : ℕ} {γ : Fin m → ℝ}
    (hγ : ∀ e : Fin m, 0 ≤ γ e ∧ γ e ≤ 1) (z : Fin m → Bool) : bernoulliProdProb γ z ≤ 1 :=
  Finset.prod_le_one₀ (fun e _ ↦ bernoulliWeight_nonneg (hγ e).1 (hγ e).2 (z e))
    fun e _ ↦ bernoulliWeight_le_one (hγ e).1 (hγ e).2 (z e)

theorem bernoulliProdProb_sum_eq_one {m : ℕ} (γ : Fin m → ℝ) :
    ∑ z : Fin m → Bool, bernoulliProdProb γ z = 1 := by
  simp only [bernoulliProdProb_def]; rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
  exact Finset.prod_eq_one fun e _ ↦ by simp

theorem bernoulliProdProb_marginal {m : ℕ} (γ : Fin m → ℝ) (e₀ : Fin m) :
    ∑ z : Fin m → Bool, bernoulliProdProb γ z * (if z e₀ then (1 : ℝ) else 0) = γ e₀ := by
  classical
  let g : Fin m → Bool → ℝ := fun e b ↦
    if e = e₀ then (if b then γ e₀ else 0) else bernoulliWeight (γ e) b
  have hterm : ∀ z : Fin m → Bool,
      bernoulliProdProb γ z * (if z e₀ then (1 : ℝ) else 0) = ∏ e : Fin m, g e (z e) := fun z ↦ by
    rw [bernoulliProdProb_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    have hprod_eq : ∏ e ∈ Finset.univ.erase e₀, bernoulliWeight (γ e) (z e) =
        ∏ e ∈ Finset.univ.erase e₀, g e (z e) :=
      Finset.prod_congr rfl fun e he ↦ by simp [g, (Finset.mem_erase.mp he).1]
    rw [mul_right_comm, hprod_eq,
      show bernoulliWeight (γ e₀) (z e₀) * (if z e₀ then (1 : ℝ) else 0) =
        g e₀ (z e₀) by cases z e₀ <;> simp [g],
      Finset.mul_prod_erase Finset.univ (fun e ↦ g e (z e)) (Finset.mem_univ e₀)]
  simp_rw [hterm]
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀),
    Finset.prod_eq_one (fun e he ↦ by simp [g, (Finset.mem_erase.mp he).1]), mul_one]; simp [g]

/-- Bernoulli rounding expectation (`sections/switch_v2.tex`, line 73): for any knapsack-feasible
relaxed vector `γ* ∈ [0, 1]^m` (`∑ e, γ* e ≤ K`), the independent product distribution
`∏ e, Ber(γ* e)` has expected linear objective `∑ e, c e * γ* e` and expected number of closed
switches `∑ e, γ* e ≤ K`. -/
theorem bernoulliRoundingExpectation {m K : ℕ} (γStar c : Fin m → ℝ)
    (hγ : KnapsackFeasible m K γStar) :
    (∀ z : Fin m → Bool, 0 ≤ bernoulliProdProb γStar z ∧ bernoulliProdProb γStar z ≤ 1) ∧
      (∑ z : Fin m → Bool, bernoulliProdProb γStar z = 1) ∧
      (∑ z : Fin m → Bool, bernoulliProdProb γStar z *
        (∑ e : Fin m, c e * (if z e then (1 : ℝ) else 0)) = ∑ e : Fin m, c e * γStar e) ∧
      (∑ z : Fin m → Bool, bernoulliProdProb γStar z *
        (∑ e : Fin m, (if z e then (1 : ℝ) else 0)) = ∑ e : Fin m, γStar e) ∧
      (∑ z : Fin m → Bool, bernoulliProdProb γStar z *
        (∑ e : Fin m, (if z e then (1 : ℝ) else 0)) ≤ (K : ℝ)) := by
  rcases hγ with ⟨hγbox, hγsum⟩
  have hobj : ∑ z : Fin m → Bool, bernoulliProdProb γStar z *
      (∑ e : Fin m, c e * (if z e then (1 : ℝ) else 0)) = ∑ e : Fin m, c e * γStar e := by
    simp_rw [Finset.mul_sum, show ∀ z e, bernoulliProdProb γStar z * (c e *
      (if z e then (1 : ℝ) else 0)) = c e * (bernoulliProdProb γStar z *
      (if z e then (1 : ℝ) else 0)) from fun _ _ ↦ by ring]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [← Finset.mul_sum, bernoulliProdProb_marginal]
  have hcount : ∑ z : Fin m → Bool, bernoulliProdProb γStar z *
      (∑ e : Fin m, (if z e then (1 : ℝ) else 0)) = ∑ e : Fin m, γStar e := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ bernoulliProdProb_marginal γStar e
  exact ⟨fun z ↦ ⟨bernoulliProdProb_nonneg hγbox z, bernoulliProdProb_le_one hγbox z⟩,
    bernoulliProdProb_sum_eq_one γStar, hobj, hcount, hcount.le.trans hγsum⟩

end BernoulliRounding

end Papers.arxiv_2510_17071
