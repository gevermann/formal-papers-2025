module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas de Jong, Siep Weiland, Mircea Lazar, "A Kernelized Operator Approach to Nonlinear
Data-Enabled Predictive Control", arXiv:2501.17500v1, https://arxiv.org/abs/2501.17500. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_17500.Reduction
public import Papers.arxiv_2501_17500.VanDerPol

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# KerODeePC Optimization Problems, Regularization Limits, and Van der Pol Witness

Formalization of the prototype and efficient KerODeePC optimization problems from Sections III--IV
of Thomas de Jong, Siep Weiland, and Mircea Lazar, *"A Kernelized Operator Approach to Nonlinear
Data-Enabled Predictive Control"* (`arXiv:2501.17500v1`, `root.tex` lines 287--309 and 436--453),
together with $\lambda \to \infty$ convergence and an end-to-end Van der Pol witness.

## Main declarations

* `Papers.«arxiv-2501.17500».quadForm`, `Papers.«arxiv-2501.17500».terminalCost`,
  `Papers.«arxiv-2501.17500».stageCost`, `Papers.«arxiv-2501.17500».stepOutput`,
  `Papers.«arxiv-2501.17500».trackingCost`, `Papers.«arxiv-2501.17500».regCost`.
* `Papers.«arxiv-2501.17500».KerODeePCFeasible`, `Papers.«arxiv-2501.17500».kerODeePCObj`,
  `Papers.«arxiv-2501.17500».kerODeePCFeasible_iff_productPredictor`,
  `Papers.«arxiv-2501.17500».exists_isMinOn_kerODeePC`.
* `Papers.«arxiv-2501.17500».EfficientKerODeePCFeasible`,
  `Papers.«arxiv-2501.17500».efficientKerODeePCObj`,
  `Papers.«arxiv-2501.17500».efficientKerODeePCFeasible_zero_of_kerODeePCFeasible`,
  `Papers.«arxiv-2501.17500».efficientKerODeePCFeasible_lift_to_reduced`,
  `Papers.«arxiv-2501.17500».exists_isMinOn_efficientKerODeePC`.
* `Papers.«arxiv-2501.17500».efficientKerODeePC_min_regCost_le`,
  `Papers.«arxiv-2501.17500».efficientKerODeePC_tendsto_slack_zero`,
  `Papers.«arxiv-2501.17500».efficientKerODeePC_tendsto_unreg_min`,
  `Papers.«arxiv-2501.17500».counterexample_efficient_limit_ne_regularized_kerODeePC`,
  `Papers.«arxiv-2501.17500».vanDerPol_kerODeePC_joint_witness`.

## Source correspondence

* `root.tex` (`arXiv:2501.17500v1`, lines 287--309 and 436--513):
  - Problem 3.2 and Eq. (10) (lines 288--300) — `quadForm`, `terminalCost`, `stageCost`,
    `stepOutput`, `trackingCost`, `regCost`, `KerODeePCFeasible`, `kerODeePCObj`,
    `kerODeePCFeasible_iff_productPredictor`, `exists_isMinOn_kerODeePC`.
  - Assumption 3.3 (lines 305--307) & Section V (lines 454--513) —
    `vanDerPol_kerODeePC_joint_witness`.
  - Problem 4.4 and Eq. (15) (lines 438--448) — `EfficientKerODeePCFeasible`,
    `efficientKerODeePCObj`, `efficientKerODeePCFeasible_zero_of_kerODeePCFeasible`,
    `efficientKerODeePCFeasible_lift_to_reduced`, `exists_isMinOn_efficientKerODeePC`.
  - Limit $\lambda \to \infty$ (lines 450--452) — `efficientKerODeePC_min_regCost_le`,
    `efficientKerODeePC_tendsto_slack_zero`, `efficientKerODeePC_tendsto_unreg_min`,
    `counterexample_efficient_limit_ne_regularized_kerODeePC`.

## Formalization notes

* Section IV (`root.tex`, line 451) states that as
  $\lambda \to \infty$ in Problem 4.4, $\tilde{\mathbf{g}}_k \to 0$ and $\hat{\mathbf{g}}_k \to 0$
  imply $\mathbf{y}^{\Omega_e}_{[1,N]}(k) \to \mathbf{y}^{\otimes}_{[1,N]}(k)$, where
  $\mathbf{y}^{\otimes}_{[1,N]}(k)$ denotes a solution to Problem 3.2. Because Problem 4.4
  regularizes only $\tilde{\mathbf{g}}_k$ rather than $\mathbf{g}_k$, its $\lambda \to \infty$
  limit converges to the unregularized ($\lambda = 0$) Problem 3.2 solution
  (`efficientKerODeePC_tendsto_unreg_min`) rather than to the $\lambda$-regularized Problem 3.2
  solution for $\lambda > 0$ (`counterexample_efficient_limit_ne_regularized_kerODeePC`).
-/

@[expose] public section

namespace Papers.arxiv_2501_17500

open Matrix Filter Topology
open scoped Kronecker InnerProductSpace

/-! ### Quadratic stage, terminal, tracking, and regularization costs -/

section QuadraticCosts

/-- Quadratic form $v^\top M v$ on `EuclideanSpace ℝ (Fin d)`. -/
def quadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  WithLp.ofLp v ⬝ᵥ (M *ᵥ WithLp.ofLp v)
/-- Definitional equation for `Papers.«arxiv-2501.17500».quadForm`. -/
theorem quadForm_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    quadForm M v = WithLp.ofLp v ⬝ᵥ (M *ᵥ WithLp.ofLp v) := rfl
@[simp, grind =] theorem quadForm_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    quadForm M (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  rw [quadForm_def, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero]
/-- Nonnegativity of `quadForm M v` when `M` is positive semidefinite. -/
theorem quadForm_nonneg_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ quadForm M v := by
  simpa only [quadForm_def, star_trivial] using hM.dotProduct_mulVec_nonneg (WithLp.ofLp v)
/-- Nonnegativity of `quadForm M v` when `M` is positive definite. -/
theorem quadForm_nonneg_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ quadForm M v :=
  quadForm_nonneg_of_posSemidef hM.posSemidef v
/-- Strict positivity of `quadForm M v` for nonzero `v` when `M` is positive definite. -/
theorem quadForm_pos_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) : 0 < quadForm M v := by
  simpa only [quadForm_def, star_trivial] using
    hM.dotProduct_mulVec_pos (fun h ↦ hv (WithLp.ofLp_injective 2 h))
/-- Continuity of `quadForm M` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_quadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Continuous (quadForm M) := by
  have hc := PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ)
  change Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ∑ i, v i * ∑ j, M i j * v j)
  exact continuous_finsetSum _ fun i _ ↦ (hc i).mul (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (hc j))
/-- Terminal quadratic cost $l_N(y) = (y - r^y)^\top P (y - r^y)$. -/
def terminalCost {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) (rY y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  quadForm P (y - rY)
/-- Definitional equation for `Papers.«arxiv-2501.17500».terminalCost`. -/
theorem terminalCost_def {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) (rY y : EuclideanSpace ℝ (Fin p)) :
    terminalCost P rY y = quadForm P (y - rY) := rfl
@[simp, grind =] theorem terminalCost_self {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (rY : EuclideanSpace ℝ (Fin p)) : terminalCost P rY rY = 0 := by simp [terminalCost_def]
/-- Nonnegativity of `terminalCost P rY y` when `P` is positive semidefinite. -/
theorem terminalCost_nonneg_of_posSemidef {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosSemidef) (rY y : EuclideanSpace ℝ (Fin p)) : 0 ≤ terminalCost P rY y :=
  quadForm_nonneg_of_posSemidef hP (y - rY)
/-- Continuity of `terminalCost P rY` in `y`. -/
theorem continuous_terminalCost {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (rY : EuclideanSpace ℝ (Fin p)) : Continuous (terminalCost P rY) :=
  (continuous_quadForm P).comp (continuous_id.sub continuous_const)
/-- Quadratic stage cost
$l(y, u) = (y - r^y)^\top Q (y - r^y) + (u - r^u)^\top R (u - r^u)$. -/
def stageCost {m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (rY y : EuclideanSpace ℝ (Fin p)) (rU u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  quadForm Q (y - rY) + quadForm R (u - rU)
/-- Definitional equation for `Papers.«arxiv-2501.17500».stageCost`. -/
theorem stageCost_def {m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (rY y : EuclideanSpace ℝ (Fin p)) (rU u : EuclideanSpace ℝ (Fin m)) :
    stageCost Q R rY y rU u = quadForm Q (y - rY) + quadForm R (u - rU) := rfl
@[simp, grind =] theorem stageCost_self {m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (rY : EuclideanSpace ℝ (Fin p)) (rU : EuclideanSpace ℝ (Fin m)) :
    stageCost Q R rY rY rU rU = 0 := by simp [stageCost_def]
/-- Nonnegativity of `stageCost Q R rY y rU u` when `Q` and `R` are positive semidefinite. -/
theorem stageCost_nonneg_of_posSemidef {m p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (rY y : EuclideanSpace ℝ (Fin p)) (rU u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ stageCost Q R rY y rU u :=
  add_nonneg (quadForm_nonneg_of_posSemidef hQ _) (quadForm_nonneg_of_posSemidef hR _)
/-- Continuity of `stageCost Q R rY · rU ·` on `ℝ^p × ℝ^m`. -/
theorem continuous_stageCost {m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (rY : EuclideanSpace ℝ (Fin p)) (rU : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) ↦
      stageCost Q R rY q.1 rU q.2) :=
  ((continuous_quadForm Q).comp (continuous_fst.sub continuous_const)).add
    ((continuous_quadForm R).comp (continuous_snd.sub continuous_const))
/-- Continuity of the step input slice `u ↦ inputAt u i`. -/
theorem continuous_inputAt {N m : ℕ} (i : Fin N) :
    Continuous (fun u : InputSpace N m ↦ inputAt u i) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
    (continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin N × Fin m ↦ ℝ) (i, j))
/-- Continuity of the step output slice `y ↦ outputAt y i`. -/
theorem continuous_outputAt {N p : ℕ} (i : Fin N) :
    Continuous (fun y : OutputSpace N p ↦ outputAt y i) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp
    (continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin N × Fin p ↦ ℝ) (i, j))
/-- Prepends initial/reference output `y₀` at index `0` to `y : OutputSpace N p`. -/
def stepOutput {N p : ℕ} (y₀ : EuclideanSpace ℝ (Fin p)) (y : OutputSpace N p)
    (i : Fin (N + 1)) : EuclideanSpace ℝ (Fin p) := Fin.cases y₀ (outputAt y) i
/-- Definitional equation for `Papers.«arxiv-2501.17500».stepOutput`. -/
theorem stepOutput_def {N p : ℕ} (y₀ : EuclideanSpace ℝ (Fin p)) (y : OutputSpace N p)
    (i : Fin (N + 1)) : stepOutput y₀ y i = Fin.cases y₀ (outputAt y) i := rfl
@[simp, grind =] theorem stepOutput_zero {N p : ℕ} (y₀ : EuclideanSpace ℝ (Fin p))
    (y : OutputSpace N p) : stepOutput y₀ y 0 = y₀ := rfl
@[simp, grind =] theorem stepOutput_succ {N p : ℕ} (y₀ : EuclideanSpace ℝ (Fin p))
    (y : OutputSpace N p) (j : Fin N) : stepOutput y₀ y j.succ = outputAt y j := rfl
/-- Continuity of `y ↦ stepOutput y₀ y i` for every horizon index `i : Fin (N + 1)`. -/
theorem continuous_stepOutput {N p : ℕ} (y₀ : EuclideanSpace ℝ (Fin p)) (i : Fin (N + 1)) :
    Continuous (fun y : OutputSpace N p ↦ stepOutput y₀ y i) :=
  Fin.cases continuous_const continuous_outputAt i
/-- Finite-horizon MPC tracking cost $l_N(y_{N|k}) + \sum_{i=0}^{N-1} l(y_{i|k}, u_{i|k})$. -/
def trackingCost {N m p : ℕ} (P Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (y₀ rY₀ : EuclideanSpace ℝ (Fin p)) (rY : OutputSpace N p) (rU : InputSpace N m)
    (y : OutputSpace N p) (u : InputSpace N m) : ℝ :=
  terminalCost P (stepOutput rY₀ rY (Fin.last N)) (stepOutput y₀ y (Fin.last N)) +
    ∑ i : Fin N, stageCost Q R (stepOutput rY₀ rY i.castSucc) (stepOutput y₀ y i.castSucc)
      (inputAt rU i) (inputAt u i)
/-- Definitional equation for `Papers.«arxiv-2501.17500».trackingCost`. -/
theorem trackingCost_def {N m p : ℕ} (P Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (y₀ rY₀ : EuclideanSpace ℝ (Fin p)) (rY : OutputSpace N p) (rU : InputSpace N m)
    (y : OutputSpace N p) (u : InputSpace N m) :
    trackingCost P Q R y₀ rY₀ rY rU y u =
      terminalCost P (stepOutput rY₀ rY (Fin.last N)) (stepOutput y₀ y (Fin.last N)) +
        ∑ i : Fin N, stageCost Q R (stepOutput rY₀ rY i.castSucc) (stepOutput y₀ y i.castSucc)
          (inputAt rU i) (inputAt u i) := rfl
/-- At horizon `N = 0`, `trackingCost` reduces to `terminalCost P rY₀ y₀`. -/
theorem trackingCost_zero_horizon {m p : ℕ} (P Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (y₀ rY₀ : EuclideanSpace ℝ (Fin p))
    (rY : OutputSpace 0 p) (rU : InputSpace 0 m) (y : OutputSpace 0 p) (u : InputSpace 0 m) :
    trackingCost P Q R y₀ rY₀ rY rU y u = terminalCost P rY₀ y₀ := by simp [trackingCost_def]
@[simp, grind =] theorem trackingCost_self {N m p : ℕ} (P Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (y₀ : EuclideanSpace ℝ (Fin p))
    (rY : OutputSpace N p) (rU : InputSpace N m) :
    trackingCost P Q R y₀ y₀ rY rU rY rU = 0 := by
  simp only [trackingCost_def, terminalCost_self, stageCost_self, Finset.sum_const_zero, add_zero]
/-- Nonnegativity of `trackingCost` when `P`, `Q`, and `R` are positive semidefinite. -/
theorem trackingCost_nonneg {N m p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (y₀ rY₀ : EuclideanSpace ℝ (Fin p)) (rY : OutputSpace N p) (rU : InputSpace N m)
    (y : OutputSpace N p) (u : InputSpace N m) : 0 ≤ trackingCost P Q R y₀ rY₀ rY rU y u :=
  add_nonneg (terminalCost_nonneg_of_posSemidef hP _ _)
    (Finset.sum_nonneg fun _ _ ↦ stageCost_nonneg_of_posSemidef hQ hR _ _ _ _)
/-- Nonnegativity of `trackingCost` when `P`, `Q`, and `R` are positive definite. -/
theorem trackingCost_nonneg_of_posDef {N m p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef)
    (y₀ rY₀ : EuclideanSpace ℝ (Fin p)) (rY : OutputSpace N p) (rU : InputSpace N m)
    (y : OutputSpace N p) (u : InputSpace N m) : 0 ≤ trackingCost P Q R y₀ rY₀ rY rU y u :=
  trackingCost_nonneg hP.posSemidef hQ.posSemidef hR.posSemidef y₀ rY₀ rY rU y u
/-- Joint continuity of `(y, u) ↦ trackingCost P Q R y₀ rY₀ rY rU y u`. -/
theorem continuous_trackingCost {N m p : ℕ} (P Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (y₀ rY₀ : EuclideanSpace ℝ (Fin p))
    (rY : OutputSpace N p) (rU : InputSpace N m) :
    Continuous (fun q : OutputSpace N p × InputSpace N m ↦
      trackingCost P Q R y₀ rY₀ rY rU q.1 q.2) := by
  simp only [trackingCost_def]
  exact ((continuous_terminalCost P _).comp ((continuous_stepOutput y₀ (Fin.last N)).comp
    continuous_fst)).add (continuous_finsetSum _ fun i _ ↦ (continuous_stageCost Q R _ _).comp
      (((continuous_stepOutput y₀ i.castSucc).comp continuous_fst).prodMk
        ((continuous_inputAt i).comp continuous_snd)))
private lemma continuous_trackingCost_swap {N m p : ℕ} (P Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (y₀ rY₀ : EuclideanSpace ℝ (Fin p))
    (rY : OutputSpace N p) (rU : InputSpace N m) :
    Continuous (fun uy : InputSpace N m × OutputSpace N p ↦
      trackingCost P Q R y₀ rY₀ rY rU uy.2 uy.1) := by
  simp only [trackingCost_def]
  exact ((continuous_terminalCost P _).comp ((continuous_stepOutput y₀ (Fin.last N)).comp
    continuous_snd)).add (continuous_finsetSum _ fun i _ ↦ (continuous_stageCost Q R _ _).comp
      (((continuous_stepOutput y₀ i.castSucc).comp continuous_snd).prodMk
        ((continuous_inputAt i).comp continuous_fst)))
/-- Squared $\ell_2$ regularization cost `l_g(g) = ‖WithLp.toLp 2 g‖ ^ 2`. -/
noncomputable def regCost {ι : Type*} [Fintype ι] (g : ι → ℝ) : ℝ := ‖WithLp.toLp 2 g‖ ^ 2
/-- Definitional equation for `Papers.«arxiv-2501.17500».regCost`. -/
theorem regCost_def {ι : Type*} [Fintype ι] (g : ι → ℝ) : regCost g = ‖WithLp.toLp 2 g‖ ^ 2 := rfl
/-- Coordinate sum formula `regCost g = ∑ i, g i ^ 2`. -/
theorem regCost_eq_sum {ι : Type*} [Fintype ι] (g : ι → ℝ) : regCost g = ∑ i : ι, g i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 g)
/-- Nonnegativity of `regCost g`. -/
theorem regCost_nonneg {ι : Type*} [Fintype ι] (g : ι → ℝ) : 0 ≤ regCost g := sq_nonneg _
@[simp, grind =] theorem regCost_zero {ι : Type*} [Fintype ι] : regCost (0 : ι → ℝ) = 0 := by
  simp [regCost_def]
/-- Characterization `regCost g = 0 ↔ g = 0`. -/
theorem regCost_eq_zero_iff {ι : Type*} [Fintype ι] (g : ι → ℝ) : regCost g = 0 ↔ g = 0 := by
  rw [regCost_def, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ WithLp.toLp_injective 2 h, fun h ↦ by rw [h]; rfl⟩
/-- Continuity of `regCost` on `ι → ℝ`. -/
theorem continuous_regCost {ι : Type*} [Fintype ι] : Continuous (regCost (ι := ι)) := by
  change Continuous (fun g : ι → ℝ ↦ regCost g); simp only [regCost_eq_sum]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2

end QuadraticCosts

/-! ### KerODeePC optimization problems and compactness/attainment -/

section ContinuityAndCompactness

private lemma continuous_mulVec_const {r c : Type*} [Fintype c] (M : Matrix r c ℝ) :
    Continuous (fun v : c → ℝ ↦ M *ᵥ v) :=
  continuous_pi fun _ ↦ continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_apply _)
/-- Continuity of `z ↦ RKHS.kernelVec k S z` when each section `z ↦ k z (S i)` is continuous. -/
theorem continuous_kernelVec_of_continuous {Z : Type*} [TopologicalSpace Z] {ι : Type*}
    {k : Z → Z → ℝ} (S : ι → Z) (hk : ∀ i : ι, Continuous (fun z ↦ k z (S i))) :
    Continuous (fun z ↦ RKHS.kernelVec k S z) :=
  continuous_pi fun i ↦ by simpa only [RKHS.kernelVec_apply] using hk i
/-- Continuity of `z ↦ RKHS.kernelVec (RKHS.gaussianKernel σ) S z` on any normed space. -/
theorem continuous_kernelVec_gaussianKernel {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    (σ : ℝ) (S : ι → E) : Continuous (fun z ↦ RKHS.kernelVec (RKHS.gaussianKernel σ) S z) :=
  continuous_kernelVec_of_continuous S fun _ ↦ by
    simp only [RKHS.gaussianKernel_def]
    exact Real.continuous_exp.comp
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
/-- Continuity of `z ↦ RKHS.kernelVec (RKHS.inverseMultiquadric σ) S z` on any normed space. -/
theorem continuous_kernelVec_inverseMultiquadric {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    (σ : ℝ) (S : ι → E) : Continuous (fun z ↦ RKHS.kernelVec (RKHS.inverseMultiquadric σ) S z) :=
  continuous_kernelVec_of_continuous S fun i ↦ by
    simp only [RKHS.inverseMultiquadric_def]
    have hpos : ∀ z : E, 0 < 1 + (1 / σ ^ 2) * ‖z - S i‖ ^ 2 := fun _ ↦ by positivity
    exact (continuous_const.add (continuous_const.mul
      ((continuous_id.sub continuous_const).norm.pow 2))).rpow_const fun z ↦ Or.inl (hpos z).ne'
/-- Continuity of `u ↦ prodKernelVec k_u k_x U X₀ u x`. -/
theorem continuous_prodKernelVec_left {N m n T_u T_x : ℕ}
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} (X₀ : Fin T_x → StateSpace n) (x : StateSpace n)
    (hk : Continuous (fun u ↦ RKHS.kernelVec k_u U u)) :
    Continuous (fun u ↦ prodKernelVec k_u k_x U X₀ u x) :=
  continuous_pi fun ij ↦ by
    simp only [prodKernelVec_apply]; exact ((continuous_apply ij.1).comp hk).mul continuous_const
/-- Continuity of `u ↦ productPredictor k_u k_x U X₀ Y u x`. -/
theorem continuous_productPredictor_left {N m n p T_u T_x : ℕ}
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ) (x : StateSpace n)
    (hk : Continuous (fun u ↦ RKHS.kernelVec k_u U u)) :
    Continuous (fun u ↦ productPredictor k_u k_x U X₀ Y u x) := by
  simp only [productPredictor_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin p ↦ ℝ)).comp
    ((continuous_mulVec_const Y).comp ((continuous_mulVec_const (prodGram k_u k_x U X₀)⁻¹).comp
      (continuous_prodKernelVec_left X₀ x hk)))
private lemma continuous_predGap {N m n p T_u T_x : ℕ}
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ) (x_k : StateSpace n)
    (hk : Continuous (fun u ↦ RKHS.kernelVec k_u U u)) :
    Continuous (fun uy : InputSpace N m × OutputSpace N p ↦
      ‖uy.2 - productPredictor k_u k_x U X₀ Y uy.1 x_k‖) :=
  (continuous_snd.sub (Continuous.comp (continuous_productPredictor_left X₀ Y x_k hk)
    (continuous_fst (X := InputSpace N m) (Y := OutputSpace N p)))).norm
private lemma isCompact_trajBox (N d : ℕ) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S) :
    IsCompact {w : EuclideanSpace ℝ (Fin N × Fin d) |
      ∀ i : Fin N, WithLp.toLp 2 (fun j ↦ w (i, j)) ∈ S} := by
  let ψ : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin N × Fin d) :=
    fun v ↦ WithLp.toLp 2 fun kj ↦ v kj.1 kj.2
  have hψ : Continuous ψ := (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin d ↦ ℝ)).comp
    (continuous_pi fun kj ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) kj.2).comp
      (continuous_apply kj.1))
  rw [show {w : EuclideanSpace ℝ (Fin N × Fin d) |
        ∀ i : Fin N, WithLp.toLp 2 (fun j ↦ w (i, j)) ∈ S} =
        ψ '' Set.pi Set.univ (fun _ : Fin N ↦ S) from Set.ext fun w ↦
      ⟨fun hw ↦ ⟨fun i ↦ WithLp.toLp 2 (fun j ↦ w (i, j)), fun i _ ↦ hw i, PiLp.ext fun _ ↦ rfl⟩,
        fun ⟨v, hv, hEq⟩ i ↦ by
          have hvi : WithLp.toLp 2 (fun j ↦ w (i, j)) = v i := by rw [← hEq]
          exact hvi ▸ hv i (Set.mem_univ i)⟩]
  exact (isCompact_univ_pi fun _ ↦ hS).image hψ

end ContinuityAndCompactness

section PrototypeProblem

section FeasDefs
variable {N m n p T_u T_x : ℕ}
  (k_u : InputSpace N m → InputSpace N m → ℝ) (k_x : StateSpace n → StateSpace n → ℝ)
  (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
  (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
  (Uset : Set (EuclideanSpace ℝ (Fin m))) (Yset : Set (EuclideanSpace ℝ (Fin p)))
  (x_k : StateSpace n) (ξ : InputSpace N m × OutputSpace N p × (Fin T_u × Fin T_x → ℝ))
/-- Feasible set predicate for the prototype KerODeePC optimization problem. -/
def KerODeePCFeasible : Prop :=
  WillemsSystem (prodGram k_u k_x U X₀) (prodKernelVec k_u k_x U X₀ ξ.1 x_k)
      Y ξ.2.2 (WithLp.ofLp ξ.2.1) ∧
    (∀ i : Fin N, outputAt ξ.2.1 i ∈ Yset) ∧ (∀ i : Fin N, inputAt ξ.1 i ∈ Uset)
/-- Definitional equation for `Papers.«arxiv-2501.17500».KerODeePCFeasible`. -/
theorem kerODeePCFeasible_def : KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ =
    (WillemsSystem (prodGram k_u k_x U X₀) (prodKernelVec k_u k_x U X₀ ξ.1 x_k) Y ξ.2.2
      (WithLp.ofLp ξ.2.1) ∧ (∀ i : Fin N, outputAt ξ.2.1 i ∈ Yset) ∧
      (∀ i : Fin N, inputAt ξ.1 i ∈ Uset)) := rfl
@[simp, grind =] theorem kerODeePCFeasible_iff :
    KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ ↔
      WillemsSystem (prodGram k_u k_x U X₀) (prodKernelVec k_u k_x U X₀ ξ.1 x_k) Y ξ.2.2
        (WithLp.ofLp ξ.2.1) ∧ (∀ i : Fin N, outputAt ξ.2.1 i ∈ Yset) ∧
        (∀ i : Fin N, inputAt ξ.1 i ∈ Uset) := Iff.rfl
end FeasDefs

section ObjDefs
variable {N m p T_u T_x : ℕ} (P Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
  (y₀ rY₀ : EuclideanSpace ℝ (Fin p)) (rY : OutputSpace N p) (rU : InputSpace N m)
  (lam : ℝ) (ξ : InputSpace N m × OutputSpace N p × (Fin T_u × Fin T_x → ℝ))
/-- Objective function of the prototype KerODeePC optimization problem. -/
noncomputable def kerODeePCObj : ℝ :=
  trackingCost P Q R y₀ rY₀ rY rU ξ.2.1 ξ.1 + lam * regCost ξ.2.2
/-- Definitional equation for `Papers.«arxiv-2501.17500».kerODeePCObj`. -/
theorem kerODeePCObj_def : kerODeePCObj (T_u := T_u) (T_x := T_x) P Q R y₀ rY₀ rY rU lam ξ =
    trackingCost P Q R y₀ rY₀ rY rU ξ.2.1 ξ.1 + lam * regCost ξ.2.2 := rfl
end ObjDefs

variable {N m n p T_u T_x : ℕ}
@[simp, grind =] theorem kerODeePCObj_zero (P Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (y₀ rY₀ : EuclideanSpace ℝ (Fin p))
    (rY : OutputSpace N p) (rU : InputSpace N m)
    (ξ : InputSpace N m × OutputSpace N p × (Fin T_u × Fin T_x → ℝ)) :
    kerODeePCObj (T_u := T_u) (T_x := T_x) P Q R y₀ rY₀ rY rU 0 ξ =
      trackingCost P Q R y₀ rY₀ rY rU ξ.2.1 ξ.1 := by rw [kerODeePCObj_def, zero_mul, add_zero]
/-- Continuity of `kerODeePCObj P Q R y₀ rY₀ rY rU lam` on the joint decision space. -/
theorem continuous_kerODeePCObj (P Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (y₀ rY₀ : EuclideanSpace ℝ (Fin p)) (rY : OutputSpace N p) (rU : InputSpace N m) (lam : ℝ) :
    Continuous (kerODeePCObj (T_u := T_u) (T_x := T_x) P Q R y₀ rY₀ rY rU lam) := by
  change Continuous (fun ξ : InputSpace N m × OutputSpace N p × (Fin T_u × Fin T_x → ℝ) ↦
    trackingCost P Q R y₀ rY₀ rY rU ξ.2.1 ξ.1 + lam * regCost ξ.2.2)
  exact ((continuous_trackingCost P Q R y₀ rY₀ rY rU).comp
    ((continuous_fst.comp continuous_snd).prodMk continuous_fst)).add
    (continuous_const.mul (continuous_regCost.comp (continuous_snd.comp continuous_snd)))
/-- Unique product-predictor characterization of feasibility in the prototype KerODeePC problem
when `prodGram k_u k_x U X₀` is invertible. -/
theorem kerODeePCFeasible_iff_productPredictor
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : IsUnit (prodGram k_u k_x U X₀)) (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (Uset : Set (EuclideanSpace ℝ (Fin m))) (Yset : Set (EuclideanSpace ℝ (Fin p)))
    (x_k : StateSpace n) (u : InputSpace N m) (y : OutputSpace N p) (g : Fin T_u × Fin T_x → ℝ) :
    KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (u, y, g) ↔
      g = (prodGram k_u k_x U X₀)⁻¹ *ᵥ prodKernelVec k_u k_x U X₀ u x_k ∧
        y = productPredictor k_u k_x U X₀ Y u x_k ∧
        (∀ i : Fin N, outputAt y i ∈ Yset) ∧ (∀ i : Fin N, inputAt u i ∈ Uset) := by
  rw [kerODeePCFeasible_iff, willemsSystem_iff_productPredictor_of_isUnit hK Y u x_k g y, and_assoc]
/-- Compactness of the prototype KerODeePC feasible set. -/
theorem isCompact_kerODeePCFeasible
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : IsUnit (prodGram k_u k_x U X₀)) (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    {Uset : Set (EuclideanSpace ℝ (Fin m))} {Yset : Set (EuclideanSpace ℝ (Fin p))}
    (hU : IsCompact Uset) (hY : IsClosed Yset) (x_k : StateSpace n)
    (hk : Continuous (fun u ↦ RKHS.kernelVec k_u U u)) :
    IsCompact {ξ : InputSpace N m × OutputSpace N p × (Fin T_u × Fin T_x → ℝ) |
      KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} := by
  let Φ : InputSpace N m → InputSpace N m × OutputSpace N p × (Fin T_u × Fin T_x → ℝ) :=
    fun u ↦ (u, productPredictor k_u k_x U X₀ Y u x_k,
      (prodGram k_u k_x U X₀)⁻¹ *ᵥ prodKernelVec k_u k_x U X₀ u x_k)
  have hΦ : Continuous Φ :=
    continuous_id.prodMk ((continuous_productPredictor_left X₀ Y x_k hk).prodMk
      ((continuous_mulVec_const (prodGram k_u k_x U X₀)⁻¹).comp
        (continuous_prodKernelVec_left X₀ x_k hk)))
  have hYpred : IsClosed
      {u | ∀ i : Fin N, outputAt (productPredictor k_u k_x U X₀ Y u x_k) i ∈ Yset} := by
    rw [show {u | ∀ i : Fin N, outputAt (productPredictor k_u k_x U X₀ Y u x_k) i ∈ Yset} =
        ⋂ i : Fin N, (fun u ↦ outputAt (productPredictor k_u k_x U X₀ Y u x_k) i) ⁻¹' Yset from
      by ext u; simp]
    exact isClosed_iInter fun i ↦
      hY.preimage ((continuous_outputAt i).comp (continuous_productPredictor_left X₀ Y x_k hk))
  rw [show {ξ : InputSpace N m × OutputSpace N p × (Fin T_u × Fin T_x → ℝ) |
        KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} =
        Φ '' ({u | ∀ i : Fin N, inputAt u i ∈ Uset} ∩
          {u | ∀ i : Fin N, outputAt (productPredictor k_u k_x U X₀ Y u x_k) i ∈ Yset}) from by
      ext ⟨u, y, g⟩; rw [Set.mem_ofPred_eq, kerODeePCFeasible_iff_productPredictor hK]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨u, ⟨h4, fun i ↦ h2 ▸ h3 i⟩, by simp [Φ, h1, h2]⟩,
        fun ⟨u', ⟨hu', hy'⟩, hEq⟩ ↦ by
          obtain ⟨rfl, hEq2⟩ := Prod.ext_iff.mp hEq; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq2
          exact ⟨rfl, rfl, hy', hu'⟩⟩]
  exact ((isCompact_trajBox N m hU).inter_right hYpred).image hΦ
/-- Global minimum attainment for the prototype KerODeePC problem. -/
theorem exists_isMinOn_kerODeePC
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : IsUnit (prodGram k_u k_x U X₀)) (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (P Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (y₀ rY₀ : EuclideanSpace ℝ (Fin p)) (rY : OutputSpace N p) (rU : InputSpace N m)
    {Uset : Set (EuclideanSpace ℝ (Fin m))} {Yset : Set (EuclideanSpace ℝ (Fin p))}
    (hU : IsCompact Uset) (hY : IsClosed Yset) (x_k : StateSpace n)
    (hk : Continuous (fun u ↦ RKHS.kernelVec k_u U u)) (lam : ℝ)
    (hne : {ξ : InputSpace N m × OutputSpace N p × (Fin T_u × Fin T_x → ℝ) |
      KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ}.Nonempty) :
    ∃ ξ ∈ {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ},
      IsMinOn (kerODeePCObj (T_u := T_u) (T_x := T_x) P Q R y₀ rY₀ rY rU lam)
        {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} ξ :=
  (isCompact_kerODeePCFeasible hK Y hU hY x_k hk).exists_isMinOn hne
    (continuous_kerODeePCObj P Q R y₀ rY₀ rY rU lam).continuousOn

end PrototypeProblem

section EfficientProblem

section EffFeasDefs
variable {N m n p T_u T_x : ℕ}
  (k_u : InputSpace N m → InputSpace N m → ℝ) (k_x : StateSpace n → StateSpace n → ℝ)
  (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
  (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
  (Uset : Set (EuclideanSpace ℝ (Fin m))) (Yset : Set (EuclideanSpace ℝ (Fin p)))
  (x_k : StateSpace n) (ξ : InputSpace N m × OutputSpace N p × (Fin N × Fin p → ℝ))
/-- Feasible set predicate for the computationally efficient output-projected KerODeePC problem. -/
def EfficientKerODeePCFeasible : Prop :=
  ProjectedReducedSystem k_u k_x U X₀ Y ξ.1 x_k ξ.2.2 ξ.2.1 ∧
    (∀ i : Fin N, outputAt ξ.2.1 i ∈ Yset) ∧ (∀ i : Fin N, inputAt ξ.1 i ∈ Uset)
/-- Definitional equation for `Papers.«arxiv-2501.17500».EfficientKerODeePCFeasible`. -/
theorem efficientKerODeePCFeasible_def :
    EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ =
      (ProjectedReducedSystem k_u k_x U X₀ Y ξ.1 x_k ξ.2.2 ξ.2.1 ∧
        (∀ i : Fin N, outputAt ξ.2.1 i ∈ Yset) ∧ (∀ i : Fin N, inputAt ξ.1 i ∈ Uset)) := rfl
@[simp, grind =] theorem efficientKerODeePCFeasible_iff :
    EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ ↔
      ProjectedReducedSystem k_u k_x U X₀ Y ξ.1 x_k ξ.2.2 ξ.2.1 ∧
        (∀ i : Fin N, outputAt ξ.2.1 i ∈ Yset) ∧ (∀ i : Fin N, inputAt ξ.1 i ∈ Uset) := Iff.rfl
end EffFeasDefs

section EffObjDefs
variable {N m p : ℕ} (P Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
  (y₀ rY₀ : EuclideanSpace ℝ (Fin p)) (rY : OutputSpace N p) (rU : InputSpace N m)
  (lam : ℝ) (ξ : InputSpace N m × OutputSpace N p × (Fin N × Fin p → ℝ))
/-- Objective function of the efficient output-projected KerODeePC optimization problem. -/
noncomputable def efficientKerODeePCObj : ℝ :=
  trackingCost P Q R y₀ rY₀ rY rU ξ.2.1 ξ.1 + lam * regCost ξ.2.2
/-- Definitional equation for `Papers.«arxiv-2501.17500».efficientKerODeePCObj`. -/
theorem efficientKerODeePCObj_def : efficientKerODeePCObj P Q R y₀ rY₀ rY rU lam ξ =
    trackingCost P Q R y₀ rY₀ rY rU ξ.2.1 ξ.1 + lam * regCost ξ.2.2 := rfl
end EffObjDefs

variable {N m n p T_u T_x : ℕ}
@[simp, grind =] theorem efficientKerODeePCObj_zero_slack (P Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (y₀ rY₀ : EuclideanSpace ℝ (Fin p))
    (rY : OutputSpace N p) (rU : InputSpace N m) (lam : ℝ)
    (u : InputSpace N m) (y : OutputSpace N p) :
    efficientKerODeePCObj P Q R y₀ rY₀ rY rU lam (u, y, 0) =
      trackingCost P Q R y₀ rY₀ rY rU y u := by
  rw [efficientKerODeePCObj_def, regCost_zero, mul_zero, add_zero]
/-- Continuity of `efficientKerODeePCObj P Q R y₀ rY₀ rY rU lam` on the joint decision space. -/
theorem continuous_efficientKerODeePCObj (P Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (y₀ rY₀ : EuclideanSpace ℝ (Fin p))
    (rY : OutputSpace N p) (rU : InputSpace N m) (lam : ℝ) :
    Continuous (efficientKerODeePCObj P Q R y₀ rY₀ rY rU lam) := by
  change Continuous (fun ξ : InputSpace N m × OutputSpace N p × (Fin N × Fin p → ℝ) ↦
    trackingCost P Q R y₀ rY₀ rY rU ξ.2.1 ξ.1 + lam * regCost ξ.2.2)
  exact ((continuous_trackingCost P Q R y₀ rY₀ rY rU).comp
    ((continuous_fst.comp continuous_snd).prodMk continuous_fst)).add
    (continuous_const.mul (continuous_regCost.comp (continuous_snd.comp continuous_snd)))
/-- Zero-slack embedding from the prototype KerODeePC feasible set into the efficient KerODeePC
feasible set when `prodGram` is invertible. -/
theorem efficientKerODeePCFeasible_zero_of_kerODeePCFeasible
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : IsUnit (prodGram k_u k_x U X₀)) {Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ}
    {Uset : Set (EuclideanSpace ℝ (Fin m))} {Yset : Set (EuclideanSpace ℝ (Fin p))}
    {x_k : StateSpace n} {u : InputSpace N m} {y : OutputSpace N p} {g : Fin T_u × Fin T_x → ℝ}
    (hfeas : KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (u, y, g)) :
    EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (u, y, 0) ∧
      y = productPredictor k_u k_x U X₀ Y u x_k := by
  rcases (kerODeePCFeasible_iff_productPredictor hK Y Uset Yset x_k u y g).mp hfeas with
    ⟨_, hy_pred, hy_mem, hu_mem⟩
  exact ⟨⟨(projectedReducedSystem_zero_iff k_u k_x U X₀ Y u x_k y).mpr hy_pred, hy_mem, hu_mem⟩,
    hy_pred⟩
/-- Full-row-rank lifting from the efficient KerODeePC feasible set back to `ReducedWillemsSystem`
via `g = omegaRightInv k_u k_x U X₀ x_k *ᵥ RKHS.kernelVec k_u U u + Y.pinv *ᵥ gTilde`. -/
theorem efficientKerODeePCFeasible_lift_to_reduced
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    {Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ}
    (hY : Y.rank = Fintype.card (Fin N × Fin p)) (hK : IsUnit (prodGram k_u k_x U X₀))
    {Uset : Set (EuclideanSpace ℝ (Fin m))} {Yset : Set (EuclideanSpace ℝ (Fin p))}
    {u : InputSpace N m} {x_k : StateSpace n} (hkx : RKHS.kernelVec k_x X₀ x_k ≠ 0)
    {y : OutputSpace N p} {gTilde : Fin N × Fin p → ℝ}
    (hfeas : EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (u, y, gTilde)) :
    ReducedWillemsSystem k_u k_x U X₀ Y u x_k
        (omegaRightInv k_u k_x U X₀ x_k *ᵥ RKHS.kernelVec k_u U u + Y.pinv *ᵥ gTilde) y ∧
      (∀ i : Fin N, outputAt y i ∈ Yset) ∧ (∀ i : Fin N, inputAt u i ∈ Uset) :=
  ⟨projectedReducedSystem_lift_to_reduced hY hK hkx hfeas.1, hfeas.2.1, hfeas.2.2⟩
/-- Compactness of the efficient KerODeePC feasible set. -/
theorem isCompact_efficientKerODeePCFeasible
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    {Uset : Set (EuclideanSpace ℝ (Fin m))} {Yset : Set (EuclideanSpace ℝ (Fin p))}
    (hU : IsCompact Uset) (hY : IsCompact Yset) (x_k : StateSpace n)
    (hk : Continuous (fun u ↦ RKHS.kernelVec k_u U u)) :
    IsCompact {ξ : InputSpace N m × OutputSpace N p × (Fin N × Fin p → ℝ) |
      EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} := by
  let diff : InputSpace N m × OutputSpace N p → Fin N × Fin p → ℝ :=
    fun uy ↦ WithLp.ofLp uy.2 - WithLp.ofLp (productPredictor k_u k_x U X₀ Y uy.1 x_k)
  have hdiff : Continuous diff :=
    ((PiLp.continuous_ofLp 2 (fun _ : Fin N × Fin p ↦ ℝ)).comp continuous_snd).sub
      ((PiLp.continuous_ofLp 2 (fun _ : Fin N × Fin p ↦ ℝ)).comp
        ((continuous_productPredictor_left X₀ Y x_k hk).comp continuous_fst))
  let Ψ : InputSpace N m × OutputSpace N p →
      InputSpace N m × OutputSpace N p × (Fin N × Fin p → ℝ) := fun uy ↦ (uy.1, uy.2, diff uy)
  let M : Matrix (Fin T_u) (Fin N × Fin p) ℝ := omegaMatrix k_u k_x U X₀ x_k * Y.pinv
  have hΨ : Continuous Ψ := continuous_fst.prodMk (continuous_snd.prodMk hdiff)
  have hclosed : IsClosed {uy : InputSpace N m × OutputSpace N p | M *ᵥ diff uy = 0} :=
    isClosed_eq ((continuous_mulVec_const M).comp hdiff) continuous_const
  rw [show {ξ : InputSpace N m × OutputSpace N p × (Fin N × Fin p → ℝ) |
        EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} =
        Ψ '' (({u | ∀ i : Fin N, inputAt u i ∈ Uset} ×ˢ {y | ∀ i : Fin N, outputAt y i ∈ Yset}) ∩
          {uy | M *ᵥ diff uy = 0}) from by
      ext ⟨u, y, gTilde⟩
      rw [Set.mem_ofPred_eq, efficientKerODeePCFeasible_iff, projectedReducedSystem_iff]
      constructor
      · rintro ⟨⟨hM, hsum⟩, hy, hu⟩; have hg : gTilde = diff (u, y) := eq_sub_iff_add_eq'.mpr hsum
        refine ⟨(u, y), ⟨⟨hu, hy⟩, ?_⟩, by simp only [Ψ, hg]⟩
        rw [Set.mem_ofPred_eq]; simpa only [M, ← hg] using hM
      · rintro ⟨⟨u', y'⟩, ⟨⟨hu', hy'⟩, hM⟩, hEq⟩
        obtain ⟨rfl, hEq2⟩ := Prod.ext_iff.mp hEq; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq2
        exact ⟨⟨hM, by dsimp only [Ψ, diff]; exact add_sub_cancel _ _⟩, hy', hu'⟩]
  exact (((isCompact_trajBox N m hU).prod (isCompact_trajBox N p hY)).inter_right hclosed).image hΨ
/-- Global minimum attainment for the efficient KerODeePC problem for every `lam : ℝ`. -/
theorem exists_isMinOn_efficientKerODeePC
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (P Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (y₀ rY₀ : EuclideanSpace ℝ (Fin p)) (rY : OutputSpace N p) (rU : InputSpace N m)
    {Uset : Set (EuclideanSpace ℝ (Fin m))} {Yset : Set (EuclideanSpace ℝ (Fin p))}
    (hU : IsCompact Uset) (hY : IsCompact Yset) (x_k : StateSpace n)
    (hk : Continuous (fun u ↦ RKHS.kernelVec k_u U u)) (lam : ℝ)
    (hne : {ξ : InputSpace N m × OutputSpace N p × (Fin N × Fin p → ℝ) |
      EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ}.Nonempty) :
    ∃ ξ ∈ {ξ | EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ},
      IsMinOn (efficientKerODeePCObj P Q R y₀ rY₀ rY rU lam)
        {ξ | EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} ξ :=
  (isCompact_efficientKerODeePCFeasible X₀ Y hU hY x_k hk).exists_isMinOn hne
    (continuous_efficientKerODeePCObj P Q R y₀ rY₀ rY rU lam).continuousOn

end EfficientProblem

/-! ### Asymptotic convergence as $\lambda \to \infty$ -/

section AsymptoticConvergence

variable {N m n p T_u T_x : ℕ}

/-- Quantitative $O(1/\lambda)$ slack bound for any minimizer `(u_lam, y_lam, gTilde_lam)` of the
efficient KerODeePC problem when `P, Q, R` are positive semidefinite and a zero-slack feasible
point `(u₀, y₀, 0)` exists. -/
theorem efficientKerODeePC_min_regCost_le
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    {Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {yInit rY₀ : EuclideanSpace ℝ (Fin p)} {rY : OutputSpace N p} {rU : InputSpace N m}
    {Uset : Set (EuclideanSpace ℝ (Fin m))} {Yset : Set (EuclideanSpace ℝ (Fin p))}
    {x_k : StateSpace n} {u₀ : InputSpace N m} {y₀ : OutputSpace N p}
    (hfeas₀ : EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (u₀, y₀, 0))
    {lam : ℝ} (hlam : 0 < lam) {u_lam : InputSpace N m} {y_lam : OutputSpace N p}
    {gTilde_lam : Fin N × Fin p → ℝ}
    (hmin : IsMinOn (efficientKerODeePCObj P Q R yInit rY₀ rY rU lam)
      {ξ | EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ}
      (u_lam, y_lam, gTilde_lam)) :
    ‖WithLp.toLp 2 gTilde_lam‖ ^ 2 ≤ trackingCost P Q R yInit rY₀ rY rU y₀ u₀ / lam := by
  have hle : efficientKerODeePCObj P Q R yInit rY₀ rY rU lam (u_lam, y_lam, gTilde_lam) ≤
      efficientKerODeePCObj P Q R yInit rY₀ rY rU lam (u₀, y₀, 0) := hmin hfeas₀
  rw [efficientKerODeePCObj_def, efficientKerODeePCObj_zero_slack] at hle
  have htrack := trackingCost_nonneg hP hQ hR yInit rY₀ rY rU y_lam u_lam
  rw [← regCost_def]; exact (le_div_iff₀' hlam).mpr (by linarith)

/-- Vanishing of $\tilde{\mathbf{g}}_\lambda \to 0$, $\mathbf{Y}^\dagger
\tilde{\mathbf{g}}_\lambda \to 0$, and $\|\mathbf{y}_\lambda -
\mathbf{y}^\otimes(\mathbf{u}_\lambda, x_k)\| \to 0$ as $\lambda \to \infty$. -/
theorem efficientKerODeePC_tendsto_slack_zero
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    {Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {yInit rY₀ : EuclideanSpace ℝ (Fin p)} {rY : OutputSpace N p} {rU : InputSpace N m}
    {Uset : Set (EuclideanSpace ℝ (Fin m))} {Yset : Set (EuclideanSpace ℝ (Fin p))}
    {x_k : StateSpace n} {u₀ : InputSpace N m} {y₀ : OutputSpace N p}
    (hfeas₀ : EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (u₀, y₀, 0))
    (sol : ℝ → InputSpace N m × OutputSpace N p × (Fin N × Fin p → ℝ))
    (hfeas : ∀ᶠ lam in atTop, EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (sol lam))
    (hmin : ∀ᶠ lam in atTop, IsMinOn (efficientKerODeePCObj P Q R yInit rY₀ rY rU lam)
      {ξ | EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} (sol lam)) :
    Tendsto (fun lam ↦ (sol lam).2.2) atTop (𝓝 0) ∧
      Tendsto (fun lam ↦ Y.pinv *ᵥ (sol lam).2.2) atTop (𝓝 0) ∧
      Tendsto (fun lam ↦ ‖(sol lam).2.1 - productPredictor k_u k_x U X₀ Y (sol lam).1 x_k‖)
        atTop (𝓝 0) := by
  have hsq : Tendsto (fun lam ↦ ‖WithLp.toLp 2 (sol lam).2.2‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_id) (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ), hmin] with lam hlam hlm
          exact efficientKerODeePC_min_regCost_le hP hQ hR hfeas₀ hlam hlm)
  have hnorm : Tendsto (fun lam ↦ ‖WithLp.toLp 2 (sol lam).2.2‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hg : Tendsto (fun lam ↦ (sol lam).2.2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, WithLp.ofLp_toLp, WithLp.ofLp_zero] using
      ((PiLp.continuous_ofLp 2 (fun _ : Fin N × Fin p ↦ ℝ)).tendsto 0).comp
        (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm)
  refine ⟨hg, by simpa only [Function.comp_def, Matrix.mulVec_zero] using
    ((continuous_mulVec_const Y.pinv).tendsto 0).comp hg, hnorm.congr' (EventuallyEq.symm ?_)⟩
  filter_upwards [hfeas] with lam hf
  rcases (projectedReducedSystem_iff _ _ _ _ _ _ _ _ _).mp hf.1 with ⟨_, hsum⟩
  rw [show (sol lam).2.1 - productPredictor k_u k_x U X₀ Y (sol lam).1 x_k =
      WithLp.toLp 2 (sol lam).2.2 from WithLp.ofLp_injective 2 (by
    rw [WithLp.ofLp_sub, WithLp.ofLp_toLp]; exact sub_eq_iff_eq_add'.mpr hsum.symm)]

private lemma clusterPt_eq_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X] {α : Type*}
    {f : α → X} {l : Filter α} {x y : X} (ht : Tendsto f l (𝓝 y)) (hc : MapClusterPt x l f) :
    x = y := by
  have _ := hc.neBot; exact eq_of_nhds_neBot (Filter.neBot_of_le (inf_le_inf_left _ ht))

private lemma compact_filter_min_gap_tendsto {Z : Type*} [TopologicalSpace Z] {K : Set Z}
    (hK : IsCompact K) {J δ : Z → ℝ} (hJ : Continuous J) (hδ : Continuous δ)
    (hδ_nn : ∀ z, 0 ≤ δ z) {optJ : ℝ} (hopt : ∀ z ∈ K, δ z = 0 → optJ ≤ J z)
    {z_lam : ℝ → Z} {r_lam : ℝ → ℝ} (hz_mem : ∀ᶠ lam in atTop, z_lam lam ∈ K)
    (hδ_tendsto : Tendsto (fun lam ↦ δ (z_lam lam)) atTop (𝓝 0))
    (hr_ge : ∀ᶠ lam in atTop, J (z_lam lam) ≤ r_lam lam)
    (hr_le : ∀ᶠ lam in atTop, r_lam lam ≤ optJ) : Tendsto r_lam atTop (𝓝 optJ) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hJ_gt : ∀ᶠ lam in atTop, optJ - ε < J (z_lam lam) := by
    by_cases hne : {z ∈ K | J z ≤ optJ - ε}.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ :=
        (hK.inter_right (isClosed_Iic.preimage hJ)).exists_isMinOn hne hδ.continuousOn
      have hδ₀ : 0 < δ z₀ := lt_of_le_of_ne (hδ_nn z₀) fun h0 ↦ by
        have h1 : J z₀ ≤ optJ - ε := hz₀.2; have h2 := hopt z₀ hz₀.1 h0.symm; linarith
      have hsm : ∀ᶠ lam in atTop, δ (z_lam lam) < δ z₀ := by
        filter_upwards [Metric.tendsto_nhds.mp hδ_tendsto (δ z₀) hδ₀] with lam hlt
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nn _)] using hlt
      filter_upwards [hz_mem, hsm] with lam hm hlt
      by_contra hle; push Not at hle; exact not_le_of_gt hlt (hmin ⟨hm, hle⟩)
    · filter_upwards [hz_mem] with lam hm
      by_contra hle; push Not at hle; exact hne ⟨z_lam lam, hm, hle⟩
  filter_upwards [hJ_gt, hr_ge, hr_le] with lam h1 h2 h3
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Convergence of the efficient KerODeePC problem as $\lambda \to \infty$ to the unregularized
($\lambda = 0$) prototype KerODeePC problem under compactness of `Uset` and `Yset`. -/
theorem efficientKerODeePC_tendsto_unreg_min
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : IsUnit (prodGram k_u k_x U X₀)) {Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ}
    {P Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {yInit rY₀ : EuclideanSpace ℝ (Fin p)} {rY : OutputSpace N p} {rU : InputSpace N m}
    {Uset : Set (EuclideanSpace ℝ (Fin m))} {Yset : Set (EuclideanSpace ℝ (Fin p))}
    (hU : IsCompact Uset) (hY : IsCompact Yset) {x_k : StateSpace n}
    (hk : Continuous (fun u ↦ RKHS.kernelVec k_u U u))
    (hne : {ξ : InputSpace N m × OutputSpace N p × (Fin T_u × Fin T_x → ℝ) |
      KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ}.Nonempty)
    (sol : ℝ → InputSpace N m × OutputSpace N p × (Fin N × Fin p → ℝ))
    (hfeas : ∀ᶠ lam in atTop, EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (sol lam))
    (hmin : ∀ᶠ lam in atTop, IsMinOn (efficientKerODeePCObj P Q R yInit rY₀ rY rU lam)
      {ξ | EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} (sol lam)) :
    (∃ ξStar ∈ {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ},
        IsMinOn (kerODeePCObj (T_u := T_u) (T_x := T_x) P Q R yInit rY₀ rY rU 0)
          {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} ξStar ∧
        kerODeePCObj (T_u := T_u) (T_x := T_x) P Q R yInit rY₀ rY rU 0 ξStar =
          sInf (kerODeePCObj (T_u := T_u) (T_x := T_x) P Q R yInit rY₀ rY rU 0 ''
            {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ})) ∧
      Tendsto (fun lam ↦ efficientKerODeePCObj P Q R yInit rY₀ rY rU lam (sol lam)) atTop
        (𝓝 (sInf (kerODeePCObj (T_u := T_u) (T_x := T_x) P Q R yInit rY₀ rY rU 0 ''
          {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ}))) ∧
      (∀ uStar yStar, MapClusterPt (uStar, yStar) atTop (fun lam ↦ ((sol lam).1, (sol lam).2.1)) →
        ∃ gStar, KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (uStar, yStar, gStar) ∧
          IsMinOn (kerODeePCObj (T_u := T_u) (T_x := T_x) P Q R yInit rY₀ rY rU 0)
            {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} (uStar, yStar, gStar)) ∧
      (∀ uStar yStar gStar, KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (uStar, yStar, gStar) →
        IsMinOn (kerODeePCObj (T_u := T_u) (T_x := T_x) P Q R yInit rY₀ rY rU 0)
          {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} (uStar, yStar, gStar) →
        (∀ u y g, KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (u, y, g) →
          IsMinOn (kerODeePCObj (T_u := T_u) (T_x := T_x) P Q R yInit rY₀ rY rU 0)
            {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} (u, y, g) →
          (u, y) = (uStar, yStar)) →
        Tendsto (fun lam ↦ ((sol lam).1, (sol lam).2.1)) atTop (𝓝 (uStar, yStar)) ∧
          Tendsto (fun lam ↦ (sol lam).2.1) atTop (𝓝 yStar)) := by
  let F3 := {ξ : InputSpace N m × OutputSpace N p × (Fin T_u × Fin T_x → ℝ) |
    KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ}
  let obj0 := kerODeePCObj (T_u := T_u) (T_x := T_x) P Q R yInit rY₀ rY rU 0
  obtain ⟨⟨u₀, y₀, g₀⟩, hfeas₀_3, hmin₀_3⟩ :=
    exists_isMinOn_kerODeePC hK Y P Q R yInit rY₀ rY rU hU hY.isClosed x_k hk 0 hne
  have hleast : IsLeast (obj0 '' F3) (obj0 (u₀, y₀, g₀)) :=
    ⟨Set.mem_image_of_mem _ hfeas₀_3, by rintro _ ⟨ξ, hξ, rfl⟩; exact hmin₀_3 hξ⟩
  have hoptVal_eq : obj0 (u₀, y₀, g₀) = sInf (obj0 '' F3) := hleast.csInf_eq.symm
  have hfeas₀_eff := (efficientKerODeePCFeasible_zero_of_kerODeePCFeasible hK hfeas₀_3).1
  have hslack := efficientKerODeePC_tendsto_slack_zero hP hQ hR hfeas₀_eff sol hfeas hmin
  have hKbox := (isCompact_trajBox N m hU).prod (isCompact_trajBox N p hY)
  have hpair_mem : ∀ᶠ lam in atTop, ((sol lam).1, (sol lam).2.1) ∈
      {u | ∀ i : Fin N, inputAt u i ∈ Uset} ×ˢ {y | ∀ i : Fin N, outputAt y i ∈ Yset} := by
    filter_upwards [hfeas] with lam hlam; exact Set.mem_prod.mpr ⟨hlam.2.2, hlam.2.1⟩
  have hval_tendsto : Tendsto (fun lam ↦ efficientKerODeePCObj P Q R yInit rY₀ rY rU lam (sol lam))
      atTop (𝓝 (sInf (obj0 '' F3))) := by
    rw [← hoptVal_eq]; dsimp only [obj0]; rw [kerODeePCObj_zero]
    refine compact_filter_min_gap_tendsto hKbox (continuous_trackingCost_swap P Q R yInit rY₀ rY rU)
      (continuous_predGap X₀ Y x_k hk) (fun _ ↦ norm_nonneg _)
      (fun uy huy hδ0 ↦ ?_) hpair_mem hslack.2.2 ?_ ?_
    · have hp := Set.mem_prod.mp huy
      have hm : obj0 (u₀, y₀, g₀) ≤ obj0 (uy.1, uy.2, _) :=
        hmin₀_3 ((kerODeePCFeasible_iff_productPredictor hK Y Uset Yset x_k uy.1 uy.2 _).mpr
          ⟨rfl, sub_eq_zero.mp (norm_eq_zero.mp hδ0), hp.2, hp.1⟩)
      simpa only [obj0, kerODeePCObj_zero] using hm
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact le_add_of_nonneg_right (mul_nonneg hlam.le (regCost_nonneg _))
    · filter_upwards [hmin] with lam hlm
      have hm : efficientKerODeePCObj P Q R yInit rY₀ rY rU lam (sol lam) ≤
          efficientKerODeePCObj P Q R yInit rY₀ rY rU lam (u₀, y₀, 0) := hlm hfeas₀_eff
      simpa only [efficientKerODeePCObj_zero_slack] using hm
  have hcl_opt : ∀ uStar yStar, MapClusterPt (uStar, yStar) atTop
      (fun lam ↦ ((sol lam).1, (sol lam).2.1)) → ∃ gStar, KerODeePCFeasible k_u k_x U X₀ Y Uset
        Yset x_k (uStar, yStar, gStar) ∧ IsMinOn obj0 F3 (uStar, yStar, gStar) := by
    intro uStar yStar hcl
    have hp := Set.mem_prod.mp (hKbox.isClosed.mem_of_mapClusterPt hcl hpair_mem)
    let δ : InputSpace N m × OutputSpace N p → ℝ :=
      fun uy ↦ ‖uy.2 - productPredictor k_u k_x U X₀ Y uy.1 x_k‖
    have hcl_δ : MapClusterPt (δ (uStar, yStar)) atTop
        (fun lam ↦ δ ((sol lam).1, (sol lam).2.1)) :=
      hcl.continuousAt_comp (continuous_predGap X₀ Y x_k hk).continuousAt
    have hyStar : yStar = productPredictor k_u k_x U X₀ Y uStar x_k :=
      sub_eq_zero.mp (norm_eq_zero.mp (clusterPt_eq_of_tendsto hslack.2.2 hcl_δ))
    let J : InputSpace N m × OutputSpace N p → ℝ :=
      fun uy ↦ trackingCost P Q R yInit rY₀ rY rU uy.2 uy.1
    have hJ_le : ∀ᶠ lam in atTop, J ((sol lam).1, (sol lam).2.1) ≤ J (u₀, y₀) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hmin] with lam hlam_pos hlam_min
      have hle : efficientKerODeePCObj P Q R yInit rY₀ rY rU lam (sol lam) ≤
          efficientKerODeePCObj P Q R yInit rY₀ rY rU lam (u₀, y₀, 0) := hlam_min hfeas₀_eff
      rw [efficientKerODeePCObj_def, efficientKerODeePCObj_zero_slack] at hle
      exact le_of_add_le_of_nonneg_left hle (mul_nonneg hlam_pos.le (regCost_nonneg _))
    have hcl_J : MapClusterPt (J (uStar, yStar)) atTop
        (fun lam ↦ J ((sol lam).1, (sol lam).2.1)) :=
      hcl.continuousAt_comp (continuous_trackingCost_swap P Q R yInit rY₀ rY rU).continuousAt
    have hJ_cl := isClosed_Iic.mem_of_mapClusterPt hcl_J hJ_le
    refine ⟨_, (kerODeePCFeasible_iff_productPredictor hK Y Uset Yset x_k uStar yStar _).mpr
      ⟨rfl, hyStar, hp.2, hp.1⟩, fun ξ hξ ↦ ?_⟩
    have hle0 := hmin₀_3 hξ; dsimp only [obj0] at hle0 ⊢
    rw [kerODeePCObj_zero] at hle0 ⊢; exact hJ_cl.trans hle0
  refine ⟨⟨(u₀, y₀, g₀), hfeas₀_3, hmin₀_3, hoptVal_eq⟩, hval_tendsto, hcl_opt, fun uStar yStar
    gStar _ _ huniq ↦ ?_⟩
  have hp_tendsto : Tendsto (fun lam ↦ ((sol lam).1, (sol lam).2.1)) atTop (𝓝 (uStar, yStar)) :=
    hKbox.tendsto_nhds_of_unique_mapClusterPt hpair_mem fun u' _ hcl' ↦
      let ⟨g', hf', hm'⟩ := hcl_opt u'.1 u'.2 hcl'; huniq u'.1 u'.2 g' hf' hm'
  exact ⟨hp_tendsto, continuous_snd.continuousAt.tendsto.comp hp_tendsto⟩

end AsymptoticConvergence

/-! ### Counterexample separating the efficient limit from the regularized prototype problem -/

section RegularizationCounterexample

private noncomputable def ce1Sys : StateSpaceSystem 1 1 1 :=
  ⟨fun x u ↦ x + u, fun x ↦ x + WithLp.toLp 2 ![1]⟩
private noncomputable def ce1U : Fin 1 → InputSpace 1 1 := ![0]
private noncomputable def ce1X₀ : Fin 1 → StateSpace 1 := ![0]
private noncomputable def ce1Ku : InputSpace 1 1 → InputSpace 1 1 → ℝ := RKHS.gaussianKernel 1
private noncomputable def ce1Kx : StateSpace 1 → StateSpace 1 → ℝ := RKHS.gaussianKernel 1
private noncomputable def ce1Y := ce1Sys.outputDataMatrix ce1U ce1X₀
private noncomputable def ce1rY : OutputSpace 1 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
private noncomputable def ce1Uset : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
private noncomputable def ce1Yset : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
private lemma fin1_norm_eq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    Real.sqrt_sq_eq_abs]
private lemma fin11_norm_eq (v : EuclideanSpace ℝ (Fin 1 × Fin 1)) : ‖v‖ = |v (0, 0)| := by
  rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
    Fin.sum_univ_one, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
private lemma ce1Y_eq_one : ce1Y = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rw [Fin.eq_zero i₁, Fin.eq_zero j₁, Fin.eq_zero i₂, Fin.eq_zero j₂,
    ce1Y, StateSpaceSystem.outputDataMatrix_apply, StateSpaceSystem.horizonOutput_apply,
    StateSpaceSystem.horizonState_succ, Fin.castSucc_zero, StateSpaceSystem.horizonState_zero]
  simp [ce1Sys, ce1U, ce1X₀]
private lemma ce1ProdGram_eq_one : prodGram ce1Ku ce1Kx ce1U ce1X₀ = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rw [Fin.eq_zero i₁, Fin.eq_zero j₁, Fin.eq_zero i₂, Fin.eq_zero j₂]
  simp [ce1Ku, ce1Kx, ce1U, ce1X₀]
private lemma ce1ProdKernelVec_apply (u : InputSpace 1 1) (p : Fin 1 × Fin 1) :
    prodKernelVec ce1Ku ce1Kx ce1U ce1X₀ u 0 p = Real.exp (-(u (0, 0)) ^ 2) := by
  rcases p with ⟨i, j⟩; rw [Fin.eq_zero i, Fin.eq_zero j]
  have hnorm : ‖u - 0‖ ^ 2 = u (0, 0) ^ 2 := by rw [sub_zero, fin11_norm_eq, sq_abs]
  simp only [prodKernelVec_eval, ce1Ku, ce1Kx, ce1U, ce1X₀, Matrix.cons_val_fin_one,
    RKHS.gaussianKernel_self, mul_one, RKHS.gaussianKernel_def]
  rw [hnorm]; norm_num
private lemma ce1ProductPredictor_apply (u : InputSpace 1 1) :
    productPredictor ce1Ku ce1Kx ce1U ce1X₀ ce1Y u 0 (0, 0) = Real.exp (-(u (0, 0)) ^ 2) := by
  rw [ofLp_productPredictor, ce1ProdGram_eq_one, inv_one, ce1Y_eq_one,
    Matrix.one_mulVec, Matrix.one_mulVec, ce1ProdKernelVec_apply]
private lemma ce1TrackingCost_eq (y : OutputSpace 1 1) (u : InputSpace 1 1) :
    trackingCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 0 0 ce1rY 0 y u =
      (y (0, 0) - 1) ^ 2 + u (0, 0) ^ 2 := by
  have hq : ∀ v : EuclideanSpace ℝ (Fin 1), quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) v = v 0 ^ 2 :=
    fun v ↦ by simp [quadForm_def, dotProduct, sq]
  rw [trackingCost_def, terminalCost_def, Fin.sum_univ_one, stageCost_def]
  simp only [show (Fin.last 1 : Fin 2) = (0 : Fin 1).succ from rfl,
    show ((0 : Fin 1).castSucc : Fin 2) = 0 from rfl, stepOutput_succ, stepOutput_zero, hq,
    PiLp.sub_apply, outputAt_apply, inputAt_apply, PiLp.zero_apply, sub_zero, ce1rY]; ring
private lemma ce1_prodGram_posDef : (prodGram ce1Ku ce1Kx ce1U ce1X₀).PosDef :=
  posDef_prodGram_of_posDef
    ((RKHS.isStrictPdKernel_gaussianKernel zero_lt_one).posDef_gramMatrix
      fun a b _ ↦ Subsingleton.elim a b)
    ((RKHS.isStrictPdKernel_gaussianKernel zero_lt_one).posDef_gramMatrix
      fun a b _ ↦ Subsingleton.elim a b)
private lemma ce1_feasStar :
    KerODeePCFeasible ce1Ku ce1Kx ce1U ce1X₀ ce1Y ce1Uset ce1Yset 0
      (0, ce1rY, fun _ ↦ (1 : ℝ)) := by
  rw [kerODeePCFeasible_iff_productPredictor ce1_prodGram_posDef.isUnit]
  refine ⟨?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · ext ⟨a, b⟩; rw [Fin.eq_zero a, Fin.eq_zero b, ce1ProdGram_eq_one, inv_one, Matrix.one_mulVec,
      ce1ProdKernelVec_apply]; simp
  · apply WithLp.ofLp_injective 2; ext ⟨i, j⟩; rw [Fin.eq_zero i, Fin.eq_zero j]
    change ce1rY (0, 0) = productPredictor ce1Ku ce1Kx ce1U ce1X₀ ce1Y 0 0 (0, 0)
    rw [ce1ProductPredictor_apply]; simp [ce1rY]
  · rw [Fin.eq_zero i, ce1Yset, Metric.mem_closedBall, dist_zero_right, fin1_norm_eq]; simp [ce1rY]
  · rw [Fin.eq_zero i, ce1Uset, Metric.mem_closedBall, dist_zero_right, inputAt_zero, norm_zero]
    exact zero_le_one
private lemma ce1_eff_unique {lam : ℝ} (hlam : 0 < lam) :
    EfficientKerODeePCFeasible ce1Ku ce1Kx ce1U ce1X₀ ce1Y ce1Uset ce1Yset 0 (0, ce1rY, 0) ∧
    IsMinOn (efficientKerODeePCObj 1 1 1 0 0 ce1rY 0 lam)
      {ξ | EfficientKerODeePCFeasible ce1Ku ce1Kx ce1U ce1X₀ ce1Y ce1Uset ce1Yset 0 ξ}
      (0, ce1rY, 0) ∧
    (∀ u y gTilde,
      EfficientKerODeePCFeasible ce1Ku ce1Kx ce1U ce1X₀ ce1Y ce1Uset ce1Yset 0 (u, y, gTilde) →
      IsMinOn (efficientKerODeePCObj 1 1 1 0 0 ce1rY 0 lam)
        {ξ | EfficientKerODeePCFeasible ce1Ku ce1Kx ce1U ce1X₀ ce1Y ce1Uset ce1Yset 0 ξ}
        (u, y, gTilde) → u = 0 ∧ y = ce1rY ∧ gTilde = 0) := by
  have hfeas_eff := (efficientKerODeePCFeasible_zero_of_kerODeePCFeasible
    ce1_prodGram_posDef.isUnit ce1_feasStar).1
  have hobj : ∀ u y gTilde, efficientKerODeePCObj 1 1 1 0 0 ce1rY 0 lam (u, y, gTilde) =
      (y (0, 0) - 1) ^ 2 + u (0, 0) ^ 2 + lam * gTilde (0, 0) ^ 2 := fun u y gTilde ↦ by
    rw [efficientKerODeePCObj_def, ce1TrackingCost_eq, regCost_eq_sum, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_one]
  refine ⟨hfeas_eff, fun ⟨u, y, gTilde⟩ _ ↦ ?_, fun u y gTilde _ hmin_u ↦ ?_⟩
  · change efficientKerODeePCObj 1 1 1 0 0 ce1rY 0 lam (0, ce1rY, 0) ≤ _
    rw [efficientKerODeePCObj_zero_slack, ce1TrackingCost_eq, hobj]
    simp only [ce1rY, WithLp.ofLp_toLp, sub_self, PiLp.zero_apply]; norm_num; positivity
  · have hle : efficientKerODeePCObj 1 1 1 0 0 ce1rY 0 lam (u, y, gTilde) ≤
        efficientKerODeePCObj 1 1 1 0 0 ce1rY 0 lam (0, ce1rY, 0) := hmin_u hfeas_eff
    rw [hobj, efficientKerODeePCObj_zero_slack, ce1TrackingCost_eq] at hle
    simp only [ce1rY, WithLp.ofLp_toLp, sub_self, PiLp.zero_apply] at hle
    have hmul_nn := mul_nonneg hlam.le (sq_nonneg (gTilde (0, 0)))
    have hy0 : y (0, 0) = 1 := by nlinarith [sq_nonneg (y (0, 0) - 1), sq_nonneg (u (0, 0))]
    have hu0 : u (0, 0) = 0 := by nlinarith [sq_nonneg (y (0, 0) - 1), sq_nonneg (u (0, 0))]
    have hg0 : gTilde (0, 0) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (gTilde (0, 0))]) (sq_nonneg _))
    refine ⟨?_, ?_, ?_⟩ <;> ext ⟨i, j⟩ <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;> assumption
private lemma ce1_reg_min_sq_lt {lam : ℝ} (hlam : 0 ≤ lam) {u : InputSpace 1 1}
    {y : OutputSpace 1 1} {g : Fin 1 × Fin 1 → ℝ}
    (hfeas : KerODeePCFeasible ce1Ku ce1Kx ce1U ce1X₀ ce1Y ce1Uset ce1Yset 0 (u, y, g))
    (hmin : IsMinOn (kerODeePCObj 1 1 1 0 0 ce1rY 0 lam)
      {ξ | KerODeePCFeasible ce1Ku ce1Kx ce1U ce1X₀ ce1Y ce1Uset ce1Yset 0 ξ} (u, y, g)) :
    lam * y (0, 0) ^ 2 < 2 + lam / 4 := by
  let u₁ : InputSpace 1 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let y₁ : OutputSpace 1 1 := productPredictor ce1Ku ce1Kx ce1U ce1X₀ ce1Y u₁ 0
  let g₁ := (prodGram ce1Ku ce1Kx ce1U ce1X₀)⁻¹ *ᵥ prodKernelVec ce1Ku ce1Kx ce1U ce1X₀ u₁ 0
  have hy₁ : y₁ (0, 0) = Real.exp (-1) := by
    change productPredictor ce1Ku ce1Kx ce1U ce1X₀ ce1Y u₁ 0 (0, 0) = _
    rw [ce1ProductPredictor_apply]; simp [u₁]
  have hg₁ : g₁ (0, 0) = Real.exp (-1) := by
    dsimp only [g₁]; rw [ce1ProdGram_eq_one, inv_one, Matrix.one_mulVec, ce1ProdKernelVec_apply]
    simp [u₁]
  have he_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ zero_lt_two (by
      simpa only [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0))
  have hy₁_mem : ∀ i : Fin 1, outputAt y₁ i ∈ ce1Yset := by
    intro i
    rw [Fin.eq_zero i]
    dsimp only [ce1Yset]
    rw [Metric.mem_closedBall, dist_zero_right, fin1_norm_eq]
    change |y₁ (0, 0)| ≤ 2
    rw [hy₁, abs_of_pos (Real.exp_pos (-1))]
    linarith
  have hu₁_mem : ∀ i : Fin 1, inputAt u₁ i ∈ ce1Uset := by
    intro i
    rw [Fin.eq_zero i]
    dsimp only [ce1Uset]
    rw [Metric.mem_closedBall, dist_zero_right, fin1_norm_eq]
    change |u₁ (0, 0)| ≤ 1
    simp [u₁]
  have hfeas₁ : KerODeePCFeasible ce1Ku ce1Kx ce1U ce1X₀ ce1Y ce1Uset ce1Yset 0 (u₁, y₁, g₁) :=
    (kerODeePCFeasible_iff_productPredictor ce1_prodGram_posDef.isUnit _ _ _ _ _ _ _).mpr
      ⟨rfl, rfl, hy₁_mem, hu₁_mem⟩
  have hlt₁ : kerODeePCObj 1 1 1 0 0 ce1rY 0 lam (u₁, y₁, g₁) < 2 + lam / 4 := by
    rw [kerODeePCObj_def]; dsimp only; rw [ce1TrackingCost_eq, regCost_eq_sum,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one, hy₁, hg₁,
      show u₁ (0, 0) = 1 from rfl]
    have he_pos := Real.exp_pos (-1); have : (Real.exp (-1) - 1) ^ 2 < 1 := by nlinarith
    have h2 : Real.exp (-1) ^ 2 < 1 / 4 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h2.le hlam]
  rcases (kerODeePCFeasible_iff_productPredictor ce1_prodGram_posDef.isUnit ce1Y ce1Uset ce1Yset
    0 u y g).mp hfeas with ⟨rfl, hy_pred, _, _⟩
  let g_u := (prodGram ce1Ku ce1Kx ce1U ce1X₀)⁻¹ *ᵥ prodKernelVec ce1Ku ce1Kx ce1U ce1X₀ u 0
  have hg00 : g_u (0, 0) = y (0, 0) := by
    dsimp only [g_u]; rw [ce1ProdGram_eq_one, inv_one, Matrix.one_mulVec, ce1ProdKernelVec_apply,
      ← ce1ProductPredictor_apply u, ← hy_pred]
  have hobj_ge : lam * y (0, 0) ^ 2 ≤ kerODeePCObj 1 1 1 0 0 ce1rY 0 lam (u, y, g_u) := by
    rw [kerODeePCObj_def]; dsimp only; rw [ce1TrackingCost_eq, regCost_eq_sum,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one, hg00]
    linarith [add_nonneg (sq_nonneg (y (0, 0) - 1)) (sq_nonneg (u (0, 0)))]
  have hle : kerODeePCObj 1 1 1 0 0 ce1rY 0 lam (u, y, g_u) ≤
      kerODeePCObj 1 1 1 0 0 ce1rY 0 lam (u₁, y₁, g₁) := hmin hfeas₁
  linarith

/-- Concrete 1D Gaussian-kernel separation witness (`N = n = m = p = T_u = T_x = 1`,
`σ_u = σ_x = 1`, `U = ![0]`, `X₀ = ![0]`, `Y = 1`, `P = Q = R = 1`, `y₀ = rY₀ = rU = 0`,
`rY = 1`, `Uset = closedBall 0 1`, `Yset = closedBall 0 2`, `x_k = 0`). -/
theorem counterexample_efficient_limit_ne_regularized_kerODeePC :
    ∃ (sys : StateSpaceSystem 1 1 1) (k_u : InputSpace 1 1 → InputSpace 1 1 → ℝ)
      (k_x : StateSpace 1 → StateSpace 1 → ℝ) (U : Fin 1 → InputSpace 1 1)
      (X₀ : Fin 1 → StateSpace 1) (P Q R : Matrix (Fin 1) (Fin 1) ℝ)
      (y₀ rY₀ : EuclideanSpace ℝ (Fin 1)) (rY : OutputSpace 1 1) (rU : InputSpace 1 1)
      (Uset Yset : Set (EuclideanSpace ℝ (Fin 1))) (x_k : StateSpace 1),
      let Y := sys.outputDataMatrix U X₀; let yStar : OutputSpace 1 1 := rY
      let uStar : InputSpace 1 1 := 0
      (inputGram k_u U).PosDef ∧ (stateGram k_x X₀).PosDef ∧ (prodGram k_u k_x U X₀).PosDef ∧
      Y.rank = Fintype.card (Fin 1 × Fin 1) ∧ (∀ x : StateSpace 1, RKHS.kernelVec k_x X₀ x ≠ 0) ∧
      P.PosDef ∧ Q.PosDef ∧ R.PosDef ∧
      IsCompact Uset ∧ Convex ℝ Uset ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior Uset ∧
      IsCompact Yset ∧ Convex ℝ Yset ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior Yset ∧
      (∃ gStar, KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (uStar, yStar, gStar) ∧
        IsMinOn (kerODeePCObj P Q R y₀ rY₀ rY rU 0)
          {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} (uStar, yStar, gStar) ∧
        (∀ u y g, KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (u, y, g) →
          IsMinOn (kerODeePCObj P Q R y₀ rY₀ rY rU 0)
            {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} (u, y, g) →
          (u, y) = (uStar, yStar))) ∧
      (∀ lam : ℝ, 0 < lam →
        EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (uStar, yStar, 0) ∧
        IsMinOn (efficientKerODeePCObj P Q R y₀ rY₀ rY rU lam)
          {ξ | EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} (uStar, yStar, 0) ∧
        (∀ u y gTilde, EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (u, y, gTilde) →
          IsMinOn (efficientKerODeePCObj P Q R y₀ rY₀ rY rU lam)
            {ξ | EfficientKerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} (u, y, gTilde) →
          u = uStar ∧ y = yStar ∧ gTilde = 0)) ∧
      (∀ lam : ℝ, 3 ≤ lam → ∃ ξ ∈ {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ},
        IsMinOn (kerODeePCObj P Q R y₀ rY₀ rY rU lam)
          {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} ξ) ∧
      (∀ lam : ℝ, 3 ≤ lam → ∀ u y g, KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (u, y, g) →
        IsMinOn (kerODeePCObj P Q R y₀ rY₀ rY rU lam)
          {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} (u, y, g) → y ≠ yStar) ∧
      (∀ lam : ℝ, 10 ≤ lam → ∀ u y g, KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k (u, y, g) →
        IsMinOn (kerODeePCObj P Q R y₀ rY₀ rY rU lam)
          {ξ | KerODeePCFeasible k_u k_x U X₀ Y Uset Yset x_k ξ} (u, y, g) →
        y (0, 0) ≤ 3 / 4 ∧ 1 / 4 ≤ ‖y - yStar‖) := by
  refine ⟨ce1Sys, ce1Ku, ce1Kx, ce1U, ce1X₀, 1, 1, 1, 0, 0, ce1rY, 0, ce1Uset, ce1Yset, 0, ?_⟩
  dsimp only
  have hkx_ne : ∀ x : StateSpace 1, RKHS.kernelVec ce1Kx ce1X₀ x ≠ 0 := fun x h0 ↦ by
    have hev : RKHS.kernelVec ce1Kx ce1X₀ x 0 = 0 := congrFun h0 0
    rw [RKHS.kernelVec_apply] at hev; exact (RKHS.gaussianKernel_pos 1 x (ce1X₀ 0)).ne' hev
  refine ⟨(RKHS.isStrictPdKernel_gaussianKernel zero_lt_one).posDef_gramMatrix
      fun a b _ ↦ Subsingleton.elim a b,
    (RKHS.isStrictPdKernel_gaussianKernel zero_lt_one).posDef_gramMatrix
      fun a b _ ↦ Subsingleton.elim a b,
    ce1_prodGram_posDef, by change ce1Y.rank = _; rw [ce1Y_eq_one, Matrix.rank_one], hkx_ne,
    Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, isCompact_closedBall 0 1,
    convex_closedBall 0 1, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 zero_lt_one),
    isCompact_closedBall 0 2, convex_closedBall 0 2,
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 zero_lt_two),
    ⟨fun _ ↦ 1, ce1_feasStar, fun ⟨u, y, g⟩ _ ↦ ?_, fun u y g _ hmin_u ↦ ?_⟩,
    fun _ hlam ↦ ce1_eff_unique hlam, fun lam _ ↦ exists_isMinOn_kerODeePC
      ce1_prodGram_posDef.isUnit ce1Y 1 1 1 0 0 ce1rY 0 (isCompact_closedBall 0 1)
      (isCompact_closedBall 0 2).isClosed 0 (continuous_kernelVec_gaussianKernel 1 ce1U) lam
      ⟨_, ce1_feasStar⟩,
    fun lam hlam u y g hfeas_u hmin_u hy_eq ↦ ?_, fun lam hlam u y g hfeas_u hmin_u ↦ ?_⟩
  · change kerODeePCObj 1 1 1 0 0 ce1rY 0 0 (0, ce1rY, fun _ ↦ 1) ≤ _
    rw [kerODeePCObj_zero, kerODeePCObj_zero, ce1TrackingCost_eq, ce1TrackingCost_eq]
    simp only [ce1rY, WithLp.ofLp_toLp, sub_self, PiLp.zero_apply]; norm_num; positivity
  · have hle : kerODeePCObj 1 1 1 0 0 ce1rY 0 0 (u, y, g) ≤
        kerODeePCObj 1 1 1 0 0 ce1rY 0 0 (0, ce1rY, fun _ ↦ 1) := hmin_u ce1_feasStar
    rw [kerODeePCObj_zero, kerODeePCObj_zero, ce1TrackingCost_eq, ce1TrackingCost_eq] at hle
    simp only [ce1rY, WithLp.ofLp_toLp, sub_self, PiLp.zero_apply] at hle
    have hy0 : y (0, 0) = 1 := by nlinarith [sq_nonneg (y (0, 0) - 1), sq_nonneg (u (0, 0))]
    have hu0 : u (0, 0) = 0 := by nlinarith [sq_nonneg (y (0, 0) - 1), sq_nonneg (u (0, 0))]
    ext ⟨i, j⟩ <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;> assumption
  · have hsq := ce1_reg_min_sq_lt (by linarith) hfeas_u hmin_u
    have hy00 : y (0, 0) = 1 := by rw [hy_eq]; rfl
    rw [hy00, one_pow, mul_one] at hsq; linarith
  · have hsq := ce1_reg_min_sq_lt (by linarith) hfeas_u hmin_u
    have hy_le : y (0, 0) ≤ 3 / 4 := by
      by_contra hgt; push Not at hgt
      have hmul : lam * (9 / 16) < lam * y (0, 0) ^ 2 :=
        mul_lt_mul_of_pos_left (by nlinarith) (by linarith)
      linarith
    refine ⟨hy_le, ?_⟩
    have hnorm_y : ‖y - ce1rY‖ = |y (0, 0) - 1| := by rw [fin11_norm_eq]; rfl
    rw [hnorm_y]; exact (by linarith : 1 / 4 ≤ -(y (0, 0) - 1)).trans (neg_le_abs _)

end RegularizationCounterexample

/-! ### Joint intended-domain witness on the discretized Van der Pol benchmark -/

section VanDerPolWitness

private lemma mem_int_closedBall20 (v : EuclideanSpace ℝ (Fin 1)) (hv : |v 0| < 20) :
    v ∈ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 20) :=
  mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds_of_mem (by
    rw [Metric.mem_ball, dist_zero_right, fin1_norm_eq]; exact hv))

/-- Joint intended-domain non-vacuity witness on `vanDerPolBenchmark` (`T_s = 1/10`, `μ = 1`,
`N = 2`, `n = 2`, `m = 1`, `p = 1`, `T_u = 2`, `T_x = 2`, Gaussian kernels with `σ_u = 50`,
`σ_x = 3`, quadratic weights `P = Q = R = 1`, compact convex boxes `Uset = Yset = closedBall 0 20`,
and initial state `x_k = benchmarkStates 0`). -/
theorem vanDerPol_kerODeePC_joint_witness :
    let k_u := RKHS.gaussianKernel (E := InputSpace 2 1) 50
    let k_x := RKHS.gaussianKernel (E := StateSpace 2) 3
    let Y := vanDerPolBenchmark.outputDataMatrix benchmarkInputs benchmarkStates
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1; let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y₀ : EuclideanSpace ℝ (Fin 1) := 0; let rY₀ : EuclideanSpace ℝ (Fin 1) := 0
    let rY : OutputSpace 2 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ)); let rU : InputSpace 2 1 := 0
    let Uset : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 20
    let Yset : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 20
    let x_k : StateSpace 2 := benchmarkStates 0
    ((inputGram k_u benchmarkInputs).PosDef ∧ IsUnit (inputGram k_u benchmarkInputs) ∧
      (stateGram k_x benchmarkStates).PosDef ∧ IsUnit (stateGram k_x benchmarkStates) ∧
      (prodGram k_u k_x benchmarkInputs benchmarkStates).PosDef ∧
      IsUnit (prodGram k_u k_x benchmarkInputs benchmarkStates)) ∧
      (∀ x : StateSpace 2, RKHS.kernelVec k_x benchmarkStates x ≠ 0) ∧
      Y.rank = Fintype.card (Fin 2 × Fin 1) ∧
      (IsCompact Uset ∧ Convex ℝ Uset ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior Uset ∧
        (∀ i j, inputAt (benchmarkInputs i) j ∈ interior Uset)) ∧
      (IsCompact Yset ∧ Convex ℝ Yset ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior Yset ∧
        (∀ i j k,
          outputAt (vanDerPolBenchmark.horizonOutput (benchmarkInputs i) (benchmarkStates j)) k ∈
            interior Yset)) ∧
      (∀ lam : ℝ, ∃ ξ ∈ {ξ | KerODeePCFeasible k_u k_x benchmarkInputs benchmarkStates Y Uset Yset
          x_k ξ}, IsMinOn (kerODeePCObj P Q R y₀ rY₀ rY rU lam)
          {ξ | KerODeePCFeasible k_u k_x benchmarkInputs benchmarkStates Y Uset Yset x_k ξ} ξ) ∧
      (∀ lam : ℝ, 0 < lam → ∃ ξ ∈ {ξ | EfficientKerODeePCFeasible k_u k_x benchmarkInputs
          benchmarkStates Y Uset Yset x_k ξ}, IsMinOn (efficientKerODeePCObj P Q R y₀ rY₀ rY rU lam)
          {ξ | EfficientKerODeePCFeasible k_u k_x benchmarkInputs benchmarkStates
            Y Uset Yset x_k ξ} ξ) ∧
      (∃ J₀ ≥ 0, ∀ lam : ℝ, 0 < lam → ∀ u y gTilde,
        EfficientKerODeePCFeasible k_u k_x benchmarkInputs benchmarkStates Y Uset Yset x_k
          (u, y, gTilde) → IsMinOn (efficientKerODeePCObj P Q R y₀ rY₀ rY rU lam)
          {ξ | EfficientKerODeePCFeasible k_u k_x benchmarkInputs benchmarkStates
            Y Uset Yset x_k ξ} (u, y, gTilde) → ‖WithLp.toLp 2 gTilde‖ ^ 2 ≤ J₀ / lam) ∧
      (∀ sol : ℝ → InputSpace 2 1 × OutputSpace 2 1 × (Fin 2 × Fin 1 → ℝ),
        (∀ᶠ lam in atTop, EfficientKerODeePCFeasible k_u k_x benchmarkInputs benchmarkStates
          Y Uset Yset x_k (sol lam)) →
        (∀ᶠ lam in atTop, IsMinOn (efficientKerODeePCObj P Q R y₀ rY₀ rY rU lam)
          {ξ | EfficientKerODeePCFeasible k_u k_x benchmarkInputs benchmarkStates
            Y Uset Yset x_k ξ} (sol lam)) →
        Tendsto (fun lam ↦ (sol lam).2.2) atTop (𝓝 0) ∧
          Tendsto (fun lam ↦ Y.pinv *ᵥ (sol lam).2.2) atTop (𝓝 0) ∧
          Tendsto (fun lam ↦ ‖(sol lam).2.1 - productPredictor k_u k_x benchmarkInputs
            benchmarkStates Y (sol lam).1 x_k‖) atTop (𝓝 0) ∧
          Tendsto (fun lam ↦ efficientKerODeePCObj P Q R y₀ rY₀ rY rU lam (sol lam)) atTop
            (𝓝 (sInf (kerODeePCObj (T_u := 2) (T_x := 2) P Q R y₀ rY₀ rY rU 0 ''
              {ξ | KerODeePCFeasible k_u k_x benchmarkInputs benchmarkStates
                Y Uset Yset x_k ξ})))) := by
  dsimp only
  obtain ⟨_, hgrams, _, hinterp⟩ := vanDerPol_concrete_dataset_witness
  have hKprod_unit := hgrams.2.2.2.2.2
  have hkx_ne : ∀ x : StateSpace 2,
      RKHS.kernelVec (RKHS.gaussianKernel (E := StateSpace 2) 3) benchmarkStates x ≠ 0 := by
    intro x h0
    have hev : RKHS.kernelVec (RKHS.gaussianKernel (E := StateSpace 2) 3) benchmarkStates x 0 = 0 :=
      congrFun h0 0
    rw [RKHS.kernelVec_apply] at hev
    exact (RKHS.gaussianKernel_pos 3 x (benchmarkStates 0)).ne' hev
  let Y := vanDerPolBenchmark.outputDataMatrix benchmarkInputs benchmarkStates
  let B20 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 20
  have hY_rank : Y.rank = Fintype.card (Fin 2 × Fin 1) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card Y).mp
      ((Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective Y).mpr
        vecMul_injective_vanDerPolBenchmark_outputDataMatrix)
  have hU_in_int : ∀ i j, inputAt (benchmarkInputs i) j ∈ interior B20 := fun i j ↦ by
    refine mem_int_closedBall20 _ ?_
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp [inputAt_apply]; norm_num
  have hY_in_int : ∀ i j k,
      outputAt (vanDerPolBenchmark.horizonOutput (benchmarkInputs i) (benchmarkStates j)) k ∈
        interior B20 := fun i j k ↦ by
    obtain ⟨h00, h10, h01, h11, h02, h12, h03, h13⟩ := vanDerPolBenchmark_outputDataMatrix_entries
    refine mem_int_closedBall20 _ ?_; change |Y (k, 0) (i, j)| < 20
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
      simp only [Y, h00, h10, h01, h11, h02, h12, h03, h13] <;> norm_num
  let u₀ := benchmarkInputs 0
  let y₀ := vanDerPolBenchmark.horizonOutput (benchmarkInputs 0) (benchmarkStates 0)
  let g₀ := (prodGram (RKHS.gaussianKernel 50) (RKHS.gaussianKernel 3)
      benchmarkInputs benchmarkStates)⁻¹ *ᵥ prodKernelVec (RKHS.gaussianKernel 50)
      (RKHS.gaussianKernel 3) benchmarkInputs benchmarkStates u₀ (benchmarkStates 0)
  have hpred00 : productPredictor (RKHS.gaussianKernel (E := InputSpace 2 1) 50)
      (RKHS.gaussianKernel (E := StateSpace 2) 3) benchmarkInputs benchmarkStates Y u₀
      (benchmarkStates 0) = y₀ :=
    WithLp.ofLp_injective 2 (by rw [ofLp_productPredictor]; exact hinterp 0 0)
  have hfeas₃ : KerODeePCFeasible (RKHS.gaussianKernel 50) (RKHS.gaussianKernel 3)
      benchmarkInputs benchmarkStates Y B20 B20 (benchmarkStates 0) (u₀, y₀, g₀) :=
    (kerODeePCFeasible_iff_productPredictor hKprod_unit _ _ _ _ _ _ _).mpr
      ⟨rfl, hpred00.symm, fun k ↦ interior_subset (hY_in_int 0 0 k),
        fun j ↦ interior_subset (hU_in_int 0 j)⟩
  have hfeas₀_eff := (efficientKerODeePCFeasible_zero_of_kerODeePCFeasible hKprod_unit hfeas₃).1
  have hk_cont := continuous_kernelVec_gaussianKernel (E := InputSpace 2 1) 50 benchmarkInputs
  let rY : OutputSpace 2 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let P1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hP1_pd : P1.PosSemidef := Matrix.PosDef.one.posSemidef
  refine ⟨hgrams, hkx_ne, hY_rank,
    ⟨isCompact_closedBall 0 20, convex_closedBall 0 20, mem_int_closedBall20 0 (by norm_num),
      hU_in_int⟩,
    ⟨isCompact_closedBall 0 20, convex_closedBall 0 20, mem_int_closedBall20 0 (by norm_num),
      hY_in_int⟩,
    fun lam ↦ exists_isMinOn_kerODeePC hKprod_unit Y P1 P1 P1 0 0 rY 0 (isCompact_closedBall 0 20)
      (isCompact_closedBall 0 20).isClosed (benchmarkStates 0) hk_cont lam ⟨(u₀, y₀, g₀), hfeas₃⟩,
    fun lam _ ↦ exists_isMinOn_efficientKerODeePC benchmarkStates Y P1 P1 P1 0 0 rY 0
      (isCompact_closedBall 0 20) (isCompact_closedBall 0 20)
      (benchmarkStates 0) hk_cont lam ⟨(u₀, y₀, 0), hfeas₀_eff⟩,
    ⟨trackingCost P1 P1 P1 0 0 rY 0 y₀ u₀,
      trackingCost_nonneg hP1_pd hP1_pd hP1_pd 0 0 rY 0 y₀ u₀,
      fun _ hlam _ _ _ _ hmin_u ↦
        efficientKerODeePC_min_regCost_le hP1_pd hP1_pd hP1_pd hfeas₀_eff hlam hmin_u⟩,
    fun sol hfeas_sol hmin_sol ↦ ?_⟩
  have hslack := efficientKerODeePC_tendsto_slack_zero hP1_pd hP1_pd hP1_pd
    hfeas₀_eff sol hfeas_sol hmin_sol
  have hunreg := efficientKerODeePC_tendsto_unreg_min hKprod_unit hP1_pd hP1_pd hP1_pd
    (isCompact_closedBall 0 20) (isCompact_closedBall 0 20) hk_cont ⟨(u₀, y₀, g₀), hfeas₃⟩
    sol hfeas_sol hmin_sol
  exact ⟨hslack.1, hslack.2.1, hslack.2.2, hunreg.2.1⟩

end VanDerPolWitness

end Papers.arxiv_2501_17500
