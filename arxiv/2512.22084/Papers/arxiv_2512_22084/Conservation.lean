module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   John M. Mango and Ronald Katende, "A Frobenius-Optimal Projection for Enforcing Linear
   Conservation in Learned Dynamical Models", arXiv:2512.22084 (v1),
   https://arxiv.org/abs/2512.22084. Original paper copyright (c) 2025 John M. Mango and Ronald
   Katende, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linear Conservation Laws and Frobenius Geometry

This module formalizes the linear dynamical system trajectories, single and multiple linear
conservation laws, discrete-time linear trajectories and conservation constraints, feasible
conservation subspaces, and real Frobenius trace/norm identities from Section 1 (`Notation` and
problem formulation), the columnwise norm decomposition in Section 2, and the discrete-time
conservation remark of Mango and Katende (`arXiv:2512.22084v1`):

1. **Continuous-time LTI trajectories**: differential trajectories
   `Papers.«arxiv-2512.22084».IsLinearTrajectory` solving $\dot{x}(t) = A x(t)$, linearity under
   addition and scalar multiplication, the matrix-exponential flow
   `Papers.«arxiv-2512.22084».linearTrajectory` ($t \mapsto e^{t A} x_0$), and global existence and
   uniqueness on $\mathbb{R}$ (`Papers.«arxiv-2512.22084».isLinearTrajectory_linearTrajectory`,
   `Papers.«arxiv-2512.22084».eq_linearTrajectory_of_isLinearTrajectory`, and
   `Papers.«arxiv-2512.22084».existsUnique_isLinearTrajectory`).
2. **Single linear conservation laws**: trajectory invariance
   `Papers.«arxiv-2512.22084».ConservesVector` ($c^\top x(t) = c^\top x(0)$ for all trajectories of
   $\dot{x} = A x$, equivalently $c^\top x(t) \equiv \mathrm{const}$ via
   `Papers.«arxiv-2512.22084».conservesVector_iff_exists_const`) and its exact algebraic
   equivalences $c^\top A = 0^\top$
   (`Papers.«arxiv-2512.22084».conservesVector_iff_vecMul_eq_zero`) and $A^\top c = 0$
   (`Papers.«arxiv-2512.22084».conservesVector_iff_transpose_mulVec_eq_zero`).
3. **Multiple linear conservation laws**: matrix-encoded invariance
   `Papers.«arxiv-2512.22084».ConservesMatrix` ($C^\top x(t) = C^\top x(0)$ for all trajectories),
   columnwise decomposition `Papers.«arxiv-2512.22084».conservesMatrix_iff_forall_col`, exact
   algebraic equivalence $C^\top A = 0$
   (`Papers.«arxiv-2512.22084».conservesMatrix_iff_transpose_mul_eq_zero`), single-column
   specialization `Papers.«arxiv-2512.22084».conservesMatrix_replicateCol_iff_conservesVector`, and
   columnwise characterization `Papers.«arxiv-2512.22084».transpose_mul_eq_zero_iff_forall_col`.
4. **Discrete-time linear trajectories and conservation**: discrete-time state evolution
   `Papers.«arxiv-2512.22084».discreteTrajectory` ($k \mapsto M^k x_0$), step recursion and
   uniqueness `Papers.«arxiv-2512.22084».eq_discreteTrajectory_of_step`, discrete conservation
   `Papers.«arxiv-2512.22084».ConservesDiscreteMatrix`, and exact algebraic characterizations
   $C^\top M = C^\top$
   (`Papers.«arxiv-2512.22084».conservesDiscreteMatrix_iff_transpose_mul_eq`) and
   $C^\top (M - I) = 0$
   (`Papers.«arxiv-2512.22084».conservesDiscreteMatrix_iff_transpose_mul_sub_one_eq_zero`).
5. **Feasible conservation subspaces and Frobenius trace/norm identities**: the feasible
   $\mathbb{R}$-submodules `Papers.«arxiv-2512.22084».conservationSubmodule`
   ($\mathcal{S}_C = \{M \mid C^\top M = 0\}$) and
   `Papers.«arxiv-2512.22084».singleConservationSubmodule` ($\{M \mid c^\top M = 0^\top\}$), zero
   membership (`Papers.«arxiv-2512.22084».zero_mem_conservationSubmodule`,
   `Papers.«arxiv-2512.22084».zero_mem_singleConservationSubmodule`), single-column submodule
   agreement
   `Papers.«arxiv-2512.22084».conservationSubmodule_replicateCol_eq_singleConservationSubmodule`,
   and the real Frobenius inner-product, trace, and columnwise norm formulas
   `Papers.«arxiv-2512.22084».frobenius_real_inner_eq_trace_transpose_mul`,
   `Papers.«arxiv-2512.22084».frobenius_real_inner_eq_trace_transpose_mul_left`,
   `Papers.«arxiv-2512.22084».frobenius_real_norm_eq_sqrt_inner`,
   `Papers.«arxiv-2512.22084».frobenius_real_norm_eq_sqrt_trace`, and
   `Papers.«arxiv-2512.22084».frobenius_norm_sq_eq_sum_col_norm_sq`.

## Main declarations

- `Papers.«arxiv-2512.22084».IsLinearTrajectory`,
  `Papers.«arxiv-2512.22084».isLinearTrajectory_def`,
  `Papers.«arxiv-2512.22084».isLinearTrajectory_iff`,
  `Papers.«arxiv-2512.22084».isLinearTrajectory_zero_state`,
  `Papers.«arxiv-2512.22084».IsLinearTrajectory.add`,
  `Papers.«arxiv-2512.22084».IsLinearTrajectory.smul`,
  `Papers.«arxiv-2512.22084».linearTrajectory`,
  `Papers.«arxiv-2512.22084».linearTrajectory_def`,
  `Papers.«arxiv-2512.22084».linearTrajectory_zero_time`,
  `Papers.«arxiv-2512.22084».linearTrajectory_zero_state`,
  `Papers.«arxiv-2512.22084».linearTrajectory_zero_matrix`,
  `Papers.«arxiv-2512.22084».isLinearTrajectory_linearTrajectory`,
  `Papers.«arxiv-2512.22084».eq_linearTrajectory_of_isLinearTrajectory`,
  `Papers.«arxiv-2512.22084».existsUnique_isLinearTrajectory`.
- `Papers.«arxiv-2512.22084».ConservesVector`,
  `Papers.«arxiv-2512.22084».conservesVector_def`,
  `Papers.«arxiv-2512.22084».conservesVector_iff_exists_const`,
  `Papers.«arxiv-2512.22084».conservesVector_iff_vecMul_eq_zero`,
  `Papers.«arxiv-2512.22084».conservesVector_iff_transpose_mulVec_eq_zero`.
- `Papers.«arxiv-2512.22084».ConservesMatrix`,
  `Papers.«arxiv-2512.22084».conservesMatrix_def`,
  `Papers.«arxiv-2512.22084».conservesMatrix_iff_forall_col`,
  `Papers.«arxiv-2512.22084».conservesMatrix_iff_transpose_mul_eq_zero`,
  `Papers.«arxiv-2512.22084».conservesMatrix_replicateCol_iff_conservesVector`,
  `Papers.«arxiv-2512.22084».transpose_mul_eq_zero_iff_forall_col`.
- `Papers.«arxiv-2512.22084».discreteTrajectory`,
  `Papers.«arxiv-2512.22084».discreteTrajectory_def`,
  `Papers.«arxiv-2512.22084».discreteTrajectory_zero`,
  `Papers.«arxiv-2512.22084».discreteTrajectory_succ`,
  `Papers.«arxiv-2512.22084».eq_discreteTrajectory_of_step`,
  `Papers.«arxiv-2512.22084».ConservesDiscreteMatrix`,
  `Papers.«arxiv-2512.22084».conservesDiscreteMatrix_def`,
  `Papers.«arxiv-2512.22084».conservesDiscreteMatrix_iff_transpose_mul_eq`,
  `Papers.«arxiv-2512.22084».conservesDiscreteMatrix_iff_transpose_mul_sub_one_eq_zero`.
- `Papers.«arxiv-2512.22084».conservationSubmodule`,
  `Papers.«arxiv-2512.22084».zero_mem_conservationSubmodule`,
  `Papers.«arxiv-2512.22084».mem_conservationSubmodule_iff`,
  `Papers.«arxiv-2512.22084».conservesMatrix_iff_mem_conservationSubmodule`,
  `Papers.«arxiv-2512.22084».singleConservationSubmodule`,
  `Papers.«arxiv-2512.22084».zero_mem_singleConservationSubmodule`,
  `Papers.«arxiv-2512.22084».mem_singleConservationSubmodule_iff`,
  `Papers.«arxiv-2512.22084».conservesVector_iff_mem_singleConservationSubmodule`,
  `Papers.«arxiv-2512.22084».conservationSubmodule_replicateCol_eq_singleConservationSubmodule`.
- `Papers.«arxiv-2512.22084».frobenius_real_inner_eq_trace_transpose_mul`,
  `Papers.«arxiv-2512.22084».frobenius_real_inner_eq_trace_transpose_mul_left`,
  `Papers.«arxiv-2512.22084».frobenius_real_norm_eq_sqrt_inner`,
  `Papers.«arxiv-2512.22084».frobenius_real_norm_eq_sqrt_trace`,
  `Papers.«arxiv-2512.22084».frobenius_norm_sq_eq_sum_col_norm_sq`.

## Source correspondence

Mango and Katende, `arXiv:2512.22084v1`:
- `\label{sec:problem}`, `\label{eq:linsys}`: `Papers.«arxiv-2512.22084».IsLinearTrajectory`,
  `Papers.«arxiv-2512.22084».IsLinearTrajectory.add`,
  `Papers.«arxiv-2512.22084».IsLinearTrajectory.smul`,
  `Papers.«arxiv-2512.22084».linearTrajectory`,
  `Papers.«arxiv-2512.22084».isLinearTrajectory_linearTrajectory`,
  `Papers.«arxiv-2512.22084».eq_linearTrajectory_of_isLinearTrajectory`,
  `Papers.«arxiv-2512.22084».existsUnique_isLinearTrajectory`.
- `\label{eq:single-invariant}`, `\label{eq:single-constraint}`:
  `Papers.«arxiv-2512.22084».ConservesVector`,
  `Papers.«arxiv-2512.22084».conservesVector_iff_exists_const`,
  `Papers.«arxiv-2512.22084».conservesVector_iff_vecMul_eq_zero`,
  `Papers.«arxiv-2512.22084».conservesVector_iff_transpose_mulVec_eq_zero`.
- `\label{eq:multi-constraint}`: `Papers.«arxiv-2512.22084».ConservesMatrix`,
  `Papers.«arxiv-2512.22084».conservesMatrix_iff_forall_col`,
  `Papers.«arxiv-2512.22084».conservesMatrix_iff_transpose_mul_eq_zero`,
  `Papers.«arxiv-2512.22084».conservesMatrix_replicateCol_iff_conservesVector`.
- `\label{eq:SC}`: `Papers.«arxiv-2512.22084».conservationSubmodule`,
  `Papers.«arxiv-2512.22084».zero_mem_conservationSubmodule`,
  `Papers.«arxiv-2512.22084».mem_conservationSubmodule_iff`,
  `Papers.«arxiv-2512.22084».conservesMatrix_iff_mem_conservationSubmodule`,
  `Papers.«arxiv-2512.22084».singleConservationSubmodule`,
  `Papers.«arxiv-2512.22084».zero_mem_singleConservationSubmodule`,
  `Papers.«arxiv-2512.22084».mem_singleConservationSubmodule_iff`,
  `Papers.«arxiv-2512.22084».conservesVector_iff_mem_singleConservationSubmodule`,
  `Papers.«arxiv-2512.22084».conservationSubmodule_replicateCol_eq_singleConservationSubmodule`.
- `Notation` (Section 1) and Section 2 columnwise Frobenius norm:
  `Papers.«arxiv-2512.22084».transpose_mul_eq_zero_iff_forall_col`,
  `Papers.«arxiv-2512.22084».frobenius_real_inner_eq_trace_transpose_mul`,
  `Papers.«arxiv-2512.22084».frobenius_real_inner_eq_trace_transpose_mul_left`,
  `Papers.«arxiv-2512.22084».frobenius_real_norm_eq_sqrt_inner`,
  `Papers.«arxiv-2512.22084».frobenius_real_norm_eq_sqrt_trace`,
  `Papers.«arxiv-2512.22084».frobenius_norm_sq_eq_sum_col_norm_sq`.
- `\label{sec:multi}` (discrete-time conservation remark):
  `Papers.«arxiv-2512.22084».discreteTrajectory`,
  `Papers.«arxiv-2512.22084».eq_discreteTrajectory_of_step`,
  `Papers.«arxiv-2512.22084».ConservesDiscreteMatrix`,
  `Papers.«arxiv-2512.22084».conservesDiscreteMatrix_iff_transpose_mul_eq`,
  `Papers.«arxiv-2512.22084».conservesDiscreteMatrix_iff_transpose_mul_sub_one_eq_zero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_22084

open Matrix

/-! ### Continuous-time LTI trajectories -/

section IsLinearTrajectory
variable {ι : Type*} [Fintype ι]

/-- Predicate asserting that $x : \mathbb{R} \to \iota \to \mathbb{R}$ is a differentiable global
trajectory of the homogeneous linear time-invariant ODE $\dot{x}(t) = A x(t)$ on $\mathbb{R}$. -/
def IsLinearTrajectory (A : Matrix ι ι ℝ) (x : ℝ → ι → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (A *ᵥ x t) t

/-- Defining formula for `Papers.«arxiv-2512.22084».IsLinearTrajectory`. -/
theorem isLinearTrajectory_def (A : Matrix ι ι ℝ) (x : ℝ → ι → ℝ) :
    IsLinearTrajectory A x ↔ ∀ t : ℝ, HasDerivAt x (A *ᵥ x t) t := Iff.rfl

@[simp, grind =]
theorem isLinearTrajectory_iff (A : Matrix ι ι ℝ) (x : ℝ → ι → ℝ) :
    IsLinearTrajectory A x ↔ ∀ t : ℝ, HasDerivAt x (A *ᵥ x t) t := Iff.rfl

/-- The identically zero state function is a trajectory of $\dot{x}(t) = A x(t)$. -/
theorem isLinearTrajectory_zero_state (A : Matrix ι ι ℝ) : IsLinearTrajectory A 0 := by
  intro t
  rw [Pi.zero_apply, mulVec_zero]
  exact hasDerivAt_const t (0 : ι → ℝ)

/-- Pointwise addition of two trajectories of $\dot{x}(t) = A x(t)$ is again a trajectory. -/
theorem IsLinearTrajectory.add {A : Matrix ι ι ℝ} {x y : ℝ → ι → ℝ}
    (hx : IsLinearTrajectory A x) (hy : IsLinearTrajectory A y) :
    IsLinearTrajectory A (x + y) := by
  intro t
  rw [Pi.add_apply, mulVec_add]
  exact (hx t).add (hy t)

/-- Pointwise scalar multiplication of a trajectory of $\dot{x}(t) = A x(t)$ by $r \in \mathbb{R}$
is again a trajectory. -/
theorem IsLinearTrajectory.smul {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ}
    (hx : IsLinearTrajectory A x) (r : ℝ) :
    IsLinearTrajectory A (r • x) := by
  intro t
  rw [Pi.smul_apply, mulVec_smul]
  exact (hx t).const_smul r

end IsLinearTrajectory

section LinearTrajectory
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix-exponential state trajectory $t \mapsto e^{t A} x_0$ of the homogeneous linear
time-invariant system $\dot{x}(t) = A x(t)$ with initial state $x_0$ at $t = 0$. -/
noncomputable def linearTrajectory (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (t : ℝ) : ι → ℝ :=
  NormedSpace.exp (t • A) *ᵥ x₀

/-- Defining formula for `Papers.«arxiv-2512.22084».linearTrajectory`. -/
theorem linearTrajectory_def (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    linearTrajectory A x₀ t = NormedSpace.exp (t • A) *ᵥ x₀ := rfl

@[simp, grind =]
theorem linearTrajectory_zero_time (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    linearTrajectory A x₀ 0 = x₀ := by
  simp [linearTrajectory]

@[simp, grind =]
theorem linearTrajectory_zero_state (A : Matrix ι ι ℝ) (t : ℝ) :
    linearTrajectory A 0 t = 0 := by
  simp [linearTrajectory]

@[simp, grind =]
theorem linearTrajectory_zero_matrix (x₀ : ι → ℝ) (t : ℝ) :
    linearTrajectory (0 : Matrix ι ι ℝ) x₀ t = x₀ := by
  simp [linearTrajectory]

/-- For every generator $A$ and initial state $x_0$, the matrix-exponential curve
`linearTrajectory A x₀` solves $\dot{x}(t) = A x(t)$ for all $t \in \mathbb{R}$. -/
theorem isLinearTrajectory_linearTrajectory (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    IsLinearTrajectory A (linearTrajectory A x₀) := by
  intro t
  change HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ x₀)
    (A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) t
  rw [mulVec_mulVec]
  exact hasDerivAt_exp_smul_mulVec A x₀ t

/-- Global uniqueness of continuous-time LTI trajectories: every global solution $x$ of
$\dot{x}(t) = A x(t)$ on $\mathbb{R}$ equals $e^{t A} x(0)$ at every time $t \in \mathbb{R}$. -/
theorem eq_linearTrajectory_of_isLinearTrajectory {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ}
    (hx : IsLinearTrajectory A x) (t : ℝ) :
    x t = linearTrajectory A (x 0) t := by
  have hx_cont : Continuous x :=
    continuous_iff_continuousAt.mpr fun s ↦ (hx s).continuousAt
  rcases le_total 0 t with ht | ht
  · have h := eq_exp_smul_mulVec_of_hasDerivAt_zero ht hx_cont.continuousOn
      (fun s _ ↦ hx s) t ⟨ht, le_rfl⟩
    simpa only [sub_zero, linearTrajectory] using h
  · let y : ℝ → ι → ℝ := fun s ↦ x (-s)
    have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    have hy_cont : Continuous y := hx_cont.comp continuous_neg
    have hy_deriv : ∀ s : ℝ, HasDerivAt y ((-A) *ᵥ y s) s := by
      intro s
      have hd := (hx (-s)).scomp s (hasDerivAt_id s).neg
      simpa only [y, neg_one_smul, neg_mulVec, Function.comp_def] using hd
    have h := eq_exp_smul_mulVec_of_hasDerivAt_zero hnt hy_cont.continuousOn
      (fun s _ ↦ hy_deriv s) (-t) ⟨hnt, le_rfl⟩
    simpa only [y, neg_neg, neg_zero, sub_zero, smul_neg, neg_smul, linearTrajectory] using h

end LinearTrajectory

/-- Global existence and uniqueness of continuous-time LTI trajectories: for every generator $A$
and initial state $x_0$, there is a unique trajectory $x$ solving $\dot{x}(t) = A x(t)$ on
$\mathbb{R}$ with $x(0) = x_0$. -/
theorem existsUnique_isLinearTrajectory {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    ∃! x : ℝ → ι → ℝ, IsLinearTrajectory A x ∧ x 0 = x₀ := by
  classical
  refine ⟨linearTrajectory A x₀,
    ⟨isLinearTrajectory_linearTrajectory A x₀, linearTrajectory_zero_time A x₀⟩, ?_⟩
  rintro x ⟨hx, hx0⟩
  ext t
  rw [eq_linearTrajectory_of_isLinearTrajectory hx t, hx0]

/-! ### Single linear conservation laws -/

section SingleConservation
variable {ι : Type*} [Fintype ι]

/-- Predicate asserting that the linear functional $x \mapsto c^\top x$ is conserved along every
trajectory of $\dot{x}(t) = A x(t)$, i.e., $c^\top x(t) = c^\top x(0)$ for all
$t \in \mathbb{R}$. -/
def ConservesVector (A : Matrix ι ι ℝ) (c : ι → ℝ) : Prop :=
  ∀ x : ℝ → ι → ℝ, IsLinearTrajectory A x → ∀ t : ℝ, c ⬝ᵥ x t = c ⬝ᵥ x 0

/-- Defining formula for `Papers.«arxiv-2512.22084».ConservesVector`. -/
theorem conservesVector_def (A : Matrix ι ι ℝ) (c : ι → ℝ) :
    ConservesVector A c ↔
      ∀ x : ℝ → ι → ℝ, IsLinearTrajectory A x → ∀ t : ℝ, c ⬝ᵥ x t = c ⬝ᵥ x 0 := Iff.rfl

/-- Constant-value formulation of a single linear conservation law: $c^\top x(t) = c^\top x(0)$
along all trajectories of $\dot{x}(t) = A x(t)$ if and only if $c^\top x(t)$ is constant in $t$
along every trajectory. -/
theorem conservesVector_iff_exists_const (A : Matrix ι ι ℝ) (c : ι → ℝ) :
    ConservesVector A c ↔
      ∀ x : ℝ → ι → ℝ, IsLinearTrajectory A x → ∃ k : ℝ, ∀ t : ℝ, c ⬝ᵥ x t = k := by
  constructor
  · exact fun hc x hx ↦ ⟨c ⬝ᵥ x 0, hc x hx⟩
  · rintro hc x hx t
    rcases hc x hx with ⟨k, hk⟩
    rw [hk t, hk 0]

private lemma hasDerivAt_dotProduct_of_isLinearTrajectory {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ}
    (c : ι → ℝ) (hx : IsLinearTrajectory A x) (t : ℝ) :
    HasDerivAt (fun s ↦ c ⬝ᵥ x s) ((c ᵥ* A) ⬝ᵥ x t) t := by
  let L : (ι → ℝ) →L[ℝ] ℝ := ∑ i : ι, c i • ContinuousLinearMap.proj (R := ℝ) i
  have hL : ∀ w : ι → ℝ, L w = c ⬝ᵥ w := fun w ↦ by
    simp [L, dotProduct]
  have hd : HasDerivAt (L ∘ x) (L (A *ᵥ x t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hx t)
  have hfun : L ∘ x = fun s ↦ c ⬝ᵥ x s := funext fun s ↦ hL (x s)
  rw [hfun, hL (A *ᵥ x t), dotProduct_mulVec] at hd
  exact hd

/-- Exact algebraic characterization of a single linear conservation law:
$c^\top x(t) = c^\top x(0)$ along all trajectories of $\dot{x}(t) = A x(t)$ if and only if
$c^\top A = 0^\top$. -/
theorem conservesVector_iff_vecMul_eq_zero (A : Matrix ι ι ℝ) (c : ι → ℝ) :
    ConservesVector A c ↔ c ᵥ* A = 0 := by
  constructor
  · intro hc
    classical
    ext j
    let x : ℝ → ι → ℝ := linearTrajectory A (Pi.single j 1)
    have hx : IsLinearTrajectory A x := isLinearTrajectory_linearTrajectory A (Pi.single j 1)
    have hconst : (fun s : ℝ ↦ c ⬝ᵥ x s) = fun _ : ℝ ↦ c ⬝ᵥ x 0 :=
      funext fun s ↦ hc x hx s
    have hd1 : HasDerivAt (fun s ↦ c ⬝ᵥ x s) ((c ᵥ* A) ⬝ᵥ x 0) 0 :=
      hasDerivAt_dotProduct_of_isLinearTrajectory c hx 0
    have hd0 : HasDerivAt (fun s ↦ c ⬝ᵥ x s) 0 0 := by
      rw [hconst]
      exact hasDerivAt_const 0 (c ⬝ᵥ x 0)
    have hzero : (c ᵥ* A) ⬝ᵥ x 0 = 0 := hd1.unique hd0
    simpa only [x, linearTrajectory_zero_time, dotProduct_single_one, Pi.zero_apply] using hzero
  · intro hc x hx t
    have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ c ⬝ᵥ x r) 0 s := by
      intro s
      simpa only [hc, zero_dotProduct] using hasDerivAt_dotProduct_of_isLinearTrajectory c hx s
    exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Transpose-form algebraic characterization of a single linear conservation law: $A$ conserves
$c$ if and only if $A^\top c = 0$. -/
theorem conservesVector_iff_transpose_mulVec_eq_zero (A : Matrix ι ι ℝ) (c : ι → ℝ) :
    ConservesVector A c ↔ Aᵀ *ᵥ c = 0 := by
  rw [conservesVector_iff_vecMul_eq_zero, mulVec_transpose]

end SingleConservation

/-! ### Multiple linear conservation laws -/

section MultiConservation
variable {ι κ : Type*} [Fintype ι]

/-- Predicate asserting that the vector of linear invariants $x \mapsto C^\top x$ is conserved along
every trajectory of $\dot{x}(t) = A x(t)$, i.e., $C^\top x(t) = C^\top x(0)$ for all
$t \in \mathbb{R}$. -/
def ConservesMatrix (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) : Prop :=
  ∀ x : ℝ → ι → ℝ, IsLinearTrajectory A x → ∀ t : ℝ, Cᵀ *ᵥ x t = Cᵀ *ᵥ x 0

/-- Defining formula for `Papers.«arxiv-2512.22084».ConservesMatrix`. -/
theorem conservesMatrix_def (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) :
    ConservesMatrix A C ↔
      ∀ x : ℝ → ι → ℝ, IsLinearTrajectory A x → ∀ t : ℝ, Cᵀ *ᵥ x t = Cᵀ *ᵥ x 0 := Iff.rfl

/-- Columnwise decomposition of multiple linear conservation laws: $A$ conserves the constraint
matrix $C$ if and only if $A$ conserves every column of $C$. -/
theorem conservesMatrix_iff_forall_col (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) :
    ConservesMatrix A C ↔ ∀ k : κ, ConservesVector A (C.col k) := by
  constructor
  · intro hC k x hx t
    exact congr_fun (hC x hx t) k
  · intro hcol x hx t
    ext k
    exact hcol k x hx t

/-- Exact algebraic characterization of multiple linear conservation laws:
$C^\top x(t) = C^\top x(0)$ along all trajectories of $\dot{x}(t) = A x(t)$ if and only if
$C^\top A = 0$. -/
theorem conservesMatrix_iff_transpose_mul_eq_zero (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) :
    ConservesMatrix A C ↔ Cᵀ * A = 0 := by
  rw [conservesMatrix_iff_forall_col]
  simp_rw [conservesVector_iff_vecMul_eq_zero]
  constructor
  · intro h
    ext k j
    exact congr_fun (h k) j
  · intro h k
    ext j
    exact congr_fun (congr_fun h k) j

/-- Single-column specialization of `Papers.«arxiv-2512.22084».ConservesMatrix`: for a unique
column index type $u$, conserving the single-column constraint matrix `Matrix.replicateCol u c` is
equivalent to conserving the vector $c$. -/
theorem conservesMatrix_replicateCol_iff_conservesVector (u : Type*) [Unique u]
    (A : Matrix ι ι ℝ) (c : ι → ℝ) :
    ConservesMatrix A (Matrix.replicateCol u c) ↔ ConservesVector A c := by
  rw [conservesMatrix_iff_forall_col]
  have hcol : ∀ k : u, (Matrix.replicateCol u c).col k = c := fun _ ↦ rfl
  simp_rw [hcol]
  exact ⟨fun h ↦ h default, fun h _ ↦ h⟩

/-- Columnwise characterization of the matrix constraint $C^\top A = 0$: $C^\top A = 0$ if and only
if $C^\top a_j = 0$ for every column $a_j$ of $A$. -/
theorem transpose_mul_eq_zero_iff_forall_col (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) :
    Cᵀ * A = 0 ↔ ∀ j : ι, Cᵀ *ᵥ A.col j = 0 := by
  constructor
  · intro h j
    ext k
    exact congr_fun (congr_fun h k) j
  · intro h
    ext k j
    exact congr_fun (h j) k

end MultiConservation

/-! ### Discrete-time linear trajectories and conservation -/

section DiscreteConservation
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Discrete-time linear state trajectory $k \mapsto M^k x_0$ of the autonomous recurrence
$x_{k + 1} = M x_k$ starting at $x_0$. -/
def discreteTrajectory (M : Matrix ι ι ℝ) (x₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  (M ^ k) *ᵥ x₀

/-- Defining formula for `Papers.«arxiv-2512.22084».discreteTrajectory`. -/
theorem discreteTrajectory_def (M : Matrix ι ι ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    discreteTrajectory M x₀ k = (M ^ k) *ᵥ x₀ := rfl

@[simp, grind =]
theorem discreteTrajectory_zero (M : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    discreteTrajectory M x₀ 0 = x₀ := by
  simp [discreteTrajectory]

@[simp, grind =]
theorem discreteTrajectory_succ (M : Matrix ι ι ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    discreteTrajectory M x₀ (k + 1) = M *ᵥ discreteTrajectory M x₀ k := by
  rw [discreteTrajectory, pow_succ', ← mulVec_mulVec, discreteTrajectory]

/-- Uniqueness of discrete-time linear trajectories: any sequence $x : \mathbb{N} \to \iota \to
\mathbb{R}$ satisfying $x_0 = x(0)$ and $x(k + 1) = M x(k)$ for all $k \in \mathbb{N}$ equals
`discreteTrajectory M x₀`. -/
theorem eq_discreteTrajectory_of_step {M : Matrix ι ι ℝ} {x : ℕ → ι → ℝ} {x₀ : ι → ℝ}
    (h0 : x 0 = x₀) (hstep : ∀ k : ℕ, x (k + 1) = M *ᵥ x k) (k : ℕ) :
    x k = discreteTrajectory M x₀ k := by
  induction k with
  | zero => rw [h0, discreteTrajectory_zero]
  | succ k ih => rw [hstep k, ih, discreteTrajectory_succ]

/-- Predicate asserting that the discrete-time linear operator $M$ conserves $C^\top x_k$ across
all initial states $x_0$ and all time steps $k \in \mathbb{N}$. -/
def ConservesDiscreteMatrix (M : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) : Prop :=
  ∀ x₀ : ι → ℝ, ∀ k : ℕ, Cᵀ *ᵥ discreteTrajectory M x₀ k = Cᵀ *ᵥ x₀

/-- Defining formula for `Papers.«arxiv-2512.22084».ConservesDiscreteMatrix`. -/
theorem conservesDiscreteMatrix_def (M : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) :
    ConservesDiscreteMatrix M C ↔
      ∀ x₀ : ι → ℝ, ∀ k : ℕ, Cᵀ *ᵥ discreteTrajectory M x₀ k = Cᵀ *ᵥ x₀ := Iff.rfl

/-- Exact algebraic characterization of discrete-time linear conservation: $C^\top M^k x_0 =
C^\top x_0$ for all $x_0$ and $k \in \mathbb{N}$ if and only if $C^\top M = C^\top$. -/
theorem conservesDiscreteMatrix_iff_transpose_mul_eq (M : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) :
    ConservesDiscreteMatrix M C ↔ Cᵀ * M = Cᵀ := by
  constructor
  · intro h
    ext r j
    have hj := congr_fun (h (Pi.single j 1) 1) r
    simp only [discreteTrajectory_succ, discreteTrajectory_zero, mulVec_single_one, col_apply] at hj
    exact hj
  · intro h x₀ k
    induction k with
    | zero => rw [discreteTrajectory_zero]
    | succ k ih => rw [discreteTrajectory_succ, mulVec_mulVec, h, ih]

/-- Generator-form characterization of discrete-time linear conservation: $M$ conserves $C$ in
discrete time if and only if $C^\top (M - I) = 0$. -/
theorem conservesDiscreteMatrix_iff_transpose_mul_sub_one_eq_zero
    (M : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) :
    ConservesDiscreteMatrix M C ↔ Cᵀ * (M - 1) = 0 := by
  rw [conservesDiscreteMatrix_iff_transpose_mul_eq, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero]

end DiscreteConservation

/-! ### Feasible conservation subspaces and Frobenius trace identities -/

section ConservationSubmodule
variable {ι κ : Type*} [Fintype ι]

/-- The feasible conservation $\mathbb{R}$-submodule
$\mathcal{S}_C = \{M \in \mathbb{R}^{\iota \times \iota} \mid C^\top M = 0\}$ of matrices
annihilated on the left by $C^\top$. -/
def conservationSubmodule (C : Matrix ι κ ℝ) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {M : Matrix ι ι ℝ | Cᵀ * M = 0}
  zero_mem' := Matrix.mul_zero Cᵀ
  add_mem' {M₁ M₂} h₁ h₂ := by
    change Cᵀ * (M₁ + M₂) = 0
    rw [Matrix.mul_add, h₁, h₂, add_zero]
  smul_mem' r {M} hM := by
    change Cᵀ * (r • M) = 0
    rw [Matrix.mul_smul, hM, smul_zero]

/-- The zero matrix belongs to the feasible conservation submodule `conservationSubmodule C`. -/
theorem zero_mem_conservationSubmodule (C : Matrix ι κ ℝ) :
    (0 : Matrix ι ι ℝ) ∈ conservationSubmodule C :=
  (conservationSubmodule C).zero_mem

@[simp, grind =]
theorem mem_conservationSubmodule_iff {C : Matrix ι κ ℝ} {M : Matrix ι ι ℝ} :
    M ∈ conservationSubmodule C ↔ Cᵀ * M = 0 := Iff.rfl

/-- A generator $A$ conserves the constraint matrix $C$ along continuous-time trajectories if and
only if $A$ belongs to `Papers.«arxiv-2512.22084».conservationSubmodule C`. -/
theorem conservesMatrix_iff_mem_conservationSubmodule (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) :
    ConservesMatrix A C ↔ A ∈ conservationSubmodule C :=
  conservesMatrix_iff_transpose_mul_eq_zero A C

/-- The single-invariant feasible $\mathbb{R}$-submodule
$\{M \in \mathbb{R}^{\iota \times \iota} \mid c^\top M = 0^\top\}$ of matrices annihilated on the
left by the conservation vector $c$. -/
def singleConservationSubmodule (c : ι → ℝ) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {M : Matrix ι ι ℝ | c ᵥ* M = 0}
  zero_mem' := vecMul_zero c
  add_mem' {M₁ M₂} h₁ h₂ := by
    change c ᵥ* (M₁ + M₂) = 0
    rw [vecMul_add, h₁, h₂, add_zero]
  smul_mem' r {M} hM := by
    change c ᵥ* (r • M) = 0
    ext j
    have hj : ∑ i : ι, c i * M i j = 0 := congr_fun hM j
    calc (c ᵥ* (r • M)) j
      _ = ∑ i : ι, r * (c i * M i j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change c i * (r * M i j) = r * (c i * M i j)
          ring
      _ = r * ∑ i : ι, c i * M i j := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hj, mul_zero]

/-- The zero matrix belongs to `singleConservationSubmodule c`. -/
theorem zero_mem_singleConservationSubmodule (c : ι → ℝ) :
    (0 : Matrix ι ι ℝ) ∈ singleConservationSubmodule c :=
  (singleConservationSubmodule c).zero_mem

@[simp, grind =]
theorem mem_singleConservationSubmodule_iff {c : ι → ℝ} {M : Matrix ι ι ℝ} :
    M ∈ singleConservationSubmodule c ↔ c ᵥ* M = 0 := Iff.rfl

/-- A generator $A$ conserves the vector $c$ along continuous-time trajectories if and only if $A$
belongs to `Papers.«arxiv-2512.22084».singleConservationSubmodule c`. -/
theorem conservesVector_iff_mem_singleConservationSubmodule (A : Matrix ι ι ℝ) (c : ι → ℝ) :
    ConservesVector A c ↔ A ∈ singleConservationSubmodule c :=
  conservesVector_iff_vecMul_eq_zero A c

/-- For a unique column index type $u$, the multi-constraint submodule associated with
`Matrix.replicateCol u c` coincides with
`Papers.«arxiv-2512.22084».singleConservationSubmodule c`. -/
theorem conservationSubmodule_replicateCol_eq_singleConservationSubmodule
    (u : Type*) [Unique u] (c : ι → ℝ) :
    conservationSubmodule (Matrix.replicateCol u c) = singleConservationSubmodule c := by
  ext M
  rw [mem_conservationSubmodule_iff, mem_singleConservationSubmodule_iff,
    ← conservesMatrix_iff_transpose_mul_eq_zero,
    conservesMatrix_replicateCol_iff_conservesVector,
    conservesVector_iff_vecMul_eq_zero]

end ConservationSubmodule

section FrobeniusTrace
open scoped Matrix.Norms.Frobenius InnerProductSpace
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Left-transpose trace representation of the real Frobenius inner product:
$\langle X, Y \rangle_{\mathbb{R}} = \mathrm{trace}(X^\top Y)$. -/
theorem frobenius_real_inner_eq_trace_transpose_mul_left (X Y : Matrix ι κ ℝ) :
    ⟪X, Y⟫_ℝ = (Xᵀ * Y).trace := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]

/-- Right-transpose trace representation of the real Frobenius inner product matching the paper's
$\langle X, Y \rangle_F = \mathrm{trace}(Y^\top X)$ convention:
$\langle X, Y \rangle_{\mathbb{R}} = \mathrm{trace}(Y^\top X)$. -/
theorem frobenius_real_inner_eq_trace_transpose_mul (X Y : Matrix ι κ ℝ) :
    ⟪X, Y⟫_ℝ = (Yᵀ * X).trace := by
  rw [← real_inner_comm, frobenius_real_inner_eq_trace_transpose_mul_left]

/-- Expression of the real Frobenius norm as the square root of the Frobenius inner product:
$\|X\|_F = \sqrt{\langle X, X \rangle_{\mathbb{R}}}$. -/
theorem frobenius_real_norm_eq_sqrt_inner (X : Matrix ι κ ℝ) :
    ‖X‖ = Real.sqrt ⟪X, X⟫_ℝ :=
  norm_eq_sqrt_real_inner X

/-- Expression of the real Frobenius norm as the square root of $\mathrm{trace}(X^\top X)$:
$\|X\|_F = \sqrt{\mathrm{trace}(X^\top X)}$. -/
theorem frobenius_real_norm_eq_sqrt_trace (X : Matrix ι κ ℝ) :
    ‖X‖ = Real.sqrt (Xᵀ * X).trace := by
  rw [frobenius_real_norm_eq_sqrt_inner, frobenius_real_inner_eq_trace_transpose_mul]

/-- Columnwise Euclidean decomposition of the squared real Frobenius norm:
$\|X\|_F^2 = \sum_{j} \|x_j\|_2^2$, where $x_j$ is the $j$-th column of $X$. -/
theorem frobenius_norm_sq_eq_sum_col_norm_sq (X : Matrix ι κ ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖X‖ ^ 2 = ∑ j : κ, ‖WithLp.toLp 2 (X.col j)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp [col_apply, sq]

end FrobeniusTrace

end Papers.arxiv_2512_22084
