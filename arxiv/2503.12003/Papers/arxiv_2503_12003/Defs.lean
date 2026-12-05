module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Usevitch, Jackson Sahleen, "Safety
   for Time-Varying Parameterized Sets Using Control Barrier Function Methods",
   arXiv:2503.12003, https://arxiv.org/abs/2503.12003v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.NonlinearProgramming.ConvexSlater
public import PaperLib.Optimization.SelfConcordant.Defs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Section II Definitions and Problem Formulation for Time-Varying Parameterized Set CBFs

This module formalizes the core Section II definitions, standing assumptions, and problem
formulation from James Usevitch and Jackson Sahleen, *"Safety for Time-Varying Parameterized Sets
Using Control Barrier Function Methods"* (`arXiv:2503.12003v1`):

1. **Log-Sum-Exp variants and derivatives (`root.tex:129-156`, `578-587`)**:
   - `lse`, `lsePlus`, `lseEpsPlus`, `maxZeroVec`, `lseExpVec`, `lseDenom`, `lseEpsPlusGrad`,
     `lseCovarianceBlock`, and `lseEpsPlusHessian`.
2. **Parameterized convex sublevel sets and $LSE_\epsilon^+$ overapproximations
   (`root.tex:159-236`)**:
   - Definition 1: `paramSublevelSet`, literal threshold set
     `lseOverapproxSetLit` ($\log(q)/\epsilon$), and repaired threshold set `lseOverapproxSet`
     ($\log(q+1)/\epsilon$).
   - Problem Formulation: `unsafeSet`, Assumption 1
     (`UnsafeUnionAssumption`), control-affine parameter dynamics
     `controlAffineParamField`, Definition 2
     (`SatisfiesStandardConditions`), Assumption 2
     (`ApplicableSetsAssumption`), Assumption 3
     (`HasFullColumnRank`, `HasFullRowRank`, `spatialJacobianMatrix`,
     `FullColumnRankAssumption`), and Problem 1
     (`SolvesSafetyProblem`).
-/

public section

namespace Papers.arxiv_2503_12003

open ContDiff Filter Matrix Metric Set Topology

/-! ## 1. Log-Sum-Exp Variants, Gradients, and Hessians (`root.tex:129-156`) -/

/-- The log-sum-exp function $LSE(\bm x) = \log(\sum_{i=1}^q e^{x_i})$ on `Fin q → ℝ`
(`root.tex:129`). -/
noncomputable def lse {q : ℕ} (x : Fin q → ℝ) : ℝ :=
  Real.log (∑ i : Fin q, Real.exp (x i))

theorem lse_def {q : ℕ} (x : Fin q → ℝ) :
    lse x = Real.log (∑ i : Fin q, Real.exp (x i)) := by rfl

@[simp]
theorem lse_apply {q : ℕ} (x : Fin q → ℝ) :
    lse x = Real.log (∑ i : Fin q, Real.exp (x i)) := by rfl

/-- The strictly convex log-sum-exp variant $LSE^+(\bm x) = LSE(0, x_1, \dots, x_q) =
\log(1 + \sum_{i=1}^q e^{x_i})$ (`root.tex:130`). -/
noncomputable def lsePlus {q : ℕ} (x : Fin q → ℝ) : ℝ :=
  Real.log (1 + ∑ i : Fin q, Real.exp (x i))

theorem lsePlus_def {q : ℕ} (x : Fin q → ℝ) :
    lsePlus x = Real.log (1 + ∑ i : Fin q, Real.exp (x i)) := by rfl

@[simp]
theorem lsePlus_apply {q : ℕ} (x : Fin q → ℝ) :
    lsePlus x = Real.log (1 + ∑ i : Fin q, Real.exp (x i)) := by rfl

/-- $LSE^+(\bm x)$ equals $LSE(0, x_1, \dots, x_q)$ via `Fin.cons 0 x` (`root.tex:130`). -/
theorem lsePlus_eq_lse_cons {q : ℕ} (x : Fin q → ℝ) :
    lsePlus x = lse (Fin.cons 0 x) := by
  simp [Fin.sum_univ_succ]

/-- The scaled strictly convex log-sum-exp variant
$LSE_\epsilon^+(\bm x) = \frac{1}{\epsilon} LSE^+(\epsilon \bm x) =
\frac{1}{\epsilon} \log(1 + \sum_{i=1}^q e^{\epsilon x_i})$ (`root.tex:134-135`). -/
noncomputable def lseEpsPlus {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) : ℝ :=
  ε⁻¹ * lsePlus (fun i ↦ ε * x i)

theorem lseEpsPlus_def {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) :
    lseEpsPlus ε x = ε⁻¹ * lsePlus (fun i ↦ ε * x i) := by rfl

@[simp]
theorem lseEpsPlus_apply {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) :
    lseEpsPlus ε x = ε⁻¹ * Real.log (1 + ∑ i : Fin q, Real.exp (ε * x i)) := by rfl

/-- The componentwise maximum with zero $\max(0, \bm x) = \max(0, x_1, \dots, x_q)$
(`root.tex:144`). -/
noncomputable def maxZeroVec {q : ℕ} (x : Fin q → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (Fin.cons (0 : ℝ) x)

theorem maxZeroVec_def {q : ℕ} (x : Fin q → ℝ) :
    maxZeroVec x = Finset.univ.sup' Finset.univ_nonempty (Fin.cons (0 : ℝ) x) := by rfl

/-- Zero is bounded above by $\max(0, \bm x)$. -/
theorem zero_le_maxZeroVec {q : ℕ} (x : Fin q → ℝ) : 0 ≤ maxZeroVec x := by
  rw [maxZeroVec_def]
  exact Finset.le_sup' (f := Fin.cons (0 : ℝ) x) (Finset.mem_univ (0 : Fin (q + 1)))

/-- Every component $x_i$ is bounded above by $\max(0, \bm x)$. -/
theorem le_maxZeroVec {q : ℕ} (x : Fin q → ℝ) (i : Fin q) : x i ≤ maxZeroVec x := by
  rw [maxZeroVec_def]
  simpa only [Fin.cons_succ] using
    Finset.le_sup' (f := Fin.cons (0 : ℝ) x) (Finset.mem_univ i.succ)

/-- Least upper bound property for `maxZeroVec`. -/
theorem maxZeroVec_le_iff {q : ℕ} (x : Fin q → ℝ) (c : ℝ) :
    maxZeroVec x ≤ c ↔ 0 ≤ c ∧ ∀ i : Fin q, x i ≤ c := by
  rw [maxZeroVec_def, Finset.sup'_le_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0 (Finset.mem_univ 0),
      fun i ↦ by simpa using h i.succ (Finset.mem_univ i.succ)⟩
  · rintro ⟨h0, hx⟩ j _
    exact Fin.cases h0 hx j

@[simp]
theorem maxZeroVec_zero (q : ℕ) : maxZeroVec (0 : Fin q → ℝ) = 0 := by
  apply le_antisymm
  · rw [maxZeroVec_le_iff]
    exact ⟨le_rfl, fun _ ↦ le_rfl⟩
  · exact zero_le_maxZeroVec 0

/-- The auxiliary exponential vector
$\tilde{\bm z} = [e^{\epsilon x_1}, \dots, e^{\epsilon x_q}]^\intercal$
from the proof of Lemma 2 (`root.tex:579`). -/
noncomputable def lseExpVec {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) : Fin q → ℝ :=
  fun i ↦ Real.exp (ε * x i)

@[simp]
theorem lseExpVec_apply {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) (i : Fin q) :
    lseExpVec ε x i = Real.exp (ε * x i) := by rfl

/-- The denominator $1 + \bm 1^\intercal \tilde{\bm z} = 1 + \sum_{i=1}^q e^{\epsilon x_i}$
from the proof of Lemma 2 (`root.tex:580`). -/
noncomputable def lseDenom {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) : ℝ :=
  1 + ∑ i : Fin q, lseExpVec ε x i

@[simp]
theorem lseDenom_apply {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) :
    lseDenom ε x = 1 + ∑ i : Fin q, Real.exp (ε * x i) := by rfl

theorem lseDenom_pos {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) : 0 < lseDenom ε x := by
  rw [lseDenom_apply]
  have hsum : 0 ≤ ∑ i : Fin q, Real.exp (ε * x i) :=
    Finset.sum_nonneg fun i _ ↦ Real.exp_nonneg (ε * x i)
  linarith

/-- The gradient vector $\frac{\partial}{\partial \bm x} LSE_\epsilon^+(\bm x) =
\frac{1}{1 + \bm 1^\intercal \tilde{\bm z}} \tilde{\bm z}$ (`root.tex:580`). -/
noncomputable def lseEpsPlusGrad {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) : Fin q → ℝ :=
  fun i ↦ lseExpVec ε x i / lseDenom ε x

@[simp]
theorem lseEpsPlusGrad_apply {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) (i : Fin q) :
    lseEpsPlusGrad ε x i = Real.exp (ε * x i) / lseDenom ε x := by rfl

/-- The PSD matrix block $(\bm 1^\intercal \tilde{\bm z})\,\mathrm{diag}(\tilde{\bm z}) -
\tilde{\bm z}\tilde{\bm z}^\intercal$ appearing in the Hessian of $LSE_\epsilon^+$
(`root.tex:584-586`). -/
noncomputable def lseCovarianceBlock {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  (∑ k : Fin q, lseExpVec ε x k) • Matrix.diagonal (lseExpVec ε x) -
    Matrix.vecMulVec (lseExpVec ε x) (lseExpVec ε x)

theorem lseCovarianceBlock_def {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) :
    lseCovarianceBlock ε x =
      (∑ k : Fin q, lseExpVec ε x k) • Matrix.diagonal (lseExpVec ε x) -
        Matrix.vecMulVec (lseExpVec ε x) (lseExpVec ε x) := by rfl

/-- The Hessian matrix $\frac{\partial^2}{\partial \bm x^2} LSE_\epsilon^+(\bm x) =
\frac{\epsilon}{(1 + \bm 1^\intercal \tilde{\bm z})^2} (\mathrm{diag}(\tilde{\bm z}) +
(\bm 1^\intercal \tilde{\bm z})\,\mathrm{diag}(\tilde{\bm z}) -
\tilde{\bm z}\tilde{\bm z}^\intercal)$ from the proof of Lemma 2 (`root.tex:583-585`). -/
noncomputable def lseEpsPlusHessian {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  (ε / (lseDenom ε x) ^ 2) •
    (Matrix.diagonal (lseExpVec ε x) + lseCovarianceBlock ε x)

theorem lseEpsPlusHessian_def {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) :
    lseEpsPlusHessian ε x =
      (ε / (lseDenom ε x) ^ 2) •
        (Matrix.diagonal (lseExpVec ε x) + lseCovarianceBlock ε x) := by rfl

/-! ## 2. Parameterized Sets, Overapproximations, and Problem Formulation (`root.tex:159-237`) -/

/-- Parameterized sublevel set $S(\bm \lambda) = \{\bm x \in \mathbb{R}^N : F^j(\bm x, \bm \lambda)
\le 0\ \forall j = 1, \dots, q\}$ from Definition 1 (`\label{def:eps_plus}`, `root.tex:161`). -/
def paramSublevelSet {N M q : ℕ}
    (F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (lam : EuclideanSpace ℝ (Fin M)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ j : Fin q, F j x lam ≤ 0}

theorem paramSublevelSet_def {N M q : ℕ}
    (F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (lam : EuclideanSpace ℝ (Fin M)) :
    paramSublevelSet F lam = {x | ∀ j : Fin q, F j x lam ≤ 0} := by rfl

@[simp]
theorem mem_paramSublevelSet_iff {N M q : ℕ}
    {F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {lam : EuclideanSpace ℝ (Fin M)} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ paramSublevelSet F lam ↔ ∀ j : Fin q, F j x lam ≤ 0 := by rfl

/-- The literal $LSE_\epsilon^+$ set map from Definition 1 (`\label{def:eps_plus}`, `root.tex:163`)
with threshold $\frac{\log(q)}{\epsilon}$. -/
def lseOverapproxSetLit {N M q : ℕ}
    (F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (ε : ℝ) (lam : EuclideanSpace ℝ (Fin M)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | lseEpsPlus ε (fun j ↦ F j x lam) ≤ Real.log (q : ℝ) / ε}

theorem lseOverapproxSetLit_def {N M q : ℕ}
    (F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (ε : ℝ) (lam : EuclideanSpace ℝ (Fin M)) :
    lseOverapproxSetLit F ε lam =
      {x | lseEpsPlus ε (fun j ↦ F j x lam) ≤ Real.log (q : ℝ) / ε} := by rfl

@[simp]
theorem mem_lseOverapproxSetLit_iff {N M q : ℕ}
    {F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {ε : ℝ} {lam : EuclideanSpace ℝ (Fin M)} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ lseOverapproxSetLit F ε lam ↔
      lseEpsPlus ε (fun j ↦ F j x lam) ≤ Real.log (q : ℝ) / ε := by rfl

/-- The repaired $LSE_\epsilon^+$ overapproximation set map $S_\epsilon^+(\bm \lambda) =
\{\bm x : LSE_\epsilon^+(F^1(\bm x, \bm \lambda), \dots, F^q(\bm x, \bm \lambda)) \le
\frac{\log(q + 1)}{\epsilon}\}$ matching the $(q + 1)$-component vector
$\bm x^+ = (0, x_1, \dots, x_q)$ in Lemma 1 (`\label{def:eps_plus}`, `root.tex:163`, `574`). -/
def lseOverapproxSet {N M q : ℕ}
    (F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (ε : ℝ) (lam : EuclideanSpace ℝ (Fin M)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | lseEpsPlus ε (fun j ↦ F j x lam) ≤ Real.log ((q : ℝ) + 1) / ε}

theorem lseOverapproxSet_def {N M q : ℕ}
    (F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (ε : ℝ) (lam : EuclideanSpace ℝ (Fin M)) :
    lseOverapproxSet F ε lam =
      {x | lseEpsPlus ε (fun j ↦ F j x lam) ≤ Real.log ((q : ℝ) + 1) / ε} := by rfl

@[simp]
theorem mem_lseOverapproxSet_iff {N M q : ℕ}
    {F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {ε : ℝ} {lam : EuclideanSpace ℝ (Fin M)} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ lseOverapproxSet F ε lam ↔
      lseEpsPlus ε (fun j ↦ F j x lam) ≤ Real.log ((q : ℝ) + 1) / ε := by rfl

/-- The unsafe set $\overline{S}(\bm \lambda) = \mathbb{R}^N \setminus S(\bm \lambda)$
(`root.tex:175`). -/
def unsafeSet {N M : ℕ}
    (S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N)))
    (lam : EuclideanSpace ℝ (Fin M)) : Set (EuclideanSpace ℝ (Fin N)) :=
  (S lam)ᶜ

theorem unsafeSet_def {N M : ℕ}
    (S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N)))
    (lam : EuclideanSpace ℝ (Fin M)) :
    unsafeSet S lam = (S lam)ᶜ := by rfl

@[simp]
theorem mem_unsafeSet_iff {N M : ℕ}
    {S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N))}
    {lam : EuclideanSpace ℝ (Fin M)} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ unsafeSet S lam ↔ x ∉ S lam := by rfl

/-- Assumption 1 (`\label{assume:unsafe}`, `root.tex:179-182`): the unsafe set
$\overline{S}(\bm \lambda)$ is a subset of the finite union $\bigcup_{j=1}^J
\mathrm{cl}(\overline{S}_j(\bm \lambda_j))$. -/
def UnsafeUnionAssumption {N M J : ℕ} {Mj : Fin J → ℕ}
    (S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N)))
    (proj : ∀ j : Fin J, EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (Mj j)))
    (Sbar : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)) → Set (EuclideanSpace ℝ (Fin N))) :
    Prop :=
  ∀ lam : EuclideanSpace ℝ (Fin M),
    unsafeSet S lam ⊆ ⋃ j : Fin J, closure (Sbar j (proj j lam))

theorem unsafeUnionAssumption_def {N M J : ℕ} {Mj : Fin J → ℕ}
    (S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N)))
    (proj : ∀ j : Fin J, EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (Mj j)))
    (Sbar : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)) → Set (EuclideanSpace ℝ (Fin N))) :
    UnsafeUnionAssumption S proj Sbar =
      (∀ lam : EuclideanSpace ℝ (Fin M),
        unsafeSet S lam ⊆ ⋃ j : Fin J, closure (Sbar j (proj j lam))) := by rfl

@[simp]
theorem unsafeUnionAssumption_iff {N M J : ℕ} {Mj : Fin J → ℕ}
    {S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N))}
    {proj : ∀ j : Fin J, EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (Mj j))}
    {Sbar : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)) → Set (EuclideanSpace ℝ (Fin N))} :
    UnsafeUnionAssumption S proj Sbar ↔
      ∀ lam : EuclideanSpace ℝ (Fin M),
        unsafeSet S lam ⊆ ⋃ j : Fin J, closure (Sbar j (proj j lam)) := by rfl

/-- Control-affine parameter dynamics $\dot{\bm \lambda}_E = \bm f(\bm \lambda_E) +
\bm g(\bm \lambda_E)\bm u$ (`\label{eq:parameter_dynamics}`, `root.tex:188`). -/
def controlAffineParamField {ME PE : ℕ}
    (f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME))
    (g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ)
    (lamE : EuclideanSpace ℝ (Fin ME)) (u : EuclideanSpace ℝ (Fin PE)) :
    EuclideanSpace ℝ (Fin ME) :=
  f lamE + WithLp.toLp 2 (g lamE *ᵥ u.ofLp)

theorem controlAffineParamField_def {ME PE : ℕ}
    (f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME))
    (g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ)
    (lamE : EuclideanSpace ℝ (Fin ME)) (u : EuclideanSpace ℝ (Fin PE)) :
    controlAffineParamField f g lamE u = f lamE + WithLp.toLp 2 (g lamE *ᵥ u.ofLp) := by rfl

@[simp]
theorem controlAffineParamField_apply {ME PE : ℕ}
    (f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME))
    (g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ)
    (lamE : EuclideanSpace ℝ (Fin ME)) (u : EuclideanSpace ℝ (Fin PE)) (i : Fin ME) :
    (controlAffineParamField f g lamE u).ofLp i =
      (f lamE).ofLp i + (g lamE *ᵥ u.ofLp) i := by rfl

/-- Definition 2 (`\label{def:standard_conditions}`, `root.tex:194-202`): a set-valued map
$S : \mathbb{R}^{M'} \to 2^{\mathbb{R}^N}$ defined by $n_F \ge 1$ functions
$F^k(\bm x, \bm \lambda')$ satisfies the standard conditions if:
1) $S(\bm \lambda')$ is convex, compact, and has nonempty interior for all $\bm \lambda'$,
2) $S(\bm \lambda') = \{\bm x : F^k(\bm x, \bm \lambda') \le 0\ \forall k\}$ with each
   $F^k(\cdot, \bm \lambda')$ convex,
3) Each $F^k$ is $C^1$ in $(\bm x, \bm \lambda')$ and its spatial derivative
   $\frac{\partial F^k}{\partial \bm x}(\bm x, \bm \lambda')$ is $C^1$ in $(\bm x, \bm \lambda')$
   (hence $F^k(\cdot, \bm \lambda')$ is $C^2$ in $\bm x$ and $\frac{\partial F^k}{\partial \bm x}$
   is $C^1$ in $\bm \lambda'$, without assuming second derivatives in $\bm \lambda'$). -/
structure SatisfiesStandardConditions {N M' nF : ℕ}
    (S : EuclideanSpace ℝ (Fin M') → Set (EuclideanSpace ℝ (Fin N)))
    (F : Fin nF → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ) : Prop where
  /-- There is at least one defining constraint function ($n_F \ge 1$). -/
  nF_pos : 0 < nF
  /-- For every parameter $\bm \lambda'$, $S(\bm \lambda')$ is the sublevel set of $F$. -/
  set_eq : ∀ lam' : EuclideanSpace ℝ (Fin M'), S lam' = paramSublevelSet F lam'
  /-- For every parameter $\bm \lambda'$, $S(\bm \lambda')$ is convex. -/
  convex_set : ∀ lam' : EuclideanSpace ℝ (Fin M'), Convex ℝ (S lam')
  /-- For every parameter $\bm \lambda'$, $S(\bm \lambda')$ is compact. -/
  compact_set : ∀ lam' : EuclideanSpace ℝ (Fin M'), IsCompact (S lam')
  /-- For every parameter $\bm \lambda'$, $S(\bm \lambda')$ has nonempty interior. -/
  interior_nonempty : ∀ lam' : EuclideanSpace ℝ (Fin M'), (interior (S lam')).Nonempty
  /-- Each $F^k(\cdot, \bm \lambda')$ is convex on $\mathbb{R}^N$. -/
  convex_fun : ∀ (k : Fin nF) (lam' : EuclideanSpace ℝ (Fin M')),
    ConvexOn ℝ Set.univ (fun x ↦ F k x lam')
  /-- Each $F^k$ is $C^1$ in $(\bm x, \bm \lambda')$. -/
  contDiff_fun : ∀ k : Fin nF,
    ContDiff ℝ (1 : ℕ∞ω) (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M') ↦
      F k p.1 p.2)
  /-- Each spatial derivative $(\bm x, \bm \lambda') \mapsto \frac{\partial F^k}{\partial \bm x}
  (\bm x, \bm \lambda')$ is $C^1$ in $(\bm x, \bm \lambda')$. -/
  contDiff_fderiv_x : ∀ k : Fin nF,
    ContDiff ℝ (1 : ℕ∞ω) (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M') ↦
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin N) ↦ F k x p.2) p.1)

/-- Under Definition 2 (`SatisfiesStandardConditions`), each $F^k(\cdot, \bm \lambda')$ is $C^2$ in
$\bm x$ for every fixed parameter $\bm \lambda'$. -/
theorem SatisfiesStandardConditions.contDiff_x_two {N M' nF : ℕ}
    {S : EuclideanSpace ℝ (Fin M') → Set (EuclideanSpace ℝ (Fin N))}
    {F : Fin nF → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ}
    (hStd : SatisfiesStandardConditions S F) (k : Fin nF) (lam' : EuclideanSpace ℝ (Fin M')) :
    ContDiff ℝ (2 : ℕ∞ω) (fun x : EuclideanSpace ℝ (Fin N) ↦ F k x lam') := by
  have h1 : ContDiff ℝ (1 : ℕ∞ω) (fun x : EuclideanSpace ℝ (Fin N) ↦ F k x lam') :=
    (hStd.contDiff_fun k).comp (contDiff_id.prodMk contDiff_const)
  have hderiv : ContDiff ℝ (1 : ℕ∞ω)
      (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin N) ↦ F k x lam')) :=
    (hStd.contDiff_fderiv_x k).comp (contDiff_id.prodMk contDiff_const)
  have h2 : ContDiff ℝ (((1 : ℕ) + 1 : ℕ) : ℕ∞ω)
      (fun x : EuclideanSpace ℝ (Fin N) ↦ F k x lam') :=
    contDiff_succ_iff_fderiv.mpr ⟨h1.differentiable (by decide), by simp, hderiv⟩
  simpa using h2

/-- Assumption 2 (`\label{assume:applicable_sets}`, `root.tex:204-207`): the ego set $S_E$ and each
unsafe subset $\overline{S}_j$ ($j \in \{1, \dots, J\}$) satisfy the standard conditions of
Definition 2. -/
structure ApplicableSetsAssumption {N ME J nFE : ℕ} {Mj nFj : Fin J → ℕ}
    (SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N)))
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Sbar : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)) → Set (EuclideanSpace ℝ (Fin N)))
    (Fj : ∀ j : Fin J, Fin (nFj j) → EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin (Mj j)) → ℝ) : Prop where
  /-- The ego set $S_E$ satisfies the standard conditions with defining functions $F_E$. -/
  ego_standard : SatisfiesStandardConditions SE FE
  /-- Every unsafe component set $\overline{S}_j$ satisfies the standard conditions with $F_j$. -/
  unsafe_standard : ∀ j : Fin J, SatisfiesStandardConditions (Sbar j) (Fj j)

/-- A matrix $A \in \mathbb{R}^{m \times n}$ has full column rank if its linear action
$\bm v \mapsto A \bm v$ is injective (equivalently $\ker A = \{0\}$). -/
def HasFullColumnRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  Function.Injective A.mulVec

theorem hasFullColumnRank_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    HasFullColumnRank A = Function.Injective A.mulVec := by rfl

@[simp]
theorem hasFullColumnRank_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    HasFullColumnRank A ↔ ∀ v : Fin n → ℝ, A *ᵥ v = 0 → v = 0 := by
  rw [hasFullColumnRank_def]
  constructor
  · intro hinj v hv
    apply hinj
    rw [hv, Matrix.mulVec_zero]
  · intro hker v₁ v₂ hv
    have hsub : A *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    exact sub_eq_zero.mp (hker (v₁ - v₂) hsub)

/-- A matrix $B \in \mathbb{R}^{m \times n}$ has full row rank if its transpose $B^\intercal$ has
full column rank (`root.tex:403`). -/
def HasFullRowRank {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  HasFullColumnRank Bᵀ

theorem hasFullRowRank_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    HasFullRowRank B = HasFullColumnRank Bᵀ := by rfl

@[simp]
theorem hasFullRowRank_iff {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ} :
    HasFullRowRank B ↔ ∀ y : Fin m → ℝ, Bᵀ *ᵥ y = 0 → y = 0 :=
  hasFullColumnRank_iff

/-- Spatial Jacobian matrix $\frac{\partial \bm F(\bm x, \bm \lambda')}{\partial \bm x} \in
\mathbb{R}^{q \times N}$ of a parameterized vector of functions $F^1, \dots, F^q$
(`root.tex:216`). -/
noncomputable def spatialJacobianMatrix {N M' q : ℕ}
    (F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (lam' : EuclideanSpace ℝ (Fin M')) :
    Matrix (Fin q) (Fin N) ℝ :=
  Matrix.of fun k i ↦
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin N) ↦ F k z lam') x (EuclideanSpace.single i 1)

@[simp]
theorem spatialJacobianMatrix_apply {N M' q : ℕ}
    (F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (lam' : EuclideanSpace ℝ (Fin M'))
    (k : Fin q) (i : Fin N) :
    spatialJacobianMatrix F x lam' k i =
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin N) ↦ F k z lam') x (EuclideanSpace.single i 1) := by
  rfl

/-- Assumption 3 (`\label{assume:full_column_rank}`, `root.tex:214-217`): the gradient matrices
$\frac{\partial \bm F_E(\bm x, \bm \lambda_E)}{\partial \bm x}$ and
$\frac{\partial \bm F_j(\bm x, \bm \lambda_j)}{\partial \bm x}$ have full column rank for all
$\bm x \in \mathbb{R}^N$, $\bm \lambda_E \in \mathbb{R}^{M_E}$, and
$\bm \lambda_j \in \mathbb{R}^{M_j}$. -/
structure FullColumnRankAssumption {N ME J nFE : ℕ} {Mj nFj : Fin J → ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : ∀ j : Fin J, Fin (nFj j) → EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin (Mj j)) → ℝ) : Prop where
  /-- $\frac{\partial \bm F_E(\bm x, \bm \lambda_E)}{\partial \bm x}$ has full column rank. -/
  ego_fullColumnRank : ∀ (x : EuclideanSpace ℝ (Fin N)) (lamE : EuclideanSpace ℝ (Fin ME)),
    HasFullColumnRank (spatialJacobianMatrix FE x lamE)
  /-- $\frac{\partial \bm F_j(\bm x, \bm \lambda_j)}{\partial \bm x}$ has full column rank. -/
  unsafe_fullColumnRank : ∀ (j : Fin J) (x : EuclideanSpace ℝ (Fin N))
    (lamj : EuclideanSpace ℝ (Fin (Mj j))),
    HasFullColumnRank (spatialJacobianMatrix (Fj j) x lamj)

/-- Problem 1 (`\label{prob:computecontrolinputs}`, `root.tex:233-236`): forward-time safety of the
ego set $S_E(\bm \lambda_E(t)) \subseteq S(\bm \lambda(t))$ on $I \subseteq [t_0, \infty)$. -/
def SolvesSafetyProblem {N ME M : ℕ}
    (SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N)))
    (S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N)))
    (lamE : ℝ → EuclideanSpace ℝ (Fin ME))
    (lam : ℝ → EuclideanSpace ℝ (Fin M))
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, SE (lamE t) ⊆ S (lam t)

theorem solvesSafetyProblem_def {N ME M : ℕ}
    (SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N)))
    (S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N)))
    (lamE : ℝ → EuclideanSpace ℝ (Fin ME))
    (lam : ℝ → EuclideanSpace ℝ (Fin M))
    (I : Set ℝ) :
    SolvesSafetyProblem SE S lamE lam I = (∀ t ∈ I, SE (lamE t) ⊆ S (lam t)) := by rfl

/-- Ensuring $S_E(\bm \lambda_E(t)) \subseteq S(\bm \lambda(t))$ is equivalent to ensuring
$S_E(\bm \lambda_E(t)) \cap \overline{S}(\bm \lambda(t)) = \emptyset$ (`root.tex:427`). -/
theorem solvesSafetyProblem_iff_disjoint_unsafeSet {N ME M : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N))}
    {lamE : ℝ → EuclideanSpace ℝ (Fin ME)}
    {lam : ℝ → EuclideanSpace ℝ (Fin M)}
    {I : Set ℝ} :
    SolvesSafetyProblem SE S lamE lam I ↔
      ∀ t ∈ I, Disjoint (SE (lamE t)) (unsafeSet S (lam t)) := by
  simp only [solvesSafetyProblem_def, unsafeSet_def, Set.disjoint_compl_right_iff_subset]

end Papers.arxiv_2503_12003
