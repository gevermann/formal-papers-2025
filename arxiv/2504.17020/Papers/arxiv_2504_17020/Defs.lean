module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasper Engelen, Guillermo A. Pérez, Shrisha
   Rao, "Analyzing Value Functions of States in Parametric Markov Chains", arXiv:2504.17020,
   https://arxiv.org/abs/2504.17020, DOI: https://doi.org/10.1007/978-3-031-75775-4_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Parametric Markov Chains and Value Functions

This module defines the core mathematical objects of Engelen, Pérez, and Rao,
*Analyzing Value Functions of States in Parametric Markov Chains* (`arXiv:2504.17020`, §§2–3):

* Polynomial metrics: maximal reduced coefficient component `maxCoeff`, binary+unary
  representation size `polyRepSize`, and the restricted constant alphabet `SignConst` (`{-1, 0, 1}`)
  for arithmetic circuits over `ℚ[x₁, …, xₘ]`, reusing `Cslib.Circuits.Circuit` and
  `Cslib.Circuits.arithSignature`.
* Parametric Markov chains (`ParametricMC m n`), graph-preserving valuations (`IsGraphPreserving`),
  simple pMCs (`IsSimple`), reachability linear systems (`reachMatrix`, `evalReachMatrix`),
  and unique reachability value functions (`valueFunction`), together with the discrete maximum
  principle (`valueFunction_mem_Icc`) and instantiation as a classical
  `Cslib.Probability.MarkovChain`.
* Monotonicity (`IsMonotoneInc`, `IsMonotoneDec`) and the never-worse relation
  (`NeverWorse`, `NWREquiv`), plus analytic differentiation of real-valued rational functions
  and the derivative characterization of monotonicity on simple pMCs
  (`isMonotoneInc_iff_partialDeriv_nonneg`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Matrix Cslib.Circuits

/-! ### Polynomial Metrics and Restricted-Constant Arithmetic Circuits -/

/-- Maximal numerator/denominator component among reduced coefficients in the support of a
multivariate rational polynomial `f` (`\coeff{f}`, `main.tex:173`), with `max ∅ = 0`. -/
@[expose] noncomputable def maxCoeff {m : ℕ} (f : MvPolynomial (Fin m) ℚ) : ℕ :=
  f.support.sup fun α => max (f.coeff α).num.natAbs (f.coeff α).den

theorem maxCoeff_eq_sup {m : ℕ} (f : MvPolynomial (Fin m) ℚ) :
    maxCoeff f = f.support.sup fun α => max (f.coeff α).num.natAbs (f.coeff α).den := rfl

/-- Representation size of a polynomial `f ∈ ℚ[x₁, …, xₘ]` (`\reps{f}`, `main.tex:248–251`):
sum-of-products size with unary exponents and binary numerator/denominator encoding.
The `+ 1` and `+ 2` offsets match the bitsize analysis in `main.tex:465–476` so that constant
and unit-coefficient polynomials have positive encoding length. -/
@[expose] noncomputable def polyRepSize {m : ℕ} (f : MvPolynomial (Fin m) ℚ) : ℕ :=
  (f.support.card * f.totalDegree + 1) * (Nat.log 2 (maxCoeff f) + 2)

theorem polyRepSize_eq_mul {m : ℕ} (f : MvPolynomial (Fin m) ℚ) :
    polyRepSize f = (f.support.card * f.totalDegree + 1) * (Nat.log 2 (maxCoeff f) + 2) := rfl

/-- Binary bit-length of a natural number `k` (`⌊log₂ k⌋ + 1`). -/
@[expose] def bitLen (k : ℕ) : ℕ :=
  Nat.log 2 k + 1

theorem bitLen_eq_log_add_one (k : ℕ) : bitLen k = Nat.log 2 k + 1 := rfl

/-- The three-element constant alphabet `{-1, 0, 1}` for polynomial arithmetic circuits
(`main.tex:180`). -/
inductive SignConst : Type
  /-- Constant `-1`. -/
  | negOne
  /-- Constant `0`. -/
  | zero
  /-- Constant `1`. -/
  | one
  deriving DecidableEq, Repr

/-- Embedding of `SignConst` into any ring `R` (`-1`, `0`, `1`). -/
@[expose] def SignConst.toRing {R : Type*} [Ring R] : SignConst → R
  | .negOne => -1
  | .zero => 0
  | .one => 1

/-- Embedding of `SignConst` into `ℚ`. -/
abbrev SignConst.toRat : SignConst → ℚ := SignConst.toRing

@[simp] theorem SignConst.toRing_negOne {R : Type*} [Ring R] :
    SignConst.toRing (R := R) .negOne = -1 := rfl

@[simp] theorem SignConst.toRing_zero {R : Type*} [Ring R] :
    SignConst.toRing (R := R) .zero = 0 := rfl

@[simp] theorem SignConst.toRing_one {R : Type*} [Ring R] :
    SignConst.toRing (R := R) .one = 1 := rfl

/-- Formal polynomial over `ℚ` computed by output `j` of a `SignConst`-constant arithmetic
circuit (`main.tex:185–190`). -/
@[expose] noncomputable def signCircPoly {m k : ℕ} (c : Circuit (arithSignature SignConst) m k)
    (j : Fin k) : MvPolynomial (Fin m) ℚ :=
  c.eval (arithInterpretationWith SignConst (C ∘ SignConst.toRat)) X j

theorem signCircPoly_eq_eval {m k : ℕ} (c : Circuit (arithSignature SignConst) m k) (j : Fin k) :
    signCircPoly c j = c.eval (arithInterpretationWith SignConst (C ∘ SignConst.toRat)) X j := rfl

/-- Lift a `SignConst`-constant arithmetic operation to a `ℚ`-constant arithmetic operation by
mapping each `SignConst` to its rational value. -/
def liftSignOp : ArithOp SignConst → ArithOp ℚ
  | .add => .add
  | .mul => .mul
  | .const c => .const c.toRat

/-- `SignConst` polynomial circuits compute polynomials with integer coefficients. -/
theorem signCircPoly_eq_map_int {m k : ℕ} (c : Circuit (arithSignature SignConst) m k)
    (j : Fin k) :
    signCircPoly c j =
      MvPolynomial.map (Int.castRingHom ℚ)
        (c.eval (arithInterpretationWith SignConst (C ∘ SignConst.toRing (R := ℤ))) X j) := by
  let h : Homomorphism
      (arithInterpretationWith SignConst (C (σ := Fin m) ∘ SignConst.toRing (R := ℤ)))
      (arithInterpretationWith SignConst (C (σ := Fin m) ∘ SignConst.toRat)) :=
    ⟨MvPolynomial.map (Int.castRingHom ℚ), fun op args => by
      cases op with
      | add => simp [arithInterpretationWith]
      | mul => simp [arithInterpretationWith]
      | const s =>
        cases s <;> simp [arithInterpretationWith, SignConst.toRing]⟩
  have hev := congrFun (c.map_eval h X) j
  have hX : h.map ∘ (X (R := ℤ) (σ := Fin m)) = X (R := ℚ) (σ := Fin m) := by
    funext i; exact MvPolynomial.map_X _ _
  rw [hX] at hev
  exact hev.symm

/-- Real evaluation of a rational multivariate polynomial `f ∈ ℚ[x₁, …, xₘ]` at
`v : Fin m → ℝ`. -/
noncomputable def evalReal {m : ℕ} (f : MvPolynomial (Fin m) ℚ) (v : Fin m → ℝ) : ℝ :=
  aeval v f

@[simp] theorem evalReal_zero {m : ℕ} (v : Fin m → ℝ) :
    evalReal (0 : MvPolynomial (Fin m) ℚ) v = 0 :=
  map_zero _

@[simp] theorem evalReal_one {m : ℕ} (v : Fin m → ℝ) :
    evalReal (1 : MvPolynomial (Fin m) ℚ) v = 1 :=
  map_one _

@[simp] theorem evalReal_C {m : ℕ} (q : ℚ) (v : Fin m → ℝ) : evalReal (C q) v = (q : ℝ) := by
  simp [evalReal]

@[simp] theorem evalReal_X {m : ℕ} (i : Fin m) (v : Fin m → ℝ) : evalReal (X i) v = v i := by
  simp [evalReal]

@[simp] theorem evalReal_add {m : ℕ} (f g : MvPolynomial (Fin m) ℚ) (v : Fin m → ℝ) :
    evalReal (f + g) v = evalReal f v + evalReal g v :=
  map_add _ f g

@[simp] theorem evalReal_sub {m : ℕ} (f g : MvPolynomial (Fin m) ℚ) (v : Fin m → ℝ) :
    evalReal (f - g) v = evalReal f v - evalReal g v :=
  map_sub _ f g

@[simp] theorem evalReal_mul {m : ℕ} (f g : MvPolynomial (Fin m) ℚ) (v : Fin m → ℝ) :
    evalReal (f * g) v = evalReal f v * evalReal g v :=
  map_mul _ f g

@[simp] theorem evalReal_neg {m : ℕ} (f : MvPolynomial (Fin m) ℚ) (v : Fin m → ℝ) :
    evalReal (-f) v = -evalReal f v :=
  map_neg _ f

@[simp] theorem evalReal_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℚ) (v : Fin m → ℝ) :
    evalReal (∑ i ∈ s, f i) v = ∑ i ∈ s, evalReal (f i) v :=
  map_sum _ f s

@[simp] theorem evalReal_prod {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℚ) (v : Fin m → ℝ) :
    evalReal (∏ i ∈ s, f i) v = ∏ i ∈ s, evalReal (f i) v :=
  map_prod _ f s

theorem maxCoeff_zero {m : ℕ} : maxCoeff (0 : MvPolynomial (Fin m) ℚ) = 0 := by
  simp [maxCoeff]

theorem maxCoeff_le_iff {m : ℕ} {f : MvPolynomial (Fin m) ℚ} {B : ℕ} :
    maxCoeff f ≤ B ↔ ∀ α ∈ f.support, (f.coeff α).num.natAbs ≤ B ∧ (f.coeff α).den ≤ B := by
  simp only [maxCoeff, Finset.sup_le_iff, max_le_iff]

theorem num_natAbs_le_maxCoeff {m : ℕ} (f : MvPolynomial (Fin m) ℚ) (α : Fin m →₀ ℕ) :
    (f.coeff α).num.natAbs ≤ maxCoeff f := by
  by_cases h : α ∈ f.support
  · exact (maxCoeff_le_iff.mp le_rfl α h).1
  · rw [MvPolynomial.notMem_support_iff.mp h]
    simp

theorem den_le_maxCoeff {m : ℕ} {f : MvPolynomial (Fin m) ℚ} {α : Fin m →₀ ℕ}
    (h : α ∈ f.support) : (f.coeff α).den ≤ maxCoeff f :=
  (maxCoeff_le_iff.mp le_rfl α h).2

theorem two_le_polyRepSize {m : ℕ} (f : MvPolynomial (Fin m) ℚ) : 2 ≤ polyRepSize f := by
  unfold polyRepSize
  have h1 : 1 ≤ f.support.card * f.totalDegree + 1 := Nat.le_add_left 1 _
  have h2 : 2 ≤ Nat.log 2 (maxCoeff f) + 2 := Nat.le_add_left 2 _
  calc 2 = 1 * 2 := (one_mul 2).symm
    _ ≤ (f.support.card * f.totalDegree + 1) * (Nat.log 2 (maxCoeff f) + 2) :=
        Nat.mul_le_mul h1 h2

/-! ### Parametric Markov Chains -/

/-- A parametric Markov chain (pMC) with `m` real-valued parameters and `n` states
(`main.tex:227–231`), following the §3 convention (`main.tex:256–258`) where `n ≥ 2`, the last
state `target` (`n - 1`) is the unique target state, and `sink` (`n - 2`) is the unique state
that does not reach `target` with positive probability. -/
@[ext]
structure ParametricMC (m n : ℕ) where
  /-- Parameterized transition probability matrix `P : Fin n × Fin n → ℚ[x₁, …, xₘ]`. -/
  P : Fin n → Fin n → MvPolynomial (Fin m) ℚ
  /-- At least two states (for the target and fail/sink states of §3). -/
  hn : 2 ≤ n

namespace ParametricMC

variable {m n : ℕ}

/-- The unique target state (`n` in 1-indexed notation, `n - 1` in `Fin n`). -/
@[expose] def target (M : ParametricMC m n) : Fin n :=
  ⟨n - 1, by have := M.hn; omega⟩

theorem target_eq (M : ParametricMC m n) : M.target = ⟨n - 1, by have := M.hn; omega⟩ := rfl

theorem val_target (M : ParametricMC m n) : M.target.val = n - 1 := rfl

/-- The unique fail/sink state (`n - 1` in 1-indexed notation, `n - 2` in `Fin n`). -/
@[expose] def sink (M : ParametricMC m n) : Fin n :=
  ⟨n - 2, by have := M.hn; omega⟩

theorem sink_eq (M : ParametricMC m n) : M.sink = ⟨n - 2, by have := M.hn; omega⟩ := rfl

theorem val_sink (M : ParametricMC m n) : M.sink.val = n - 2 := rfl

theorem sink_ne_target (M : ParametricMC m n) : M.sink ≠ M.target := by
  intro h
  have := congrArg Fin.val h
  simp only [sink, target] at this
  have := M.hn
  omega

/-- A valuation `v : Fin m → ℝ` is *graph-preserving* for `M` (`main.tex:231–236`) if every
non-identically-zero transition polynomial evaluates in `(0, 1]` and every row sums to `1`. -/
@[expose] def IsGraphPreserving (M : ParametricMC m n) (v : Fin m → ℝ) : Prop :=
  (∀ i j : Fin n, M.P i j ≠ 0 → 0 < evalReal (M.P i j) v ∧ evalReal (M.P i j) v ≤ 1) ∧
    (∀ i : Fin n, ∑ j : Fin n, evalReal (M.P i j) v = 1)

/-- The open unit hypercube `(0, 1)^m ⊆ ℝ^m`. -/
@[expose] def unitCube (m : ℕ) : Set (Fin m → ℝ) :=
  {v | ∀ k : Fin m, 0 < v k ∧ v k < 1}

/-- A pMC is *simple* (`main.tex:238`) if its set of graph-preserving valuations is exactly
`(0, 1)^m`. -/
@[expose] def IsSimple (M : ParametricMC m n) : Prop :=
  ∀ v : Fin m → ℝ, M.IsGraphPreserving v ↔ v ∈ unitCube m

/-- Maximal polynomial degree among all transition entries `d = max_{i,j} deg(p_{ij})`
(`main.tex:390, 397`). -/
noncomputable def maxDegree (M : ParametricMC m n) : ℕ :=
  Finset.univ.sup fun p : Fin n × Fin n => (M.P p.1 p.2).totalDegree

theorem maxDegree_eq_sup (M : ParametricMC m n) :
    M.maxDegree = Finset.univ.sup fun p : Fin n × Fin n => (M.P p.1 p.2).totalDegree := by rfl

/-- Representation size of a pMC `|M| = ∑_{i,j} ‖p_{ij}‖` (`main.tex:252–253`). -/
noncomputable def pmcSize (M : ParametricMC m n) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, polyRepSize (M.P i j)

theorem pmcSize_eq_sum (M : ParametricMC m n) :
    M.pmcSize = ∑ i : Fin n, ∑ j : Fin n, polyRepSize (M.P i j) := by rfl

theorem two_mul_sq_le_pmcSize (M : ParametricMC m n) : 2 * (n * n) ≤ M.pmcSize := by
  unfold pmcSize
  calc 2 * (n * n) = ∑ _i : Fin n, ∑ _j : Fin n, 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, polyRepSize (M.P i j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => two_le_polyRepSize _

theorem deg_le_maxDegree (M : ParametricMC m n) (i j : Fin n) :
    (M.P i j).totalDegree ≤ M.maxDegree :=
  Finset.le_sup (f := fun p : Fin n × Fin n => (M.P p.1 p.2).totalDegree) (Finset.mem_univ (i, j))

/-- The underlying directed graph of `M`: edge `i → j` exists iff `p_{ij} ≢ 0`. -/
@[expose] def HasEdge (M : ParametricMC m n) (i j : Fin n) : Prop :=
  M.P i j ≠ 0

theorem hasEdge_iff (M : ParametricMC m n) (i j : Fin n) : M.HasEdge i j ↔ M.P i j ≠ 0 := Iff.rfl

/-- Reachability along edges of `M` (`HasEdge` reflexive-transitive closure). -/
@[expose] def CanReach (M : ParametricMC m n) (i j : Fin n) : Prop :=
  Relation.ReflTransGen M.HasEdge i j

/-- The standing §3 qualitative normal-form condition (`main.tex:258`): `target` is the unique
target state (self-loop probability `1`) and `sink` is the unique state that does not reach
`target` with positive probability (self-loop probability `1`). -/
@[expose] def IsWellFormed (M : ParametricMC m n) : Prop :=
  (∀ j : Fin n, M.P M.target j = if j = M.target then 1 else 0) ∧
  (∀ j : Fin n, M.P M.sink j = if j = M.sink then 1 else 0) ∧
  (∀ i : Fin n, i ≠ M.sink → M.CanReach i M.target)

/-- The truncated transition matrix `A` (`main.tex:271–273`): `A_{ij} = p_{ij}` for
`i ∉ {sink, target}` and `0` for `i ∈ {sink, target}`. -/
noncomputable def truncMatrix (M : ParametricMC m n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℚ) :=
  Matrix.of fun i j => if i = M.sink ∨ i = M.target then 0 else M.P i j

theorem truncMatrix_apply (M : ParametricMC m n) (i j : Fin n) :
    M.truncMatrix i j = if i = M.sink ∨ i = M.target then 0 else M.P i j := by rfl

/-- The reachability system matrix `Iₙ - A` (`main.tex:274–279`). -/
noncomputable def reachMatrix (M : ParametricMC m n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℚ) :=
  1 - M.truncMatrix

theorem reachMatrix_apply (M : ParametricMC m n) (i j : Fin n) :
    M.reachMatrix i j =
      (if i = j then 1 else 0) - (if i = M.sink ∨ i = M.target then 0 else M.P i j) := by
  simp [reachMatrix, truncMatrix, Matrix.one_apply]

/-- The right-hand side vector `e_{target}` (`[0, …, 0, 1]ᵀ`, `main.tex:275–278`). -/
def reachRhs (M : ParametricMC m n) : Fin n → ℝ :=
  fun i => if i = M.target then 1 else 0

/-- The evaluated real matrix `(Iₙ - A)(v)` at a valuation `v : Fin m → ℝ`. -/
noncomputable def evalReachMatrix (M : ParametricMC m n) (v : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  M.reachMatrix.map fun p => evalReal p v

theorem evalReachMatrix_apply (M : ParametricMC m n) (v : Fin m → ℝ) (i j : Fin n) :
    M.evalReachMatrix v i j =
      (if i = j then 1 else 0) -
        (if i = M.sink ∨ i = M.target then 0 else evalReal (M.P i j) v) := by
  simp only [evalReachMatrix, reachMatrix, truncMatrix, Matrix.map_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.of_apply, evalReal_sub]
  split_ifs <;> simp

/-- Instantiating a pMC at a graph-preserving valuation yields a classical discrete-time
`Cslib.Probability.MarkovChain (Fin n)` (`main.tex:237–238`). -/
noncomputable def toMarkovChain (M : ParametricMC m n) (v : Fin m → ℝ)
    (hv : M.IsGraphPreserving v) : Cslib.Probability.MarkovChain (Fin n) where
  step i :=
    PMF.ofFintype (fun j => ENNReal.ofReal (evalReal (M.P i j) v)) <| by
      have hnonneg : ∀ j : Fin n, 0 ≤ evalReal (M.P i j) v := fun j => by
        by_cases h0 : M.P i j = 0
        · simp [h0]
        · exact le_of_lt (hv.1 i j h0).1
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hnonneg j), hv.2 i, ENNReal.ofReal_one]

/-- Nonnegativity of evaluated transition probabilities under a graph-preserving valuation. -/
theorem IsGraphPreserving.eval_nonneg {M : ParametricMC m n} {v : Fin m → ℝ}
    (hv : M.IsGraphPreserving v) (i j : Fin n) : 0 ≤ evalReal (M.P i j) v := by
  by_cases h0 : M.P i j = 0
  · simp [h0]
  · exact le_of_lt (hv.1 i j h0).1

/-- Positive evaluated transition probability iff `p_{ij} ≢ 0` under a graph-preserving
valuation. -/
theorem IsGraphPreserving.eval_pos_iff {M : ParametricMC m n} {v : Fin m → ℝ}
    (hv : M.IsGraphPreserving v) (i j : Fin n) :
    0 < evalReal (M.P i j) v ↔ M.HasEdge i j := by
  constructor
  · intro hpos heq
    rw [heq, evalReal_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hedge
    exact (hv.1 i j hedge).1

/-- A vector `y : Fin n → ℝ` satisfies the reachability equation `(Iₙ - A)(v) y = e_{target}`
iff `y_{target} = 1`, `y_{sink} = 0`, and `y_i = ∑_j p_{ij}(v) y_j` for `i ∉ {sink, target}`. -/
theorem evalReachMatrix_mulVec_iff (M : ParametricMC m n) (v : Fin m → ℝ) (y : Fin n → ℝ) :
    M.evalReachMatrix v *ᵥ y = M.reachRhs ↔
      y M.target = 1 ∧ y M.sink = 0 ∧
        ∀ i : Fin n, i ≠ M.sink → i ≠ M.target →
          y i = ∑ j : Fin n, evalReal (M.P i j) v * y j := by
  have hst := M.sink_ne_target
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have ht := congrFun h M.target
      simp only [Matrix.mulVec, dotProduct, evalReachMatrix_apply, reachRhs, ite_true,
        or_true, sub_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ] at ht
      exact ht
    · have hs := congrFun h M.sink
      simp only [Matrix.mulVec, dotProduct, evalReachMatrix_apply, reachRhs, hst, ite_false,
        true_or, ite_true, sub_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ] at hs
      exact hs
    · intro i his hit
      have hi := congrFun h i
      simp only [Matrix.mulVec, dotProduct, evalReachMatrix_apply, reachRhs, hit, ite_false,
        his, or_self, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hi
      linarith
  · rintro ⟨ht, hs, hrest⟩
    funext i
    simp only [Matrix.mulVec, dotProduct, evalReachMatrix_apply, reachRhs]
    by_cases hit : i = M.target
    · subst hit
      simp [ht]
    · by_cases his : i = M.sink
      · subst his
        simp [hst, hs]
      · simp only [hit, ite_false, his, or_self, sub_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        linarith [hrest i his hit]

/-- Helper: if a nonempty subset `T ⊆ Fin n` is closed under outgoing transitions of `M`
(and disjoint from `{sink, target}`), then `(Iₙ - A)(v)` is singular at any graph-preserving `v`. -/
private theorem det_evalReachMatrix_eq_zero_of_closed {M : ParametricMC m n} {v : Fin m → ℝ}
    (hv : M.IsGraphPreserving v) (T : Finset (Fin n)) (hTne : T.Nonempty)
    (hTsink : M.sink ∉ T) (hTtarget : M.target ∉ T)
    (hclosed : ∀ i ∈ T, ∀ j : Fin n, j ∉ T → evalReal (M.P i j) v = 0) :
    (M.evalReachMatrix v).det = 0 := by
  classical
  let B : Matrix T T ℝ := Matrix.of fun i j => M.evalReachMatrix v i.1 j.1
  have hB1 : B *ᵥ (fun _ : T => (1 : ℝ)) = 0 := by
    funext ⟨i, hiT⟩
    have his : i ≠ M.sink := fun h => hTsink (h ▸ hiT)
    have hit : i ≠ M.target := fun h => hTtarget (h ▸ hiT)
    simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
      evalReachMatrix_apply, his, hit, or_self, ite_false, mul_one]
    have hsum : ∑ j : T, evalReal (M.P i j.1) v = 1 := by
      rw [← hv.2 i, Finset.univ_eq_attach]
      have hsub := Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => hclosed i hiT j hj)
      rw [← hsub]
      exact Finset.sum_attach T (fun j => evalReal (M.P i j) v)
    have hdiag : (∑ j : T, if i = j.1 then (1 : ℝ) else 0) = 1 := by
      have heq : (fun j : T => if i = j.1 then (1 : ℝ) else 0) =
          (fun j : T => if (⟨i, hiT⟩ : T) = j then (1 : ℝ) else 0) := by
        funext ⟨j, hj⟩; simp [Subtype.ext_iff]
      rw [heq, Finset.sum_ite_eq Finset.univ (⟨i, hiT⟩ : T) (fun _ => (1 : ℝ))]
      simp
    simp only [Finset.sum_sub_distrib, hdiag, hsum, sub_self]
  have h1ne : (fun _ : T => (1 : ℝ)) ≠ 0 := by
    obtain ⟨i0, hi0⟩ := hTne
    intro h
    have := congrFun h ⟨i0, hi0⟩
    norm_num at this
  have hBdet : B.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, h1ne, hB1⟩
  have hBTdet : Bᵀ.det = 0 := by rw [Matrix.det_transpose, hBdet]
  obtain ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hBTdet
  let w : Fin n → ℝ := fun i => if h : i ∈ T then u ⟨i, h⟩ else 0
  have hw_ne : w ≠ 0 := by
    intro hw
    apply hu_ne
    funext ⟨i, hi⟩
    have := congrFun hw i
    simpa [w, hi] using this
  have hw_ker : (M.evalReachMatrix v)ᵀ *ᵥ w = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    by_cases hjT : j ∈ T
    · have hrow := congrFun hu_ker ⟨j, hjT⟩
      simp only [B, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Pi.zero_apply] at hrow
      calc ∑ i : Fin n, M.evalReachMatrix v i j * w i
          = ∑ i ∈ T, M.evalReachMatrix v i j * w i := by
            symm
            refine Finset.sum_subset (Finset.subset_univ T) fun i _ hi => ?_
            simp [w, hi]
        _ = ∑ i : T, M.evalReachMatrix v i.1 j * u i := by
            rw [← Finset.sum_attach T]
            refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_
            simp [w, hi]
        _ = 0 := hrow
    · refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hiT : i ∈ T
      · have his : i ≠ M.sink := fun h => hTsink (h ▸ hiT)
        have hit : i ≠ M.target := fun h => hTtarget (h ▸ hiT)
        have hij : i ≠ j := fun h => hjT (h ▸ hiT)
        rw [evalReachMatrix_apply]
        simp [hij, his, hit, hclosed i hiT j hjT]
      · simp [w, hiT]
  have hdetT : (M.evalReachMatrix v)ᵀ.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hw_ker⟩
  rwa [Matrix.det_transpose] at hdetT

/-- Discrete maximum principle: if `v` is graph-preserving and `evalReachMatrix v` is nonsingular,
then every solution `y` of `(Iₙ - A)(v) y = e_{target}` satisfies `0 ≤ y i ≤ 1` for all `i`. -/
theorem solution_mem_Icc {M : ParametricMC m n} {v : Fin m → ℝ} (hv : M.IsGraphPreserving v)
    (hdet : (M.evalReachMatrix v).det ≠ 0) {y : Fin n → ℝ}
    (hy : M.evalReachMatrix v *ᵥ y = M.reachRhs) (i : Fin n) :
    0 ≤ y i ∧ y i ≤ 1 := by
  classical
  have ⟨ht, hs, hrest⟩ := (M.evalReachMatrix_mulVec_iff v y).mp hy
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨M.target, Finset.mem_univ _⟩
  constructor
  · by_contra hlt
    push Not at hlt
    obtain ⟨imin, -, himin_le⟩ := Finset.exists_min_image Finset.univ y hnonempty
    have hmin_neg : y imin < 0 := lt_of_le_of_lt (himin_le i (Finset.mem_univ i)) hlt
    let T := Finset.univ.filter fun s => y s = y imin
    have hTne : T.Nonempty := ⟨imin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hTsink : M.sink ∉ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hs]
      linarith
    have hTtarget : M.target ∉ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, ht]
      linarith
    have hclosed : ∀ s ∈ T, ∀ j : Fin n, j ∉ T → evalReal (M.P s j) v = 0 := by
      intro s hsT j hjT
      have hys : y s = y imin := (Finset.mem_filter.mp hsT).2
      have hss : s ≠ M.sink := fun h => hTsink (h ▸ hsT)
      have hst : s ≠ M.target := fun h => hTtarget (h ▸ hsT)
      have hsum_eq : ∑ k : Fin n, evalReal (M.P s k) v * (y k - y imin) = 0 := by
        calc ∑ k : Fin n, evalReal (M.P s k) v * (y k - y imin)
            = (∑ k : Fin n, evalReal (M.P s k) v * y k) -
                (∑ k : Fin n, evalReal (M.P s k) v) * y imin := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = y s - 1 * y imin := by rw [← hrest s hss hst, hv.2 s]
          _ = 0 := by linarith
      have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ evalReal (M.P s k) v * (y k - y imin) := fun k _ =>
        mul_nonneg (hv.eval_nonneg s k) (sub_nonneg.mpr (himin_le k (Finset.mem_univ k)))
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_eq j
        (Finset.mem_univ j)
      rcases mul_eq_zero.mp hterm0 with hp0 | hy0
      · exact hp0
      · exfalso
        apply hjT
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp hy0⟩
    exact hdet (det_evalReachMatrix_eq_zero_of_closed hv T hTne hTsink hTtarget hclosed)
  · by_contra hgt
    push Not at hgt
    obtain ⟨imax, -, himax_ge⟩ := Finset.exists_max_image Finset.univ y hnonempty
    have hmax_gt : 1 < y imax := lt_of_lt_of_le hgt (himax_ge i (Finset.mem_univ i))
    let T := Finset.univ.filter fun s => y s = y imax
    have hTne : T.Nonempty := ⟨imax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hTsink : M.sink ∉ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hs]
      linarith
    have hTtarget : M.target ∉ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, ht]
      linarith
    have hclosed : ∀ s ∈ T, ∀ j : Fin n, j ∉ T → evalReal (M.P s j) v = 0 := by
      intro s hsT j hjT
      have hys : y s = y imax := (Finset.mem_filter.mp hsT).2
      have hss : s ≠ M.sink := fun h => hTsink (h ▸ hsT)
      have hst : s ≠ M.target := fun h => hTtarget (h ▸ hsT)
      have hsum_eq : ∑ k : Fin n, evalReal (M.P s k) v * (y imax - y k) = 0 := by
        calc ∑ k : Fin n, evalReal (M.P s k) v * (y imax - y k)
            = (∑ k : Fin n, evalReal (M.P s k) v) * y imax -
                (∑ k : Fin n, evalReal (M.P s k) v * y k) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = 1 * y imax - y s := by rw [← hrest s hss hst, hv.2 s]
          _ = 0 := by linarith
      have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ evalReal (M.P s k) v * (y imax - y k) := fun k _ =>
        mul_nonneg (hv.eval_nonneg s k) (sub_nonneg.mpr (himax_ge k (Finset.mem_univ k)))
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_eq j
        (Finset.mem_univ j)
      rcases mul_eq_zero.mp hterm0 with hp0 | hy0
      · exact hp0
      · exfalso
        apply hjT
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sub_eq_zero.mp hy0).symm⟩
    exact hdet (det_evalReachMatrix_eq_zero_of_closed hv T hTne hTsink hTtarget hclosed)

/-- Standing §3 well-formedness implies `(Iₙ - A)(v)` is nonsingular at every graph-preserving
valuation `v` (`main.tex:280–281`, Baier–Katoen Theorem 10.19). -/
theorem IsWellFormed.det_evalReachMatrix_ne_zero {M : ParametricMC m n} (hwf : M.IsWellFormed)
    {v : Fin m → ℝ} (hv : M.IsGraphPreserving v) :
    (M.evalReachMatrix v).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have ht0 : y M.target = 0 := by
    have ht := congrFun hy0 M.target
    simp only [Matrix.mulVec, dotProduct, evalReachMatrix_apply, Pi.zero_apply, or_true,
      ite_true, sub_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ] at ht
    exact ht
  have hs0 : y M.sink = 0 := by
    have hs := congrFun hy0 M.sink
    simp only [Matrix.mulVec, dotProduct, evalReachMatrix_apply, Pi.zero_apply, true_or,
      ite_true, sub_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ] at hs
    exact hs
  have hrest : ∀ i : Fin n, i ≠ M.sink → i ≠ M.target →
      y i = ∑ j : Fin n, evalReal (M.P i j) v * y j := by
    intro i his hit
    have hi := congrFun hy0 i
    simp only [Matrix.mulVec, dotProduct, evalReachMatrix_apply, Pi.zero_apply, his, hit,
      or_self, ite_false, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hi
    linarith
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨M.target, Finset.mem_univ _⟩
  obtain ⟨imax, -, himax⟩ := Finset.exists_max_image Finset.univ (fun s => |y s|) hnonempty
  have hmax_pos : 0 < |y imax| := by
    by_contra hle
    push Not at hle
    apply hy_ne
    funext s
    have : |y s| ≤ 0 := (himax s (Finset.mem_univ s)).trans hle
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have hstep : ∀ s j : Fin n, |y s| = |y imax| → M.HasEdge s j → |y j| = |y imax| := by
    intro s j hsmax hedge
    have hss : s ≠ M.sink := by
      intro h; rw [h, hs0, abs_zero] at hsmax; linarith
    have hst : s ≠ M.target := by
      intro h; rw [h, ht0, abs_zero] at hsmax; linarith
    have hle_sum : |y s| ≤ ∑ k : Fin n, evalReal (M.P s k) v * |y k| := by
      rw [hrest s hss hst]
      calc |∑ k : Fin n, evalReal (M.P s k) v * y k|
          ≤ ∑ k : Fin n, |evalReal (M.P s k) v * y k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin n, evalReal (M.P s k) v * |y k| := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (hv.eval_nonneg s k)]
    have hsum_le : ∑ k : Fin n, evalReal (M.P s k) v * |y k| ≤ |y imax| := by
      calc ∑ k : Fin n, evalReal (M.P s k) v * |y k|
          ≤ ∑ k : Fin n, evalReal (M.P s k) v * |y imax| :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (himax k (Finset.mem_univ k)) (hv.eval_nonneg s k)
        _ = (∑ k : Fin n, evalReal (M.P s k) v) * |y imax| := (Finset.sum_mul _ _ _).symm
        _ = |y imax| := by rw [hv.2 s, one_mul]
    have hsum_eq : ∑ k : Fin n, evalReal (M.P s k) v * (|y imax| - |y k|) = 0 := by
      have h1 : ∑ k : Fin n, evalReal (M.P s k) v * |y k| = |y imax| :=
        le_antisymm hsum_le (hsmax ▸ hle_sum)
      calc ∑ k : Fin n, evalReal (M.P s k) v * (|y imax| - |y k|)
          = (∑ k : Fin n, evalReal (M.P s k) v) * |y imax| -
              ∑ k : Fin n, evalReal (M.P s k) v * |y k| := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [hv.2 s, one_mul, h1, sub_self]
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ evalReal (M.P s k) v * (|y imax| - |y k|) := fun k _ =>
      mul_nonneg (hv.eval_nonneg s k) (sub_nonneg.mpr (himax k (Finset.mem_univ k)))
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq j (Finset.mem_univ j)
    have hppos : 0 < evalReal (M.P s j) v := (hv.eval_pos_iff s j).mpr hedge
    rcases mul_eq_zero.mp hj0 with hp0 | hd0
    · linarith
    · linarith
  have himax_ne_sink : imax ≠ M.sink := by
    intro h; rw [h, hs0, abs_zero] at hmax_pos; exact lt_irrefl 0 hmax_pos
  have hreach_prop : ∀ t : Fin n, M.CanReach imax t → |y t| = |y imax| := by
    intro t hr
    induction hr with
    | refl => rfl
    | tail _ hedge ih => exact hstep _ _ ih hedge
  have htarget_max : |y M.target| = |y imax| := hreach_prop M.target (hwf.2.2 imax himax_ne_sink)
  rw [ht0, abs_zero] at htarget_max
  linarith

/-- Formal numerator polynomial `N_i = adj(Iₙ - A)_{i, target} ∈ ℚ[x₁, …, xₘ]` of the `i`-th
value function via Cramer's rule (`main.tex:274–283`). -/
noncomputable def valueNum (M : ParametricMC m n) (i : Fin n) : MvPolynomial (Fin m) ℚ :=
  (Matrix.adjugate M.reachMatrix) i M.target

theorem valueNum_eq_adjugate (M : ParametricMC m n) (i : Fin n) :
    M.valueNum i = (Matrix.adjugate M.reachMatrix) i M.target := by rfl

/-- Formal denominator polynomial `D = det(Iₙ - A) ∈ ℚ[x₁, …, xₘ]` of the value functions
(`main.tex:274–283`). -/
noncomputable def valueDen (M : ParametricMC m n) : MvPolynomial (Fin m) ℚ :=
  M.reachMatrix.det

theorem valueDen_eq_det (M : ParametricMC m n) :
    M.valueDen = M.reachMatrix.det := by rfl

theorem evalReal_valueDen (M : ParametricMC m n) (v : Fin m → ℝ) :
    evalReal M.valueDen v = (M.evalReachMatrix v).det := by
  simp only [valueDen, evalReachMatrix, evalReal]
  exact (aeval v).map_det M.reachMatrix

theorem evalReal_valueNum (M : ParametricMC m n) (i : Fin n) (v : Fin m → ℝ) :
    evalReal (M.valueNum i) v = (Matrix.adjugate (M.evalReachMatrix v)) i M.target := by
  simp only [valueNum, evalReachMatrix, evalReal]
  have h := (aeval v).map_adjugate M.reachMatrix
  exact congrFun (congrFun h i) M.target

/-- Real-valued reachability value function `g_i(v) = N_i(v) / D(v)` (`main.tex:269–283`).
At every valuation `v` where `(Iₙ - A)(v)` is nonsingular, this is the unique solution of
`(Iₙ - A)(v) y = e_{target}`. -/
noncomputable def valueFunction (M : ParametricMC m n) (i : Fin n) (v : Fin m → ℝ) : ℝ :=
  evalReal (M.valueNum i) v / evalReal M.valueDen v

theorem valueFunction_eq_div (M : ParametricMC m n) (i : Fin n) (v : Fin m → ℝ) :
    M.valueFunction i v = evalReal (M.valueNum i) v / evalReal M.valueDen v := by rfl

/-- Formal rational value function `g_i ∈ ℚ(x₁, …, xₘ)` in
`FractionRing (MvPolynomial (Fin m) ℚ)`. -/
noncomputable def rationalValueFunction (M : ParametricMC m n) (i : Fin n) :
    FractionRing (MvPolynomial (Fin m) ℚ) :=
  algebraMap (MvPolynomial (Fin m) ℚ) _ (M.valueNum i) /
    algebraMap (MvPolynomial (Fin m) ℚ) _ M.valueDen

theorem rationalValueFunction_eq_div (M : ParametricMC m n) (i : Fin n) :
    M.rationalValueFunction i =
      algebraMap (MvPolynomial (Fin m) ℚ) _ (M.valueNum i) /
        algebraMap (MvPolynomial (Fin m) ℚ) _ M.valueDen := by rfl

/-- At any valuation `v` where `det((Iₙ - A)(v)) ≠ 0`, `valueFunction M · v` solves
`(Iₙ - A)(v) y = e_{target}`. -/
theorem evalReachMatrix_mulVec_valueFunction (M : ParametricMC m n) (v : Fin m → ℝ)
    (hdet : (M.evalReachMatrix v).det ≠ 0) :
    M.evalReachMatrix v *ᵥ (fun i => M.valueFunction i v) = M.reachRhs := by
  funext i
  have hmul : ∑ j : Fin n, M.evalReachMatrix v i j *
      Matrix.adjugate (M.evalReachMatrix v) j M.target =
      (M.evalReachMatrix v).det * M.reachRhs i := by
    have h := congrFun (congrFun (Matrix.mul_adjugate (M.evalReachMatrix v)) i) M.target
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
    exact h
  simp only [Matrix.mulVec, dotProduct, valueFunction, evalReal_valueNum, evalReal_valueDen]
  have hpull : ∀ j : Fin n,
      M.evalReachMatrix v i j *
        (Matrix.adjugate (M.evalReachMatrix v) j M.target / (M.evalReachMatrix v).det) =
      (M.evalReachMatrix v i j * Matrix.adjugate (M.evalReachMatrix v) j M.target) /
        (M.evalReachMatrix v).det := fun j => (mul_div_assoc _ _ _).symm
  simp_rw [hpull]
  rw [← Finset.sum_div, hmul, mul_div_cancel_left₀ _ hdet]

/-- Uniqueness of value functions: any solution `y` of `(Iₙ - A)(v) y = e_{target}` at a
nonsingular valuation `v` equals `valueFunction M · v`. -/
theorem eq_valueFunction_of_mulVec (M : ParametricMC m n) (v : Fin m → ℝ)
    (hdet : (M.evalReachMatrix v).det ≠ 0) {y : Fin n → ℝ}
    (hy : M.evalReachMatrix v *ᵥ y = M.reachRhs) :
    y = fun i => M.valueFunction i v := by
  have hsol := M.evalReachMatrix_mulVec_valueFunction v hdet
  have hdiff : M.evalReachMatrix v *ᵥ (y - fun i => M.valueFunction i v) = 0 := by
    rw [Matrix.mulVec_sub, hy, hsol, sub_self]
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdet hdiff
  exact sub_eq_zero.mp hzero

/-- Value functions of any pMC lie in `[0, 1]` at every nonsingular graph-preserving valuation. -/
theorem valueFunction_mem_Icc (M : ParametricMC m n) {v : Fin m → ℝ}
    (hv : M.IsGraphPreserving v) (hdet : (M.evalReachMatrix v).det ≠ 0) (i : Fin n) :
    0 ≤ M.valueFunction i v ∧ M.valueFunction i v ≤ 1 :=
  solution_mem_Icc hv hdet (M.evalReachMatrix_mulVec_valueFunction v hdet) i

/-- `valueFunction` at `target` equals `1` when `(Iₙ - A)(v)` is nonsingular. -/
theorem valueFunction_target (M : ParametricMC m n) {v : Fin m → ℝ}
    (hdet : (M.evalReachMatrix v).det ≠ 0) :
    M.valueFunction M.target v = 1 :=
  ((M.evalReachMatrix_mulVec_iff v _).mp (M.evalReachMatrix_mulVec_valueFunction v hdet)).1

/-- `valueFunction` at `sink` equals `0` when `(Iₙ - A)(v)` is nonsingular. -/
theorem valueFunction_sink (M : ParametricMC m n) {v : Fin m → ℝ}
    (hdet : (M.evalReachMatrix v).det ≠ 0) :
    M.valueFunction M.sink v = 0 :=
  ((M.evalReachMatrix_mulVec_iff v _).mp (M.evalReachMatrix_mulVec_valueFunction v hdet)).2.1

/-- First-step Bellman equation for `valueFunction` at non-extremal states. -/
theorem valueFunction_eq_sum (M : ParametricMC m n) {v : Fin m → ℝ}
    (hdet : (M.evalReachMatrix v).det ≠ 0) {i : Fin n} (his : i ≠ M.sink) (hit : i ≠ M.target) :
    M.valueFunction i v = ∑ j : Fin n, evalReal (M.P i j) v * M.valueFunction j v :=
  ((M.evalReachMatrix_mulVec_iff v _).mp (M.evalReachMatrix_mulVec_valueFunction v hdet)).2.2
    i his hit

/-! ### Monotonicity, Never-Worse Relation, and Partial Derivatives -/

/-- `M` is *monotonically increasing* from state `i` in parameter `x_k` (`\moninc{M}{x_k}{i}`,
`main.tex:288`): for all graph-preserving `u, v` differing by `ε e_k` with `ε ≥ 0`,
`g_i(u) ≤ g_i(v)`. -/
@[expose] def IsMonotoneInc (M : ParametricMC m n) (i : Fin n) (k : Fin m) : Prop :=
  ∀ u v : Fin m → ℝ, M.IsGraphPreserving u → M.IsGraphPreserving v →
    (∃ ε : ℝ, 0 ≤ ε ∧ v = Function.update u k (u k + ε)) →
    M.valueFunction i u ≤ M.valueFunction i v

/-- `M` is *monotonically decreasing* from state `i` in parameter `x_k` (`main.tex:288`). -/
@[expose] def IsMonotoneDec (M : ParametricMC m n) (i : Fin n) (k : Fin m) : Prop :=
  ∀ u v : Fin m → ℝ, M.IsGraphPreserving u → M.IsGraphPreserving v →
    (∃ ε : ℝ, 0 ≤ ε ∧ v = Function.update u k (u k + ε)) →
    M.valueFunction i v ≤ M.valueFunction i u

/-- The *never-worse relation* `i ⊴ j` (`main.tex:291`): `g_i(v) ≤ g_j(v)` for all
graph-preserving valuations `v`. -/
@[expose] def NeverWorse (M : ParametricMC m n) (i j : Fin n) : Prop :=
  ∀ v : Fin m → ℝ, M.IsGraphPreserving v → M.valueFunction i v ≤ M.valueFunction j v

/-- NWR equivalence `i ≡_{NWR} j` (`main.tex:569`): `i ⊴ j ∧ j ⊴ i`, i.e., `g_i(v) = g_j(v)`
for all graph-preserving valuations `v`. -/
@[expose] def NWREquiv (M : ParametricMC m n) (i j : Fin n) : Prop :=
  M.NeverWorse i j ∧ M.NeverWorse j i

theorem nwrEquiv_iff (M : ParametricMC m n) (i j : Fin n) :
    M.NWREquiv i j ↔
      ∀ v : Fin m → ℝ, M.IsGraphPreserving v → M.valueFunction i v = M.valueFunction j v := by
  constructor
  · rintro ⟨h1, h2⟩ v hv
    exact le_antisymm (h1 v hv) (h2 v hv)
  · intro h
    exact ⟨fun v hv => le_of_eq (h v hv), fun v hv => le_of_eq (h v hv).symm⟩

/-- Formal quotient-rule numerator of `∂ g_i / ∂ x_k`:
`∂_k(N_i) · D - N_i · ∂_k(D) ∈ ℚ[x₁, …, xₘ]`. -/
noncomputable def valuePartialDerivNum (M : ParametricMC m n) (i : Fin n) (k : Fin m) :
    MvPolynomial (Fin m) ℚ :=
  pderiv k (M.valueNum i) * M.valueDen - M.valueNum i * pderiv k M.valueDen

theorem valuePartialDerivNum_eq (M : ParametricMC m n) (i : Fin n) (k : Fin m) :
    M.valuePartialDerivNum i k =
      pderiv k (M.valueNum i) * M.valueDen - M.valueNum i * pderiv k M.valueDen := by rfl

/-- Formal quotient-rule denominator of `∂ g_i / ∂ x_k`: `D² ∈ ℚ[x₁, …, xₘ]`. -/
noncomputable def valuePartialDerivDen (M : ParametricMC m n) : MvPolynomial (Fin m) ℚ :=
  M.valueDen ^ 2

theorem valuePartialDerivDen_eq (M : ParametricMC m n) :
    M.valuePartialDerivDen = M.valueDen ^ 2 := by rfl

/-- Real-valued partial derivative `∂ g_i / ∂ x_k (v)` computed via the formal quotient rule. -/
noncomputable def valuePartialDeriv (M : ParametricMC m n) (i : Fin n) (k : Fin m)
    (v : Fin m → ℝ) : ℝ :=
  evalReal (M.valuePartialDerivNum i k) v / evalReal M.valuePartialDerivDen v

theorem valuePartialDeriv_eq_div (M : ParametricMC m n) (i : Fin n) (k : Fin m)
    (v : Fin m → ℝ) :
    M.valuePartialDeriv i k v =
      evalReal (M.valuePartialDerivNum i k) v / evalReal M.valuePartialDerivDen v := by rfl

/-- Formal rational partial derivative `∂ g_i / ∂ x_k ∈ ℚ(x₁, …, xₘ)`. -/
noncomputable def rationalPartialDeriv (M : ParametricMC m n) (i : Fin n) (k : Fin m) :
    FractionRing (MvPolynomial (Fin m) ℚ) :=
  algebraMap (MvPolynomial (Fin m) ℚ) _ (M.valuePartialDerivNum i k) /
    algebraMap (MvPolynomial (Fin m) ℚ) _ M.valuePartialDerivDen

/-- Analytic partial derivative of a multivariate rational polynomial `f` along coordinate `k`
equals `evalReal (pderiv k f) v`. -/
theorem hasDerivAt_evalReal_update {m : ℕ} (f : MvPolynomial (Fin m) ℚ) (k : Fin m)
    (v : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ => evalReal f (Function.update v k t))
      (evalReal (pderiv k f) v) (v k) := by
  induction f using MvPolynomial.induction_on with
  | C q =>
    simp only [evalReal_C, pderiv_C, evalReal_zero]
    exact hasDerivAt_const (v k) (q : ℝ)
  | add p q hp hq =>
    simp only [evalReal_add, map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [evalReal_mul, evalReal_X, pderiv_mul, pderiv_X]
    have hX : HasDerivAt (fun t : ℝ => Function.update v k t j)
        (if j = k then (1 : ℝ) else 0) (v k) := by
      by_cases hjk : j = k
      · subst hjk
        simp only [Function.update_self, ite_true]
        exact hasDerivAt_id (v j)
      · simp only [Function.update_of_ne hjk, hjk, ite_false]
        exact hasDerivAt_const (v k) (v j)
    have hprod := hp.fun_mul hX
    have heq : evalReal (pderiv k p) v * Function.update v k (v k) j +
        evalReal p (Function.update v k (v k)) * (if j = k then (1 : ℝ) else 0) =
        evalReal ((pderiv k) p * X j +
          p * Pi.single (M := fun _ => MvPolynomial (Fin m) ℚ) k 1 j) v := by
      simp only [Function.update_eq_self, evalReal_add, evalReal_mul, evalReal_X]
      by_cases hjk : j = k
      · subst hjk
        simp [Pi.single_eq_same]
      · simp [hjk]
    rw [heq] at hprod
    exact hprod

/-- Analytic partial derivative of `valueFunction M i` along coordinate `k` at any nonsingular
point `v` equals `valuePartialDeriv M i k v`. -/
theorem hasDerivAt_valueFunction_update (M : ParametricMC m n) (i : Fin n) (k : Fin m)
    (v : Fin m → ℝ) (hdet : (M.evalReachMatrix v).det ≠ 0) :
    HasDerivAt (fun t : ℝ => M.valueFunction i (Function.update v k t))
      (M.valuePartialDeriv i k v) (v k) := by
  have hden : evalReal M.valueDen (Function.update v k (v k)) ≠ 0 := by
    rw [Function.update_eq_self, evalReal_valueDen]; exact hdet
  have hN := hasDerivAt_evalReal_update (M.valueNum i) k v
  have hD := hasDerivAt_evalReal_update M.valueDen k v
  have hdiv := hN.fun_div hD hden
  have hval : (evalReal (pderiv k (M.valueNum i)) v *
        evalReal M.valueDen (Function.update v k (v k)) -
      evalReal (M.valueNum i) (Function.update v k (v k)) *
        evalReal (pderiv k M.valueDen) v) /
      evalReal M.valueDen (Function.update v k (v k)) ^ 2 = M.valuePartialDeriv i k v := by
    simp [valuePartialDeriv, valuePartialDerivNum, valuePartialDerivDen, evalReal_mul,
      evalReal_sub, sq]
  rw [hval] at hdiv
  exact hdiv

/-- On a simple well-formed pMC (whose graph-preserving valuations form the open unit cube
`(0, 1)^m`), monotonicity in `x_k` is equivalent to nonnegativity of `∂ g_i / ∂ x_k` on `(0, 1)^m`
(`main.tex:359`). -/
theorem isMonotoneInc_iff_partialDeriv_nonneg {M : ParametricMC m n} (hsimple : M.IsSimple)
    (hdet : ∀ v ∈ unitCube m, (M.evalReachMatrix v).det ≠ 0) (i : Fin n) (k : Fin m) :
    M.IsMonotoneInc i k ↔ ∀ v ∈ unitCube m, 0 ≤ M.valuePartialDeriv i k v := by
  constructor
  · intro hmon v hv
    have hline : MonotoneOn (fun t : ℝ => M.valueFunction i (Function.update v k t))
        (Set.Ioo 0 1) := by
      intro a ha b hb hab
      have hu : Function.update v k a ∈ unitCube m := fun r => by
        by_cases hr : r = k
        · subst hr; simpa using ha
        · simpa [Function.update_of_ne hr] using hv r
      have hw : Function.update v k b ∈ unitCube m := fun r => by
        by_cases hr : r = k
        · subst hr; simpa using hb
        · simpa [Function.update_of_ne hr] using hv r
      refine hmon _ _ ((hsimple _).mpr hu) ((hsimple _).mpr hw) ⟨b - a, sub_nonneg.mpr hab, ?_⟩
      funext r
      by_cases hr : r = k
      · subst hr; simp
      · simp [Function.update_of_ne hr]
    have hvk : v k ∈ Set.Ioo 0 1 := hv k
    have hderiv := M.hasDerivAt_valueFunction_update i k v (hdet v hv)
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhds (v k) := isOpen_Ioo.mem_nhds hvk
    have hslope : ∀ᶠ t in nhdsWithin (v k) (Set.Ioi (v k)),
        0 ≤ slope (fun s : ℝ => M.valueFunction i (Function.update v k s)) (v k) t := by
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht hgt
      have hgt' : v k < t := hgt
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hline hvk ht hgt'.le)) (sub_pos.mpr hgt').le
    have hsub : Set.Ioi (v k) ⊆ ({v k} : Set ℝ)ᶜ := fun t (ht : v k < t) => ne_of_gt ht
    have htend' := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono (v k) hsub)
    exact ge_of_tendsto htend' hslope
  · intro hnn u w hu hw ⟨ε, hε, heq⟩
    have hu' : u ∈ unitCube m := (hsimple u).mp hu
    have hw' : w ∈ unitCube m := (hsimple w).mp hw
    have ha : u k ∈ Set.Ioo (0 : ℝ) 1 := hu' k
    have hb : u k + ε ∈ Set.Ioo (0 : ℝ) 1 := by
      have := hw' k
      rw [heq, Function.update_self] at this
      exact this
    have hmono : MonotoneOn (fun t : ℝ => M.valueFunction i (Function.update u k t))
        (Set.Ioo 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
      · intro t ht
        have hvt : Function.update u k t ∈ unitCube m := fun r => by
          by_cases hr : r = k
          · subst hr; simpa using ht
          · simpa [Function.update_of_ne hr] using hu' r
        have hd := M.hasDerivAt_valueFunction_update i k (Function.update u k t) (hdet _ hvt)
        have hd' : HasDerivAt (fun s : ℝ => M.valueFunction i (Function.update u k s))
            (M.valuePartialDeriv i k (Function.update u k t)) t := by
          simpa [Function.update_idem, Function.update_self] using hd
        exact hd'.continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ioo] at ht
        have hvt : Function.update u k t ∈ unitCube m := fun r => by
          by_cases hr : r = k
          · subst hr; simpa using ht
          · simpa [Function.update_of_ne hr] using hu' r
        have hd := M.hasDerivAt_valueFunction_update i k (Function.update u k t) (hdet _ hvt)
        have hd' : HasDerivAt (fun s : ℝ => M.valueFunction i (Function.update u k s))
            (M.valuePartialDeriv i k (Function.update u k t)) t := by
          simpa [Function.update_idem, Function.update_self] using hd
        exact hd'.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ioo] at ht
        have hvt : Function.update u k t ∈ unitCube m := fun r => by
          by_cases hr : r = k
          · subst hr; simpa using ht
          · simpa [Function.update_of_ne hr] using hu' r
        have hd := M.hasDerivAt_valueFunction_update i k (Function.update u k t) (hdet _ hvt)
        have hd' : HasDerivAt (fun s : ℝ => M.valueFunction i (Function.update u k s))
            (M.valuePartialDeriv i k (Function.update u k t)) t := by
          simpa [Function.update_idem, Function.update_self] using hd
        rw [hd'.deriv]
        exact hnn _ hvt
    have hle := hmono ha hb (by linarith)
    simpa [heq, Function.update_eq_self] using hle

end ParametricMC

end Papers.arxiv_2504_17020
