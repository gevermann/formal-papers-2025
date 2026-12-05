module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Fogel, Meir Feder, "Leave-One-Out
   Learning with Log-Loss", arXiv:2511.12718 (v1), https://arxiv.org/abs/2511.12718v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.EReal.Operations
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.InformationTheory.Hamming

/-!
# Leave-One-Out Learning with Log-Loss: Problem Formulation and Core Carriers

Core definitions and canonical carrier bridges for individual batch learning under leave-one-out
logarithmic loss (`arXiv:2511.12718v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_12718.leaveOneOut`, `Papers.arxiv_2511_12718.pairedSeq`,
  `Papers.arxiv_2511_12718.CondHypothesis`, `Papers.arxiv_2511_12718.LooLearner`,
  `Papers.arxiv_2511_12718.mkStdSimplex`: leave-one-out context removal $z^{N \setminus t}$,
  conditional probability hypotheses on `Convexity.StdSimplex ℝ Y`, and leave-one-out probability
  assignments $q(\cdot \mid x_t, z^{N \setminus t})$.
- `Papers.arxiv_2511_12718.hypLooRegret`, `Papers.arxiv_2511_12718.looRegret`,
  `Papers.arxiv_2511_12718.worstCaseLooRegret`, `Papers.arxiv_2511_12718.minimaxLooRegret`,
  `Papers.arxiv_2511_12718.minimaxLooRegretReal`: extended-real and finite-real leave-one-out
  regret and minimax regret $R^*_{\mathrm{loo}}(x^N, \Theta)$.
- `Papers.arxiv_2511_12718.IsDeterministicHyp`,
  `Papers.arxiv_2511_12718.IsDeterministicClass`, `Papers.arxiv_2511_12718.IsRealizable`,
  `Papers.arxiv_2511_12718.RealizableSeq`, `Papers.arxiv_2511_12718.positiveFamily`,
  `Papers.arxiv_2511_12718.HasBinaryVCDimLe`, `Papers.arxiv_2511_12718.HasExactBinaryVCDim`:
  deterministic hypothesis classes, sequence realizability, and Vapnik–Chervonenkis dimension via
  `ProbabilityTheory.HasVCDimLe` and `ProbabilityTheory.ShattersSet`.
- `Papers.arxiv_2511_12718.EmpiricalCountVec`,
  `Papers.arxiv_2511_12718.MultinomialCountLearner`,
  `Papers.arxiv_2511_12718.multinomialClass`,
  `Papers.arxiv_2511_12718.multinomialLooRegret`,
  `Papers.arxiv_2511_12718.multinomialMinimaxRegret`,
  `Papers.arxiv_2511_12718.modifiedAddOneLearner`: featureless multinomial empirical-count
  carriers, count-based leave-one-out regret, and the linear shrinkage add-$1$ estimator.
- `Papers.arxiv_2511_12718.oneInclusionGraph`,
  `Papers.arxiv_2511_12718.oneInclusionHypergraphOfSet`,
  `Papers.arxiv_2511_12718.oneInclusionHypergraph`,
  `Papers.arxiv_2511_12718.hypergraphAvgDegree`,
  `Papers.arxiv_2511_12718.barrierThresholdClass`,
  `Papers.arxiv_2511_12718.dUniqueValuesClass`,
  `Papers.arxiv_2511_12718.oneUniqueValueClass`,
  `Papers.arxiv_2511_12718.twoGroupProbClass`,
  `Papers.arxiv_2511_12718.pNMLProb`, `Papers.arxiv_2511_12718.pNMLRegret`,
  `Papers.arxiv_2511_12718.pNML2Prob`, `Papers.arxiv_2511_12718.pNML2Regret`:
  one-inclusion graphs and hypergraphs, $1$-dimensional thresholds, $d$-unique-values classes,
  two-group probabilistic classes, and predictive normalized maximum likelihood learners.

## Source correspondence

Corresponds to `arXiv:2511.12718v1`:
- `sections/formal_problem_statement.tex` (`\label{section_definition}`, Equations 1–2):
  `leaveOneOut`, `pairedSeq`, `CondHypothesis`, `LooLearner`, `hypLooRegret`, `looRegret`,
  `worstCaseLooRegret`, `minimaxLooRegret`, `minimaxLooRegretReal`, `IsMinimaxLooOptimal`,
  `IsDeterministicHyp`, `IsDeterministicClass`, `IsRealizable`.
- `sections/Multinomial.tex`:
  `EmpiricalCountVec`, `MultinomialCountLearner`, `empiricalCounts`, `subUnitCount`,
  `addUnitCount`, `multinomialClass`, `multinomialLooRegret`, `multinomialWorstRegret`,
  `multinomialMinimaxRegret`, `multinomialMinimaxRegretReal`, `modifiedAddOneLearner`.
- `sections/realizable_hypothesis_classes.tex` and
  `sections/multiclasss.tex`:
  `RealizableSeq`, `oneInclusionGraph`, `oneInclusionHypergraphOfSet`, `oneInclusionHypergraph`,
  `hypergraphAvgDegree`, `barrierThresholdClass`, `dUniqueValuesClass`, `oneUniqueValueClass`.
- `sections/non_deterministic_hypothesis_classes.tex`:
  `twoGroupProbClass`.
- `sections/pNMLs_comparison.tex`: `maxJointLikelihood`, `mleTestProb`, `pNMLProb`, `pNMLRegret`,
  `pNML2Prob`, `pNML2Regret`.

## Formalization Notes

None in definitions; statement clarifications in downstream theorems are documented in
`Papers/arxiv_2511_12718/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_12718

open Convexity Finset Filter ProbabilityTheory Real Set
open scoped BigOperators Hypergraph Topology

/-! ### 1. Leave-One-Out Contexts, Simplex Constructors, and Regret (Section IV) -/

/-- Leave-one-out subsequence $z^{N \setminus t} = (z_0, \dots, z_{t-1}, z_{t+1}, \dots, z_{N-1})$
obtained by removing coordinate $t$ from a tuple $z : \mathrm{Fin}\,N \to \alpha$. -/
def leaveOneOut {α : Type*} {N : ℕ} (z : Fin N → α) (t : Fin N) : Fin (N - 1) → α :=
  fun i ↦ z ⟨if i.1 < t.1 then i.1 else i.1 + 1, by split_ifs <;> omega⟩

theorem leaveOneOut_def {α : Type*} {N : ℕ} (z : Fin N → α) (t : Fin N) :
    leaveOneOut z t =
      fun i ↦ z ⟨if i.1 < t.1 then i.1 else i.1 + 1, by split_ifs <;> omega⟩ := by rfl

@[simp]
theorem leaveOneOut_apply {α : Type*} {N : ℕ} (z : Fin N → α) (t : Fin N) (i : Fin (N - 1)) :
    leaveOneOut z t i = z ⟨if i.1 < t.1 then i.1 else i.1 + 1, by split_ifs <;> omega⟩ := by rfl

/-- Paired feature-outcome sequence $z^N = ((x_1, y_1), \dots, (x_N, y_N))$. -/
def pairedSeq {X Y : Type*} {N : ℕ} (x : Fin N → X) (y : Fin N → Y) : Fin N → X × Y :=
  fun t ↦ (x t, y t)

theorem pairedSeq_def {X Y : Type*} {N : ℕ} (x : Fin N → X) (y : Fin N → Y) :
    pairedSeq x y = fun t ↦ (x t, y t) := by rfl

@[simp]
theorem pairedSeq_apply {X Y : Type*} {N : ℕ} (x : Fin N → X) (y : Fin N → Y) (t : Fin N) :
    pairedSeq x y t = (x t, y t) := by rfl

/-- Constructor building a `Convexity.StdSimplex ℝ Y` element on a finite outcome space $Y$ from a
nonnegative weight function summing to $1$. -/
def mkStdSimplex {Y : Type*} [Fintype Y] (f : Y → ℝ) (h0 : ∀ y, 0 ≤ f y)
    (h1 : ∑ y : Y, f y = 1) : StdSimplex ℝ Y where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg y := by simp [h0 y]
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa using h1

@[simp]
theorem mkStdSimplex_weights_apply {Y : Type*} [Fintype Y] (f : Y → ℝ) (h0 : ∀ y, 0 ≤ f y)
    (h1 : ∑ y : Y, f y = 1) (y : Y) :
    (mkStdSimplex f h0 h1).weights y = f y := by
  simp [mkStdSimplex]

/-- Every coordinate of a standard simplex distribution is at most $1$. -/
theorem stdSimplex_weights_le_one {Y : Type*} (p : StdSimplex ℝ Y) (y : Y) :
    p.weights y ≤ 1 := by
  by_cases hy : y ∈ p.weights.support
  · rw [← p.total, Finsupp.sum]
    exact Finset.single_le_sum (fun z _ ↦ p.weights_nonneg z) hy
  · rw [Finsupp.notMem_support_iff.mp hy]
    norm_num

/-- A memoryless conditional probability hypothesis $p_\theta(\cdot \mid x) \in \Delta_Y$
assigning a probability vector in `Convexity.StdSimplex ℝ Y` to each feature $x \in X$. -/
abbrev CondHypothesis (X Y : Type*) := X → StdSimplex ℝ Y

/-- A leave-one-out learner $q(\cdot \mid x_t, z^{N \setminus t})$ mapping the test feature $x_t$
and the remaining $N - 1$ labeled examples $z^{N \setminus t}$ to `Convexity.StdSimplex ℝ Y`. -/
abbrev LooLearner (N : ℕ) (X Y : Type*) :=
  X → (Fin (N - 1) → X × Y) → StdSimplex ℝ Y

/-- Constant uniform probability distribution on a nonempty finite outcome space $Y$. -/
def uniformSimplex (Y : Type*) [Fintype Y] [Nonempty Y] : StdSimplex ℝ Y :=
  mkStdSimplex (fun _ ↦ (Fintype.card Y : ℝ)⁻¹) (fun _ ↦ by positivity) (by simp)

@[simp]
theorem uniformSimplex_weights_apply (Y : Type*) [Fintype Y] [Nonempty Y] (y : Y) :
    (uniformSimplex Y).weights y = (Fintype.card Y : ℝ)⁻¹ := by
  simp [uniformSimplex]

/-- Point-mass (Dirac) distribution $\delta_{y_0} \in \Delta_Y$ on a finite outcome space $Y$. -/
def diracSimplex {Y : Type*} [Fintype Y] (y₀ : Y) : StdSimplex ℝ Y := by
  classical
  exact mkStdSimplex (fun y ↦ if y = y₀ then 1 else 0)
    (fun y ↦ by split_ifs <;> norm_num) (by simp)

@[simp]
theorem diracSimplex_weights_self {Y : Type*} [Fintype Y] (y₀ : Y) :
    (diracSimplex y₀).weights y₀ = 1 := by
  classical
  simp [diracSimplex]

theorem diracSimplex_weights_ne {Y : Type*} [Fintype Y] {y₀ y : Y} (h : y ≠ y₀) :
    (diracSimplex y₀).weights y = 0 := by
  classical
  simp [diracSimplex, h]

theorem diracSimplex_weights_apply {Y : Type*} [Fintype Y] [DecidableEq Y] (y₀ y : Y) :
    (diracSimplex y₀).weights y = if y = y₀ then 1 else 0 := by
  by_cases h : y = y₀
  · subst h; simp
  · rw [diracSimplex_weights_ne h, ite_eq_right_iff.mpr fun h' ↦ (h h').elim]

/-- Single-hypothesis leave-one-out log-loss regret
$\frac{1}{N} \sum_{t=1}^N \log \frac{p_\theta(y_t \mid x_t)}{q(y_t \mid x_t, z^{N \setminus t})}$
valued in `EReal`: returns `⊥` when $p_\theta(y_t \mid x_t) = 0$ for some $t$ (zero reference
likelihood), `⊤` when $p_\theta$ is strictly positive along $y^N$ while $q$ assigns probability
$0$ to some $y_t$, and the finite average log-likelihood ratio otherwise. -/
def hypLooRegret {N : ℕ} {X Y : Type*} (x : Fin N → X) (y : Fin N → Y)
    (θ : CondHypothesis X Y) (q : LooLearner N X Y) : EReal :=
  let _ := Classical.propDecidable
  if N = 0 then 0
  else if ∃ t : Fin N, (θ (x t)).weights (y t) = 0 then ⊥
  else if ∃ t : Fin N, (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) = 0 then ⊤
  else (((N : ℝ)⁻¹ * ∑ t : Fin N,
    Real.log ((θ (x t)).weights (y t) /
      (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t))) : EReal)

@[simp]
theorem hypLooRegret_zero_len {X Y : Type*} (x : Fin 0 → X) (y : Fin 0 → Y)
    (θ : CondHypothesis X Y) (q : LooLearner 0 X Y) :
    hypLooRegret x y θ q = 0 := by
  simp [hypLooRegret]

theorem hypLooRegret_eq_bot_of_zero {N : ℕ} {X Y : Type*} (hN : N ≠ 0)
    (x : Fin N → X) (y : Fin N → Y) (θ : CondHypothesis X Y) (q : LooLearner N X Y)
    (h0 : ∃ t : Fin N, (θ (x t)).weights (y t) = 0) :
    hypLooRegret x y θ q = ⊥ := by
  classical
  simp [hypLooRegret, hN, h0]

theorem hypLooRegret_eq_top_of_q_zero {N : ℕ} {X Y : Type*} (hN : N ≠ 0)
    (x : Fin N → X) (y : Fin N → Y) (θ : CondHypothesis X Y) (q : LooLearner N X Y)
    (hθ : ∀ t : Fin N, 0 < (θ (x t)).weights (y t))
    (hq : ∃ t : Fin N, (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) = 0) :
    hypLooRegret x y θ q = ⊤ := by
  classical
  have hθ0 : ¬∃ t : Fin N, (θ (x t)).weights (y t) = 0 := by
    rintro ⟨t, ht⟩; exact (ne_of_gt (hθ t)) ht
  simp [hypLooRegret, hN, hθ0, hq]

theorem hypLooRegret_eq_coe_of_pos {N : ℕ} {X Y : Type*} (hN : N ≠ 0)
    (x : Fin N → X) (y : Fin N → Y) (θ : CondHypothesis X Y) (q : LooLearner N X Y)
    (hθ : ∀ t : Fin N, 0 < (θ (x t)).weights (y t))
    (hq : ∀ t : Fin N, 0 < (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)) :
    hypLooRegret x y θ q = (((N : ℝ)⁻¹ * ∑ t : Fin N,
      Real.log ((θ (x t)).weights (y t) /
        (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t))) : EReal) := by
  classical
  have hθ0 : ¬∃ t : Fin N, (θ (x t)).weights (y t) = 0 := by
    rintro ⟨t, ht⟩; exact (ne_of_gt (hθ t)) ht
  have hq0 : ¬∃ t : Fin N, (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) = 0 := by
    rintro ⟨t, ht⟩; exact (ne_of_gt (hq t)) ht
  simp only [hypLooRegret, hN, hθ0, hq0, ↓reduceIte]

/-- Leave-one-out regret $R_{\mathrm{loo}}(x^N, y^N, \Theta, q) = \sup_{\theta \in \Theta}
\frac{1}{N} \sum_{t=1}^N \log \frac{p_\theta(y_t \mid x_t)}{q(y_t \mid x_t, z^{N \setminus t})}$. -/
def looRegret {N : ℕ} {X Y : Type*} (x : Fin N → X) (y : Fin N → Y)
    (Θ : Set (CondHypothesis X Y)) (q : LooLearner N X Y) : EReal :=
  sSup ((fun θ ↦ hypLooRegret x y θ q) '' Θ)

theorem looRegret_def {N : ℕ} {X Y : Type*} (x : Fin N → X) (y : Fin N → Y)
    (Θ : Set (CondHypothesis X Y)) (q : LooLearner N X Y) :
    looRegret x y Θ q = sSup ((fun θ ↦ hypLooRegret x y θ q) '' Θ) := by rfl

/-- Worst-case leave-one-out regret $\sup_{y^N} R_{\mathrm{loo}}(x^N, y^N, \Theta, q)$ of a
learner $q$ across all outcome sequences $y^N : \mathrm{Fin}\,N \to Y$. -/
def worstCaseLooRegret {N : ℕ} {X Y : Type*} (x : Fin N → X)
    (Θ : Set (CondHypothesis X Y)) (q : LooLearner N X Y) : EReal :=
  ⨆ y : Fin N → Y, looRegret x y Θ q

theorem worstCaseLooRegret_def {N : ℕ} {X Y : Type*} (x : Fin N → X)
    (Θ : Set (CondHypothesis X Y)) (q : LooLearner N X Y) :
    worstCaseLooRegret x Θ q = ⨆ y : Fin N → Y, looRegret x y Θ q := by rfl

/-- Minimax optimal leave-one-out regret
$R^*_{\mathrm{loo}}(x^N, \Theta) = \inf_q \sup_{y^N} R_{\mathrm{loo}}(x^N, y^N, \Theta, q)$ in
`EReal`. -/
def minimaxLooRegret {N : ℕ} {X Y : Type*} (x : Fin N → X)
    (Θ : Set (CondHypothesis X Y)) : EReal :=
  ⨅ q : LooLearner N X Y, worstCaseLooRegret x Θ q

theorem minimaxLooRegret_def {N : ℕ} {X Y : Type*} (x : Fin N → X)
    (Θ : Set (CondHypothesis X Y)) :
    minimaxLooRegret x Θ = ⨅ q : LooLearner N X Y, worstCaseLooRegret x Θ q := by rfl

/-- Real-valued minimax optimal leave-one-out regret `R*_{loo}(x^N, Θ)`. -/
def minimaxLooRegretReal {N : ℕ} {X Y : Type*} (x : Fin N → X)
    (Θ : Set (CondHypothesis X Y)) : ℝ :=
  (minimaxLooRegret x Θ).toReal

theorem minimaxLooRegretReal_def {N : ℕ} {X Y : Type*} (x : Fin N → X)
    (Θ : Set (CondHypothesis X Y)) :
    minimaxLooRegretReal x Θ = (minimaxLooRegret x Θ).toReal := by rfl

/-- A learner $q$ is minimax optimal for $(x^N, \Theta)$ if its worst-case leave-one-out regret
attains `minimaxLooRegret x Θ`. -/
def IsMinimaxLooOptimal {N : ℕ} {X Y : Type*} (x : Fin N → X)
    (Θ : Set (CondHypothesis X Y)) (q : LooLearner N X Y) : Prop :=
  worstCaseLooRegret x Θ q = minimaxLooRegret x Θ

@[simp]
theorem isMinimaxLooOptimal_iff {N : ℕ} {X Y : Type*} (x : Fin N → X)
    (Θ : Set (CondHypothesis X Y)) (q : LooLearner N X Y) :
    IsMinimaxLooOptimal x Θ q ↔ worstCaseLooRegret x Θ q = minimaxLooRegret x Θ := by rfl

/-- Upper bound `minimaxLooRegret x Θ ≤ Real.log |Y|` via the constant uniform learner. -/
theorem minimaxLooRegret_le_log_card {N : ℕ} {X Y : Type*} [Fintype Y] [Nonempty Y]
    (hN : 1 ≤ N) (x : Fin N → X) (Θ : Set (CondHypothesis X Y)) :
    minimaxLooRegret x Θ ≤ (Real.log (Fintype.card Y : ℝ) : EReal) := by
  let qUnif : LooLearner N X Y := fun _ _ ↦ uniformSimplex Y
  rw [minimaxLooRegret_def]
  refine iInf_le_of_le qUnif ?_
  rw [worstCaseLooRegret_def, iSup_le_iff]
  intro y
  rw [looRegret_def, sSup_le_iff]
  rintro _ ⟨θ, _, rfl⟩
  dsimp only
  have hN0 : N ≠ 0 := by omega
  have hcard_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_pos : ∀ t : Fin N,
      0 < (qUnif (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) := by
    intro t; simp [qUnif, inv_pos.mpr hcard_pos]
  by_cases hθ0 : ∃ t : Fin N, (θ (x t)).weights (y t) = 0
  · rw [hypLooRegret_eq_bot_of_zero hN0 x y θ qUnif hθ0]; exact bot_le
  · push Not at hθ0
    have hθ_pos : ∀ t : Fin N, 0 < (θ (x t)).weights (y t) := fun t ↦
      lt_of_le_of_ne ((θ (x t)).weights_nonneg (y t)) (hθ0 t).symm
    rw [hypLooRegret_eq_coe_of_pos hN0 x y θ qUnif hθ_pos hq_pos, ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    have hterm : ∀ t : Fin N,
        Real.log ((θ (x t)).weights (y t) / (Fintype.card Y : ℝ)⁻¹) ≤
          Real.log (Fintype.card Y : ℝ) := by
      intro t
      rw [div_inv_eq_mul]
      refine Real.log_le_log (mul_pos (hθ_pos t) hcard_pos) ?_
      nlinarith [stdSimplex_weights_le_one (θ (x t)) (y t)]
    have hsum : ∑ t : Fin N,
        Real.log ((θ (x t)).weights (y t) /
          ((fun (_ : X) (_ : Fin (N - 1) → X × Y) ↦ uniformSimplex Y)
            (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)) ≤
        (N : ℝ) * Real.log (Fintype.card Y : ℝ) := by
      simpa [uniformSimplex_weights_apply] using Finset.sum_le_card_nsmul Finset.univ _ _
        fun t _ ↦ hterm t
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc
      (N : ℝ)⁻¹ * ∑ t : Fin N,
          Real.log ((θ (x t)).weights (y t) /
            ((fun (_ : X) (_ : Fin (N - 1) → X × Y) ↦ uniformSimplex Y)
              (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t))
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * Real.log (Fintype.card Y : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
      _ = Real.log (Fintype.card Y : ℝ) := inv_mul_cancel_left₀ hN_pos.ne' _

/-! ### 2. Deterministic Hypothesis Classes, Realizability, and VC Dimension -/

/-- A conditional hypothesis $p_\theta$ is deterministic if $p_\theta(y \mid x) \in \{0, 1\}$ for
all $x \in X$ and $y \in Y$. -/
def IsDeterministicHyp {X Y : Type*} (θ : CondHypothesis X Y) : Prop :=
  ∀ (x : X) (y : Y), (θ x).weights y = 0 ∨ (θ x).weights y = 1

@[simp]
theorem isDeterministicHyp_iff {X Y : Type*} {θ : CondHypothesis X Y} :
    IsDeterministicHyp θ ↔ ∀ (x : X) (y : Y), (θ x).weights y = 0 ∨ (θ x).weights y = 1 := by rfl

/-- A hypothesis class $\Theta$ is deterministic if every $\theta \in \Theta$ assigns probabilities
in $\{0, 1\}$. -/
def IsDeterministicClass {X Y : Type*} (Θ : Set (CondHypothesis X Y)) : Prop :=
  ∀ θ ∈ Θ, IsDeterministicHyp θ

@[simp]
theorem isDeterministicClass_iff {X Y : Type*} {Θ : Set (CondHypothesis X Y)} :
    IsDeterministicClass Θ ↔ ∀ θ ∈ Θ, IsDeterministicHyp θ := by rfl

/-- An outcome sequence $y^N$ is realizable by $\Theta$ on $x^N$ if
$\prod_{t=1}^N p_\theta(y_t \mid x_t) = 1$ for some $\theta \in \Theta$. -/
def IsRealizable {N : ℕ} {X Y : Type*} (Θ : Set (CondHypothesis X Y))
    (x : Fin N → X) (y : Fin N → Y) : Prop :=
  ∃ θ ∈ Θ, ∏ t : Fin N, (θ (x t)).weights (y t) = 1

@[simp]
theorem isRealizable_iff {N : ℕ} {X Y : Type*} {Θ : Set (CondHypothesis X Y)}
    {x : Fin N → X} {y : Fin N → Y} :
    IsRealizable Θ x y ↔ ∃ θ ∈ Θ, ∏ t : Fin N, (θ (x t)).weights (y t) = 1 := by rfl

/-- Subtype of outcome sequences $y^N : \mathrm{Fin}\,N \to Y$ realizable by $\Theta$ on $x^N$. -/
abbrev RealizableSeq {N : ℕ} {X Y : Type*} (Θ : Set (CondHypothesis X Y)) (x : Fin N → X) :=
  {y : Fin N → Y // IsRealizable Θ x y}

/-- Deterministic hypothesis induced by an ordinary function $f : X \to Y$. -/
def deterministicHypOfFn {X Y : Type*} [Fintype Y] (f : X → Y) : CondHypothesis X Y :=
  fun x ↦ diracSimplex (f x)

theorem deterministicHypOfFn_def {X Y : Type*} [Fintype Y] (f : X → Y) :
    deterministicHypOfFn f = fun x ↦ diracSimplex (f x) := by rfl

@[simp]
theorem deterministicHypOfFn_weights_self {X Y : Type*} [Fintype Y] (f : X → Y) (x : X) :
    (deterministicHypOfFn f x).weights (f x) = 1 :=
  diracSimplex_weights_self (f x)

theorem deterministicHypOfFn_weights_ne {X Y : Type*} [Fintype Y] (f : X → Y) (x : X) {y : Y}
    (hy : y ≠ f x) : (deterministicHypOfFn f x).weights y = 0 :=
  diracSimplex_weights_ne hy

theorem deterministicHypOfFn_weights_apply {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : X → Y) (x : X) (y : Y) :
    (deterministicHypOfFn f x).weights y = if y = f x then 1 else 0 :=
  diracSimplex_weights_apply (f x) y

theorem isDeterministicHyp_deterministicHypOfFn {X Y : Type*} [Fintype Y] (f : X → Y) :
    IsDeterministicHyp (deterministicHypOfFn f) := by
  rw [isDeterministicHyp_iff]
  intro x y
  by_cases h : y = f x
  · subst h; right; exact deterministicHypOfFn_weights_self f x
  · left; exact deterministicHypOfFn_weights_ne f x h

/-- Binary deterministic hypothesis class induced by a set family
$\mathcal{C} \subseteq \mathcal{P}(X)$, mapping $x \in C$ to `true` ($1$) and $x \notin C$ to
`false` ($0$). -/
def indicatorDetClass {X : Type*} (𝒞 : Set (Set X)) : Set (CondHypothesis X Bool) :=
  (fun C : Set X ↦ by classical exact deterministicHypOfFn (fun x ↦ decide (x ∈ C))) '' 𝒞

theorem mem_indicatorDetClass_iff {X : Type*} {𝒞 : Set (Set X)} {θ : CondHypothesis X Bool} :
    θ ∈ indicatorDetClass 𝒞 ↔ ∃ C ∈ 𝒞,
      θ = (by classical exact deterministicHypOfFn (fun x ↦ decide (x ∈ C))) :=
  ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, h.symm⟩, fun ⟨C, hC, h⟩ ↦ ⟨C, hC, h.symm⟩⟩

theorem isDeterministicClass_indicatorDetClass {X : Type*} (𝒞 : Set (Set X)) :
    IsDeterministicClass (indicatorDetClass 𝒞) := by
  rw [isDeterministicClass_iff]
  rintro _ ⟨C, _, rfl⟩
  exact isDeterministicHyp_deterministicHypOfFn _

/-- Positive-label region $\{x \in X \mid p_\theta(\mathrm{true} \mid x) = 1\}$ of a binary
hypothesis $\theta$. -/
def positiveRegion {X : Type*} (θ : CondHypothesis X Bool) : Set X :=
  {x : X | (θ x).weights true = 1}

@[simp]
theorem mem_positiveRegion_iff {X : Type*} {θ : CondHypothesis X Bool} {x : X} :
    x ∈ positiveRegion θ ↔ (θ x).weights true = 1 := by rfl

/-- Family of positive-label subsets induced by a binary hypothesis class $\Theta$. -/
def positiveFamily {X : Type*} (Θ : Set (CondHypothesis X Bool)) : Set (Set X) :=
  positiveRegion '' Θ

@[simp]
theorem mem_positiveFamily_iff {X : Type*} {Θ : Set (CondHypothesis X Bool)} {S : Set X} :
    S ∈ positiveFamily Θ ↔ ∃ θ ∈ Θ, positiveRegion θ = S := by rfl

/-- A binary hypothesis class $\Theta$ has Vapnik–Chervonenkis dimension at most $d$ if its
positive-label set family `positiveFamily Θ` shatters no $(d+1)$-point subset. -/
def HasBinaryVCDimLe {X : Type*} (Θ : Set (CondHypothesis X Bool)) (d : ℕ) : Prop :=
  ProbabilityTheory.HasVCDimLe (positiveFamily Θ) d

@[simp]
theorem hasBinaryVCDimLe_iff {X : Type*} {Θ : Set (CondHypothesis X Bool)} {d : ℕ} :
    HasBinaryVCDimLe Θ d ↔ ProbabilityTheory.HasVCDimLe (positiveFamily Θ) d := by rfl

/-- A binary hypothesis class $\Theta$ has exact finite Vapnik–Chervonenkis dimension
$d \in \mathbb{N}$ if it has VC-dimension at most $d$ and shatters at least one $d$-element
subset of $X$. -/
def HasExactBinaryVCDim {X : Type*} (Θ : Set (CondHypothesis X Bool)) (d : ℕ) : Prop :=
  HasBinaryVCDimLe Θ d ∧
    ∃ S : Finset X, S.card = d ∧ ProbabilityTheory.ShattersSet (positiveFamily Θ) (S : Set X)

@[simp]
theorem hasExactBinaryVCDim_iff {X : Type*} {Θ : Set (CondHypothesis X Bool)} {d : ℕ} :
    HasExactBinaryVCDim Θ d ↔ HasBinaryVCDimLe Θ d ∧
      ∃ S : Finset X, S.card = d ∧
        ProbabilityTheory.ShattersSet (positiveFamily Θ) (S : Set X) := by rfl

/-! ### 3. Featureless Multinomial Setting and Empirical Count Carriers (Section V) -/

/-- Featureless i.i.d. multinomial hypothesis class on an alphabet `Fin m` of size $m$. -/
def multinomialClass (m : ℕ) : Set (CondHypothesis Unit (Fin m)) :=
  Set.range (fun θ : StdSimplex ℝ (Fin m) ↦ fun _ : Unit ↦ θ)

@[simp]
theorem mem_multinomialClass_iff {m : ℕ} {h : CondHypothesis Unit (Fin m)} :
    h ∈ multinomialClass m ↔ ∃ θ : StdSimplex ℝ (Fin m), h = fun _ ↦ θ :=
  ⟨fun ⟨θ, hθ⟩ ↦ ⟨θ, hθ.symm⟩, fun ⟨θ, hθ⟩ ↦ ⟨θ, hθ.symm⟩⟩

/-- Vector $\vec{v} \in \mathbb{N}^m$ of empirical symbol counts summing to $N$. -/
abbrev EmpiricalCountVec (m N : ℕ) := {v : Fin m → ℕ // ∑ j : Fin m, v j = N}

/-- Count-based leave-one-out probability assignment $q(\cdot \mid \vec{e})$ taking a training
count vector $\vec{e}$ of total count $N - 1$ to `Convexity.StdSimplex ℝ (Fin m)`. -/
abbrev MultinomialCountLearner (m N : ℕ) :=
  EmpiricalCountVec m (N - 1) → StdSimplex ℝ (Fin m)

/-- Empirical count vector $\vec{v}$ of a symbol sequence
$y^N : \mathrm{Fin}\,N \to \mathrm{Fin}\,m$. -/
def empiricalCounts {m N : ℕ} (y : Fin N → Fin m) : EmpiricalCountVec m N :=
  ⟨fun j ↦ #{t : Fin N | y t = j}, by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := y) (s := Finset.univ) (t := Finset.univ) (fun t _ ↦ Finset.mem_univ (y t))).symm⟩

@[simp]
theorem empiricalCounts_apply {m N : ℕ} (y : Fin N → Fin m) (j : Fin m) :
    (empiricalCounts y).1 j = #{t : Fin N | y t = j} := by rfl

/-- Training empirical count vector $\vec{v} - \hat{i}_j$ obtained by removing one occurrence of
symbol $j$ from $\vec{v}$ (when $\vec{v}(j) \ge 1$). -/
def subUnitCount {m N : ℕ} (v : EmpiricalCountVec m N) (j : Fin m) (hj : 1 ≤ v.1 j) :
    EmpiricalCountVec m (N - 1) :=
  ⟨fun i ↦ if i = j then v.1 i - 1 else v.1 i, by
    have hsum := v.2
    have hmem : j ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ j
    rw [← Finset.add_sum_erase _ _ hmem] at hsum ⊢
    simp only [↓reduceIte]
    have hcongr : ∑ x ∈ Finset.univ.erase j, (if x = j then v.1 x - 1 else v.1 x) =
        ∑ x ∈ Finset.univ.erase j, v.1 x :=
      Finset.sum_congr rfl fun x hx ↦
        ite_eq_right_iff.mpr fun hxj ↦ (Finset.ne_of_mem_erase hx hxj).elim
    rw [hcongr]
    omega⟩

@[simp]
theorem subUnitCount_apply {m N : ℕ} (v : EmpiricalCountVec m N) (j : Fin m) (hj : 1 ≤ v.1 j)
    (i : Fin m) : (subUnitCount v j hj).1 i = if i = j then v.1 i - 1 else v.1 i := by rfl

/-- Full empirical count vector $\vec{e} + \hat{i}_j$ obtained by adding one occurrence of symbol
$j$ to a training count vector $\vec{e}$ of total count $k$. -/
def addUnitCount {m k : ℕ} (e : EmpiricalCountVec m k) (j : Fin m) :
    EmpiricalCountVec m (k + 1) :=
  ⟨fun i ↦ if i = j then e.1 i + 1 else e.1 i, by
    have hsum := e.2
    have hmem : j ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ j
    rw [← Finset.add_sum_erase _ _ hmem] at hsum ⊢
    simp only [↓reduceIte]
    have hcongr : ∑ x ∈ Finset.univ.erase j, (if x = j then e.1 x + 1 else e.1 x) =
        ∑ x ∈ Finset.univ.erase j, e.1 x :=
      Finset.sum_congr rfl fun x hx ↦
        ite_eq_right_iff.mpr fun hxj ↦ (Finset.ne_of_mem_erase hx hxj).elim
    rw [hcongr]
    omega⟩

@[simp]
theorem addUnitCount_apply {m k : ℕ} (e : EmpiricalCountVec m k) (j : Fin m) (i : Fin m) :
    (addUnitCount e j).1 i = if i = j then e.1 i + 1 else e.1 i := by rfl

/-- Multinomial count-form leave-one-out regret (Equation 3):
$R_{\mathrm{loo}}(\vec{v}, q) = \sum_{j=0}^{m-1} \frac{\vec{v}(j)}{N}
\log \frac{\vec{v}(j)/N}{q(j \mid \vec{v} - \hat{i}_j)}$, taking value `⊤` when
$q(j \mid \vec{v} - \hat{i}_j) = 0$ for some symbol $j$ with $\vec{v}(j) \ge 1$. -/
def multinomialLooRegret {m N : ℕ} (v : EmpiricalCountVec m N)
    (q : MultinomialCountLearner m N) : EReal :=
  let _ := Classical.propDecidable
  if N = 0 then 0
  else if ∃ (j : Fin m) (hj : 1 ≤ v.1 j), (q (subUnitCount v j hj)).weights j = 0 then ⊤
  else ((∑ j : Fin m,
    if hj : 1 ≤ v.1 j then
      ((v.1 j : ℝ) / (N : ℝ)) *
        Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q (subUnitCount v j hj)).weights j)
    else 0) : EReal)

theorem multinomialLooRegret_eq_top {m N : ℕ} (hN : N ≠ 0) (v : EmpiricalCountVec m N)
    (q : MultinomialCountLearner m N)
    (hq : ∃ (j : Fin m) (hj : 1 ≤ v.1 j), (q (subUnitCount v j hj)).weights j = 0) :
    multinomialLooRegret v q = ⊤ := by
  classical
  simp [multinomialLooRegret, hN, hq]

theorem multinomialLooRegret_eq_coe {m N : ℕ} (hN : N ≠ 0) (v : EmpiricalCountVec m N)
    (q : MultinomialCountLearner m N)
    (hq : ∀ (j : Fin m) (hj : 1 ≤ v.1 j), 0 < (q (subUnitCount v j hj)).weights j) :
    multinomialLooRegret v q = ((∑ j : Fin m,
      if hj : 1 ≤ v.1 j then
        ((v.1 j : ℝ) / (N : ℝ)) *
          Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q (subUnitCount v j hj)).weights j)
      else 0) : EReal) := by
  classical
  have hq0 : ¬∃ (j : Fin m) (hj : 1 ≤ v.1 j), (q (subUnitCount v j hj)).weights j = 0 := by
    rintro ⟨j, hj, h0⟩; exact (ne_of_gt (hq j hj)) h0
  dsimp only [multinomialLooRegret]
  split_ifs with h1
  · exact (hN h1).elim
  · norm_cast

/-- Worst-case multinomial count regret $\max_{\vec{v}} R_{\mathrm{loo}}(\vec{v}, q)$. -/
def multinomialWorstRegret (m N : ℕ) (q : MultinomialCountLearner m N) : EReal :=
  ⨆ v : EmpiricalCountVec m N, multinomialLooRegret v q

theorem multinomialWorstRegret_def (m N : ℕ) (q : MultinomialCountLearner m N) :
    multinomialWorstRegret m N q = ⨆ v : EmpiricalCountVec m N, multinomialLooRegret v q := by rfl

/-- Minimax multinomial leave-one-out regret
$R^*_{\mathrm{loo}} = \inf_q \sup_{\vec{v}} R_{\mathrm{loo}}(\vec{v}, q)$ in `EReal`. -/
def multinomialMinimaxRegret (m N : ℕ) : EReal :=
  ⨅ q : MultinomialCountLearner m N, multinomialWorstRegret m N q

theorem multinomialMinimaxRegret_def (m N : ℕ) :
    multinomialMinimaxRegret m N =
      ⨅ q : MultinomialCountLearner m N, multinomialWorstRegret m N q := by rfl

/-- Real-valued minimax multinomial leave-one-out regret `R*_{loo}`. -/
def multinomialMinimaxRegretReal (m N : ℕ) : ℝ :=
  (multinomialMinimaxRegret m N).toReal

theorem multinomialMinimaxRegretReal_def (m N : ℕ) :
    multinomialMinimaxRegretReal m N = (multinomialMinimaxRegret m N).toReal := by rfl

/-- Linear shrinkage (modified add-$1$) probability assignment of Theorem 3:
$q_{\vec{e}}(j) = \hat{\theta}_j + \frac{1}{N - 1}(1 - m \hat{\theta}_j)$ where
$\hat{\theta}_j = \frac{\vec{e}(j)}{N - 1}$, valid on `Convexity.StdSimplex ℝ (Fin m)` whenever
$m \ge 1$ and $N \ge m + 1$. -/
def modifiedAddOneLearner {m N : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N) :
    MultinomialCountLearner m N :=
  fun e ↦
    have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
      have : 1 ≤ N - 1 := by omega
      exact Nat.cast_pos.mpr this
    have hle : (m : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ N - 1)
    mkStdSimplex
      (fun j ↦ (e.1 j : ℝ) / ((N - 1 : ℕ) : ℝ) +
        (1 - (m : ℝ) * ((e.1 j : ℝ) / ((N - 1 : ℕ) : ℝ))) / ((N - 1 : ℕ) : ℝ))
      (fun j ↦ by
        have he_nonneg : (0 : ℝ) ≤ (e.1 j : ℝ) := Nat.cast_nonneg _
        have hfactor : 0 ≤ 1 - (m : ℝ) / ((N - 1 : ℕ) : ℝ) := by
          rw [sub_nonneg, div_le_one hN1]; exact hle
        have hrewrite :
            (e.1 j : ℝ) / ((N - 1 : ℕ) : ℝ) +
              (1 - (m : ℝ) * ((e.1 j : ℝ) / ((N - 1 : ℕ) : ℝ))) / ((N - 1 : ℕ) : ℝ) =
            ((e.1 j : ℝ) / ((N - 1 : ℕ) : ℝ)) * (1 - (m : ℝ) / ((N - 1 : ℕ) : ℝ)) +
              1 / ((N - 1 : ℕ) : ℝ) := by ring
        rw [hrewrite]
        positivity)
      (by
        have _ := hm
        have hsum_nat : (∑ j : Fin m, (e.1 j : ℝ)) = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast e.2
        have hsum_hat : ∑ j : Fin m, (e.1 j : ℝ) / ((N - 1 : ℕ) : ℝ) = 1 := by
          rw [← Finset.sum_div, hsum_nat, div_self hN1.ne']
        have hrew : ∀ x : Fin m,
            (e.1 x : ℝ) / ((N - 1 : ℕ) : ℝ) +
              (1 - (m : ℝ) * ((e.1 x : ℝ) / ((N - 1 : ℕ) : ℝ))) / ((N - 1 : ℕ) : ℝ) =
            (1 - (m : ℝ) / ((N - 1 : ℕ) : ℝ)) * ((e.1 x : ℝ) / ((N - 1 : ℕ) : ℝ)) +
              1 / ((N - 1 : ℕ) : ℝ) := fun x ↦ by ring
        simp_rw [hrew]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_hat]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN1.ne']
        ring)

@[simp]
theorem modifiedAddOneLearner_weights_apply {m N : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N)
    (e : EmpiricalCountVec m (N - 1)) (j : Fin m) :
    (modifiedAddOneLearner hm hN e).weights j =
      (e.1 j : ℝ) / ((N - 1 : ℕ) : ℝ) +
        (1 - (m : ℝ) * ((e.1 j : ℝ) / ((N - 1 : ℕ) : ℝ))) / ((N - 1 : ℕ) : ℝ) := by
  simp [modifiedAddOneLearner]

/-! ### 4. One-Inclusion Graphs, Hypergraphs, and Canonical Hypothesis Families (Sections VI–IX) -/

/-- The one-inclusion graph of a hypothesis class $\Theta$ on $x^N$ (Haussler–Littlestone–Warmuth
1994; Section VI): vertices are realizable outcome sequences `RealizableSeq Θ x`, and two nodes are
adjacent iff they differ on exactly one coordinate (`hammingDist u.1 v.1 = 1`). -/
def oneInclusionGraph {N : ℕ} {X Y : Type*} [DecidableEq Y]
    (Θ : Set (CondHypothesis X Y)) (x : Fin N → X) : SimpleGraph (RealizableSeq Θ x) where
  Adj u v := hammingDist u.1 v.1 = 1
  symm := ⟨fun _ _ h ↦ by rwa [hammingDist_comm]⟩
  loopless := ⟨fun u h ↦ by simp [hammingDist_self] at h⟩

@[simp]
theorem oneInclusionGraph_adj {N : ℕ} {X Y : Type*} [DecidableEq Y]
    {Θ : Set (CondHypothesis X Y)} {x : Fin N → X} {u v : RealizableSeq Θ x} :
    (oneInclusionGraph Θ x).Adj u v ↔ hammingDist u.1 v.1 = 1 := by rfl

/-- One-inclusion hypergraph on a vertex set $W \subseteq (\mathrm{Fin}\,N \to \mathrm{Fin}\,m)$
(Daniely–Shalev-Shwartz 2014; Section VII): vertices are sequences in $W$, and hyperedges are
all fibers $e = \{y \in W \mid y_{\setminus t} = u\}$ of cardinality at least $2$. -/
def oneInclusionHypergraphOfSet {N m : ℕ} (W : Set (Fin N → Fin m)) :
    Hypergraph (Fin N → Fin m) where
  vertexSet := W
  edgeSet := {e : Set (Fin N → Fin m) |
    e ⊆ W ∧ 2 ≤ e.ncard ∧ ∃ (t : Fin N) (u : Fin (N - 1) → Fin m),
      e = {y ∈ W | leaveOneOut y t = u}}
  subset_vertexSet_of_mem_edgeSet' _ he := he.1

@[simp]
theorem oneInclusionHypergraphOfSet_vertexSet {N m : ℕ} (W : Set (Fin N → Fin m)) :
    V(oneInclusionHypergraphOfSet W) = W := by rfl

theorem mem_oneInclusionHypergraphOfSet_edgeSet {N m : ℕ} {W : Set (Fin N → Fin m)}
    {e : Set (Fin N → Fin m)} :
    e ∈ E(oneInclusionHypergraphOfSet W) ↔
      e ⊆ W ∧ 2 ≤ e.ncard ∧ ∃ (t : Fin N) (u : Fin (N - 1) → Fin m),
        e = {y ∈ W | leaveOneOut y t = u} := by rfl

/-- One-inclusion hypergraph of a multiclass hypothesis class $\Theta$ on $x^N$. -/
def oneInclusionHypergraph {N m : ℕ} {X : Type*}
    (Θ : Set (CondHypothesis X (Fin m))) (x : Fin N → X) : Hypergraph (Fin N → Fin m) :=
  oneInclusionHypergraphOfSet {y : Fin N → Fin m | IsRealizable Θ x y}

theorem oneInclusionHypergraph_def {N m : ℕ} {X : Type*}
    (Θ : Set (CondHypothesis X (Fin m))) (x : Fin N → X) :
    oneInclusionHypergraph Θ x =
      oneInclusionHypergraphOfSet {y : Fin N → Fin m | IsRealizable Θ x y} := by rfl

/-- Average vertex degree $\frac{1}{|V(H)|} \sum_{v \in V(H)} \deg_H(v)$ of a finite hypergraph
$H$ (`0` on the empty vertex set). -/
def hypergraphAvgDegree {V : Type*} (H : Hypergraph V) : ℝ :=
  let _ := Classical.propDecidable
  if hfin : (V(H)).Finite then
    if hfin.toFinset.card = 0 then 0
    else (∑ v ∈ hfin.toFinset, (H.degree v : ℝ)) / (hfin.toFinset.card : ℝ)
  else 0

theorem hypergraphAvgDegree_of_finite {V : Type*} (H : Hypergraph V) (hfin : (V(H)).Finite) :
    hypergraphAvgDegree H =
      if hfin.toFinset.card = 0 then 0
      else (∑ v ∈ hfin.toFinset, (H.degree v : ℝ)) / (hfin.toFinset.card : ℝ) := by
  classical
  simp [hypergraphAvgDegree, hfin]

/-- $1$-dimensional barrier threshold hypothesis class on $\mathbb{R}$ (Section VI, Figure 1):
$p_\theta(\mathrm{true} \mid x) = 1$ iff $x > \theta$, and $p_\theta(\mathrm{false} \mid x) = 1$
iff $x \le \theta$. -/
def barrierThresholdClass : Set (CondHypothesis ℝ Bool) :=
  Set.range fun θ : ℝ ↦ by
    classical
    exact deterministicHypOfFn (fun x : ℝ ↦ decide (θ < x))

theorem mem_barrierThresholdClass_iff {h : CondHypothesis ℝ Bool} :
    h ∈ barrierThresholdClass ↔ ∃ θ : ℝ,
      h = (by classical exact deterministicHypOfFn (fun x : ℝ ↦ decide (θ < x))) :=
  ⟨fun ⟨θ, hθ⟩ ↦ ⟨θ, hθ.symm⟩, fun ⟨θ, hθ⟩ ↦ ⟨θ, hθ.symm⟩⟩

/-- The "$d$-unique-values" deterministic hypothesis class on $[0, 1]$ (Section VI, Figure 2 and
Theorem 7): each $\theta : \mathrm{Fin}\,d \to [0, 1]$ assigns `true` ($1$) iff
$x \in \{\theta_1, \dots, \theta_d\}$. -/
def dUniqueValuesClass (d : ℕ) : Set (CondHypothesis (Set.Icc (0 : ℝ) 1) Bool) :=
  Set.range fun θ : Fin d → Set.Icc (0 : ℝ) 1 ↦ by
    classical
    exact deterministicHypOfFn (fun x ↦ decide (∃ i : Fin d, x = θ i))

theorem mem_dUniqueValuesClass_iff {d : ℕ}
    {h : CondHypothesis (Set.Icc (0 : ℝ) 1) Bool} :
    h ∈ dUniqueValuesClass d ↔ ∃ θ : Fin d → Set.Icc (0 : ℝ) 1,
      h = (by classical exact deterministicHypOfFn (fun x ↦ decide (∃ i : Fin d, x = θ i))) :=
  ⟨fun ⟨θ, hθ⟩ ↦ ⟨θ, hθ.symm⟩, fun ⟨θ, hθ⟩ ↦ ⟨θ, hθ.symm⟩⟩

/-- The "$1$-unique-value" deterministic hypothesis class on an arbitrary feature space $X$
(Section IX, Theorem 10): each $\theta \in X$ assigns `true` ($1$) iff $x = \theta$. -/
def oneUniqueValueClass (X : Type*) : Set (CondHypothesis X Bool) :=
  Set.range fun θ : X ↦ by
    classical
    exact deterministicHypOfFn (fun x : X ↦ decide (x = θ))

theorem mem_oneUniqueValueClass_iff {X : Type*} {h : CondHypothesis X Bool} :
    h ∈ oneUniqueValueClass X ↔ ∃ θ : X,
      h = (by classical exact deterministicHypOfFn (fun x : X ↦ decide (x = θ))) :=
  ⟨fun ⟨θ, hθ⟩ ↦ ⟨θ, hθ.symm⟩, fun ⟨θ, hθ⟩ ↦ ⟨θ, hθ.symm⟩⟩

/-- Two-group probabilistic hypothesis class induced by a partition set family
$\mathcal{G} \subseteq \mathcal{P}(X)$ on an outcome space $Y$ (Section VIII, Theorem 9): each
hypothesis chooses a group indicator $G \in \mathcal{G}$ and two outcome distributions
$p_0, p_1 \in \Delta_Y$, assigning $p_1$ on $G$ and $p_0$ on $G^c$. -/
def twoGroupProbClass {X Y : Type*} (𝒢 : Set (Set X)) : Set (CondHypothesis X Y) :=
  {θ : CondHypothesis X Y | ∃ G ∈ 𝒢, ∃ (p₀ p₁ : StdSimplex ℝ Y),
    θ = fun x ↦ by classical exact if x ∈ G then p₁ else p₀}

@[simp]
theorem mem_twoGroupProbClass_iff {X Y : Type*} {𝒢 : Set (Set X)} {θ : CondHypothesis X Y} :
    θ ∈ twoGroupProbClass 𝒢 ↔ ∃ G ∈ 𝒢, ∃ (p₀ p₁ : StdSimplex ℝ Y),
      θ = fun x ↦ by classical exact if x ∈ G then p₁ else p₀ := by rfl

/-- Maximum joint likelihood $\sup_{\theta \in \Theta} \prod_{t=1}^N p_\theta(y_t \mid x_t)$ of a
sequence $(x^N, y^N)$ under a hypothesis class $\Theta$. -/
def maxJointLikelihood {N : ℕ} {X Y : Type*} (Θ : Set (CondHypothesis X Y))
    (x : Fin N → X) (y : Fin N → Y) : ℝ :=
  sSup ((fun θ : CondHypothesis X Y ↦ ∏ t : Fin N, (θ (x t)).weights (y t)) '' Θ)

theorem maxJointLikelihood_def {N : ℕ} {X Y : Type*} (Θ : Set (CondHypothesis X Y))
    (x : Fin N → X) (y : Fin N → Y) :
    maxJointLikelihood Θ x y =
      sSup ((fun θ : CondHypothesis X Y ↦ ∏ t : Fin N, (θ (x t)).weights (y t)) '' Θ) := by rfl

/-- Test-sample likelihood $\sup \{ p_\theta(y_N \mid x_N) \mid \theta \in \Theta \text{ maximizes }
p_\theta(y^N \mid x^N) \}$ at an $\arg\max$ hypothesis $\hat{\theta}(z^N)$ when the maximum joint
likelihood is attained (`sections/pNMLs_comparison.tex`, Equation 4). -/
def mleTestProb {n : ℕ} {X Y : Type*} (Θ : Set (CondHypothesis X Y))
    (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y) : ℝ :=
  sSup ((fun θ : CondHypothesis X Y ↦ (θ (x (Fin.last n))).weights (y (Fin.last n))) ''
    {θ ∈ Θ | ∏ t : Fin (n + 1), (θ (x t)).weights (y t) = maxJointLikelihood Θ x y})

theorem mleTestProb_def {n : ℕ} {X Y : Type*} (Θ : Set (CondHypothesis X Y))
    (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y) :
    mleTestProb Θ x y =
      sSup ((fun θ : CondHypothesis X Y ↦ (θ (x (Fin.last n))).weights (y (Fin.last n))) ''
        {θ ∈ Θ | ∏ t : Fin (n + 1), (θ (x t)).weights (y t) = maxJointLikelihood Θ x y}) := by rfl

/-- Predictive Normalized Maximum Likelihood (`pNML`, Equation 4 in `pNMLs_comparison.tex`),
dividing $p_{\hat{\theta}(z^N)}(y_N \mid x_N)$ by the sum over $\tilde{y}_N$ of
$p_{\hat{\theta}(\tilde{z}^N)}(\tilde{y}_N \mid x_N)$ at the final test coordinate. -/
def pNMLProb {n : ℕ} {X Y : Type*} [Fintype Y] (Θ : Set (CondHypothesis X Y))
    (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y) (yTest : Y) : ℝ :=
  let yMod : Y → (Fin (n + 1) → Y) := fun y' t ↦ if t = Fin.last n then y' else y t
  mleTestProb Θ x (yMod yTest) / ∑ y' : Y, mleTestProb Θ x (yMod y')

theorem pNMLProb_def {n : ℕ} {X Y : Type*} [Fintype Y] (Θ : Set (CondHypothesis X Y))
    (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y) (yTest : Y) :
    pNMLProb Θ x y yTest =
      let yMod : Y → (Fin (n + 1) → Y) := fun y' t ↦ if t = Fin.last n then y' else y t
      mleTestProb Θ x (yMod yTest) / ∑ y' : Y, mleTestProb Θ x (yMod y') := by rfl

/-- Individual test-point log-regret of `pNML`:
$\log (p_{\hat{\theta}(z^N)}(y_N \mid x_N) / q_{\mathrm{pNML}}(y_N \mid x_N; z^{N-1}))$. -/
def pNMLRegret {n : ℕ} {X Y : Type*} [Fintype Y] (Θ : Set (CondHypothesis X Y))
    (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y) : ℝ :=
  Real.log (mleTestProb Θ x y / pNMLProb Θ x y (y (Fin.last n)))

theorem pNMLRegret_def {n : ℕ} {X Y : Type*} [Fintype Y] (Θ : Set (CondHypothesis X Y))
    (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y) :
    pNMLRegret Θ x y = Real.log (mleTestProb Θ x y / pNMLProb Θ x y (y (Fin.last n))) := by rfl

/-- Second Predictive Normalized Maximum Likelihood variant (`pNML-2`, Equation 6 in
`pNMLs_comparison.tex`), dividing $\max_\theta p_\theta(y^N \mid x^N)$ by the sum over
$\tilde{y}_N$ of $\max_\theta p_\theta(\tilde{y}^N \mid x^N)$. -/
def pNML2Prob {n : ℕ} {X Y : Type*} [Fintype Y] (Θ : Set (CondHypothesis X Y))
    (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y) (yTest : Y) : ℝ :=
  let yMod : Y → (Fin (n + 1) → Y) := fun y' t ↦ if t = Fin.last n then y' else y t
  maxJointLikelihood Θ x (yMod yTest) / ∑ y' : Y, maxJointLikelihood Θ x (yMod y')

theorem pNML2Prob_def {n : ℕ} {X Y : Type*} [Fintype Y] (Θ : Set (CondHypothesis X Y))
    (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y) (yTest : Y) :
    pNML2Prob Θ x y yTest =
      let yMod : Y → (Fin (n + 1) → Y) := fun y' t ↦ if t = Fin.last n then y' else y t
      maxJointLikelihood Θ x (yMod yTest) / ∑ y' : Y, maxJointLikelihood Θ x (yMod y') := by rfl

/-- Full-sequence permutation log-regret of `pNML-2`:
$\log (\max_{\theta \in \Theta} p_\theta(y^N \mid x^N) /
q_{\mathrm{pNML\text{-}2}}(y_N \mid x_N; z^{N-1}))$. -/
def pNML2Regret {n : ℕ} {X Y : Type*} [Fintype Y] (Θ : Set (CondHypothesis X Y))
    (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y) : ℝ :=
  Real.log (maxJointLikelihood Θ x y / pNML2Prob Θ x y (y (Fin.last n)))

theorem pNML2Regret_def {n : ℕ} {X Y : Type*} [Fintype Y] (Θ : Set (CondHypothesis X Y))
    (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y) :
    pNML2Regret Θ x y =
      Real.log (maxJointLikelihood Θ x y / pNML2Prob Θ x y (y (Fin.last n))) := by rfl

end Papers.arxiv_2511_12718
