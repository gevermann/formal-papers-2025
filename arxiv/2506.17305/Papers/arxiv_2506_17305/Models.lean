module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinesha Peiris, Nadezda Sukhorukova, Julien
   Ugon, "KKT-based optimality conditions for neural network approximation", arXiv:2506.17305,
   https://arxiv.org/abs/2506.17305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Monoid

/-!
# Neural Network Approximation Models and Smooth Epigraph Reformulations

Formalization of Section 2 and the active-set partitions of Section 3 of Vinesha Peiris, Nadezda
Sukhorukova, and Julien Ugon,
*KKT-based optimality conditions for neural network approximation* (`arXiv:2506.17305v1`):

1. **Feedforward prototypes & `NeuralNetwork.ANN` bridges**: no-hidden-layer
   and single-hidden-layer prototypes, Remark 2.1 specialization, and
   bridges to `NeuralNetwork.AffineLayer`, `NeuralNetwork.ANNChain`, and `NeuralNetwork.ANN`.
2. **Uniform ($L_\infty$) and Manhattan ($L_1$) empirical loss functions**: nonsmooth
objectives, Remark 2.3 quasiconvexity for monotone or
   antitone activations without hidden layers, and residual partitions into positive, negative,
   and inactive/zero index sets.
3. **Smooth epigraph reformulations**: `Optimization.NonlinearProgram` instances
   (`\label{eq:free_disc_uniform}`–`\label{eq:free_disc_c0nstraints_uniform}` and
   `\label{eq:free_disc_l11}`–`\label{eq:free_disc_c0nstraints_l11}`), and exact equivalence of
   nonsmooth and smooth global and local minimizers.

## Main declarations

- `Papers.arxiv_2506_17305.Param0`, `Papers.arxiv_2506_17305.Param1`,
  `Papers.arxiv_2506_17305.evalNoHidden`, `Papers.arxiv_2506_17305.evalSingleHidden`,
  `Papers.arxiv_2506_17305.evalSingleHidden_one_eq_evalNoHidden`,
  `Papers.arxiv_2506_17305.toNoHiddenANN`, `Papers.arxiv_2506_17305.toSingleHiddenANN`.
- `Papers.arxiv_2506_17305.uniformLoss`, `Papers.arxiv_2506_17305.manhattanLoss`,
  `Papers.arxiv_2506_17305.uniformPosSet`, `Papers.arxiv_2506_17305.uniformNegSet`,
  `Papers.arxiv_2506_17305.uniformPosSet_eq_filter_pos`,
  `Papers.arxiv_2506_17305.uniformNegSet_eq_filter_neg`,
  `Papers.arxiv_2506_17305.posSet`, `Papers.arxiv_2506_17305.negSet`,
  `Papers.arxiv_2506_17305.zeroSet`.
- `Papers.arxiv_2506_17305.uniformNoHiddenNLP`,
  `Papers.arxiv_2506_17305.uniformSingleHiddenNLP`,
  `Papers.arxiv_2506_17305.manhattanNoHiddenNLP`,
  `Papers.arxiv_2506_17305.manhattanSingleHiddenNLP`.
- `Papers.arxiv_2506_17305.uniformNoHidden_isGlobalMin_iff`,
  `Papers.arxiv_2506_17305.uniformSingleHidden_isGlobalMin_iff`,
  `Papers.arxiv_2506_17305.manhattanNoHidden_isGlobalMin_iff`,
  `Papers.arxiv_2506_17305.manhattanSingleHidden_isGlobalMin_iff`,
  `Papers.arxiv_2506_17305.uniformNoHidden_isLocalMinOn_iff`,
  `Papers.arxiv_2506_17305.uniformSingleHidden_isLocalMinOn_iff`,
  `Papers.arxiv_2506_17305.manhattanNoHidden_isLocalMinOn_iff`,
  `Papers.arxiv_2506_17305.manhattanSingleHidden_isLocalMinOn_iff`.
- `Papers.arxiv_2506_17305.uniformNoHidden_quasiconvexOn_of_monotone`,
  `Papers.arxiv_2506_17305.uniformNoHidden_quasiconvexOn_of_antitone`.

## Source correspondence

- `\label{eq:nolayer}` and Remark 2.1: `Param0`, `evalNoHidden`,
  `evalSingleHidden_one_eq_evalNoHidden`, `toNoHiddenANN`, `realize_toNoHiddenANN`.
- `\label{eq:singlelayer}`: `Param1`, `evalSingleHidden`, `toSingleHiddenANN`,
  `realize_toSingleHiddenANN`.
- `\label{eq:free_disc}`–`\label{eq:free_disc_c0nstraints_uniform}` and Remark 2.3
  (`ArxivCOT.tex` lines 187–189): `uniformLoss`, `uniformNoHiddenNLP`, `uniformSingleHiddenNLP`,
  `uniformNoHidden_isGlobalMin_iff`, `uniformSingleHidden_isGlobalMin_iff`,
  `uniformNoHidden_isLocalMinOn_iff`, `uniformSingleHidden_isLocalMinOn_iff`,
  `uniformNoHidden_quasiconvexOn_of_monotone`, `uniformNoHidden_quasiconvexOn_of_antitone`.
- `\label{eq:free_discl1}`–`\label{eq:free_disc_c0nstraints_l11}`: `manhattanLoss`,
  `manhattanNoHiddenNLP`, `manhattanSingleHiddenNLP`, `manhattanNoHidden_isGlobalMin_iff`,
  `manhattanSingleHidden_isGlobalMin_iff`, `manhattanNoHidden_isLocalMinOn_iff`,
  `manhattanSingleHidden_isLocalMinOn_iff`.
- Section 3 (`ArxivCOT.tex` lines 233–236): `uniformPosSet_eq_filter_pos`,
  `uniformNegSet_eq_filter_neg`.

## Formalization notes

See `Papers/arxiv_2506_17305/README.md` (`## Formalization Notes`) for Section 3 notes.
-/

@[expose] public section

open Filter Set Topology BigOperators
open NeuralNetwork Optimization

namespace Papers.arxiv_2506_17305

/-! ### 1. Neural Network Prototypes and `NeuralNetwork.ANN` Bridges -/

/-- Decision-variable space `(w, w₀)` in `ℝ^d × ℝ` for a neural network with no hidden layer
(`\label{eq:nolayer}`, with output weight normalized to `a₁ = 1`). -/
abbrev Param0 (d : ℕ) : Type := (Fin d → ℝ) × ℝ

/-- Decision-variable space `((w, w₀), a)` in `((Fin n → Fin d → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)`
for a neural network with one hidden layer of width `n`. -/
abbrev Param1 (d n : ℕ) : Type := ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)

/-- Pre-activation affine functional `⟨w, x⟩ + w₀` for a no-hidden-layer network. -/
def affineNoHidden {d : ℕ} (p : Param0 d) (x : Fin d → ℝ) : ℝ :=
  (∑ k : Fin d, p.1 k * x k) + p.2

@[simp, grind =]
lemma affineNoHidden_apply {d : ℕ} (p : Param0 d) (x : Fin d → ℝ) :
    affineNoHidden p x = (∑ k : Fin d, p.1 k * x k) + p.2 := rfl

/-- Evaluation `σ(⟨w, x⟩ + w₀)` of a neural network with no hidden layer. -/
def evalNoHidden {d : ℕ} (σ : ℝ → ℝ) (p : Param0 d) (x : Fin d → ℝ) : ℝ :=
  σ (affineNoHidden p x)

@[simp, grind =]
lemma evalNoHidden_apply {d : ℕ} (σ : ℝ → ℝ) (p : Param0 d) (x : Fin d → ℝ) :
    evalNoHidden σ p x = σ (affineNoHidden p x) := rfl

/-- Equivalence between `Param0 d` and `NeuralNetwork.AffineLayer d 1`. -/
def noHiddenLayerEquiv (d : ℕ) : Param0 d ≃ AffineLayer d 1 where
  toFun p := ⟨Matrix.of fun _ k ↦ p.1 k, fun _ ↦ p.2⟩
  invFun L := (fun k ↦ L.weight 0 k, L.bias 0)
  left_inv p := by ext <;> rfl
  right_inv L := by
    ext i j
    · fin_cases i; rfl
    · fin_cases i; rfl

/-- Canonical `NeuralNetwork.ANN` associated with `p : Param0 d`. -/
def toNoHiddenANN {d : ℕ} (p : Param0 d) : ANN :=
  ANN.single (noHiddenLayerEquiv d p)

/-- `evalNoHidden` equals `σ` composed with the realization of `toNoHiddenANN p`. -/
theorem realize_toNoHiddenANN {d : ℕ} (σ : ℝ → ℝ) (p : Param0 d) (x : Fin d → ℝ) :
    σ ((toNoHiddenANN p).realize σ x ⟨0, Nat.zero_lt_one⟩) = evalNoHidden σ p x := by
  simp [toNoHiddenANN, noHiddenLayerEquiv, Matrix.mulVec, dotProduct]

/-- Pre-activation affine functional `⟨w^j, x⟩ + w₀^j` for the `j`-th hidden unit. -/
def affineHiddenUnit {d n : ℕ} (p : Param1 d n) (j : Fin n) (x : Fin d → ℝ) : ℝ :=
  (∑ k : Fin d, p.1.1 j k * x k) + p.1.2 j

@[simp, grind =]
lemma affineHiddenUnit_apply {d n : ℕ} (p : Param1 d n) (j : Fin n) (x : Fin d → ℝ) :
    affineHiddenUnit p j x = (∑ k : Fin d, p.1.1 j k * x k) + p.1.2 j := rfl

/-- Evaluation `∑ j, a_j σ(⟨w^j, x⟩ + w₀^j)` of a single-hidden-layer neural network. -/
def evalSingleHidden {d n : ℕ} (σ : ℝ → ℝ) (p : Param1 d n) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin n, p.2 j * σ (affineHiddenUnit p j x)

@[simp, grind =]
lemma evalSingleHidden_apply {d n : ℕ} (σ : ℝ → ℝ) (p : Param1 d n) (x : Fin d → ℝ) :
    evalSingleHidden σ p x = ∑ j : Fin n, p.2 j * σ (affineHiddenUnit p j x) := rfl

/-- Remark 2.1 (`ArxivCOT.tex` lines 134–136): for `n = 1` hidden unit with output weight `a₁`,
`evalSingleHidden` reduces to `evalNoHidden` with scaled activation `a₁ • σ`
(and to `evalNoHidden σ` when `a₁ = 1`). -/
theorem evalSingleHidden_one_eq_evalNoHidden {d : ℕ} (σ : ℝ → ℝ) (w : Fin d → ℝ) (w₀ a₁ : ℝ)
    (x : Fin d → ℝ) :
    evalSingleHidden σ (((fun _ ↦ w, fun _ ↦ w₀), fun _ ↦ a₁) : Param1 d 1) x =
      evalNoHidden (fun t ↦ a₁ * σ t) (w, w₀) x := by
  simp [evalSingleHidden, evalNoHidden, affineHiddenUnit, affineNoHidden]

/-- Equivalence between `Param1 d n` and a hidden `AffineLayer d n` together with output weights
`Fin n → ℝ`. -/
def singleHiddenLayerEquiv (d n : ℕ) : Param1 d n ≃ AffineLayer d n × (Fin n → ℝ) where
  toFun p := (⟨Matrix.of p.1.1, p.1.2⟩, p.2)
  invFun q := ((fun j k ↦ q.1.weight j k, q.1.bias), q.2)
  left_inv p := by ext <;> rfl
  right_inv q := by
    ext j k
    · rfl
    · rfl
    · rfl

/-- Canonical one-hidden-layer `NeuralNetwork.ANN` (`hiddenLength = 1`, zero output bias)
associated with `p : Param1 d n`. -/
def toSingleHiddenANN {d n : ℕ} (p : Param1 d n) : ANN :=
  let L₁ : AffineLayer d n := ⟨Matrix.of p.1.1, p.1.2⟩
  let L₂ : AffineLayer n 1 := ⟨Matrix.of fun _ j ↦ p.2 j, 0⟩
  ⟨d, 1, ANNChain.cons L₁ (ANNChain.single L₂)⟩

/-- `evalSingleHidden` agrees identically with `NeuralNetwork.ANN.realize` on
`toSingleHiddenANN p`. -/
theorem realize_toSingleHiddenANN {d n : ℕ} (σ : ℝ → ℝ) (p : Param1 d n) (x : Fin d → ℝ) :
    (toSingleHiddenANN p).realize σ x ⟨0, Nat.zero_lt_one⟩ = evalSingleHidden σ p x := by
  simp [toSingleHiddenANN, Matrix.mulVec, dotProduct]

/-! ### 2. Empirical Losses and Residual Index Partitions -/

/-- Uniform ($L_\infty$) empirical loss `max_{i ∈ Fin N} |y_hat i - y i|`. -/
noncomputable def uniformLoss {N : ℕ} (yhat y : Fin N → ℝ) : ℝ :=
  ⨆ i : Fin N, |yhat i - y i|

/-- Manhattan ($L_1$) empirical loss `∑ i, |y_hat i - y i|`. -/
def manhattanLoss {N : ℕ} (yhat y : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, |yhat i - y i|

lemma manhattanLoss_def {N : ℕ} (yhat y : Fin N → ℝ) :
    manhattanLoss yhat y = ∑ i : Fin N, |yhat i - y i| := rfl

lemma uniformLoss_nonneg {N : ℕ} [Nonempty (Fin N)] (yhat y : Fin N → ℝ) :
    0 ≤ uniformLoss yhat y := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin N)›
  exact le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (abs_nonneg _)

lemma abs_sub_le_uniformLoss {N : ℕ} (yhat y : Fin N → ℝ) (i : Fin N) :
    |yhat i - y i| ≤ uniformLoss yhat y :=
  le_ciSup_of_le (Set.finite_range _).bddAbove i le_rfl

lemma uniformLoss_le_iff {N : ℕ} [Nonempty (Fin N)] (yhat y : Fin N → ℝ) {z : ℝ} :
    uniformLoss yhat y ≤ z ↔ ∀ i : Fin N, |yhat i - y i| ≤ z :=
  ciSup_le_iff (Set.finite_range _).bddAbove

lemma exists_eq_uniformLoss {N : ℕ} [Nonempty (Fin N)] (yhat y : Fin N → ℝ) :
    ∃ i : Fin N, |yhat i - y i| = uniformLoss yhat y :=
  exists_eq_ciSup_of_finite

lemma continuous_uniformLoss {N : ℕ} [Nonempty (Fin N)] (y : Fin N → ℝ) :
    Continuous fun v : Fin N → ℝ ↦ uniformLoss v y := by
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨ε, hε, fun {u} huv ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  have h1 : uniformLoss u y ≤ uniformLoss v y + dist u v := by
    rw [uniformLoss_le_iff]
    intro i
    calc |u i - y i| ≤ |v i - y i| + |u i - v i| := by
          have := abs_add_le (v i - y i) (u i - v i)
          simpa [sub_add_sub_cancel'] using this
      _ ≤ uniformLoss v y + dist u v :=
          add_le_add (abs_sub_le_uniformLoss v y i) (dist_le_pi_dist u v i)
  have h2 : uniformLoss v y ≤ uniformLoss u y + dist u v := by
    rw [uniformLoss_le_iff]
    intro i
    calc |v i - y i| ≤ |u i - y i| + |u i - v i| := by
          have := abs_add_le (u i - y i) (v i - u i)
          rw [abs_sub_comm (v i) (u i)] at this
          simpa [sub_add_sub_cancel'] using this
      _ ≤ uniformLoss u y + dist u v :=
          add_le_add (abs_sub_le_uniformLoss u y i) (dist_le_pi_dist u v i)
  exact ⟨by linarith, by linarith⟩

/-- Residual vector `i ↦ yhat i - y i` on the discretisation points `T`. -/
def residualVec {N : ℕ} (yhat y : Fin N → ℝ) (i : Fin N) : ℝ :=
  yhat i - y i

@[simp, grind =]
lemma residualVec_apply {N : ℕ} (yhat y : Fin N → ℝ) (i : Fin N) :
    residualVec yhat y i = yhat i - y i := rfl

/-- Positive maximal-deviation index set `ℙ = {i | r_i = z}` for uniform loss (`z > 0`). -/
noncomputable def uniformPosSet {N : ℕ} (r : Fin N → ℝ) (z : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ r i = z

/-- Negative maximal-deviation index set `ℕ = {i | r_i = -z}` for uniform loss (`z > 0`). -/
noncomputable def uniformNegSet {N : ℕ} (r : Fin N → ℝ) (z : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ r i = -z

/-- Non-maximal deviation index set `ℂ = {i | |r_i| < z}` for uniform loss. -/
noncomputable def uniformInactiveSet {N : ℕ} (r : Fin N → ℝ) (z : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ |r i| < z

@[simp, grind =]
lemma mem_uniformPosSet_iff {N : ℕ} {r : Fin N → ℝ} {z : ℝ} {i : Fin N} :
    i ∈ uniformPosSet r z ↔ r i = z := by
  simp [uniformPosSet]

@[simp, grind =]
lemma mem_uniformNegSet_iff {N : ℕ} {r : Fin N → ℝ} {z : ℝ} {i : Fin N} :
    i ∈ uniformNegSet r z ↔ r i = -z := by
  simp [uniformNegSet]

@[simp, grind =]
lemma mem_uniformInactiveSet_iff {N : ℕ} {r : Fin N → ℝ} {z : ℝ} {i : Fin N} :
    i ∈ uniformInactiveSet r z ↔ |r i| < z := by
  simp [uniformInactiveSet]

/-- When `z > 0` and `∀ i, |r i| ≤ z`, `uniformPosSet`, `uniformNegSet`, and `uniformInactiveSet`
are pairwise disjoint and partition `Finset.univ`. -/
lemma uniformSets_disjoint_and_union {N : ℕ} {r : Fin N → ℝ} {z : ℝ}
    (hz : 0 < z) (hb : ∀ i : Fin N, |r i| ≤ z) :
    Disjoint (uniformPosSet r z) (uniformNegSet r z) ∧
    Disjoint (uniformPosSet r z ∪ uniformNegSet r z) (uniformInactiveSet r z) ∧
    uniformPosSet r z ∪ uniformNegSet r z ∪ uniformInactiveSet r z = Finset.univ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [mem_uniformPosSet_iff] at hi₁
    rw [mem_uniformNegSet_iff] at hi₂
    linarith
  · rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [Finset.mem_union, mem_uniformPosSet_iff, mem_uniformNegSet_iff] at hi₁
    rw [mem_uniformInactiveSet_iff] at hi₂
    rcases hi₁ with h | h <;> rw [h] at hi₂ <;> simp [abs_of_pos hz] at hi₂
  · ext i
    simp only [Finset.mem_union, mem_uniformPosSet_iff, mem_uniformNegSet_iff,
      mem_uniformInactiveSet_iff, Finset.mem_univ, iff_true]
    have hle : -z ≤ r i ∧ r i ≤ z := abs_le.mp (hb i)
    rcases eq_or_lt_of_le hle.2 with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases eq_or_lt_of_le hle.1 with h2 | h2
      · exact Or.inl (Or.inr h2.symm)
      · exact Or.inr (abs_lt.mpr ⟨h2, h1⟩)

/-- For `z > 0`, `uniformPosSet r z` equals `{i | |r i| = z ∧ 0 < r i}`, matching the
positive maximal-deviation index set in `ArxivCOT.tex` lines 233–234. -/
lemma uniformPosSet_eq_filter_pos {N : ℕ} {r : Fin N → ℝ} {z : ℝ} (hz : 0 < z) :
    uniformPosSet r z = Finset.univ.filter fun i ↦ |r i| = z ∧ 0 < r i := by
  ext i
  simp only [mem_uniformPosSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro rfl
    exact ⟨abs_of_pos hz, hz⟩
  · rintro ⟨habs, hpos⟩
    rwa [abs_of_pos hpos] at habs

/-- For `z > 0`, `uniformNegSet r z` equals `{i | |r i| = z ∧ r i < 0}`, matching the
negative maximal-deviation index set in `ArxivCOT.tex` lines 235–236. -/
lemma uniformNegSet_eq_filter_neg {N : ℕ} {r : Fin N → ℝ} {z : ℝ} (hz : 0 < z) :
    uniformNegSet r z = Finset.univ.filter fun i ↦ |r i| = z ∧ r i < 0 := by
  ext i
  simp only [mem_uniformNegSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    rw [h, abs_neg, abs_of_pos hz]
    exact ⟨rfl, by linarith⟩
  · rintro ⟨habs, hneg⟩
    rw [abs_of_neg hneg] at habs
    linarith

/-- Strictly positive residual index set `ℙ = {i | 0 < r_i}` for Manhattan loss. -/
noncomputable def posSet {N : ℕ} (r : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ 0 < r i

/-- Strictly negative residual index set `ℕ = {i | r_i < 0}` for Manhattan loss. -/
noncomputable def negSet {N : ℕ} (r : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ r i < 0

/-- Zero residual index set `ℂ = {i | r_i = 0}` for Manhattan loss. -/
noncomputable def zeroSet {N : ℕ} (r : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ r i = 0

lemma mem_posSet_iff {N : ℕ} {r : Fin N → ℝ} {i : Fin N} : i ∈ posSet r ↔ 0 < r i := by
  simp [posSet]

lemma mem_negSet_iff {N : ℕ} {r : Fin N → ℝ} {i : Fin N} : i ∈ negSet r ↔ r i < 0 := by
  simp [negSet]

lemma mem_zeroSet_iff {N : ℕ} {r : Fin N → ℝ} {i : Fin N} : i ∈ zeroSet r ↔ r i = 0 := by
  simp [zeroSet]

/-- `posSet r`, `negSet r`, and `zeroSet r` are pairwise disjoint and partition `Finset.univ`. -/
lemma signSets_disjoint_and_union {N : ℕ} (r : Fin N → ℝ) :
    Disjoint (posSet r) (negSet r) ∧
    Disjoint (posSet r ∪ negSet r) (zeroSet r) ∧
    posSet r ∪ negSet r ∪ zeroSet r = Finset.univ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [mem_posSet_iff] at hi₁
    rw [mem_negSet_iff] at hi₂
    linarith
  · rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [Finset.mem_union, mem_posSet_iff, mem_negSet_iff] at hi₁
    rw [mem_zeroSet_iff] at hi₂
    rcases hi₁ with h | h <;> linarith
  · ext i
    simp only [Finset.mem_union, mem_posSet_iff, mem_negSet_iff, mem_zeroSet_iff, Finset.mem_univ,
      iff_true]
    rcases lt_trichotomy 0 (r i) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)

/-! ### 3. Smooth Epigraph Reformulations (`Optimization.NonlinearProgram`) -/

/-- General smooth epigraph `NonlinearProgram` for minimizing `max_{i ∈ Fin N} |F X i - y i|`
(`\label{eq:free_disc_uniform}`–`\label{eq:free_disc_c0nstraints_uniform}`).
`Sum.inl i` encodes `0 ≤ z - (F X i - y i)` and `Sum.inr i` encodes `0 ≤ z - (y i - F X i)`. -/
def uniformEpigraphNLP {P : Type*} {N : ℕ} (F : P → Fin N → ℝ) (y : Fin N → ℝ) :
    NonlinearProgram (P × ℝ) Empty (Fin N ⊕ Fin N) where
  obj xz := xz.2
  eqCon := isEmptyElim
  ineqCon
    | Sum.inl i, xz => xz.2 - (F xz.1 i - y i)
    | Sum.inr i, xz => xz.2 - (y i - F xz.1 i)

@[simp, grind =]
lemma uniformEpigraphNLP_ineqCon_inl {P : Type*} {N : ℕ} (F : P → Fin N → ℝ) (y : Fin N → ℝ)
    (i : Fin N) (xz : P × ℝ) :
    (uniformEpigraphNLP F y).ineqCon (Sum.inl i) xz = xz.2 - (F xz.1 i - y i) := rfl

@[simp, grind =]
lemma uniformEpigraphNLP_ineqCon_inr {P : Type*} {N : ℕ} (F : P → Fin N → ℝ) (y : Fin N → ℝ)
    (i : Fin N) (xz : P × ℝ) :
    (uniformEpigraphNLP F y).ineqCon (Sum.inr i) xz = xz.2 - (y i - F xz.1 i) := rfl

/-- General smooth epigraph `NonlinearProgram` for minimizing `∑ i ∈ Fin N, |F X i - y i|`
(`\label{eq:free_disc_l11}`–`\label{eq:free_disc_c0nstraints_l11}`).
`Sum.inl i` encodes `0 ≤ z_i - (F X i - y i)` and `Sum.inr i` encodes `0 ≤ z_i - (y i - F X i)`. -/
def manhattanEpigraphNLP {P : Type*} {N : ℕ} (F : P → Fin N → ℝ) (y : Fin N → ℝ) :
    NonlinearProgram (P × (Fin N → ℝ)) Empty (Fin N ⊕ Fin N) where
  obj xz := ∑ i : Fin N, xz.2 i
  eqCon := isEmptyElim
  ineqCon
    | Sum.inl i, xz => xz.2 i - (F xz.1 i - y i)
    | Sum.inr i, xz => xz.2 i - (y i - F xz.1 i)

@[simp, grind =]
lemma manhattanEpigraphNLP_ineqCon_inl {P : Type*} {N : ℕ} (F : P → Fin N → ℝ) (y : Fin N → ℝ)
    (i : Fin N) (xz : P × (Fin N → ℝ)) :
    (manhattanEpigraphNLP F y).ineqCon (Sum.inl i) xz = xz.2 i - (F xz.1 i - y i) := rfl

@[simp, grind =]
lemma manhattanEpigraphNLP_ineqCon_inr {P : Type*} {N : ℕ} (F : P → Fin N → ℝ) (y : Fin N → ℝ)
    (i : Fin N) (xz : P × (Fin N → ℝ)) :
    (manhattanEpigraphNLP F y).ineqCon (Sum.inr i) xz = xz.2 i - (y i - F xz.1 i) := rfl

lemma uniformEpigraphNLP_isFeasible_iff {P : Type*} {N : ℕ} (F : P → Fin N → ℝ) (y : Fin N → ℝ)
    (xz : P × ℝ) :
    (uniformEpigraphNLP F y).IsFeasible xz ↔ ∀ i : Fin N, |F xz.1 i - y i| ≤ xz.2 := by
  simp only [NonlinearProgram.isFeasible_iff, IsEmpty.forall_iff, true_and, Sum.forall,
    uniformEpigraphNLP, sub_nonneg, abs_le]
  exact ⟨fun ⟨h₁, h₂⟩ i ↦ ⟨by linarith [h₂ i], h₁ i⟩,
    fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ by linarith [(h i).1]⟩⟩

lemma manhattanEpigraphNLP_isFeasible_iff {P : Type*} {N : ℕ} (F : P → Fin N → ℝ) (y : Fin N → ℝ)
    (xz : P × (Fin N → ℝ)) :
    (manhattanEpigraphNLP F y).IsFeasible xz ↔ ∀ i : Fin N, |F xz.1 i - y i| ≤ xz.2 i := by
  simp only [NonlinearProgram.isFeasible_iff, IsEmpty.forall_iff, true_and, Sum.forall,
    manhattanEpigraphNLP, sub_nonneg, abs_le]
  exact ⟨fun ⟨h₁, h₂⟩ i ↦ ⟨by linarith [h₂ i], h₁ i⟩,
    fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ by linarith [(h i).1]⟩⟩

/-- Exact equivalence between global minimizers of the nonsmooth uniform loss and global
minimizers of `uniformEpigraphNLP` (`N ≥ 1`, `\label{eq:free_disc}` ↔
`\label{eq:free_disc_uniform}`). -/
theorem uniformEpigraph_isGlobalMin_iff {P : Type*} {N : ℕ} [Nonempty (Fin N)]
    (F : P → Fin N → ℝ) (y : Fin N → ℝ) (x₀ : P) :
    (∀ x : P, uniformLoss (F x₀) y ≤ uniformLoss (F x) y) ↔
      IsMinOn (uniformEpigraphNLP F y).obj (uniformEpigraphNLP F y).feasibleSet
        (x₀, uniformLoss (F x₀) y) := by
  constructor
  · intro hmin xz hxz
    rw [NonlinearProgram.mem_feasibleSet_iff, uniformEpigraphNLP_isFeasible_iff] at hxz
    exact (hmin xz.1).trans ((uniformLoss_le_iff (F xz.1) y).mpr hxz)
  · intro hmin x
    have hfeas : (x, uniformLoss (F x) y) ∈ (uniformEpigraphNLP F y).feasibleSet :=
      (uniformEpigraphNLP_isFeasible_iff F y _).mpr (abs_sub_le_uniformLoss (F x) y)
    exact hmin hfeas

/-- Exact equivalence between global minimizers of the nonsmooth Manhattan loss and global
minimizers of `manhattanEpigraphNLP` (`\label{eq:free_discl1}` ↔ `\label{eq:free_disc_l11}`). -/
theorem manhattanEpigraph_isGlobalMin_iff {P : Type*} {N : ℕ}
    (F : P → Fin N → ℝ) (y : Fin N → ℝ) (x₀ : P) :
    (∀ x : P, manhattanLoss (F x₀) y ≤ manhattanLoss (F x) y) ↔
      IsMinOn (manhattanEpigraphNLP F y).obj (manhattanEpigraphNLP F y).feasibleSet
        (x₀, fun i ↦ |F x₀ i - y i|) := by
  constructor
  · intro hmin xz hxz
    rw [NonlinearProgram.mem_feasibleSet_iff, manhattanEpigraphNLP_isFeasible_iff] at hxz
    exact (hmin xz.1).trans (Finset.sum_le_sum fun i _ ↦ hxz i)
  · intro hmin x
    have hfeas : (x, fun i ↦ |F x i - y i|) ∈ (manhattanEpigraphNLP F y).feasibleSet :=
      (manhattanEpigraphNLP_isFeasible_iff F y _).mpr fun _ ↦ le_rfl
    exact hmin hfeas

/-- Exact equivalence between local minimizers of the nonsmooth uniform loss and local minimizers
of `uniformEpigraphNLP` (`N ≥ 1`, at any point where `F` is continuous). -/
theorem uniformEpigraph_isLocalMinOn_iff {P : Type*} [TopologicalSpace P] {N : ℕ}
    [Nonempty (Fin N)] (F : P → Fin N → ℝ) (y : Fin N → ℝ) {x₀ : P}
    (hF : ContinuousAt F x₀) :
    IsLocalMin (fun x ↦ uniformLoss (F x) y) x₀ ↔
      IsLocalMinOn (uniformEpigraphNLP F y).obj (uniformEpigraphNLP F y).feasibleSet
        (x₀, uniformLoss (F x₀) y) := by
  constructor
  · intro hmin
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem] at hmin
    obtain ⟨U, hU, hle⟩ := hmin
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff_exists_mem]
    refine ⟨(uniformEpigraphNLP F y).feasibleSet ∩ (U ×ˢ Set.univ),
      inter_mem_nhdsWithin _ (prod_mem_nhds hU Filter.univ_mem), ?_⟩
    rintro ⟨x, z⟩ ⟨hfeas, hxU, -⟩
    rw [NonlinearProgram.mem_feasibleSet_iff, uniformEpigraphNLP_isFeasible_iff] at hfeas
    exact (hle x hxU).trans ((uniformLoss_le_iff (F x) y).mpr hfeas)
  · intro hmin
    have hcont : ContinuousAt (fun x ↦ (x, uniformLoss (F x) y)) x₀ :=
      continuousAt_id.prodMk ((continuous_uniformLoss y).continuousAt.comp hF)
    rw [IsLocalMinOn, IsMinFilter] at hmin
    have htend : Tendsto (fun x ↦ (x, uniformLoss (F x) y)) (𝓝 x₀)
        (𝓝[(uniformEpigraphNLP F y).feasibleSet] (x₀, uniformLoss (F x₀) y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont.tendsto, Filter.Eventually.of_forall fun x ↦
        (uniformEpigraphNLP_isFeasible_iff F y _).mpr (abs_sub_le_uniformLoss (F x) y)⟩
    exact htend.eventually hmin

/-- Exact equivalence between local minimizers of the nonsmooth Manhattan loss and local
minimizers of `manhattanEpigraphNLP` at any point where `F` is continuous. -/
theorem manhattanEpigraph_isLocalMinOn_iff {P : Type*} [TopologicalSpace P] {N : ℕ}
    (F : P → Fin N → ℝ) (y : Fin N → ℝ) {x₀ : P} (hF : ContinuousAt F x₀) :
    IsLocalMin (fun x ↦ manhattanLoss (F x) y) x₀ ↔
      IsLocalMinOn (manhattanEpigraphNLP F y).obj (manhattanEpigraphNLP F y).feasibleSet
        (x₀, fun i ↦ |F x₀ i - y i|) := by
  constructor
  · intro hmin
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem] at hmin
    obtain ⟨U, hU, hle⟩ := hmin
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff_exists_mem]
    refine ⟨(manhattanEpigraphNLP F y).feasibleSet ∩ (U ×ˢ Set.univ),
      inter_mem_nhdsWithin _ (prod_mem_nhds hU Filter.univ_mem), ?_⟩
    rintro ⟨x, z⟩ ⟨hfeas, hxU, -⟩
    rw [NonlinearProgram.mem_feasibleSet_iff, manhattanEpigraphNLP_isFeasible_iff] at hfeas
    exact (hle x hxU).trans (Finset.sum_le_sum fun i _ ↦ hfeas i)
  · intro hmin
    have hcont : ContinuousAt (fun x ↦ (x, fun i ↦ |F x i - y i|)) x₀ := by
      refine continuousAt_id.prodMk ?_
      have hfin : Continuous fun v : Fin N → ℝ ↦ fun i : Fin N ↦ |v i - y i| :=
        continuous_pi fun i ↦ ((continuous_apply i).sub continuous_const).abs
      exact hfin.continuousAt.comp hF
    rw [IsLocalMinOn, IsMinFilter] at hmin
    have htend : Tendsto (fun x ↦ (x, fun i ↦ |F x i - y i|)) (𝓝 x₀)
        (𝓝[(manhattanEpigraphNLP F y).feasibleSet] (x₀, fun i ↦ |F x₀ i - y i|)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont.tendsto, Filter.Eventually.of_forall fun _ ↦
        (manhattanEpigraphNLP_isFeasible_iff F y _).mpr fun _ ↦ le_rfl⟩
    exact htend.eventually hmin

/-! ### 4. Network-Specific NLPs and Minimizer Equivalences -/

/-- Smooth uniform-loss NLP for a no-hidden-layer neural network on dataset `(T, f)`. -/
def uniformNoHiddenNLP {d N : ℕ} (σ : ℝ → ℝ) (T : Fin N → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) : NonlinearProgram (Param0 d × ℝ) Empty (Fin N ⊕ Fin N) :=
  uniformEpigraphNLP (fun p i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))

lemma uniformNoHiddenNLP_def {d N : ℕ} (σ : ℝ → ℝ) (T : Fin N → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    uniformNoHiddenNLP σ T f =
      uniformEpigraphNLP (fun p i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i)) := rfl

/-- Smooth Manhattan-loss NLP for a no-hidden-layer neural network on dataset `(T, f)`. -/
def manhattanNoHiddenNLP {d N : ℕ} (σ : ℝ → ℝ) (T : Fin N → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) : NonlinearProgram (Param0 d × (Fin N → ℝ)) Empty (Fin N ⊕ Fin N) :=
  manhattanEpigraphNLP (fun p i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))

lemma manhattanNoHiddenNLP_def {d N : ℕ} (σ : ℝ → ℝ) (T : Fin N → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    manhattanNoHiddenNLP σ T f =
      manhattanEpigraphNLP (fun p i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i)) := rfl

/-- Smooth uniform-loss NLP for a one-hidden-layer neural network on dataset `(T, f)`. -/
def uniformSingleHiddenNLP {d n N : ℕ} (σ : ℝ → ℝ) (T : Fin N → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) : NonlinearProgram (Param1 d n × ℝ) Empty (Fin N ⊕ Fin N) :=
  uniformEpigraphNLP (fun p i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))

lemma uniformSingleHiddenNLP_def {d n N : ℕ} (σ : ℝ → ℝ) (T : Fin N → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    @uniformSingleHiddenNLP d n N σ T f =
      uniformEpigraphNLP (fun p i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i)) := rfl

/-- Smooth Manhattan-loss NLP for a one-hidden-layer neural network on dataset `(T, f)`. -/
def manhattanSingleHiddenNLP {d n N : ℕ} (σ : ℝ → ℝ) (T : Fin N → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) : NonlinearProgram (Param1 d n × (Fin N → ℝ)) Empty (Fin N ⊕ Fin N) :=
  manhattanEpigraphNLP (fun p i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))

lemma manhattanSingleHiddenNLP_def {d n N : ℕ} (σ : ℝ → ℝ) (T : Fin N → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    @manhattanSingleHiddenNLP d n N σ T f =
      manhattanEpigraphNLP (fun p i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i)) := rfl

/-- Global minimizer equivalence for no-hidden-layer uniform approximation (`N ≥ 1`). -/
theorem uniformNoHidden_isGlobalMin_iff {d N : ℕ} [Nonempty (Fin N)] (σ : ℝ → ℝ)
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) (p₀ : Param0 d) :
    (∀ p : Param0 d,
      uniformLoss (fun i ↦ evalNoHidden σ p₀ (T i)) (fun i ↦ f (T i)) ≤
        uniformLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) ↔
      IsMinOn (uniformNoHiddenNLP σ T f).obj (uniformNoHiddenNLP σ T f).feasibleSet
        (p₀, uniformLoss (fun i ↦ evalNoHidden σ p₀ (T i)) (fun i ↦ f (T i))) :=
  uniformEpigraph_isGlobalMin_iff (fun p i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i)) p₀

/-- Global minimizer equivalence for one-hidden-layer uniform approximation (`N ≥ 1`). -/
theorem uniformSingleHidden_isGlobalMin_iff {d n N : ℕ} [Nonempty (Fin N)] (σ : ℝ → ℝ)
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) (p₀ : Param1 d n) :
    (∀ p : Param1 d n,
      uniformLoss (fun i ↦ evalSingleHidden σ p₀ (T i)) (fun i ↦ f (T i)) ≤
        uniformLoss (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) ↔
      IsMinOn (uniformSingleHiddenNLP σ T f).obj (uniformSingleHiddenNLP σ T f).feasibleSet
        (p₀, uniformLoss (fun i ↦ evalSingleHidden σ p₀ (T i)) (fun i ↦ f (T i))) :=
  uniformEpigraph_isGlobalMin_iff (fun p i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i)) p₀

/-- Global minimizer equivalence for no-hidden-layer Manhattan approximation. -/
theorem manhattanNoHidden_isGlobalMin_iff {d N : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) (p₀ : Param0 d) :
    (∀ p : Param0 d,
      manhattanLoss (fun i ↦ evalNoHidden σ p₀ (T i)) (fun i ↦ f (T i)) ≤
        manhattanLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) ↔
      IsMinOn (manhattanNoHiddenNLP σ T f).obj (manhattanNoHiddenNLP σ T f).feasibleSet
        (p₀, fun i ↦ |evalNoHidden σ p₀ (T i) - f (T i)|) :=
  manhattanEpigraph_isGlobalMin_iff (fun p i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i)) p₀

/-- Global minimizer equivalence for one-hidden-layer Manhattan approximation. -/
theorem manhattanSingleHidden_isGlobalMin_iff {d n N : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) (p₀ : Param1 d n) :
    (∀ p : Param1 d n,
      manhattanLoss (fun i ↦ evalSingleHidden σ p₀ (T i)) (fun i ↦ f (T i)) ≤
        manhattanLoss (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) ↔
      IsMinOn (manhattanSingleHiddenNLP σ T f).obj (manhattanSingleHiddenNLP σ T f).feasibleSet
        (p₀, fun i ↦ |evalSingleHidden σ p₀ (T i) - f (T i)|) :=
  manhattanEpigraph_isGlobalMin_iff (fun p i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i)) p₀

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

private lemma continuousAt_finset_sum_real {α ι : Type*} [TopologicalSpace α] {a₀ : α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousAt (f i) a₀) :
    ContinuousAt (fun a ↦ ∑ i ∈ s, f i a) a₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

private lemma continuous_affineNoHidden {d : ℕ} (x : Fin d → ℝ) :
    Continuous (fun p : Param0 d ↦ affineNoHidden p x) := by
  have hk : ∀ k : Fin d, Continuous (fun p : Param0 d ↦ p.1 k) := fun k ↦
    (continuous_apply k).comp continuous_fst
  exact (continuous_finset_sum_real Finset.univ _ fun k _ ↦ (hk k).mul continuous_const).add
    continuous_snd

private lemma continuousAt_evalSingleHidden_at {d n : ℕ} {σ : ℝ → ℝ} {p₀ : Param1 d n}
    (x : Fin d → ℝ) (hσ : ∀ j : Fin n, ContinuousAt σ (affineHiddenUnit p₀ j x)) :
    ContinuousAt (fun p : Param1 d n ↦ evalSingleHidden σ p x) p₀ := by
  refine continuousAt_finset_sum_real Finset.univ _ fun j _ ↦ ?_
  have ha : Continuous (fun p : Param1 d n ↦ p.2 j) :=
    (continuous_apply j).comp continuous_snd
  have hjk : ∀ k : Fin d, Continuous (fun p : Param1 d n ↦ p.1.1 j k) := fun k ↦
    (continuous_apply k).comp ((continuous_apply j).comp (continuous_fst.comp continuous_fst))
  have hbj : Continuous (fun p : Param1 d n ↦ p.1.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  have haff : Continuous (fun p : Param1 d n ↦ affineHiddenUnit p j x) :=
    (continuous_finset_sum_real Finset.univ _ fun k _ ↦ (hjk k).mul continuous_const).add hbj
  exact ha.continuousAt.mul ((hσ j).comp (x := p₀) haff.continuousAt)

/-- Local minimizer equivalence for no-hidden-layer uniform approximation (`N ≥ 1`). -/
theorem uniformNoHidden_isLocalMinOn_iff {d N : ℕ} [Nonempty (Fin N)] {σ : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p₀ : Param0 d}
    (hσ : ∀ i : Fin N, ContinuousAt σ (affineNoHidden p₀ (T i))) :
    IsLocalMin (fun p ↦ uniformLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) p₀ ↔
      IsLocalMinOn (uniformNoHiddenNLP σ T f).obj (uniformNoHiddenNLP σ T f).feasibleSet
        (p₀, uniformLoss (fun i ↦ evalNoHidden σ p₀ (T i)) (fun i ↦ f (T i))) :=
  uniformEpigraph_isLocalMinOn_iff _ _ (continuousAt_pi.mpr fun i ↦
    (hσ i).comp (x := p₀) (continuous_affineNoHidden (T i)).continuousAt)

/-- Local minimizer equivalence for one-hidden-layer uniform approximation (`N ≥ 1`). -/
theorem uniformSingleHidden_isLocalMinOn_iff {d n N : ℕ} [Nonempty (Fin N)] {σ : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p₀ : Param1 d n}
    (hσ : ∀ (i : Fin N) (j : Fin n), ContinuousAt σ (affineHiddenUnit p₀ j (T i))) :
    IsLocalMin
        (fun p ↦ uniformLoss (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) p₀ ↔
      IsLocalMinOn (uniformSingleHiddenNLP σ T f).obj (uniformSingleHiddenNLP σ T f).feasibleSet
        (p₀, uniformLoss (fun i ↦ evalSingleHidden σ p₀ (T i)) (fun i ↦ f (T i))) :=
  uniformEpigraph_isLocalMinOn_iff _ _ (continuousAt_pi.mpr fun i ↦
    continuousAt_evalSingleHidden_at (T i) (hσ i))

/-- Local minimizer equivalence for no-hidden-layer Manhattan approximation. -/
theorem manhattanNoHidden_isLocalMinOn_iff {d N : ℕ} {σ : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p₀ : Param0 d}
    (hσ : ∀ i : Fin N, ContinuousAt σ (affineNoHidden p₀ (T i))) :
    IsLocalMin (fun p ↦ manhattanLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) p₀ ↔
      IsLocalMinOn (manhattanNoHiddenNLP σ T f).obj (manhattanNoHiddenNLP σ T f).feasibleSet
        (p₀, fun i ↦ |evalNoHidden σ p₀ (T i) - f (T i)|) :=
  manhattanEpigraph_isLocalMinOn_iff _ _ (continuousAt_pi.mpr fun i ↦
    (hσ i).comp (x := p₀) (continuous_affineNoHidden (T i)).continuousAt)

/-- Local minimizer equivalence for one-hidden-layer Manhattan approximation. -/
theorem manhattanSingleHidden_isLocalMinOn_iff {d n N : ℕ} {σ : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p₀ : Param1 d n}
    (hσ : ∀ (i : Fin N) (j : Fin n), ContinuousAt σ (affineHiddenUnit p₀ j (T i))) :
    IsLocalMin
        (fun p ↦ manhattanLoss (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) p₀ ↔
      IsLocalMinOn (manhattanSingleHiddenNLP σ T f).obj (manhattanSingleHiddenNLP σ T f).feasibleSet
        (p₀, fun i ↦ |evalSingleHidden σ p₀ (T i) - f (T i)|) :=
  manhattanEpigraph_isLocalMinOn_iff _ _ (continuousAt_pi.mpr fun i ↦
    continuousAt_evalSingleHidden_at (T i) (hσ i))

private lemma affineNoHidden_add_smul {d : ℕ} (a b : ℝ) (p q : Param0 d) (x : Fin d → ℝ) :
    affineNoHidden (a • p + b • q) x =
      a * affineNoHidden p x + b * affineNoHidden q x := by
  simp only [affineNoHidden_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Prod.snd_add, Prod.smul_snd, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, add_add_add_comm, ← mul_add]

private lemma abs_sub_le_max_of_between {u v w y : ℝ} (hlo : min u v ≤ w) (hhi : w ≤ max u v) :
    |w - y| ≤ max |u - y| |v - y| := by
  have hM1 : u ≤ y + max |u - y| |v - y| := by
    linarith [le_abs_self (u - y), le_max_left |u - y| |v - y|]
  have hM2 : v ≤ y + max |u - y| |v - y| := by
    linarith [le_abs_self (v - y), le_max_right |u - y| |v - y|]
  have hm1 : y - max |u - y| |v - y| ≤ u := by
    linarith [neg_le_abs (u - y), le_max_left |u - y| |v - y|]
  have hm2 : y - max |u - y| |v - y| ≤ v := by
    linarith [neg_le_abs (v - y), le_max_right |u - y| |v - y|]
  rw [abs_sub_le_iff]
  exact ⟨by linarith [max_le hM1 hM2], by linarith [le_min hm1 hm2]⟩

/-- Remark 2.3 (`ArxivCOT.tex` lines 187–189): when there is no hidden layer and the activation `σ`
is monotone, the uniform-loss objective is quasiconvex on `Param0 d`. -/
theorem uniformNoHidden_quasiconvexOn_of_monotone {d N : ℕ} [Nonempty (Fin N)] {σ : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) (hσ : Monotone σ) :
    QuasiconvexOn ℝ Set.univ
      (fun p : Param0 d ↦ uniformLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  rw [uniformLoss_le_iff]
  intro i
  set t₁ := affineNoHidden p (T i)
  set t₂ := affineNoHidden q (T i)
  have hcomb : affineNoHidden (a • p + b • q) (T i) = a * t₁ + b * t₂ :=
    affineNoHidden_add_smul a b p q (T i)
  have hmin : min t₁ t₂ ≤ a * t₁ + b * t₂ :=
    calc min t₁ t₂ = a * min t₁ t₂ + b * min t₁ t₂ := by rw [← add_mul, hab, one_mul]
      _ ≤ a * t₁ + b * t₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left t₁ t₂) ha)
          (mul_le_mul_of_nonneg_left (min_le_right t₁ t₂) hb)
  have hmax : a * t₁ + b * t₂ ≤ max t₁ t₂ :=
    calc a * t₁ + b * t₂ ≤ a * max t₁ t₂ + b * max t₁ t₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left t₁ t₂) ha)
          (mul_le_mul_of_nonneg_left (le_max_right t₁ t₂) hb)
      _ = max t₁ t₂ := by rw [← add_mul, hab, one_mul]
  have hσ_lo : min (σ t₁) (σ t₂) ≤ σ (a * t₁ + b * t₂) := by
    rw [← hσ.map_min]
    exact hσ hmin
  have hσ_hi : σ (a * t₁ + b * t₂) ≤ max (σ t₁) (σ t₂) := by
    rw [← hσ.map_max]
    exact hσ hmax
  have habs := abs_sub_le_max_of_between hσ_lo hσ_hi (y := f (T i))
  calc |evalNoHidden σ (a • p + b • q) (T i) - f (T i)|
      = |σ (a * t₁ + b * t₂) - f (T i)| := by rw [evalNoHidden_apply, hcomb]
    _ ≤ max |evalNoHidden σ p (T i) - f (T i)| |evalNoHidden σ q (T i) - f (T i)| := by
        simpa [evalNoHidden_apply, t₁, t₂] using habs
    _ ≤ max (uniformLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i)))
            (uniformLoss (fun i ↦ evalNoHidden σ q (T i)) (fun i ↦ f (T i))) :=
        max_le_max
          (abs_sub_le_uniformLoss (fun j ↦ evalNoHidden σ p (T j)) (fun j ↦ f (T j)) i)
          (abs_sub_le_uniformLoss (fun j ↦ evalNoHidden σ q (T j)) (fun j ↦ f (T j)) i)

/-- Remark 2.3 (`ArxivCOT.tex` lines 187–189): when there is no hidden layer and the activation `σ`
is antitone, the uniform-loss objective is quasiconvex on `Param0 d`. -/
theorem uniformNoHidden_quasiconvexOn_of_antitone {d N : ℕ} [Nonempty (Fin N)] {σ : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) (hσ : Antitone σ) :
    QuasiconvexOn ℝ Set.univ
      (fun p : Param0 d ↦ uniformLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) := by
  have hneg : Monotone (fun t ↦ -σ t) := fun _ _ h ↦ neg_le_neg (hσ h)
  have hq := uniformNoHidden_quasiconvexOn_of_monotone T (fun x ↦ -f x) hneg
  have heq :
      (fun p : Param0 d ↦
        uniformLoss (fun i ↦ evalNoHidden (fun t ↦ -σ t) p (T i)) (fun i ↦ -f (T i))) =
      (fun p : Param0 d ↦ uniformLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) := by
    funext p
    simp only [uniformLoss, evalNoHidden_apply]
    refine congr_arg iSup (funext fun i ↦ ?_)
    rw [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
  rwa [heq] at hq

end Papers.arxiv_2506_17305
