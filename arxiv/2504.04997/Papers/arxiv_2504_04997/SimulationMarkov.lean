module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Kelly Chen, Sören Dittmer, Kinga
   Bernatowicz, Josep Arús-Pous, Kamen Bliznashki, John Aston, James H. F. Rudd, Carola-Bibiane
   Schönlieb, James Jones, Michael Roberts, "SurvSurf: a partially monotonic neural network for
   first-hitting time prediction of intermittently observed discrete and continuous sequential
   events", arXiv:2504.04997, https://arxiv.org/abs/2504.04997v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yichen Kelly Chen, Sören Dittmer,
Kinga Bernatowicz, Josep Arús-Pous, Kamen Bliznashki, John Aston, James H.F. Rudd,
Carola-Bibiane Schönlieb, James Jones, Michael Roberts, "SurvSurf: a partially monotonic neural
network for first-hitting time prediction of intermittently observed discrete and continuous
sequential events", arXiv:2504.04997 (v1), https://arxiv.org/abs/2504.04997v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2504_04997/README.md.
-/

public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential First Hitting Times and Simulated Disease-Progression Markov Chains

This module formalizes the sequential first-hitting-time probability framework from the
Introduction of `arXiv:2504.04997v1` and the 6-state simulated disease-progression Markov chain
construction from Section 2.1 (`text/data.tex`, Figure `simulation`) under standard Lean axioms.

In sequential event analysis, events are indexed by a preordered severity grade `G` such that the
first hitting time $T_{g_1}$ of an earlier-order event precedes or coincides with $T_{g_2}$ whenever
$g_1 \le g_2$. Consequently, $\mathrm{CIF}_g(t) = P(T_g \le t) = 1 - S_g(t)$ is non-decreasing in
time $t$ and antitone in grade $g$, matching canonical `ProbabilityTheory.cdf` and
`ProbabilityTheory.survivalFun` of the pushforward law $\mu \circ T_g^{-1}$.

For the simulated benchmarks (`Sim-Main` and `Sim-LackProg`), a 32-dimensional subject feature
vector (with coordinate 31 binarized to $\{0, 1\}$) passes through two 32-unit $\tanh$ hidden layers
and a 16-unit `Real.sigmoid` output layer to produce 16 strictly positive parameters
$(a, b, \dots, p) \in (0, 1)^{16}$. These populate a tridiagonal $6 \times 6$ transition matrix over
grades $\{0, \dots, 5\}$ scaled by $\pi = p \lambda_{\mathrm{prog}}$ and
$\varphi = f \lambda_{\mathrm{stay}}$, column-normalized so that each column sums to $1$,
non-adjacent transitions vanish, and grade $5$ is absorbing. Aggregating trajectory probabilities
over all paths reaching grade at least $g$ by step $t$ yields a normalized cumulative incidence
function in $[0, 1]$ that is monotone in time and antitone in severity grade.

## Main declarations

* `Papers.arxiv_2504_04997.IsSequentialHittingTime`,
  `Papers.arxiv_2504_04997.sequentialSurvivalProb`,
  `Papers.arxiv_2504_04997.sequentialTrueCIF`: Sequential first hitting times, marginal survival
  probability $S_g(t)$, and true cumulative incidence function $\mathrm{CIF}_g(t)$, bridged to
  `ProbabilityTheory.survivalFun` and `ProbabilityTheory.cdf` via
  `Papers.arxiv_2504_04997.sequentialSurvivalProb_eq_survivalFun_map` and
  `Papers.arxiv_2504_04997.sequentialTrueCIF_eq_cdf_map`.
* `Papers.arxiv_2504_04997.binarizeLastFeature`, `Papers.arxiv_2504_04997.simDenseLayer`,
  `Papers.arxiv_2504_04997.SimFeatureNetParams`, `Papers.arxiv_2504_04997.simFeatureNet`,
  `Papers.arxiv_2504_04997.SimMarkovNetOutputs`, `Papers.arxiv_2504_04997.simFeatureNetOutputs`:
  Feature preprocessing and 3-layer ($32 \xrightarrow{\tanh} 32 \xrightarrow{\tanh} 32
  \xrightarrow{\mathrm{sigmoid}} 16$) simulation network using `Real.sigmoid`.
* `Papers.arxiv_2504_04997.simNetOutputMatrix`,
  `Papers.arxiv_2504_04997.simRateMultiplierMatrix`,
  `Papers.arxiv_2504_04997.simUnnormalizedMatrix`, `Papers.arxiv_2504_04997.simColumnSum`,
  `Papers.arxiv_2504_04997.simTransitionMatrix`: The column-stochastic, tridiagonal,
  grade-5-absorbing $6 \times 6$ Markov transition matrix and its structural theorems.
* `Papers.arxiv_2504_04997.markovTrajectoryProb`, `Papers.arxiv_2504_04997.ReachesGradeBy`,
  `Papers.arxiv_2504_04997.markovTrueCIF`,
  `Papers.arxiv_2504_04997.sum_markovTrajectoryProb_eq_one`,
  `Papers.arxiv_2504_04997.markovTrueCIF_le_one`,
  `Papers.arxiv_2504_04997.simTransitionMatrix_markovTrueCIF_mem_Icc`,
  `Papers.arxiv_2504_04997.exists_simFeatureNet_transition_and_cif`: Normalized trajectory
  distribution, `[0, 1]`-valued trajectory-aggregated CIF, time monotonicity, grade antitonicity,
  and a concrete non-degenerate end-to-end witness.

## Source correspondence

* `text/intro.tex` (lines 1–6): Sequential first hitting times, $S(t)$, $\mathrm{CIF}(t) =
  1 - S(t)$, and grade/time monotonicity ↔ `Papers.arxiv_2504_04997.IsSequentialHittingTime`,
  `Papers.arxiv_2504_04997.sequentialSurvivalProb`, `Papers.arxiv_2504_04997.sequentialTrueCIF`,
  `Papers.arxiv_2504_04997.sequentialSurvivalProb_eq_survivalFun_map`,
  `Papers.arxiv_2504_04997.sequentialTrueCIF_eq_cdf_map`,
  `Papers.arxiv_2504_04997.sequentialTrueCIF_mono_time`,
  `Papers.arxiv_2504_04997.sequentialTrueCIF_anti_grade`,
  `Papers.arxiv_2504_04997.sequentialSurvivalProb_mono_grade`,
  `Papers.arxiv_2504_04997.sequentialTrueCIF_eq_one_sub_sequentialSurvivalProb`.
* `text/data.tex` (Section 2.1, lines 4–12) & `figs/simulation.pdf`:
  Binarization of coordinate 31, 3-layer network, 16-parameter tridiagonal $6 \times 6$ transition
  matrix with $\pi = p \lambda_{\mathrm{prog}}$, $\varphi = f \lambda_{\mathrm{stay}}$, absorbing
  grade 5, `Sim-Main` ($\lambda_{\mathrm{prog}} = 2, \lambda_{\mathrm{stay}} = 1$), and
  `Sim-LackProg` ($\lambda_{\mathrm{prog}} = 0.02, \lambda_{\mathrm{stay}} = 1$) ↔
  `Papers.arxiv_2504_04997.binarizeLastFeature`, `Papers.arxiv_2504_04997.simFeatureNet`,
  `Papers.arxiv_2504_04997.SimMarkovNetOutputs`, `Papers.arxiv_2504_04997.simNetOutputMatrix`,
  `Papers.arxiv_2504_04997.simRateMultiplierMatrix`,
  `Papers.arxiv_2504_04997.simTransitionMatrix`, `Papers.arxiv_2504_04997.simColumnSum_pos`,
  `Papers.arxiv_2504_04997.sum_simTransitionMatrix_col`,
  `Papers.arxiv_2504_04997.simTransitionMatrix_eq_zero_of_dist_gt_one`,
  `Papers.arxiv_2504_04997.simTransitionMatrix_absorbing_last`.
* `text/data.tex` (Section 2.1, line 18): Exact trajectory-aggregated $\mathrm{CIF}(t)$ ↔
  `Papers.arxiv_2504_04997.markovTrajectoryProb`, `Papers.arxiv_2504_04997.ReachesGradeBy`,
  `Papers.arxiv_2504_04997.markovTrueCIF`,
  `Papers.arxiv_2504_04997.sum_markovTrajectoryProb_eq_one`,
  `Papers.arxiv_2504_04997.markovTrueCIF_le_one`,
  `Papers.arxiv_2504_04997.simTransitionMatrix_markovTrueCIF_mem_Icc`,
  `Papers.arxiv_2504_04997.markovTrueCIF_mono_time`,
  `Papers.arxiv_2504_04997.markovTrueCIF_anti_grade`,
  `Papers.arxiv_2504_04997.simMainMarkovTrueCIF_mono_and_anti`,
  `Papers.arxiv_2504_04997.simLackProgMarkovTrueCIF_mono_and_anti`,
  `Papers.arxiv_2504_04997.exists_simFeatureNet_transition_and_cif`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_04997

open MeasureTheory ProbabilityTheory

/-! ### Sequential First Hitting Times and True Cumulative Incidence Function -/

section SequentialHittingTimeOrder

variable {Ω G : Type*} [Preorder G]

/-- A family of first-hitting-time functions `T : G → Ω → ℝ` indexed by a preordered event grade
`G` is sequential if for every sample point `ω`, the first hitting time of an earlier-order event
precedes or coincides with the first hitting time of a later-order event. -/
def IsSequentialHittingTime (T : G → Ω → ℝ) : Prop :=
  ∀ ⦃g₁ g₂ : G⦄, g₁ ≤ g₂ → ∀ ω, T g₁ ω ≤ T g₂ ω

@[simp, grind =]
theorem isSequentialHittingTime_iff (T : G → Ω → ℝ) :
    IsSequentialHittingTime T ↔ ∀ ⦃g₁ g₂ : G⦄, g₁ ≤ g₂ → ∀ ω, T g₁ ω ≤ T g₂ ω :=
  Iff.rfl

end SequentialHittingTimeOrder

section SequentialCIF

variable {Ω G : Type*} [MeasurableSpace Ω]

/-- The marginal survival probability $S_g(t) = \mu(\{\omega \mid t < T_g(\omega)\})$ for event
grade `g` at time `t` with respect to a measure `μ`. -/
noncomputable def sequentialSurvivalProb (μ : Measure Ω) (T : G → Ω → ℝ) (t : ℝ) (g : G) : ℝ :=
  μ.real {ω | t < T g ω}

/-- The true marginal cumulative incidence function
$\mathrm{CIF}_g(t) = \mu(\{\omega \mid T_g(\omega) \le t\})$ for event grade `g` at time `t` with
respect to a measure `μ`. -/
noncomputable def sequentialTrueCIF (μ : Measure Ω) (T : G → Ω → ℝ) (t : ℝ) (g : G) : ℝ :=
  μ.real {ω | T g ω ≤ t}

theorem sequentialSurvivalProb_def (μ : Measure Ω) (T : G → Ω → ℝ) (t : ℝ) (g : G) :
    sequentialSurvivalProb μ T t g = μ.real {ω | t < T g ω} := by
  rfl

theorem sequentialTrueCIF_def (μ : Measure Ω) (T : G → Ω → ℝ) (t : ℝ) (g : G) :
    sequentialTrueCIF μ T t g = μ.real {ω | T g ω ≤ t} := by
  rfl

/-- On a probability space, the marginal survival probability `sequentialSurvivalProb μ T t g` of a
measurable first hitting time `T g` equals the canonical survival function
`ProbabilityTheory.survivalFun (μ.map (T g)) t` of its pushforward distribution. -/
theorem sequentialSurvivalProb_eq_survivalFun_map (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : G → Ω → ℝ) (t : ℝ) (g : G) (hT : Measurable (T g)) :
    sequentialSurvivalProb μ T t g = ProbabilityTheory.survivalFun (μ.map (T g)) t := by
  have hprob : IsProbabilityMeasure (μ.map (T g)) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  rw [ProbabilityTheory.survivalFun_eq_measureReal_Ioi, Measure.real_def,
    Measure.map_apply hT measurableSet_Ioi, ← Measure.real_def, sequentialSurvivalProb_def]
  rfl

/-- On a probability space, the true cumulative incidence function `sequentialTrueCIF μ T t g` of a
measurable first hitting time `T g` equals the canonical cumulative distribution function
`ProbabilityTheory.cdf (μ.map (T g)) t` of its pushforward distribution. -/
theorem sequentialTrueCIF_eq_cdf_map (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : G → Ω → ℝ) (t : ℝ) (g : G) (hT : Measurable (T g)) :
    sequentialTrueCIF μ T t g = ProbabilityTheory.cdf (μ.map (T g)) t := by
  have hprob : IsProbabilityMeasure (μ.map (T g)) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  rw [ProbabilityTheory.cdf_eq_real, Measure.real_def,
    Measure.map_apply hT measurableSet_Iic, ← Measure.real_def, sequentialTrueCIF_def]
  rfl

/-- The true cumulative incidence function $\mathrm{CIF}_g(t)$ is monotonically non-decreasing in
time `t` on any finite measure space. -/
theorem sequentialTrueCIF_mono_time (μ : Measure Ω) [IsFiniteMeasure μ] (T : G → Ω → ℝ)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (g : G) :
    sequentialTrueCIF μ T t₁ g ≤ sequentialTrueCIF μ T t₂ g :=
  measureReal_mono (fun _ hω ↦ le_trans hω ht) (measure_ne_top μ _)

/-- For sequential first hitting times on a finite measure space, the true cumulative incidence
function $\mathrm{CIF}_g(t)$ is antitone in the event grade `g`: a later-order event has cumulative
incidence no greater than that of an earlier-order event at the same time `t`. -/
theorem sequentialTrueCIF_anti_grade [Preorder G] (μ : Measure Ω) [IsFiniteMeasure μ]
    {T : G → Ω → ℝ} (hT : IsSequentialHittingTime T) (t : ℝ) {g₁ g₂ : G} (hg : g₁ ≤ g₂) :
    sequentialTrueCIF μ T t g₂ ≤ sequentialTrueCIF μ T t g₁ :=
  measureReal_mono (fun ω hω ↦ le_trans (hT hg ω) hω) (measure_ne_top μ _)

/-- For sequential first hitting times on a finite measure space, the marginal survival probability
$S_g(t)$ is monotone non-decreasing in the event grade `g`. -/
theorem sequentialSurvivalProb_mono_grade [Preorder G] (μ : Measure Ω) [IsFiniteMeasure μ]
    {T : G → Ω → ℝ} (hT : IsSequentialHittingTime T) (t : ℝ) {g₁ g₂ : G} (hg : g₁ ≤ g₂) :
    sequentialSurvivalProb μ T t g₁ ≤ sequentialSurvivalProb μ T t g₂ :=
  measureReal_mono (fun ω hω ↦ lt_of_lt_of_le hω (hT hg ω)) (measure_ne_top μ _)

/-- On a probability space, whenever the event $\{T_g \le t\}$ is measurable, the cumulative
incidence function satisfies $\mathrm{CIF}_g(t) = 1 - S_g(t)$ and lies in $[0, 1]$. -/
theorem sequentialTrueCIF_eq_one_sub_sequentialSurvivalProb (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : G → Ω → ℝ) (t : ℝ) (g : G)
    (hmeas : MeasurableSet {ω | T g ω ≤ t}) :
    sequentialTrueCIF μ T t g = 1 - sequentialSurvivalProb μ T t g ∧
      (0 ≤ sequentialTrueCIF μ T t g ∧ sequentialTrueCIF μ T t g ≤ 1) := by
  have hcompl : {ω | t < T g ω} = {ω | T g ω ≤ t}ᶜ := by
    ext ω; simp [not_le]
  have hle : sequentialTrueCIF μ T t g ≤ 1 := by
    rw [sequentialTrueCIF_def, ← probReal_univ (μ := μ)]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)
  refine ⟨?_, measureReal_nonneg, hle⟩
  rw [sequentialTrueCIF_def, sequentialSurvivalProb_def, hcompl,
    measureReal_compl hmeas, probReal_univ, sub_sub_cancel]

end SequentialCIF

/-! ### Feature Preprocessing and 3-Layer Feature-to-Transition Neural Network -/

/-- Binarization of the final coordinate (index `31`) of a 32-dimensional subject feature vector,
replacing positive values with `1` and non-positive values with `0` while leaving the first 31
coordinates unchanged. -/
noncomputable def binarizeLastFeature (x : Fin 32 → ℝ) : Fin 32 → ℝ :=
  fun i ↦ if i = 31 then (if 0 < x 31 then 1 else 0) else x i

@[simp, grind =]
theorem binarizeLastFeature_apply (x : Fin 32 → ℝ) (i : Fin 32) :
    binarizeLastFeature x i = if i = 31 then (if 0 < x 31 then 1 else 0) else x i := by
  rfl

/-- The binarized final coordinate of a 32-dimensional feature vector takes value either `1` or
`0`. -/
theorem binarizeLastFeature_last_eq_one_or_zero (x : Fin 32 → ℝ) :
    binarizeLastFeature x 31 = 1 ∨ binarizeLastFeature x 31 = 0 := by
  simp only [binarizeLastFeature_apply, ↓reduceIte]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Binarizing the final feature preserves all coordinates `i ≠ 31`. -/
theorem binarizeLastFeature_of_ne_last (x : Fin 32 → ℝ) {i : Fin 32} (hi : i ≠ 31) :
    binarizeLastFeature x i = x i := by
  simp [binarizeLastFeature_apply, hi]

/-- Dense neural network layer mapping an input vector `v : Fin n → ℝ` to `Fin m → ℝ` via weight
matrix `W`, bias vector `b`, and coordinatewise activation function `act`. -/
def simDenseLayer {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (act : ℝ → ℝ)
    (v : Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ act (∑ j : Fin n, W i j * v j + b i)

@[simp, grind =]
theorem simDenseLayer_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (act : ℝ → ℝ) (v : Fin n → ℝ) (i : Fin m) :
    simDenseLayer W b act v i = act (∑ j : Fin n, W i j * v j + b i) := by
  rfl

/-- Parameters of the three-layer fully connected feature-to-transition neural network consisting of
two 32-neuron hidden layers and a 16-unit output layer. -/
@[ext]
structure SimFeatureNetParams where
  /-- Weight matrix of the first 32-neuron $\tanh$ hidden layer. -/
  w1 : Matrix (Fin 32) (Fin 32) ℝ
  /-- Bias vector of the first 32-neuron $\tanh$ hidden layer. -/
  b1 : Fin 32 → ℝ
  /-- Weight matrix of the second 32-neuron $\tanh$ hidden layer. -/
  w2 : Matrix (Fin 32) (Fin 32) ℝ
  /-- Bias vector of the second 32-neuron $\tanh$ hidden layer. -/
  b2 : Fin 32 → ℝ
  /-- Weight matrix of the 16-neuron logistic-sigmoid output layer. -/
  w3 : Matrix (Fin 16) (Fin 32) ℝ
  /-- Bias vector of the 16-neuron logistic-sigmoid output layer. -/
  b3 : Fin 16 → ℝ

/-- Default zero-parameter instance of `SimFeatureNetParams`. -/
instance instInhabitedSimFeatureNetParams : Inhabited SimFeatureNetParams :=
  ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- Evaluation of the three-layer feature-to-transition neural network: after binarizing the 32nd
feature coordinate, the vector passes through two 32-unit $\tanh$ hidden layers and a 16-unit
`Real.sigmoid` output layer. -/
noncomputable def simFeatureNet (net : SimFeatureNetParams) (x : Fin 32 → ℝ) : Fin 16 → ℝ :=
  let h1 := simDenseLayer net.w1 net.b1 Real.tanh (binarizeLastFeature x)
  let h2 := simDenseLayer net.w2 net.b2 Real.tanh h1
  simDenseLayer net.w3 net.b3 Real.sigmoid h2

theorem simFeatureNet_def (net : SimFeatureNetParams) (x : Fin 32 → ℝ) :
    simFeatureNet net x =
      simDenseLayer net.w3 net.b3 Real.sigmoid
        (simDenseLayer net.w2 net.b2 Real.tanh
          (simDenseLayer net.w1 net.b1 Real.tanh (binarizeLastFeature x))) := by
  rfl

/-- Every output coordinate of `simFeatureNet` is strictly positive. -/
theorem simFeatureNet_pos (net : SimFeatureNetParams) (x : Fin 32 → ℝ) (k : Fin 16) :
    0 < simFeatureNet net x k :=
  Real.sigmoid_pos _

/-- Every output coordinate of `simFeatureNet` is strictly less than `1`. -/
theorem simFeatureNet_lt_one (net : SimFeatureNetParams) (x : Fin 32 → ℝ) (k : Fin 16) :
    simFeatureNet net x k < 1 :=
  Real.sigmoid_lt_one _

/-! ### 6-State Disease-Progression Markov Transition Matrix -/

/-- The 16 scalar output parameters $(a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p)$ emitted by
the feature-to-transition neural network to parameterize the 6-state Markov transition matrix. -/
@[ext]
structure SimMarkovNetOutputs where
  /-- Diagonal stay weight $a$ for severity grade 0. -/
  a : ℝ
  /-- Diagonal stay weight $b$ for severity grade 1. -/
  b : ℝ
  /-- Diagonal stay weight $c$ for severity grade 2. -/
  c : ℝ
  /-- Diagonal stay weight $d$ for severity grade 3. -/
  d : ℝ
  /-- Diagonal stay weight $e$ for severity grade 4. -/
  e : ℝ
  /-- Global stay-rate multiplier network factor $f$ in $\varphi = f \lambda_{\mathrm{stay}}$. -/
  f : ℝ
  /-- Subdiagonal progression weight $g$ from severity grade 0 to grade 1. -/
  g : ℝ
  /-- Subdiagonal progression weight $h$ from severity grade 1 to grade 2. -/
  h : ℝ
  /-- Subdiagonal progression weight $i$ from severity grade 2 to grade 3. -/
  i : ℝ
  /-- Subdiagonal progression weight $j$ from severity grade 3 to grade 4. -/
  j : ℝ
  /-- Subdiagonal progression weight $k$ from severity grade 4 to grade 5. -/
  k : ℝ
  /-- Superdiagonal temporary-recovery weight $l$ from severity grade 1 to grade 0. -/
  l : ℝ
  /-- Superdiagonal temporary-recovery weight $m$ from severity grade 2 to grade 1. -/
  m : ℝ
  /-- Superdiagonal temporary-recovery weight $n$ from severity grade 3 to grade 2. -/
  n : ℝ
  /-- Superdiagonal temporary-recovery weight $o$ from severity grade 4 to grade 3. -/
  o : ℝ
  /-- Global progression-rate multiplier network factor $p$ in
  $\pi = p \lambda_{\mathrm{prog}}$. -/
  p : ℝ

/-- Default unit-parameter instance of `SimMarkovNetOutputs`. -/
instance instInhabitedSimMarkovNetOutputs : Inhabited SimMarkovNetOutputs :=
  ⟨⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩⟩

/-- Positivity condition stating that all 16 neural network outputs $(a, \dots, p)$ are strictly
positive. -/
def SimMarkovNetOutputs.IsPositive (out : SimMarkovNetOutputs) : Prop :=
  0 < out.a ∧ 0 < out.b ∧ 0 < out.c ∧ 0 < out.d ∧ 0 < out.e ∧ 0 < out.f ∧ 0 < out.g ∧
    0 < out.h ∧ 0 < out.i ∧ 0 < out.j ∧ 0 < out.k ∧ 0 < out.l ∧ 0 < out.m ∧ 0 < out.n ∧
    0 < out.o ∧ 0 < out.p

@[simp, grind =]
theorem SimMarkovNetOutputs.isPositive_iff (out : SimMarkovNetOutputs) :
    out.IsPositive ↔
      0 < out.a ∧ 0 < out.b ∧ 0 < out.c ∧ 0 < out.d ∧ 0 < out.e ∧ 0 < out.f ∧ 0 < out.g ∧
        0 < out.h ∧ 0 < out.i ∧ 0 < out.j ∧ 0 < out.k ∧ 0 < out.l ∧ 0 < out.m ∧ 0 < out.n ∧
        0 < out.o ∧ 0 < out.p :=
  Iff.rfl

/-- Bundles the 16 outputs of `simFeatureNet net x` into a `SimMarkovNetOutputs` record. -/
noncomputable def simFeatureNetOutputs (net : SimFeatureNetParams) (x : Fin 32 → ℝ) :
    SimMarkovNetOutputs :=
  let y := simFeatureNet net x
  { a := y 0, b := y 1, c := y 2, d := y 3, e := y 4, f := y 5, g := y 6, h := y 7,
    i := y 8, j := y 9, k := y 10, l := y 11, m := y 12, n := y 13, o := y 14, p := y 15 }

theorem simFeatureNetOutputs_def (net : SimFeatureNetParams) (x : Fin 32 → ℝ) :
    simFeatureNetOutputs net x =
      { a := simFeatureNet net x 0, b := simFeatureNet net x 1, c := simFeatureNet net x 2,
        d := simFeatureNet net x 3, e := simFeatureNet net x 4, f := simFeatureNet net x 5,
        g := simFeatureNet net x 6, h := simFeatureNet net x 7, i := simFeatureNet net x 8,
        j := simFeatureNet net x 9, k := simFeatureNet net x 10, l := simFeatureNet net x 11,
        m := simFeatureNet net x 12, n := simFeatureNet net x 13, o := simFeatureNet net x 14,
        p := simFeatureNet net x 15 } := by
  rfl

/-- The 16 outputs produced by `simFeatureNetOutputs` are always strictly positive. -/
theorem simFeatureNetOutputs_isPositive (net : SimFeatureNetParams) (x : Fin 32 → ℝ) :
    (simFeatureNetOutputs net x).IsPositive := by
  simp [SimMarkovNetOutputs.isPositive_iff, simFeatureNetOutputs_def, simFeatureNet_pos]

/-- Progression rate parameter $\lambda_{\mathrm{prog}} = 2$ used in the main simulated dataset
(`Sim-Main`). -/
def simMainLambdaProg : ℝ := 2

/-- Stay rate parameter $\lambda_{\mathrm{stay}} = 1$ used in the main simulated dataset
(`Sim-Main`). -/
def simMainLambdaStay : ℝ := 1

/-- Progression rate parameter $\lambda_{\mathrm{prog}} = 0.02$ used in the low-progression
simulated dataset (`Sim-LackProg`). -/
noncomputable def simLackProgLambdaProg : ℝ := 0.02

/-- Stay rate parameter $\lambda_{\mathrm{stay}} = 1$ used in the low-progression simulated dataset
(`Sim-LackProg`). -/
def simLackProgLambdaStay : ℝ := 1

theorem simMainLambdaProg_def : simMainLambdaProg = 2 := by rfl
theorem simMainLambdaStay_def : simMainLambdaStay = 1 := by rfl
theorem simLackProgLambdaProg_def : simLackProgLambdaProg = 0.02 := by rfl
theorem simLackProgLambdaStay_def : simLackProgLambdaStay = 1 := by rfl

theorem simMainLambdaProg_pos : 0 < simMainLambdaProg := by norm_num [simMainLambdaProg_def]
theorem simMainLambdaStay_pos : 0 < simMainLambdaStay := by norm_num [simMainLambdaStay_def]
theorem simLackProgLambdaProg_pos : 0 < simLackProgLambdaProg := by
  norm_num [simLackProgLambdaProg_def]
theorem simLackProgLambdaStay_pos : 0 < simLackProgLambdaStay := by
  norm_num [simLackProgLambdaStay_def]

/-- Scaled progression multiplier $\pi = p \cdot \lambda_{\mathrm{prog}}$. -/
def simProgScale (out : SimMarkovNetOutputs) (lamProg : ℝ) : ℝ :=
  out.p * lamProg

/-- Scaled stay multiplier $\varphi = f \cdot \lambda_{\mathrm{stay}}$. -/
def simStayScale (out : SimMarkovNetOutputs) (lamStay : ℝ) : ℝ :=
  out.f * lamStay

@[simp, grind =]
theorem simProgScale_def (out : SimMarkovNetOutputs) (lamProg : ℝ) :
    simProgScale out lamProg = out.p * lamProg := by
  rfl

@[simp, grind =]
theorem simStayScale_def (out : SimMarkovNetOutputs) (lamStay : ℝ) :
    simStayScale out lamStay = out.f * lamStay := by
  rfl

/-- The $6 \times 6$ tridiagonal network output matrix over severity grades $\{0, 1, 2, 3, 4, 5\}$
whose rows are $(a, l, 0, 0, 0, 0)$, $(g, b, m, 0, 0, 0)$, $(0, h, c, n, 0, 0)$,
$(0, 0, i, d, o, 0)$, $(0, 0, 0, j, e, 0)$, and $(0, 0, 0, 0, k, 1)$. -/
def simNetOutputMatrix (out : SimMarkovNetOutputs) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun r s ↦
    match r.val, s.val with
    | 0, 0 => out.a
    | 0, 1 => out.l
    | 1, 0 => out.g
    | 1, 1 => out.b
    | 1, 2 => out.m
    | 2, 1 => out.h
    | 2, 2 => out.c
    | 2, 3 => out.n
    | 3, 2 => out.i
    | 3, 3 => out.d
    | 3, 4 => out.o
    | 4, 3 => out.j
    | 4, 4 => out.e
    | 5, 4 => out.k
    | 5, 5 => 1
    | _, _ => 0

/-- The $6 \times 6$ tridiagonal rate-multiplier matrix over severity grades $\{0, 1, 2, 3, 4, 5\}$
with diagonal $\varphi = f \lambda_{\mathrm{stay}}$, subdiagonal
$\pi = p \lambda_{\mathrm{prog}}$, and superdiagonal $1$ on columns $1, 2, 3, 4$ (and $0$ in entry
$(4, 5)$ so that column $5$ is absorbing). -/
def simRateMultiplierMatrix (out : SimMarkovNetOutputs) (lamProg lamStay : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  let π := simProgScale out lamProg
  let φ := simStayScale out lamStay
  fun r s ↦
    match r.val, s.val with
    | 0, 0 => φ
    | 0, 1 => 1
    | 1, 0 => π
    | 1, 1 => φ
    | 1, 2 => 1
    | 2, 1 => π
    | 2, 2 => φ
    | 2, 3 => 1
    | 3, 2 => π
    | 3, 3 => φ
    | 3, 4 => 1
    | 4, 3 => π
    | 4, 4 => φ
    | 5, 4 => π
    | 5, 5 => φ
    | _, _ => 0

/-- The unnormalized $6 \times 6$ transition weight matrix obtained as the Hadamard (entrywise)
product of `simNetOutputMatrix` and `simRateMultiplierMatrix`. -/
def simUnnormalizedMatrix (out : SimMarkovNetOutputs) (lamProg lamStay : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  fun r s ↦ simNetOutputMatrix out r s * simRateMultiplierMatrix out lamProg lamStay r s

@[simp, grind =]
theorem simUnnormalizedMatrix_apply (out : SimMarkovNetOutputs) (lamProg lamStay : ℝ)
    (r s : Fin 6) :
    simUnnormalizedMatrix out lamProg lamStay r s =
      simNetOutputMatrix out r s * simRateMultiplierMatrix out lamProg lamStay r s := by
  rfl

/-- The sum of entries in column `s` of `simUnnormalizedMatrix out lamProg lamStay`. -/
def simColumnSum (out : SimMarkovNetOutputs) (lamProg lamStay : ℝ) (s : Fin 6) : ℝ :=
  ∑ r : Fin 6, simUnnormalizedMatrix out lamProg lamStay r s

theorem simColumnSum_def (out : SimMarkovNetOutputs) (lamProg lamStay : ℝ) (s : Fin 6) :
    simColumnSum out lamProg lamStay s =
      ∑ r : Fin 6, simUnnormalizedMatrix out lamProg lamStay r s := by
  rfl

/-- The normalized $6 \times 6$ Markov transition matrix obtained by dividing each column of
`simUnnormalizedMatrix` by its column sum `simColumnSum`. -/
noncomputable def simTransitionMatrix (out : SimMarkovNetOutputs) (lamProg lamStay : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  fun r s ↦ simUnnormalizedMatrix out lamProg lamStay r s / simColumnSum out lamProg lamStay s

@[simp, grind =]
theorem simTransitionMatrix_apply (out : SimMarkovNetOutputs) (lamProg lamStay : ℝ)
    (r s : Fin 6) :
    simTransitionMatrix out lamProg lamStay r s =
      simUnnormalizedMatrix out lamProg lamStay r s / simColumnSum out lamProg lamStay s := by
  rfl

private theorem fin6_val_three : (3 : Fin 6).val = 3 := rfl
private theorem fin6_val_four : (4 : Fin 6).val = 4 := rfl
private theorem fin6_val_five : (5 : Fin 6).val = 5 := rfl

/-- Every entry of `simUnnormalizedMatrix` is non-negative when the 16 network outputs and the rate
parameters `lamProg`, `lamStay` are positive. -/
theorem simUnnormalizedMatrix_nonneg {out : SimMarkovNetOutputs} (hout : out.IsPositive)
    {lamProg lamStay : ℝ} (hProg : 0 < lamProg) (hStay : 0 < lamStay) (r s : Fin 6) :
    0 ≤ simUnnormalizedMatrix out lamProg lamStay r s := by
  rcases hout with ⟨ha, hb, hc, hd, he, hf, hg, hh, hi, hj, hk, hl, hm, hn, ho, hp⟩
  fin_cases r <;> fin_cases s <;>
    simp only [simUnnormalizedMatrix, simNetOutputMatrix, simRateMultiplierMatrix,
      simProgScale, simStayScale] <;>
    positivity

/-- Every column sum of `simUnnormalizedMatrix` is strictly positive when the 16 network outputs and
the rate parameters `lamProg`, `lamStay` are positive, ensuring that column normalization never
divides by zero. -/
theorem simColumnSum_pos {out : SimMarkovNetOutputs} (hout : out.IsPositive)
    {lamProg lamStay : ℝ} (hProg : 0 < lamProg) (hStay : 0 < lamStay) (s : Fin 6) :
    0 < simColumnSum out lamProg lamStay s := by
  rcases hout with ⟨ha, hb, hc, hd, he, hf, hg, hh, hi, hj, hk, hl, hm, hn, ho, hp⟩
  rw [simColumnSum_def, Fin.sum_univ_six]
  fin_cases s <;>
    simp only [simUnnormalizedMatrix, simNetOutputMatrix, simRateMultiplierMatrix,
      simProgScale, simStayScale, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin6_val_three, fin6_val_four, fin6_val_five] <;>
    positivity

/-- Every entry of `simTransitionMatrix` is non-negative when the 16 network outputs and the rate
parameters `lamProg`, `lamStay` are positive. -/
theorem simTransitionMatrix_nonneg {out : SimMarkovNetOutputs} (hout : out.IsPositive)
    {lamProg lamStay : ℝ} (hProg : 0 < lamProg) (hStay : 0 < lamStay) (r s : Fin 6) :
    0 ≤ simTransitionMatrix out lamProg lamStay r s :=
  div_nonneg (simUnnormalizedMatrix_nonneg hout hProg hStay r s)
    (le_of_lt (simColumnSum_pos hout hProg hStay s))

/-- Each column of `simTransitionMatrix` sums to `1` when the 16 network outputs and the rate
parameters `lamProg`, `lamStay` are positive. -/
theorem sum_simTransitionMatrix_col {out : SimMarkovNetOutputs} (hout : out.IsPositive)
    {lamProg lamStay : ℝ} (hProg : 0 < lamProg) (hStay : 0 < lamStay) (s : Fin 6) :
    ∑ r : Fin 6, simTransitionMatrix out lamProg lamStay r s = 1 := by
  simp only [simTransitionMatrix_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (simColumnSum_pos hout hProg hStay s))

/-- Transitions in `simTransitionMatrix` can only occur between immediately adjacent severity grades
in the sequence: whenever $|r - s| > 1$, the transition entry $(r, s)$ is zero. -/
theorem simTransitionMatrix_eq_zero_of_dist_gt_one (out : SimMarkovNetOutputs)
    (lamProg lamStay : ℝ) (r s : Fin 6) (hdist : 1 < |(r : ℤ) - (s : ℤ)|) :
    simTransitionMatrix out lamProg lamStay r s = 0 := by
  have hnet : simNetOutputMatrix out r s = 0 := by
    fin_cases r <;> fin_cases s <;>
      first | rfl | (exfalso; revert hdist; decide)
  simp [simTransitionMatrix_apply, simUnnormalizedMatrix_apply, hnet]

/-- Severity grade `5` is an absorbing end-stage state of `simTransitionMatrix`: the self-transition
probability at grade `5` is `1` and all transitions from grade `5` to grades `r ≠ 5` have
probability `0`. -/
theorem simTransitionMatrix_absorbing_last {out : SimMarkovNetOutputs} (hout : out.IsPositive)
    (lamProg : ℝ) {lamStay : ℝ} (hStay : 0 < lamStay) :
    simTransitionMatrix out lamProg lamStay 5 5 = 1 ∧
      ∀ r : Fin 6, r ≠ 5 → simTransitionMatrix out lamProg lamStay r 5 = 0 := by
  rcases hout with ⟨_, _, _, _, _, hf, _, _, _, _, _, _, _, _, _, _⟩
  have hcol5 : simColumnSum out lamProg lamStay 5 = out.f * lamStay := by
    rw [simColumnSum_def, Fin.sum_univ_six]
    simp only [simUnnormalizedMatrix, simNetOutputMatrix, simRateMultiplierMatrix,
      simStayScale, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin6_val_three, fin6_val_four, fin6_val_five]
    ring
  have hφ : out.f * lamStay ≠ 0 := ne_of_gt (mul_pos hf hStay)
  refine ⟨?_, ?_⟩
  · rw [simTransitionMatrix_apply, hcol5]
    simp only [simUnnormalizedMatrix, simNetOutputMatrix, simRateMultiplierMatrix,
      simStayScale, Fin.isValue, fin6_val_five, one_mul]
    exact div_self hφ
  · intro r hr
    rw [simTransitionMatrix_apply]
    have hnet : simNetOutputMatrix out r 5 = 0 := by
      fin_cases r <;> first | rfl | exact False.elim (hr rfl)
    simp [simUnnormalizedMatrix_apply, hnet]

/-! ### True Trajectory-Aggregated Markov Cumulative Incidence Function -/

/-- The probability of a discrete-time state trajectory `ω : Fin (N + 1) → Fin 6` of horizon `N`
under a column-oriented transition matrix `P` and initial severity grade `s₀`, equal to
$\prod_{\mathrm{step} < N} P(\omega(\mathrm{step} + 1), \omega(\mathrm{step}))$ when
$\omega(0) = s_0$ and $0$ otherwise. -/
def markovTrajectoryProb {N : ℕ} (P : Matrix (Fin 6) (Fin 6) ℝ) (s₀ : Fin 6)
    (ω : Fin (N + 1) → Fin 6) : ℝ :=
  (if ω 0 = s₀ then 1 else 0) * ∏ step : Fin N, P (ω step.succ) (ω step.castSucc)

theorem markovTrajectoryProb_def {N : ℕ} (P : Matrix (Fin 6) (Fin 6) ℝ) (s₀ : Fin 6)
    (ω : Fin (N + 1) → Fin 6) :
    markovTrajectoryProb P s₀ ω =
      (if ω 0 = s₀ then 1 else 0) * ∏ step : Fin N, P (ω step.succ) (ω step.castSucc) := by
  rfl

/-- Predicate stating that a discrete-time trajectory `ω : Fin (N + 1) → Fin 6` reaches severity
grade at least `g` at some time step `s ≤ t`. -/
def ReachesGradeBy {N : ℕ} (ω : Fin (N + 1) → Fin 6) (t : Fin (N + 1)) (g : Fin 6) : Prop :=
  ∃ s : Fin (N + 1), s ≤ t ∧ g ≤ ω s

@[simp, grind =]
theorem reachesGradeBy_iff {N : ℕ} (ω : Fin (N + 1) → Fin 6) (t : Fin (N + 1)) (g : Fin 6) :
    ReachesGradeBy ω t g ↔ ∃ s : Fin (N + 1), s ≤ t ∧ g ≤ ω s :=
  Iff.rfl

/-- The exact trajectory-aggregated Markov cumulative incidence function $\mathrm{CIF}_g(t)$ at time
step `t` for severity grade `g`, computed by summing the trajectory probabilities of all paths from
initial severity grade `s₀` that reach severity grade at least `g` by time step `t`. -/
def markovTrueCIF {N : ℕ} (P : Matrix (Fin 6) (Fin 6) ℝ) (s₀ : Fin 6) (t : Fin (N + 1))
    (g : Fin 6) : ℝ :=
  ∑ ω : Fin (N + 1) → Fin 6,
    if ∃ s : Fin (N + 1), s ≤ t ∧ g ≤ ω s then markovTrajectoryProb P s₀ ω else 0

theorem markovTrueCIF_def {N : ℕ} (P : Matrix (Fin 6) (Fin 6) ℝ) (s₀ : Fin 6)
    (t : Fin (N + 1)) (g : Fin 6) :
    markovTrueCIF P s₀ t g =
      ∑ ω : Fin (N + 1) → Fin 6,
        if ∃ s : Fin (N + 1), s ≤ t ∧ g ≤ ω s then markovTrajectoryProb P s₀ ω else 0 := by
  rfl

/-- If all entries of `P` are non-negative, then the probability of every discrete-time trajectory
is non-negative. -/
theorem markovTrajectoryProb_nonneg {N : ℕ} {P : Matrix (Fin 6) (Fin 6) ℝ}
    (hP : ∀ r s, 0 ≤ P r s) (s₀ : Fin 6) (ω : Fin (N + 1) → Fin 6) :
    0 ≤ markovTrajectoryProb P s₀ ω := by
  apply mul_nonneg
  · split_ifs <;> norm_num
  · exact Finset.prod_nonneg (fun step _ ↦ hP _ _)

private theorem markovTrajectoryProb_snoc {N : ℕ} (P : Matrix (Fin 6) (Fin 6) ℝ) (s₀ : Fin 6)
    (ω : Fin (N + 1) → Fin 6) (x : Fin 6) :
    markovTrajectoryProb P s₀ (Fin.snoc (α := fun _ ↦ Fin 6) ω x) =
      markovTrajectoryProb P s₀ ω * P x (ω (Fin.last N)) := by
  rw [markovTrajectoryProb_def, markovTrajectoryProb_def, Fin.prod_univ_castSucc]
  have h0 : Fin.snoc (α := fun _ ↦ Fin 6) ω x 0 = ω 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  have hprod :
      (∏ step : Fin N,
          P (Fin.snoc (α := fun _ ↦ Fin 6) ω x step.castSucc.succ)
            (Fin.snoc (α := fun _ ↦ Fin 6) ω x step.castSucc.castSucc)) =
        ∏ step : Fin N, P (ω step.succ) (ω step.castSucc) := by
    apply Finset.prod_congr rfl
    intro step _
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hlast1 : Fin.snoc (α := fun _ ↦ Fin 6) ω x (Fin.last N).succ = x := by
    simp [Fin.succ_last]
  have hlast2 : Fin.snoc (α := fun _ ↦ Fin 6) ω x (Fin.last N).castSucc = ω (Fin.last N) :=
    Fin.snoc_castSucc (α := fun _ ↦ Fin 6) x ω (Fin.last N)
  rw [h0, hprod, hlast1, hlast2, mul_assoc]

/-- For any column-stochastic transition matrix `P` and initial state `s₀`, the trajectory
probabilities `markovTrajectoryProb P s₀ ω` sum to `1` over all length-`N + 1` paths. -/
theorem sum_markovTrajectoryProb_eq_one {N : ℕ} {P : Matrix (Fin 6) (Fin 6) ℝ}
    (hcol : ∀ s, ∑ r : Fin 6, P r s = 1) (s₀ : Fin 6) :
    ∑ ω : Fin (N + 1) → Fin 6, markovTrajectoryProb P s₀ ω = 1 := by
  induction N with
  | zero =>
    have heq :
        (∑ ω : Fin 1 → Fin 6, markovTrajectoryProb P s₀ ω) =
          ∑ x : Fin 6, if x = s₀ then (1 : ℝ) else 0 := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 6)) _ _ (fun ω ↦ ?_)
      simp [markovTrajectoryProb_def]
    rw [heq]
    simp
  | succ N ih =>
    let e : (Fin (N + 1) → Fin 6) × Fin 6 ≃ (Fin (N + 2) → Fin 6) :=
      { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Fin 6) p.1 p.2
        invFun := fun ω ↦ (Fin.init ω, ω (Fin.last (N + 1)))
        left_inv := fun p ↦
          Prod.ext (Fin.init_snoc (α := fun _ ↦ Fin 6) p.2 p.1)
            (Fin.snoc_last (α := fun _ ↦ Fin 6) p.2 p.1)
        right_inv := fun ω ↦ Fin.snoc_init_self (α := fun _ ↦ Fin 6) ω }
    have hsplit :
        (∑ ω : Fin (N + 2) → Fin 6, markovTrajectoryProb P s₀ ω) =
          ∑ p : (Fin (N + 1) → Fin 6) × Fin 6,
            markovTrajectoryProb P s₀ (Fin.snoc (α := fun _ ↦ Fin 6) p.1 p.2) :=
      (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
    rw [hsplit, Fintype.sum_prod_type]
    simp_rw [markovTrajectoryProb_snoc, ← Finset.mul_sum, hcol, mul_one]
    exact ih

/-- If all entries of `P` are non-negative, then the trajectory-aggregated Markov cumulative
incidence function `markovTrueCIF` is non-negative. -/
theorem markovTrueCIF_nonneg {N : ℕ} {P : Matrix (Fin 6) (Fin 6) ℝ} (hP : ∀ r s, 0 ≤ P r s)
    (s₀ : Fin 6) (t : Fin (N + 1)) (g : Fin 6) :
    0 ≤ markovTrueCIF P s₀ t g := by
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact markovTrajectoryProb_nonneg hP s₀ ω
  · exact le_rfl

/-- For any column-stochastic transition matrix `P` with non-negative entries, the
trajectory-aggregated Markov cumulative incidence function `markovTrueCIF` is bounded above
by `1`. -/
theorem markovTrueCIF_le_one {N : ℕ} {P : Matrix (Fin 6) (Fin 6) ℝ} (hP : ∀ r s, 0 ≤ P r s)
    (hcol : ∀ s, ∑ r : Fin 6, P r s = 1) (s₀ : Fin 6) (t : Fin (N + 1)) (g : Fin 6) :
    markovTrueCIF P s₀ t g ≤ 1 := by
  rw [markovTrueCIF_def, ← sum_markovTrajectoryProb_eq_one (N := N) hcol s₀]
  apply Finset.sum_le_sum
  intro ω _
  split_ifs
  · exact le_rfl
  · exact markovTrajectoryProb_nonneg hP s₀ ω

/-- The trajectory-aggregated Markov cumulative incidence function `markovTrueCIF` is monotonically
non-decreasing in time `t` whenever `P` has non-negative entries. -/
theorem markovTrueCIF_mono_time {N : ℕ} {P : Matrix (Fin 6) (Fin 6) ℝ} (hP : ∀ r s, 0 ≤ P r s)
    (s₀ : Fin 6) {t₁ t₂ : Fin (N + 1)} (ht : t₁ ≤ t₂) (g : Fin 6) :
    markovTrueCIF P s₀ t₁ g ≤ markovTrueCIF P s₀ t₂ g := by
  apply Finset.sum_le_sum
  intro ω _
  split_ifs with h₁ h₂
  · exact le_rfl
  · rcases h₁ with ⟨s, hs, hg⟩
    exact False.elim (h₂ ⟨s, le_trans hs ht, hg⟩)
  · exact markovTrajectoryProb_nonneg hP s₀ ω
  · exact le_rfl

/-- The trajectory-aggregated Markov cumulative incidence function `markovTrueCIF` is antitone
(monotonically non-increasing) in the target severity grade `g` whenever `P` has non-negative
entries: the cumulative incidence of a higher severity grade `g₂` never exceeds that of a lower
severity grade `g₁` at the same time `t`. -/
theorem markovTrueCIF_anti_grade {N : ℕ} {P : Matrix (Fin 6) (Fin 6) ℝ} (hP : ∀ r s, 0 ≤ P r s)
    (s₀ : Fin 6) (t : Fin (N + 1)) {g₁ g₂ : Fin 6} (hg : g₁ ≤ g₂) :
    markovTrueCIF P s₀ t g₂ ≤ markovTrueCIF P s₀ t g₁ := by
  apply Finset.sum_le_sum
  intro ω _
  split_ifs with h₂ h₁
  · exact le_rfl
  · rcases h₂ with ⟨s, hs, hω⟩
    exact False.elim (h₁ ⟨s, hs, le_trans hg hω⟩)
  · exact markovTrajectoryProb_nonneg hP s₀ ω
  · exact le_rfl

/-- For the simulated transition matrix `simTransitionMatrix out lamProg lamStay` with positive
network outputs and positive rate multipliers, `markovTrueCIF` takes values in `[0, 1]`. -/
theorem simTransitionMatrix_markovTrueCIF_mem_Icc {N : ℕ} {out : SimMarkovNetOutputs}
    (hout : out.IsPositive) {lamProg lamStay : ℝ} (hProg : 0 < lamProg) (hStay : 0 < lamStay)
    (s₀ : Fin 6) (t : Fin (N + 1)) (g : Fin 6) :
    0 ≤ markovTrueCIF (simTransitionMatrix out lamProg lamStay) s₀ t g ∧
      markovTrueCIF (simTransitionMatrix out lamProg lamStay) s₀ t g ≤ 1 :=
  ⟨markovTrueCIF_nonneg (simTransitionMatrix_nonneg hout hProg hStay) s₀ t g,
   markovTrueCIF_le_one (simTransitionMatrix_nonneg hout hProg hStay)
     (sum_simTransitionMatrix_col hout hProg hStay) s₀ t g⟩

/-- For the simulated transition matrix `simTransitionMatrix out lamProg lamStay` with positive
network outputs and positive rate multipliers, the trajectory-aggregated cumulative incidence
function is monotonically non-decreasing in time and antitone in severity grade. -/
theorem simTransitionMatrix_markovTrueCIF_mono_and_anti {N : ℕ} {out : SimMarkovNetOutputs}
    (hout : out.IsPositive) {lamProg lamStay : ℝ} (hProg : 0 < lamProg) (hStay : 0 < lamStay)
    (s₀ : Fin 6) :
    (∀ ⦃t₁ t₂ : Fin (N + 1)⦄, t₁ ≤ t₂ → ∀ g : Fin 6,
      markovTrueCIF (simTransitionMatrix out lamProg lamStay) s₀ t₁ g ≤
        markovTrueCIF (simTransitionMatrix out lamProg lamStay) s₀ t₂ g) ∧
    (∀ (t : Fin (N + 1)) ⦃g₁ g₂ : Fin 6⦄, g₁ ≤ g₂ →
      markovTrueCIF (simTransitionMatrix out lamProg lamStay) s₀ t g₂ ≤
        markovTrueCIF (simTransitionMatrix out lamProg lamStay) s₀ t g₁) :=
  ⟨fun _ _ ht g ↦ markovTrueCIF_mono_time (simTransitionMatrix_nonneg hout hProg hStay) s₀ ht g,
   fun t _ _ hg ↦ markovTrueCIF_anti_grade (simTransitionMatrix_nonneg hout hProg hStay) s₀ t hg⟩

/-- In the main simulation regime (`Sim-Main`, with $\lambda_{\mathrm{prog}} = 2$ and
$\lambda_{\mathrm{stay}} = 1$), the trajectory-aggregated cumulative incidence function for any
positive network output vector is monotonically non-decreasing in time and antitone in severity
grade. -/
theorem simMainMarkovTrueCIF_mono_and_anti {N : ℕ} {out : SimMarkovNetOutputs}
    (hout : out.IsPositive) (s₀ : Fin 6) :
    (∀ ⦃t₁ t₂ : Fin (N + 1)⦄, t₁ ≤ t₂ → ∀ g : Fin 6,
      markovTrueCIF (simTransitionMatrix out simMainLambdaProg simMainLambdaStay) s₀ t₁ g ≤
        markovTrueCIF (simTransitionMatrix out simMainLambdaProg simMainLambdaStay) s₀ t₂ g) ∧
    (∀ (t : Fin (N + 1)) ⦃g₁ g₂ : Fin 6⦄, g₁ ≤ g₂ →
      markovTrueCIF (simTransitionMatrix out simMainLambdaProg simMainLambdaStay) s₀ t g₂ ≤
        markovTrueCIF (simTransitionMatrix out simMainLambdaProg simMainLambdaStay) s₀ t g₁) :=
  simTransitionMatrix_markovTrueCIF_mono_and_anti hout simMainLambdaProg_pos simMainLambdaStay_pos
    s₀

/-- In the low-progression simulation regime (`Sim-LackProg`, with
$\lambda_{\mathrm{prog}} = 0.02$ and $\lambda_{\mathrm{stay}} = 1$), the trajectory-aggregated
cumulative incidence function for any positive network output vector is monotonically
non-decreasing in time and antitone in severity grade. -/
theorem simLackProgMarkovTrueCIF_mono_and_anti {N : ℕ} {out : SimMarkovNetOutputs}
    (hout : out.IsPositive) (s₀ : Fin 6) :
    (∀ ⦃t₁ t₂ : Fin (N + 1)⦄, t₁ ≤ t₂ → ∀ g : Fin 6,
      markovTrueCIF (simTransitionMatrix out simLackProgLambdaProg simLackProgLambdaStay) s₀ t₁ g ≤
        markovTrueCIF
          (simTransitionMatrix out simLackProgLambdaProg simLackProgLambdaStay) s₀ t₂ g) ∧
    (∀ (t : Fin (N + 1)) ⦃g₁ g₂ : Fin 6⦄, g₁ ≤ g₂ →
      markovTrueCIF (simTransitionMatrix out simLackProgLambdaProg simLackProgLambdaStay) s₀ t g₂ ≤
        markovTrueCIF
          (simTransitionMatrix out simLackProgLambdaProg simLackProgLambdaStay) s₀ t g₁) :=
  simTransitionMatrix_markovTrueCIF_mono_and_anti hout simLackProgLambdaProg_pos
    simLackProgLambdaStay_pos s₀

/-- Non-vacuity witness: there exist concrete neural-network parameters and a subject feature
vector whose generated `Sim-Main` transition matrix is entrywise non-negative, column-stochastic,
tridiagonal, and absorbing at severity grade `5`, and whose trajectory-aggregated cumulative
incidence function lies in `[0, 1]`, is monotone in time, and is antitone in severity grade. -/
theorem exists_simFeatureNet_transition_and_cif {N : ℕ} (s₀ : Fin 6) :
    ∃ (net : SimFeatureNetParams) (x : Fin 32 → ℝ),
      let out := simFeatureNetOutputs net x
      let P := simTransitionMatrix out simMainLambdaProg simMainLambdaStay
      (∀ r s, 0 ≤ P r s) ∧
      (∀ s, ∑ r : Fin 6, P r s = 1) ∧
      (∀ r s : Fin 6, 1 < |(r : ℤ) - (s : ℤ)| → P r s = 0) ∧
      (P 5 5 = 1 ∧ ∀ r : Fin 6, r ≠ 5 → P r 5 = 0) ∧
      (∀ (t : Fin (N + 1)) (g : Fin 6),
        0 ≤ markovTrueCIF P s₀ t g ∧ markovTrueCIF P s₀ t g ≤ 1) ∧
      (∀ ⦃t₁ t₂ : Fin (N + 1)⦄, t₁ ≤ t₂ → ∀ g : Fin 6,
        markovTrueCIF P s₀ t₁ g ≤ markovTrueCIF P s₀ t₂ g) ∧
      (∀ (t : Fin (N + 1)) ⦃g₁ g₂ : Fin 6⦄, g₁ ≤ g₂ →
        markovTrueCIF P s₀ t g₂ ≤ markovTrueCIF P s₀ t g₁) := by
  let net : SimFeatureNetParams :=
    { w1 := 1, b1 := fun _ ↦ 1, w2 := 1, b2 := fun _ ↦ 1,
      w3 := fun _ _ ↦ 1, b3 := fun _ ↦ 1 }
  let x : Fin 32 → ℝ := fun i ↦ (i : ℝ) + 1
  have hout := simFeatureNetOutputs_isPositive net x
  have hmono := simMainMarkovTrueCIF_mono_and_anti (N := N) hout s₀
  exact ⟨net, x,
    simTransitionMatrix_nonneg hout simMainLambdaProg_pos simMainLambdaStay_pos,
    sum_simTransitionMatrix_col hout simMainLambdaProg_pos simMainLambdaStay_pos,
    simTransitionMatrix_eq_zero_of_dist_gt_one _ _ _,
    simTransitionMatrix_absorbing_last hout _ simMainLambdaStay_pos,
    fun t g ↦ simTransitionMatrix_markovTrueCIF_mem_Icc hout simMainLambdaProg_pos
      simMainLambdaStay_pos s₀ t g,
    hmono.1, hmono.2⟩

end Papers.arxiv_2504_04997
