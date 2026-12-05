module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Rezzouk, "Criticality of the abelian
   sandpile in dimension 1", arXiv:2509.03697 (v1), https://arxiv.org/abs/2509.03697. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Definitions for the Dissipative Abelian Sandpile and Trapped Random Walk in Dimension 1

Core definitions for the one-dimensional dissipative Abelian sandpile model and the associated
trapped random walk on $\mathbb{Z} \cup \{s\}$ (represented by `WalkState`, where
`siteState x = WalkState.site x` is site $x \in \mathbb{Z}$ and `sinkState = WalkState.sink` is
the absorbing sink $s$):

1. **Graph degree, Laplacian, and Green's function**:
   `vertexDeg`, `graphLaplacian`, `truncatedVolume`, `truncatedLaplacian`,
   `truncatedTransitionMatrix`, `occupationSeries`, `occupationMatrix`, `truncatedGreenENNReal`,
   `truncatedGreenMatrix`, `greenFun`, `IsNonCritical`, and `IsCritical`.
2. **Trapped random walk transition kernel and stopping times**:
   `WalkState`, `siteState`, `sinkState`, `transitionProb`, `trappedWalkMeasure`,
   `trappedWalkKernel` (`IsMarkovKernel`), `sinkSet`, `truncatedExitSet`, `posHalfLineExitSet`,
   `negHalfLineExitSet`, `intervalExitSet`, `expectedStoppingTime`,
   `expectedTruncatedStoppingTime`, `expectedPosHalfLineTime`, `expectedNegHalfLineTime`, and
   `expectedIntervalStoppingTime`.
3. **Half-line trap sequences, recursive sequences $(p_n, q_n)$, and barycentric decomposition**:
   `IsTrapSeq`, `trapSetOfSeq`, `IsHalfLineCritical`, `seqP`, `seqQ`, `seqA`, `seqMatrix`,
   `weightW`, `baryMu`, `baryEps`, `baryU`, `tailR`, and `goldenRatioSq`.

## Main declarations

* `Papers.«arxiv-2509.03697».vertexDeg`, `Papers.«arxiv-2509.03697».graphLaplacian`,
  `Papers.«arxiv-2509.03697».truncatedLaplacian`, `Papers.«arxiv-2509.03697».truncatedGreenENNReal`,
  `Papers.«arxiv-2509.03697».truncatedGreenMatrix`, `Papers.«arxiv-2509.03697».greenFun`,
  `Papers.«arxiv-2509.03697».IsNonCritical`, `Papers.«arxiv-2509.03697».IsCritical`.
* `Papers.«arxiv-2509.03697».WalkState`, `Papers.«arxiv-2509.03697».transitionProb`,
  `Papers.«arxiv-2509.03697».trappedWalkKernel`,
  `Papers.«arxiv-2509.03697».expectedStoppingTime`,
  `Papers.«arxiv-2509.03697».expectedTruncatedStoppingTime`,
  `Papers.«arxiv-2509.03697».expectedPosHalfLineTime`,
  `Papers.«arxiv-2509.03697».expectedNegHalfLineTime`.
* `Papers.«arxiv-2509.03697».IsTrapSeq`, `Papers.«arxiv-2509.03697».trapSetOfSeq`,
  `Papers.«arxiv-2509.03697».IsHalfLineCritical`, `Papers.«arxiv-2509.03697».seqP`,
  `Papers.«arxiv-2509.03697».seqQ`, `Papers.«arxiv-2509.03697».seqA`,
  `Papers.«arxiv-2509.03697».seqMatrix`, `Papers.«arxiv-2509.03697».weightW`,
  `Papers.«arxiv-2509.03697».baryMu`, `Papers.«arxiv-2509.03697».baryEps`,
  `Papers.«arxiv-2509.03697».baryU`, `Papers.«arxiv-2509.03697».tailR`,
  `Papers.«arxiv-2509.03697».goldenRatioSq`.

## Source correspondence

* `AbelianSandpile.tex` (`arXiv:2509.03697v1`):
  `\label{eq:P(x,y)}` (`transitionProb`, `trappedWalkKernel`),
  `\label{def:T_n}` (`truncatedExitSet`, `expectedTruncatedStoppingTime`),
  `\label{eq:defp_nq_n}` (`seqP`, `seqQ`, `seqA`),
  Section 3 Definitions 3.1, 3.2, 3.4 (`vertexDeg`, `graphLaplacian`, `truncatedLaplacian`,
  `truncatedTransitionMatrix`, `occupationMatrix`, `truncatedGreenENNReal`, `truncatedGreenMatrix`,
  `greenFun`, `IsNonCritical`, `IsCritical`),
  `\label{eq:defM}` (`seqMatrix`, `weightW`),
  `\label{eq:sommemu_nvaut1}` (`baryMu`, `baryEps`, `baryU`),
  `\label{eq:defR_k}` (`tailR`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_03697

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology Matrix

/-! ### 1. Graph degree, discrete Laplacian, and restricted Green's function -/

/-- Vertex degree $\deg_D(x) = 2 + \mathbf{1}_{x \in D}$ of a site $x \in \mathbb{Z}$ in the
one-dimensional sandpile graph with trap set $D \subseteq \mathbb{Z}$: equal to $3$ if $x \in D$
and $2$ if $x \notin D$. -/
noncomputable def vertexDeg (D : Set ℤ) (x : ℤ) : ℕ := by
  classical
  exact if x ∈ D then 3 else 2

/-- Definitional expansion of `vertexDeg`. -/
theorem vertexDeg_def (D : Set ℤ) (x : ℤ) [Decidable (x ∈ D)] :
    vertexDeg D x = if x ∈ D then 3 else 2 := by
  classical
  simp only [vertexDeg]
  split_ifs <;> rfl

@[simp, grind =]
theorem vertexDeg_of_mem {D : Set ℤ} {x : ℤ} (hx : x ∈ D) : vertexDeg D x = 3 := by
  classical
  rw [vertexDeg_def, ite_eq_left hx]

@[simp, grind =]
theorem vertexDeg_of_notMem {D : Set ℤ} {x : ℤ} (hx : x ∉ D) : vertexDeg D x = 2 := by
  classical
  rw [vertexDeg_def, ite_eq_right hx]

/-- Every vertex degree satisfies $2 \le \deg_D(x) \le 3$. -/
theorem two_le_vertexDeg (D : Set ℤ) (x : ℤ) : 2 ≤ vertexDeg D x := by
  by_cases hx : x ∈ D <;> simp [hx]

/-- Every vertex degree is bounded above by $3$. -/
theorem vertexDeg_le_three (D : Set ℤ) (x : ℤ) : vertexDeg D x ≤ 3 := by
  by_cases hx : x ∈ D <;> simp [hx]

/-- Every vertex has positive degree. -/
theorem vertexDeg_pos (D : Set ℤ) (x : ℤ) : 0 < vertexDeg D x :=
  lt_of_lt_of_le (by decide : 0 < 2) (two_le_vertexDeg D x)

/-- Nearest-neighbor adjacency relation $x \sim_{\mathbb{Z}} y$ on $\mathbb{Z}$, holding when
$|x - y| = 1$ (equivalently $y = x + 1$ or $y = x - 1$). -/
def IsIntNeighbor (x y : ℤ) : Prop :=
  y = x + 1 ∨ y = x - 1

theorem isIntNeighbor_def (x y : ℤ) : IsIntNeighbor x y = (y = x + 1 ∨ y = x - 1) := rfl

@[simp, grind =]
theorem isIntNeighbor_iff {x y : ℤ} : IsIntNeighbor x y ↔ y = x + 1 ∨ y = x - 1 := Iff.rfl

theorem IsIntNeighbor.symm {x y : ℤ} (h : IsIntNeighbor x y) : IsIntNeighbor y x := by
  rcases h with rfl | rfl
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

theorem isIntNeighbor_comm (x y : ℤ) : IsIntNeighbor x y ↔ IsIntNeighbor y x :=
  ⟨IsIntNeighbor.symm, IsIntNeighbor.symm⟩

theorem IsIntNeighbor.ne {x y : ℤ} (h : IsIntNeighbor x y) : x ≠ y := by
  rcases h with rfl | rfl <;> omega

instance instDecidableIsIntNeighbor (x y : ℤ) : Decidable (IsIntNeighbor x y) :=
  inferInstanceAs (Decidable (y = x + 1 ∨ y = x - 1))

/-- Discrete graph Laplacian $\Delta_{x,y}$ of the dissipative sandpile graph on $\mathbb{Z}$ with
trap set $D \subseteq \mathbb{Z}$:
$$\Delta_{x,y} = \begin{cases} \deg_D(x) & \text{if } x = y, \\ -1 & \text{if } |x - y| = 1, \\
0 & \text{otherwise.} \end{cases}$$ -/
noncomputable def graphLaplacian (D : Set ℤ) (x y : ℤ) : ℝ :=
  if x = y then (vertexDeg D x : ℝ)
  else if IsIntNeighbor x y then -1
  else 0

theorem graphLaplacian_def (D : Set ℤ) (x y : ℤ) :
    graphLaplacian D x y =
      if x = y then (vertexDeg D x : ℝ) else if IsIntNeighbor x y then -1 else 0 := rfl

@[simp, grind =]
theorem graphLaplacian_self (D : Set ℤ) (x : ℤ) :
    graphLaplacian D x x = (vertexDeg D x : ℝ) := by
  simp [graphLaplacian]

theorem graphLaplacian_of_isIntNeighbor (D : Set ℤ) {x y : ℤ} (h : IsIntNeighbor x y) :
    graphLaplacian D x y = -1 := by
  rw [graphLaplacian_def, ite_eq_right h.ne, ite_eq_left h]

theorem graphLaplacian_of_ne_of_not_isIntNeighbor (D : Set ℤ) {x y : ℤ} (hne : x ≠ y)
    (hnot : ¬ IsIntNeighbor x y) : graphLaplacian D x y = 0 := by
  rw [graphLaplacian_def, ite_eq_right hne, ite_eq_right hnot]

/-- Finite volume $V_n = \llbracket -n, n \rrbracket \subseteq \mathbb{Z}$ as a `Finset ℤ`. -/
def truncatedVolume (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(n : ℤ)) (n : ℤ)

@[simp]
theorem mem_truncatedVolume_iff {n : ℕ} {x : ℤ} :
    x ∈ truncatedVolume n ↔ -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) :=
  Finset.mem_Icc

/-- Restricted discrete Laplacian matrix $\Delta_n$ on $V_n = \llbracket -n, n \rrbracket$. -/
noncomputable def truncatedLaplacian (D : Set ℤ) (n : ℕ) :
    Matrix (truncatedVolume n) (truncatedVolume n) ℝ :=
  Matrix.of fun x y ↦ graphLaplacian D x.1 y.1

@[simp, grind =]
theorem truncatedLaplacian_apply (D : Set ℤ) (n : ℕ) (x y : truncatedVolume n) :
    truncatedLaplacian D n x y = graphLaplacian D x.1 y.1 := rfl

/-- Diagonal degree matrix $\Lambda_n$ on $V_n = \llbracket -n, n \rrbracket$ with
$\Lambda_n(x, x) = \deg_D(x)$. -/
noncomputable def truncatedDegreeMatrix (D : Set ℤ) (n : ℕ) :
    Matrix (truncatedVolume n) (truncatedVolume n) ℝ :=
  Matrix.diagonal fun x ↦ (vertexDeg D x.1 : ℝ)

@[simp, grind =]
theorem truncatedDegreeMatrix_apply_self (D : Set ℤ) (n : ℕ) (x : truncatedVolume n) :
    truncatedDegreeMatrix D n x x = (vertexDeg D x.1 : ℝ) := by
  simp [truncatedDegreeMatrix]

/-- Sub-stochastic transition matrix $P_n$ of the trapped random walk restricted to
$V_n = \llbracket -n, n \rrbracket$, given by
$P_n(x, y) = \delta_{x,y} - \Delta_n(x, y) / \deg_D(x)$. -/
noncomputable def truncatedTransitionMatrix (D : Set ℤ) (n : ℕ) :
    Matrix (truncatedVolume n) (truncatedVolume n) ℝ :=
  Matrix.of fun x y ↦
    if IsIntNeighbor x.1 y.1 then (vertexDeg D x.1 : ℝ)⁻¹ else 0

@[simp, grind =]
theorem truncatedTransitionMatrix_apply (D : Set ℤ) (n : ℕ) (x y : truncatedVolume n) :
    truncatedTransitionMatrix D n x y =
      if IsIntNeighbor x.1 y.1 then (vertexDeg D x.1 : ℝ)⁻¹ else 0 := rfl

/-! ### 2. Trapped random walk transition kernel and stopping times -/

/-- State space $\mathbb{Z} \sqcup \{s\}$ of the trapped random walk, where `WalkState.site x`
represents integer site $x \in \mathbb{Z}$ and `WalkState.sink` represents the absorbing sink $s$.
-/
inductive WalkState : Type
  | site (x : ℤ) : WalkState
  | sink : WalkState
  deriving DecidableEq

/-- Embedding of an integer lattice site $x \in \mathbb{Z}$ into `WalkState`. -/
abbrev siteState (x : ℤ) : WalkState := WalkState.site x

/-- The absorbing sink state $s \in \mathbb{Z} \sqcup \{s\}$. -/
abbrev sinkState : WalkState := WalkState.sink

instance instMeasurableSpaceWalkState : MeasurableSpace WalkState := ⊤

instance instDiscreteMeasurableSpaceWalkState : DiscreteMeasurableSpace WalkState :=
  ⟨fun _ ↦ trivial⟩

instance instCountableWalkState : Countable WalkState :=
  Function.Injective.countable (f := fun u : WalkState ↦ match u with
    | .site x => some x
    | .sink => none) (by
    intro a b h
    cases a <;> cases b <;> simp_all)

/-- One-step transition probabilities $P(x, y)$ of the trapped random walk on
$\mathbb{Z} \sqcup \{s\}$ (`WalkState`). -/
noncomputable def transitionProb (D : Set ℤ) : WalkState → WalkState → ℝ
  | .sink, .sink => 1
  | .sink, .site _ => 0
  | .site x, .sink => by
      classical
      exact if x ∈ D then (3 : ℝ)⁻¹ else 0
  | .site x, .site y =>
      if IsIntNeighbor x y then (vertexDeg D x : ℝ)⁻¹ else 0

@[simp, grind =]
theorem transitionProb_sink_sink (D : Set ℤ) :
    transitionProb D sinkState sinkState = 1 := rfl

@[simp, grind =]
theorem transitionProb_sink_site (D : Set ℤ) (y : ℤ) :
    transitionProb D sinkState (siteState y) = 0 := rfl

theorem transitionProb_site_sink_of_mem {D : Set ℤ} {x : ℤ} (hx : x ∈ D) :
    transitionProb D (siteState x) sinkState = (3 : ℝ)⁻¹ := by
  classical
  simp [transitionProb, hx]

theorem transitionProb_site_sink_of_notMem {D : Set ℤ} {x : ℤ} (hx : x ∉ D) :
    transitionProb D (siteState x) sinkState = 0 := by
  classical
  simp [transitionProb, hx]

@[simp, grind =]
theorem transitionProb_site_site (D : Set ℤ) (x y : ℤ) :
    transitionProb D (siteState x) (siteState y) =
      if IsIntNeighbor x y then (vertexDeg D x : ℝ)⁻¹ else 0 := rfl

/-- One-step transition probability measure on `WalkState` from a state
$u \in \mathbb{Z} \sqcup \{s\}$ for the trapped random walk with trap set $D \subseteq \mathbb{Z}$.
-/
noncomputable def trappedWalkMeasure (D : Set ℤ) : WalkState → Measure WalkState
  | .sink => Measure.dirac sinkState
  | .site x => by
      classical
      exact if x ∈ D then
        (3⁻¹ : ℝ≥0∞) • Measure.dirac (siteState (x - 1)) +
          (3⁻¹ : ℝ≥0∞) • Measure.dirac (siteState (x + 1)) +
          (3⁻¹ : ℝ≥0∞) • Measure.dirac sinkState
      else
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (siteState (x - 1)) +
          (2⁻¹ : ℝ≥0∞) • Measure.dirac (siteState (x + 1))

@[simp, grind =]
theorem trappedWalkMeasure_sink (D : Set ℤ) :
    trappedWalkMeasure D sinkState = Measure.dirac sinkState := rfl

theorem trappedWalkMeasure_site_of_mem {D : Set ℤ} {x : ℤ} (hx : x ∈ D) :
    trappedWalkMeasure D (siteState x) =
      (3⁻¹ : ℝ≥0∞) • Measure.dirac (siteState (x - 1)) +
        (3⁻¹ : ℝ≥0∞) • Measure.dirac (siteState (x + 1)) +
        (3⁻¹ : ℝ≥0∞) • Measure.dirac sinkState := by
  classical
  simp [trappedWalkMeasure, hx]

theorem trappedWalkMeasure_site_of_notMem {D : Set ℤ} {x : ℤ} (hx : x ∉ D) :
    trappedWalkMeasure D (siteState x) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (siteState (x - 1)) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (siteState (x + 1)) := by
  classical
  simp [trappedWalkMeasure, hx]

private lemma three_inv_add_three_inv_add_three_inv :
    (3⁻¹ : ℝ≥0∞) + 3⁻¹ + 3⁻¹ = 1 := by
  have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3top : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc (3⁻¹ : ℝ≥0∞) + 3⁻¹ + 3⁻¹ = 3 * 3⁻¹ := by ring
    _ = 1 := ENNReal.mul_inv_cancel h3 h3top

private lemma two_inv_add_two_inv :
    (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 2 * 2⁻¹ := by ring
    _ = 1 := ENNReal.mul_inv_cancel h2 h2top

/-- For every state $u \in \mathbb{Z} \sqcup \{s\}$, `trappedWalkMeasure D u` is a probability
measure. -/
instance instIsProbabilityMeasureTrappedWalkMeasure (D : Set ℤ) (u : WalkState) :
    IsProbabilityMeasure (trappedWalkMeasure D u) := by
  refine ⟨?_⟩
  cases u with
  | sink =>
    simp
  | site x =>
    by_cases hx : x ∈ D
    · rw [trappedWalkMeasure_site_of_mem hx]
      simp [three_inv_add_three_inv_add_three_inv]
    · rw [trappedWalkMeasure_site_of_notMem hx]
      simp [two_inv_add_two_inv]

/-- Homogeneous Markov transition kernel of the trapped random walk on
$\mathbb{Z} \sqcup \{s\}$ (`WalkState`) with trap set $D \subseteq \mathbb{Z}$. -/
noncomputable def trappedWalkKernel (D : Set ℤ) : Kernel WalkState WalkState :=
  Kernel.ofFunOfCountable (trappedWalkMeasure D)

@[simp, grind =]
theorem trappedWalkKernel_apply (D : Set ℤ) (u : WalkState) :
    trappedWalkKernel D u = trappedWalkMeasure D u := rfl

/-- `trappedWalkKernel D` is a Markov kernel. -/
instance instIsMarkovKernelTrappedWalkKernel (D : Set ℤ) :
    IsMarkovKernel (trappedWalkKernel D) :=
  ⟨fun u ↦ inferInstanceAs (IsProbabilityMeasure (trappedWalkMeasure D u))⟩

theorem lintegral_trappedWalkKernel_sink (D : Set ℤ) (f : WalkState → ℝ≥0∞) :
    ∫⁻ y, f y ∂(trappedWalkKernel D sinkState) = f sinkState := by
  rw [trappedWalkKernel_apply, trappedWalkMeasure_sink,
    lintegral_dirac' _ (measurable_of_countable f)]

theorem lintegral_trappedWalkKernel_site_of_mem {D : Set ℤ} {x : ℤ} (hx : x ∈ D)
    (f : WalkState → ℝ≥0∞) :
    ∫⁻ y, f y ∂(trappedWalkKernel D (siteState x)) =
      (3⁻¹ : ℝ≥0∞) * f (siteState (x - 1)) +
        (3⁻¹ : ℝ≥0∞) * f (siteState (x + 1)) +
        (3⁻¹ : ℝ≥0∞) * f sinkState := by
  have hf : Measurable f := measurable_of_countable f
  rw [trappedWalkKernel_apply, trappedWalkMeasure_site_of_mem hx,
    lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hf,
    lintegral_dirac' _ hf, lintegral_dirac' _ hf]
  rfl

theorem lintegral_trappedWalkKernel_site_of_notMem {D : Set ℤ} {x : ℤ} (hx : x ∉ D)
    (f : WalkState → ℝ≥0∞) :
    ∫⁻ y, f y ∂(trappedWalkKernel D (siteState x)) =
      (2⁻¹ : ℝ≥0∞) * f (siteState (x - 1)) +
        (2⁻¹ : ℝ≥0∞) * f (siteState (x + 1)) := by
  have hf : Measurable f := measurable_of_countable f
  rw [trappedWalkKernel_apply, trappedWalkMeasure_site_of_notMem hx,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hf, lintegral_dirac' _ hf]
  rfl

/-- Target singleton `{sinkState}` representing absorption in the sink $s$. -/
def sinkSet : Set WalkState := {sinkState}

theorem sinkState_mem_sinkSet : sinkState ∈ sinkSet := rfl

@[simp]
theorem siteState_notMem_sinkSet (x : ℤ) : siteState x ∉ sinkSet := by
  simp [sinkSet, siteState, sinkState]

/-- Target set for the truncated stopping time $T_n$ on $V_n = \llbracket -n, n \rrbracket$:
the walker stops upon reaching the sink $s$ or exiting $\llbracket -n, n \rrbracket$. -/
def truncatedExitSet (n : ℕ) : Set WalkState :=
  {u : WalkState | ∀ x : ℤ, u = siteState x → ¬ (-(n : ℤ) ≤ x ∧ x ≤ (n : ℤ))}

@[simp]
theorem sinkState_mem_truncatedExitSet (n : ℕ) : sinkState ∈ truncatedExitSet n := by
  simp [truncatedExitSet]

@[simp]
theorem siteState_mem_truncatedExitSet_iff {n : ℕ} {x : ℤ} :
    siteState x ∈ truncatedExitSet n ↔ x ∉ truncatedVolume n := by
  simp [truncatedExitSet, truncatedVolume]

/-- Target set $\{0, s\} \cup \mathbb{Z}_{<0}$ for the positive half-line walk on
$\mathbb{Z}_{>0}$, stopping upon hitting $0$ or the sink $s$ (or any site $\le 0$). -/
def posHalfLineExitSet : Set WalkState :=
  {u : WalkState | ∀ x : ℤ, u = siteState x → x ≤ 0}

@[simp]
theorem sinkState_mem_posHalfLineExitSet : sinkState ∈ posHalfLineExitSet := by
  simp [posHalfLineExitSet]

@[simp]
theorem siteState_mem_posHalfLineExitSet_iff {x : ℤ} :
    siteState x ∈ posHalfLineExitSet ↔ x ≤ 0 := by
  simp [posHalfLineExitSet]

/-- Target set $\{0, s\} \cup \mathbb{Z}_{>0}$ for the negative half-line walk on
$\mathbb{Z}_{<0}$, stopping upon hitting $0$ or the sink $s$ (or any site $\ge 0$). -/
def negHalfLineExitSet : Set WalkState :=
  {u : WalkState | ∀ x : ℤ, u = siteState x → 0 ≤ x}

@[simp]
theorem sinkState_mem_negHalfLineExitSet : sinkState ∈ negHalfLineExitSet := by
  simp [negHalfLineExitSet]

@[simp]
theorem siteState_mem_negHalfLineExitSet_iff {x : ℤ} :
    siteState x ∈ negHalfLineExitSet ↔ 0 ≤ x := by
  simp [negHalfLineExitSet]

/-- Target set $\{0, M, s\}$ (or outside $\llbracket 1, M - 1 \rrbracket$) for the truncated
positive half-line walk on $\llbracket 1, M - 1 \rrbracket$. -/
def intervalExitSet (M : ℤ) : Set WalkState :=
  {u : WalkState | ∀ x : ℤ, u = siteState x → ¬ (1 ≤ x ∧ x < M)}

@[simp]
theorem sinkState_mem_intervalExitSet (M : ℤ) : sinkState ∈ intervalExitSet M := by
  simp [intervalExitSet]

@[simp]
theorem siteState_mem_intervalExitSet_iff {M x : ℤ} :
    siteState x ∈ intervalExitSet M ↔ ¬ (1 ≤ x ∧ x < M) := by
  simp [intervalExitSet]

/-- Expected stopping time $\mathbb{E}_x(T) \in [0, \infty]$ of the trapped random walk on
$\mathbb{Z} \sqcup \{s\}$ started at site $x \in \mathbb{Z}$, where
$T = \inf\{n \ge 0 : X_n = s\}$. Defined directly on `TauCeti`'s `markovChainLaw` via
`ProbabilityTheory.Kernel.meanSetHittingTime`. -/
noncomputable def expectedStoppingTime (D : Set ℤ) (x : ℤ) : ℝ≥0∞ :=
  (trappedWalkKernel D).meanSetHittingTime sinkSet (siteState x)

theorem expectedStoppingTime_def (D : Set ℤ) (x : ℤ) :
    expectedStoppingTime D x =
      (trappedWalkKernel D).meanSetHittingTime sinkSet (siteState x) := rfl

/-- Expected truncated stopping time $\mathbb{E}_x(T_n) \in [0, \infty]$ on the finite volume
$V_n = \llbracket -n, n \rrbracket$, where $T_n$ is the first time the walk reaches $s$ or exits
$V_n$. -/
noncomputable def expectedTruncatedStoppingTime (D : Set ℤ) (n : ℕ) (x : ℤ) : ℝ≥0∞ :=
  (trappedWalkKernel D).meanSetHittingTime (truncatedExitSet n) (siteState x)

theorem expectedTruncatedStoppingTime_def (D : Set ℤ) (n : ℕ) (x : ℤ) :
    expectedTruncatedStoppingTime D n x =
      (trappedWalkKernel D).meanSetHittingTime (truncatedExitSet n) (siteState x) := rfl

/-- Expected stopping time $\mathbb{E}_x(\tau_+)$ of the trapped random walk on the positive
half-line $\mathbb{Z}_{>0}$, stopped upon reaching $\{0, s\}$. -/
noncomputable def expectedPosHalfLineTime (D : Set ℤ) (x : ℤ) : ℝ≥0∞ :=
  (trappedWalkKernel D).meanSetHittingTime posHalfLineExitSet (siteState x)

theorem expectedPosHalfLineTime_def (D : Set ℤ) (x : ℤ) :
    expectedPosHalfLineTime D x =
      (trappedWalkKernel D).meanSetHittingTime posHalfLineExitSet (siteState x) := rfl

/-- Expected stopping time $\mathbb{E}_x(\tau_-)$ of the trapped random walk on the negative
half-line $\mathbb{Z}_{<0}$, stopped upon reaching $\{0, s\}$. -/
noncomputable def expectedNegHalfLineTime (D : Set ℤ) (x : ℤ) : ℝ≥0∞ :=
  (trappedWalkKernel D).meanSetHittingTime negHalfLineExitSet (siteState x)

theorem expectedNegHalfLineTime_def (D : Set ℤ) (x : ℤ) :
    expectedNegHalfLineTime D x =
      (trappedWalkKernel D).meanSetHittingTime negHalfLineExitSet (siteState x) := rfl

/-- Expected stopping time $\mathbb{E}_x(T_M)$ of the positive half-line walk truncated to
$\llbracket 1, M - 1 \rrbracket$, stopped upon reaching $\{0, M, s\}$. -/
noncomputable def expectedIntervalStoppingTime (D : Set ℤ) (M : ℤ) (x : ℤ) : ℝ≥0∞ :=
  (trappedWalkKernel D).meanSetHittingTime (intervalExitSet M) (siteState x)

theorem expectedIntervalStoppingTime_def (D : Set ℤ) (M : ℤ) (x : ℤ) :
    expectedIntervalStoppingTime D M x =
      (trappedWalkKernel D).meanSetHittingTime (intervalExitSet M) (siteState x) := rfl

/-! ### 3. Occupation series $Q_n$, Green's function $G_n$, and criticality -/

/-- Extended occupation series $Q_n(x, y) = \sum_{k=0}^\infty (P_n^k)_{x,y} \in [0, \infty]$ on
$V_n = \llbracket -n, n \rrbracket$, giving the expected number of visits to $y \in V_n$ from
$x \in V_n$ prior to $T_n$. -/
noncomputable def occupationSeries (D : Set ℤ) (n : ℕ) (x y : truncatedVolume n) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (((truncatedTransitionMatrix D n) ^ k) x y)

theorem occupationSeries_def (D : Set ℤ) (n : ℕ) (x y : truncatedVolume n) :
    occupationSeries D n x y =
      ∑' k : ℕ, ENNReal.ofReal (((truncatedTransitionMatrix D n) ^ k) x y) := rfl

/-- Real-valued occupation matrix $Q_n(x, y) = \sum_{k=0}^\infty (P_n^k)_{x,y}$ on
$V_n = \llbracket -n, n \rrbracket$. -/
noncomputable def occupationMatrix (D : Set ℤ) (n : ℕ) :
    Matrix (truncatedVolume n) (truncatedVolume n) ℝ :=
  Matrix.of fun x y ↦ ∑' k : ℕ, ((truncatedTransitionMatrix D n) ^ k) x y

@[simp, grind =]
theorem occupationMatrix_apply (D : Set ℤ) (n : ℕ) (x y : truncatedVolume n) :
    occupationMatrix D n x y = ∑' k : ℕ, ((truncatedTransitionMatrix D n) ^ k) x y := rfl

/-- Extended restricted Green's function $G_n(x, y) \in [0, \infty]$ on $\mathbb{Z}$, equal to
$Q_n(x, y) / \deg_D(y)$ when $x, y \in V_n = \llbracket -n, n \rrbracket$ and $0$ outside $V_n$. -/
noncomputable def truncatedGreenENNReal (D : Set ℤ) (n : ℕ) (x y : ℤ) : ℝ≥0∞ :=
  if hx : x ∈ truncatedVolume n then
    if hy : y ∈ truncatedVolume n then
      occupationSeries D n ⟨x, hx⟩ ⟨y, hy⟩ / (vertexDeg D y : ℝ≥0∞)
    else 0
  else 0

theorem truncatedGreenENNReal_def (D : Set ℤ) (n : ℕ) (x y : ℤ) :
    truncatedGreenENNReal D n x y =
      if hx : x ∈ truncatedVolume n then
        if hy : y ∈ truncatedVolume n then
          occupationSeries D n ⟨x, hx⟩ ⟨y, hy⟩ / (vertexDeg D y : ℝ≥0∞)
        else 0
      else 0 := rfl

theorem truncatedGreenENNReal_of_mem (D : Set ℤ) (n : ℕ) {x y : ℤ}
    (hx : x ∈ truncatedVolume n) (hy : y ∈ truncatedVolume n) :
    truncatedGreenENNReal D n x y =
      occupationSeries D n ⟨x, hx⟩ ⟨y, hy⟩ / (vertexDeg D y : ℝ≥0∞) := by
  simp [truncatedGreenENNReal, hx, hy]

theorem truncatedGreenENNReal_of_notMem_left (D : Set ℤ) (n : ℕ) {x : ℤ} (y : ℤ)
    (hx : x ∉ truncatedVolume n) : truncatedGreenENNReal D n x y = 0 := by
  simp [truncatedGreenENNReal, hx]

theorem truncatedGreenENNReal_of_notMem_right (D : Set ℤ) (n : ℕ) (x : ℤ) {y : ℤ}
    (hy : y ∉ truncatedVolume n) : truncatedGreenENNReal D n x y = 0 := by
  simp [truncatedGreenENNReal, hy]

/-- Real restricted Green's matrix $G_n(x, y) = Q_n(x, y) / \deg_D(y)$ on
$V_n = \llbracket -n, n \rrbracket$ (which satisfies $\Delta_n G_n = I_n$, so
$G_n = \Delta_n^{-1}$). -/
noncomputable def truncatedGreenMatrix (D : Set ℤ) (n : ℕ) :
    Matrix (truncatedVolume n) (truncatedVolume n) ℝ :=
  Matrix.of fun x y ↦ occupationMatrix D n x y / (vertexDeg D y.1 : ℝ)

@[simp, grind =]
theorem truncatedGreenMatrix_apply (D : Set ℤ) (n : ℕ) (x y : truncatedVolume n) :
    truncatedGreenMatrix D n x y = occupationMatrix D n x y / (vertexDeg D y.1 : ℝ) := rfl

/-- Global Green's function $G(x, y) = \sup_{n \in \mathbb{N}} G_n(x, y) \in [0, \infty]$ on
$\mathbb{Z} \times \mathbb{Z}$ (Definition 3.4). -/
noncomputable def greenFun (D : Set ℤ) (x y : ℤ) : ℝ≥0∞ :=
  ⨆ n : ℕ, truncatedGreenENNReal D n x y

theorem greenFun_def (D : Set ℤ) (x y : ℤ) :
    greenFun D x y = ⨆ n : ℕ, truncatedGreenENNReal D n x y := rfl

/-- The dissipative Abelian sandpile model on $\mathbb{Z}$ with trap set $D \subseteq \mathbb{Z}$
is **non-critical** if for every $x \in \mathbb{Z}$,
$\sum_{y \in \mathbb{Z}} G(x, y) = \sup_n \sum_{y \in V_n} G_n(x, y) < \infty$
(Definition 3.4). -/
def IsNonCritical (D : Set ℤ) : Prop :=
  ∀ x : ℤ, (⨆ n : ℕ, ∑ y ∈ truncatedVolume n, truncatedGreenENNReal D n x y) < ⊤

theorem isNonCritical_def (D : Set ℤ) :
    IsNonCritical D =
      (∀ x : ℤ, (⨆ n : ℕ, ∑ y ∈ truncatedVolume n, truncatedGreenENNReal D n x y) < ⊤) := rfl

@[simp, grind =]
theorem isNonCritical_iff {D : Set ℤ} :
    IsNonCritical D ↔
      ∀ x : ℤ, (⨆ n : ℕ, ∑ y ∈ truncatedVolume n, truncatedGreenENNReal D n x y) < ⊤ := Iff.rfl

/-- The dissipative Abelian sandpile model on $\mathbb{Z}$ with trap set $D \subseteq \mathbb{Z}$
is **critical** if it is not non-critical (Definition 3.4). -/
def IsCritical (D : Set ℤ) : Prop :=
  ¬ IsNonCritical D

theorem isCritical_def (D : Set ℤ) : IsCritical D = ¬ IsNonCritical D := rfl

@[simp, grind =]
theorem isCritical_iff {D : Set ℤ} : IsCritical D ↔ ¬ IsNonCritical D := Iff.rfl

/-! ### 4. Half-line trap sequences and recursive sequences $(p_n, q_n)$ -/

/-- A sequence $x : \mathbb{N} \to \mathbb{Z}$ is an ordered positive half-line **trap sequence**
($0 < x_1 < x_2 < x_3 < \dots$) if $x_1 > 0$ and $x_k < x_{k+1}$ for all $k \ge 1$. -/
def IsTrapSeq (x : ℕ → ℤ) : Prop :=
  0 < x 1 ∧ ∀ k : ℕ, 1 ≤ k → x k < x (k + 1)

theorem isTrapSeq_def (x : ℕ → ℤ) :
    IsTrapSeq x = (0 < x 1 ∧ ∀ k : ℕ, 1 ≤ k → x k < x (k + 1)) := rfl

@[simp, grind =]
theorem isTrapSeq_iff {x : ℕ → ℤ} :
    IsTrapSeq x ↔ 0 < x 1 ∧ ∀ k : ℕ, 1 ≤ k → x k < x (k + 1) := Iff.rfl

/-- Every entry $x_k$ ($k \ge 1$) of a trap sequence satisfies $k \le x_k$. -/
theorem IsTrapSeq.le_self {x : ℕ → ℤ} (hx : IsTrapSeq x) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℤ) ≤ x k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : 0 < x 1 := hx.1
    omega
  | succ k hk ih =>
    have hlt : x k < x (k + 1) := hx.2 k hk
    push_cast
    omega

/-- Every entry $x_k$ ($k \ge 1$) of a trap sequence is strictly positive. -/
theorem IsTrapSeq.pos {x : ℕ → ℤ} (hx : IsTrapSeq x) {k : ℕ} (hk : 1 ≤ k) :
    0 < x k := by
  have hle := hx.le_self hk
  omega

/-- Every entry $x_k$ ($k \ge 1$) of a trap sequence cast to $\mathbb{R}$ is at least $1$. -/
theorem IsTrapSeq.one_le_cast {x : ℕ → ℤ} (hx : IsTrapSeq x) {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) ≤ (x k : ℝ) := by
  have hle : (1 : ℤ) ≤ x k := le_trans (by exact_mod_cast hk) (hx.le_self hk)
  exact_mod_cast hle

/-- Every entry $x_k$ ($k \ge 1$) of a trap sequence cast to $\mathbb{R}$ is strictly positive. -/
theorem IsTrapSeq.cast_pos {x : ℕ → ℤ} (hx : IsTrapSeq x) {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℝ) < (x k : ℝ) :=
  lt_of_lt_of_le zero_lt_one (hx.one_le_cast hk)

/-- For $1 \le k \le j$, a trap sequence satisfies $x_k + (j - k) \le x_j$. -/
theorem IsTrapSeq.add_sub_le {x : ℕ → ℤ} (hx : IsTrapSeq x) {k j : ℕ} (hk : 1 ≤ k)
    (hkj : k ≤ j) : x k + ((j : ℤ) - (k : ℤ)) ≤ x j := by
  induction j, hkj using Nat.le_induction with
  | base => simp
  | succ j hkj ih =>
    have hlt : x j < x (j + 1) := hx.2 j (le_trans hk hkj)
    push_cast
    omega

/-- A trap sequence is strictly monotone on $\{k : \mathbb{N} \mid 1 \le k\}$. -/
theorem IsTrapSeq.lt_of_lt {x : ℕ → ℤ} (hx : IsTrapSeq x) {k j : ℕ} (hk : 1 ≤ k)
    (hkj : k < j) : x k < x j := by
  have h := hx.add_sub_le hk hkj.le
  omega

/-- A trap sequence is monotone on $\{k : \mathbb{N} \mid 1 \le k\}$. -/
theorem IsTrapSeq.le_of_le {x : ℕ → ℤ} (hx : IsTrapSeq x) {k j : ℕ} (hk : 1 ≤ k)
    (hkj : k ≤ j) : x k ≤ x j := by
  have h := hx.add_sub_le hk hkj
  omega

/-- Positive half-line trap set $D_+ = \{x_k \mid k \ge 1\} \subseteq \mathbb{Z}_{>0}$ associated
to a sequence $x : \mathbb{N} \to \mathbb{Z}$. -/
def trapSetOfSeq (x : ℕ → ℤ) : Set ℤ :=
  x '' Set.Ici 1

@[simp]
theorem mem_trapSetOfSeq_iff {x : ℕ → ℤ} {z : ℤ} :
    z ∈ trapSetOfSeq x ↔ ∃ k : ℕ, 1 ≤ k ∧ x k = z := Iff.rfl

/-- The positive half-line trapped random walk associated to a trap sequence $x$ is **critical** if
its expected absorption time $\mathbb{E}_1(\tau_+)$ into $\{0, s\}$ started at $1$ is infinite, and
**non-critical** if $\mathbb{E}_1(\tau_+) < \infty$. -/
def IsHalfLineCritical (x : ℕ → ℤ) : Prop :=
  expectedPosHalfLineTime (trapSetOfSeq x) 1 = ⊤

theorem isHalfLineCritical_def (x : ℕ → ℤ) :
    IsHalfLineCritical x = (expectedPosHalfLineTime (trapSetOfSeq x) 1 = ⊤) := rfl

@[simp, grind =]
theorem isHalfLineCritical_iff {x : ℕ → ℤ} :
    IsHalfLineCritical x ↔ expectedPosHalfLineTime (trapSetOfSeq x) 1 = ⊤ := Iff.rfl

/-- Auxiliary 0-indexed shifted recursion for $p_{m+1}$ (`seqPAux x m = p_{m+1}`). -/
noncomputable def seqPAux (x : ℕ → ℤ) : ℕ → ℝ
  | 0 => (x 1 : ℝ)
  | m + 1 =>
      have : m < m + 1 := Nat.lt_succ_self m
      seqPAux x m +
        ((x (m + 2) : ℝ) - (x (m + 1) : ℝ)) *
          (1 + ∑ i : Fin (m + 1), seqPAux x i.1)
termination_by m => m

/-- Recursive sequence $(p_n)_{n \ge 1}$ defined by $p_1 = x_1$ and
$p_n = x_n + \sum_{i=1}^{n-1} (x_n - x_i) p_i$ for $n \ge 2$ (`\eqref{eq:defp_nq_n}`), with
convention $p_0 = 0$. -/
noncomputable def seqP (x : ℕ → ℤ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => seqPAux x m

@[simp, grind =]
theorem seqP_zero (x : ℕ → ℤ) : seqP x 0 = 0 := rfl

@[simp, grind =]
theorem seqP_one (x : ℕ → ℤ) : seqP x 1 = (x 1 : ℝ) := by
  simp [seqP, seqPAux]

/-- Step recursion $p_{n+1} = p_n + (x_{n+1} - x_n) (1 + \sum_{i=1}^n p_i)$ for $n \ge 1$. -/
theorem seqP_succ (x : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    seqP x (n + 1) =
      seqP x n + ((x (n + 1) : ℝ) - (x n : ℝ)) * (1 + ∑ i ∈ Finset.Icc 1 n, seqP x i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change seqPAux x (m + 1) =
    seqPAux x m + ((x (m + 2) : ℝ) - (x (m + 1) : ℝ)) *
      (1 + ∑ i ∈ Finset.Icc 1 (m + 1), seqP x i)
  rw [seqPAux]
  congr 3
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ seqPAux x j) (m + 1)]
  refine Finset.sum_bij (fun (j : ℕ) _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rfl

/-- Defining sum recursion $p_n = x_n + \sum_{i=1}^{n-1} (x_n - x_i) p_i$ for all $n \ge 1$
(`\eqref{eq:defp_nq_n}`). -/
theorem seqP_eq (x : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    seqP x n = (x n : ℝ) + ∑ i ∈ Finset.Ico 1 n, ((x n : ℝ) - (x i : ℝ)) * seqP x i := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [seqP_succ x hn, ih]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hn_not : n ∉ Finset.Ico 1 n := by simp
    rw [hIcc, hIco, Finset.sum_insert hn_not, Finset.sum_insert hn_not]
    have hmul :
        ((x (n + 1) : ℝ) - (x n : ℝ)) *
            (1 + (seqP x n + ∑ i ∈ Finset.Ico 1 n, seqP x i)) =
          ((x (n + 1) : ℝ) - (x n : ℝ)) +
            ((x (n + 1) : ℝ) - (x n : ℝ)) * seqP x n +
            ∑ i ∈ Finset.Ico 1 n, ((x (n + 1) : ℝ) - (x n : ℝ)) * seqP x i := by
      rw [mul_add, mul_one, mul_add, Finset.mul_sum, add_assoc]
    have hsum :
        ∑ i ∈ Finset.Ico 1 n, ((x n : ℝ) - (x i : ℝ)) * seqP x i +
            ∑ i ∈ Finset.Ico 1 n, ((x (n + 1) : ℝ) - (x n : ℝ)) * seqP x i =
          ∑ i ∈ Finset.Ico 1 n, ((x (n + 1) : ℝ) - (x i : ℝ)) * seqP x i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith

/-- Auxiliary 0-indexed shifted recursion for $q_{m+1}$ (`seqQAux x m = q_{m+1}`). -/
noncomputable def seqQAux (x : ℕ → ℤ) : ℕ → ℝ
  | 0 => (x 1 : ℝ) ^ 2
  | m + 1 =>
      have : m < m + 1 := Nat.lt_succ_self m
      seqQAux x m +
        ((x (m + 2) : ℝ) - (x (m + 1) : ℝ)) *
          ((x (m + 2) : ℝ) + (x (m + 1) : ℝ) + ∑ i : Fin (m + 1), (seqQAux x i.1 + 1))
termination_by m => m

/-- Recursive sequence $(q_n)_{n \ge 1}$ defined by $q_1 = x_1^2$ and
$q_n = x_n^2 + \sum_{i=1}^{n-1} (x_n - x_i) (q_i + 1)$ for $n \ge 2$ (`\eqref{eq:defp_nq_n}`),
with convention $q_0 = 0$. -/
noncomputable def seqQ (x : ℕ → ℤ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => seqQAux x m

@[simp, grind =]
theorem seqQ_zero (x : ℕ → ℤ) : seqQ x 0 = 0 := rfl

@[simp, grind =]
theorem seqQ_one (x : ℕ → ℤ) : seqQ x 1 = (x 1 : ℝ) ^ 2 := by
  simp [seqQ, seqQAux]

/-- Step recursion $q_{n+1} = q_n + (x_{n+1} - x_n) (x_{n+1} + x_n + \sum_{i=1}^n (q_i + 1))$
for $n \ge 1$. -/
theorem seqQ_succ (x : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    seqQ x (n + 1) =
      seqQ x n +
        ((x (n + 1) : ℝ) - (x n : ℝ)) *
          ((x (n + 1) : ℝ) + (x n : ℝ) + ∑ i ∈ Finset.Icc 1 n, (seqQ x i + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change seqQAux x (m + 1) =
    seqQAux x m +
      ((x (m + 2) : ℝ) - (x (m + 1) : ℝ)) *
        ((x (m + 2) : ℝ) + (x (m + 1) : ℝ) + ∑ i ∈ Finset.Icc 1 (m + 1), (seqQ x i + 1))
  rw [seqQAux]
  congr 3
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ seqQAux x j + 1) (m + 1)]
  refine Finset.sum_bij (fun (j : ℕ) _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rfl

/-- Defining sum recursion $q_n = x_n^2 + \sum_{i=1}^{n-1} (x_n - x_i) (q_i + 1)$ for all $n \ge 1$
(`\eqref{eq:defp_nq_n}`). -/
theorem seqQ_eq (x : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    seqQ x n =
      (x n : ℝ) ^ 2 +
        ∑ i ∈ Finset.Ico 1 n, ((x n : ℝ) - (x i : ℝ)) * (seqQ x i + 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [seqQ_succ x hn, ih]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hn_not : n ∉ Finset.Ico 1 n := by simp
    rw [hIcc, hIco, Finset.sum_insert hn_not, Finset.sum_insert hn_not]
    have hmul :
        ((x (n + 1) : ℝ) - (x n : ℝ)) *
            ((x (n + 1) : ℝ) + (x n : ℝ) +
              (seqQ x n + 1 + ∑ i ∈ Finset.Ico 1 n, (seqQ x i + 1))) =
          ((x (n + 1) : ℝ) ^ 2 - (x n : ℝ) ^ 2) +
            ((x (n + 1) : ℝ) - (x n : ℝ)) * (seqQ x n + 1) +
            ∑ i ∈ Finset.Ico 1 n, ((x (n + 1) : ℝ) - (x n : ℝ)) * (seqQ x i + 1) := by
      have hdist :
          ((x (n + 1) : ℝ) - (x n : ℝ)) *
              (seqQ x n + 1 + ∑ i ∈ Finset.Ico 1 n, (seqQ x i + 1)) =
            ((x (n + 1) : ℝ) - (x n : ℝ)) * (seqQ x n + 1) +
              ∑ i ∈ Finset.Ico 1 n, ((x (n + 1) : ℝ) - (x n : ℝ)) * (seqQ x i + 1) := by
        rw [mul_add, Finset.mul_sum]
      linarith
    have hsum :
        ∑ i ∈ Finset.Ico 1 n, ((x n : ℝ) - (x i : ℝ)) * (seqQ x i + 1) +
            ∑ i ∈ Finset.Ico 1 n, ((x (n + 1) : ℝ) - (x n : ℝ)) * (seqQ x i + 1) =
          ∑ i ∈ Finset.Ico 1 n, ((x (n + 1) : ℝ) - (x i : ℝ)) * (seqQ x i + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith

/-- The ratio sequence $a_n = q_n / p_n$ (Section 5.2). -/
noncomputable def seqA (x : ℕ → ℤ) (n : ℕ) : ℝ :=
  seqQ x n / seqP x n

theorem seqA_def (x : ℕ → ℤ) (n : ℕ) : seqA x n = seqQ x n / seqP x n := rfl

/-- For any trap sequence $x$ and $n \ge 1$, $x_n \le p_n$. -/
theorem IsTrapSeq.cast_le_seqP {x : ℕ → ℤ} (hx : IsTrapSeq x) :
    ∀ {n : ℕ}, 1 ≤ n → (x n : ℝ) ≤ seqP x n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rw [seqP_eq x hn]
    suffices hsum : (0 : ℝ) ≤ ∑ i ∈ Finset.Ico 1 n, ((x n : ℝ) - (x i : ℝ)) * seqP x i by linarith
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hdiff : (0 : ℝ) ≤ (x n : ℝ) - (x i : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast (hx.lt_of_lt hi.1 hi.2).le)
    have hpi : (0 : ℝ) ≤ seqP x i :=
      le_trans (hx.cast_pos hi.1).le (ih i hi.2 hi.1)
    exact mul_nonneg hdiff hpi

/-- For any trap sequence $x$ and $n \ge 1$, $1 \le p_n$. -/
theorem IsTrapSeq.one_le_seqP {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ seqP x n :=
  le_trans (hx.one_le_cast hn) (hx.cast_le_seqP hn)

/-- For any trap sequence $x$ and $n \ge 1$, $0 < p_n$. -/
theorem IsTrapSeq.seqP_pos {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) < seqP x n :=
  lt_of_lt_of_le zero_lt_one (hx.one_le_seqP hn)

/-- For any trap sequence $x$ and $n \ge 1$, $p_n \ne 0$. -/
theorem IsTrapSeq.seqP_ne_zero {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    seqP x n ≠ 0 :=
  (hx.seqP_pos hn).ne'

/-- For any trap sequence $x$ and $n \ge 1$, $x_n^2 \le q_n$. -/
theorem IsTrapSeq.sq_cast_le_seqQ {x : ℕ → ℤ} (hx : IsTrapSeq x) :
    ∀ {n : ℕ}, 1 ≤ n → (x n : ℝ) ^ 2 ≤ seqQ x n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rw [seqQ_eq x hn]
    suffices hsum :
        (0 : ℝ) ≤ ∑ i ∈ Finset.Ico 1 n, ((x n : ℝ) - (x i : ℝ)) * (seqQ x i + 1) by linarith
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hdiff : (0 : ℝ) ≤ (x n : ℝ) - (x i : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast (hx.lt_of_lt hi.1 hi.2).le)
    have hqi : (0 : ℝ) ≤ seqQ x i + 1 := by
      have hsq : (0 : ℝ) ≤ (x i : ℝ) ^ 2 := sq_nonneg _
      linarith [ih i hi.2 hi.1]
    exact mul_nonneg hdiff hqi

/-- For any trap sequence $x$ and $n \ge 1$, $1 \le q_n$. -/
theorem IsTrapSeq.one_le_seqQ {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ seqQ x n := by
  have h1 : (1 : ℝ) ≤ (x n : ℝ) := hx.one_le_cast hn
  have hsq : (1 : ℝ) ≤ (x n : ℝ) ^ 2 := by nlinarith
  exact le_trans hsq (hx.sq_cast_le_seqQ hn)

/-- For any trap sequence $x$ and $n \ge 1$, $0 < q_n$. -/
theorem IsTrapSeq.seqQ_pos {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) < seqQ x n :=
  lt_of_lt_of_le zero_lt_one (hx.one_le_seqQ hn)

/-- For any trap sequence $x$ and $n \ge 1$, $0 < a_n = q_n / p_n$. -/
theorem IsTrapSeq.seqA_pos {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) < seqA x n :=
  div_pos (hx.seqQ_pos hn) (hx.seqP_pos hn)

/-! ### 5. Matrix $M$, weights $W_k^{(n)}$, barycentric coefficients $\mu_k^{(n)}$, and $R_k^{(n)}$
-/

/-- Strictly lower triangular $n \times n$ matrix $M^{(n)}$ (`\eqref{eq:defM}`) indexed by
`Fin n` ($0$-based for $i, j \in \llbracket 1, n \rrbracket$), with
$M_{i,j} = x_{i+1} - x_{j+1}$ for $i > j$ and $0$ otherwise. -/
def seqMatrix (x : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j < i then (x (i.1 + 1) : ℝ) - (x (j.1 + 1) : ℝ) else 0

@[simp, grind =]
theorem seqMatrix_apply (x : ℕ → ℤ) (n : ℕ) (i j : Fin n) :
    seqMatrix x n i j = if j < i then (x (i.1 + 1) : ℝ) - (x (j.1 + 1) : ℝ) else 0 := rfl

/-- Weights $W_k^{(n)} = \sum_{m=0}^{n-1} (M^m)_{n,k}$ for $1 \le k \le n$ (Section 5.2, line 877),
and $0$ outside $1 \le k \le n$. -/
def weightW (x : ℕ → ℤ) (n k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ n then
    ∑ m ∈ Finset.range n,
      ((seqMatrix x n ^ m) ⟨n - 1, by omega⟩ ⟨k - 1, by omega⟩)
  else 0

theorem weightW_def (x : ℕ → ℤ) (n k : ℕ) :
    weightW x n k =
      if hk : 1 ≤ k ∧ k ≤ n then
        ∑ m ∈ Finset.range n,
          ((seqMatrix x n ^ m) ⟨n - 1, by omega⟩ ⟨k - 1, by omega⟩)
      else 0 := rfl

@[simp, grind =]
theorem weightW_zero (x : ℕ → ℤ) (n : ℕ) : weightW x n 0 = 0 := by
  simp [weightW]

theorem weightW_of_gt (x : ℕ → ℤ) {n k : ℕ} (h : n < k) : weightW x n k = 0 := by
  have hnot : ¬ (1 ≤ k ∧ k ≤ n) := by omega
  simp [weightW_def, hnot]

/-- Barycentric coefficients $\mu_k^{(n)} = \frac{x_k W_k^{(n)}}{p_n}$ for $1 \le k \le n$
(Section 5.2). -/
noncomputable def baryMu (x : ℕ → ℤ) (n k : ℕ) : ℝ :=
  (x k : ℝ) * weightW x n k / seqP x n

theorem baryMu_def (x : ℕ → ℤ) (n k : ℕ) :
    baryMu x n k = (x k : ℝ) * weightW x n k / seqP x n := rfl

/-- Remainder term $\varepsilon_n = \frac{-1 + \sum_{k=1}^n W_k^{(n)}}{p_n}$ in
$a_n = \varepsilon_n + \sum_{k=1}^n \mu_k^{(n)} x_k$ (`\eqref{eq:sommemu_nvaut1}`). -/
noncomputable def baryEps (x : ℕ → ℤ) (n : ℕ) : ℝ :=
  (-1 + ∑ k ∈ Finset.Icc 1 n, weightW x n k) / seqP x n

theorem baryEps_def (x : ℕ → ℤ) (n : ℕ) :
    baryEps x n = (-1 + ∑ k ∈ Finset.Icc 1 n, weightW x n k) / seqP x n := rfl

/-- Barycentric expectation $u_n = \sum_{k=1}^n \mu_k^{(n)} x_k$ (Section 5.2). -/
noncomputable def baryU (x : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, baryMu x n k * (x k : ℝ)

theorem baryU_def (x : ℕ → ℤ) (n : ℕ) :
    baryU x n = ∑ k ∈ Finset.Icc 1 n, baryMu x n k * (x k : ℝ) := rfl

/-- Tail sum $R_k^{(n)} = \sum_{j=k+1}^n \mu_j^{(n)}$ for $0 \le k \le n$ (`\eqref{eq:defR_k}`). -/
noncomputable def tailR (x : ℕ → ℤ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (k + 1) n, baryMu x n j

theorem tailR_def (x : ℕ → ℤ) (n k : ℕ) :
    tailR x n k = ∑ j ∈ Finset.Icc (k + 1) n, baryMu x n j := rfl

@[simp, grind =]
theorem tailR_self (x : ℕ → ℤ) (n : ℕ) : tailR x n n = 0 := by
  simp [tailR]

theorem tailR_of_ge (x : ℕ → ℤ) {n k : ℕ} (h : n ≤ k) : tailR x n k = 0 := by
  rw [tailR, Finset.sum_eq_zero]
  intro j hj
  rw [Finset.mem_Icc] at hj
  omega

/-- The square of the golden ratio $\phi = \frac{3 + \sqrt{5}}{2}$, which forms the geometric
growth threshold in Theorems 2.7 and 2.8. -/
noncomputable def goldenRatioSq : ℝ :=
  (3 + Real.sqrt 5) / 2

theorem goldenRatioSq_def : goldenRatioSq = (3 + Real.sqrt 5) / 2 := rfl

/-- $\phi = \frac{3 + \sqrt{5}}{2}$ satisfies the quadratic relation $\phi^2 - 3 \phi + 1 = 0$. -/
theorem goldenRatioSq_sq_sub_three_mul_add_one :
    goldenRatioSq ^ 2 - 3 * goldenRatioSq + 1 = 0 := by
  rw [goldenRatioSq_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- $\phi = \frac{3 + \sqrt{5}}{2} > 5/2 > 2 > 1$. -/
theorem two_lt_goldenRatioSq : (2 : ℝ) < goldenRatioSq := by
  rw [goldenRatioSq_def]
  have h4 : (2 : ℝ) = Real.sqrt 4 := by
    have hsq : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem one_lt_goldenRatioSq : (1 : ℝ) < goldenRatioSq :=
  lt_trans one_lt_two two_lt_goldenRatioSq

theorem goldenRatioSq_pos : (0 : ℝ) < goldenRatioSq :=
  lt_trans zero_lt_one one_lt_goldenRatioSq

end Papers.arxiv_2509_03697
