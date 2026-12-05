module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatsuaki Tsuruyama,
   "Kullback-Leibler Potential for Non-Ergodic Replication Dynamics:An Information-Theoretic Second
   Law", arXiv:2508.19894 (v2), https://arxiv.org/abs/2508.19894. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.InformationTheory.KullbackLeibler.Finite
public import TauCeti.Probability.Kernel.ClosedClass.Invariance
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Kernel.Matrix.Invariance

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Block-Invariant Markov Kernels, Reachable Steady Sets, and KLD Potential

Formalizes Section 1.1–1.2 (`arXiv:2508.19894v2`) on canonical `MeasureTheory.Measure`,
`ProbabilityTheory.Kernel`, `TauCeti.Probability.Kernel.ClosedClass`, and
`InformationTheory.klDiv` carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.19894».BlockState`, `Papers.«arxiv-2508.19894».blockSet`: block fibers of a
  finite partition `block : X → J`.
* `Papers.«arxiv-2508.19894».IsBlockInvariant`: block-invariance condition
  $x \in \mathcal{X}_j \implies T(x, \mathcal{X}_j) = 1$, bridged to `Kernel.IsClosedSet` and
  stochastic matrix coordinates.
* `Papers.«arxiv-2508.19894».blockMass`, `Papers.«arxiv-2508.19894».condBlockMeasure`,
  `Papers.«arxiv-2508.19894».condMeasure`: block masses $w_j(p)$ and within-block conditional
  distributions $p^{(j)}$.
* `Papers.«arxiv-2508.19894».blockKernel`, `Papers.«arxiv-2508.19894».blockInvariantSet`,
  `Papers.«arxiv-2508.19894».reachableSteadySet`, `Papers.«arxiv-2508.19894».kldPotential`:
  block-restricted kernels $T_j$, invariant sets $\mathcal{I}_j$, reachable steady set
  $\Pi(p_0)$ (proved nonempty), and KLD potential
  $V(p) = \inf_{\pi \in \Pi(p_0)} D_{\mathrm{KL}}(p \| \pi)$.
* `Papers.«arxiv-2508.19894».blockMass_comp_eq`,
  `Papers.«arxiv-2508.19894».condBlockMeasure_comp_eq`:
  Lemma 1 (`\label{lem:block-preservation}`), preservation of block masses and conditional
  evolution.
* `Papers.«arxiv-2508.19894».klDiv_block_decomp`,
  `Papers.«arxiv-2508.19894».toReal_klDiv_block_decomp`:
  Lemma 2 (`\label{lem:block-decomposition}`), blockwise decomposition of KLD.

## Source correspondence

* `iopjournal-template.tex`, Section 1.1 (`\label{eq:state-partition}`,
  `\label{eq:block-invariance}`, `\label{eq:block-mass-cond}`, `\label{eq:Ij}`,
  `\label{eq:Pi-def}`): core definitions and bridges.
* `iopjournal-template.tex`, Section 1.2 (`\label{lem:block-preservation}`,
  `\label{eq:block-mass-preserve}`, `\label{eq:conditional-evolution}`): `blockMass_comp_eq`,
  `condBlockMeasure_comp_eq`, `condMeasure_comp_eq`, and trajectory iterates.
* `iopjournal-template.tex`, Section 1.2 (`\label{lem:block-decomposition}`,
  `\label{eq:KL-block-decomp}`): `klDiv_block_decomp`, `toReal_klDiv_block_decomp`, and
  `klDiv_eq_sum_of_mem_reachableSteadySet`.
-/

@[expose] public section

namespace Papers.arxiv_2508_19894

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal NNReal BigOperators

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
    rw [Finset.sum_insert hit, Finset.sum_insert hit, add_apply, ih]

section BlockDefinitions

variable {X J : Type*}

/-- The subtype of states belonging to block $j \in J$ under a partition map `block : X → J`. -/
abbrev BlockState (block : X → J) (j : J) : Type _ := {x : X // block x = j}

/-- The subset $\mathcal{X}_j = \{x \in \mathcal{X} \mid \mathrm{block}(x) = j\}$ of block $j$. -/
def blockSet (block : X → J) (j : J) : Set X := block ⁻¹' {j}

lemma blockSet_def (block : X → J) (j : J) : blockSet block j = block ⁻¹' {j} := rfl

@[simp]
lemma mem_blockSet_iff (block : X → J) (j : J) (x : X) :
    x ∈ blockSet block j ↔ block x = j := Iff.rfl

@[simp]
lemma measurableSet_blockSet [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (j : J) : MeasurableSet (blockSet block j) :=
  (Set.to_countable _).measurableSet

/-- A Markov kernel $T$ is block-invariant with respect to `block : X → J` if transitions from any
state in block $j$ remain in block $j$ with probability $1$. -/
def IsBlockInvariant [MeasurableSpace X] (block : X → J) (T : Kernel X X) : Prop :=
  ∀ j (x : X), block x = j → T x (blockSet block j) = 1

lemma isBlockInvariant_def [MeasurableSpace X] (block : X → J) (T : Kernel X X) :
    IsBlockInvariant block T = ∀ j (x : X), block x = j → T x (blockSet block j) = 1 := rfl

@[simp]
lemma isBlockInvariant_iff [MeasurableSpace X] (block : X → J) (T : Kernel X X) :
    IsBlockInvariant block T ↔ ∀ j (x : X), block x = j → T x (blockSet block j) = 1 :=
  Iff.rfl

/-- For a Markov kernel, block-invariance is equivalent to every block $\mathcal{X}_j$ being a
closed set (`ProbabilityTheory.Kernel.IsClosedSet`) for $T$. -/
theorem isBlockInvariant_iff_forall_isClosedSet [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (block : X → J) (T : Kernel X X) [IsMarkovKernel T] :
    IsBlockInvariant block T ↔ ∀ j, T.IsClosedSet (blockSet block j) := by
  refine forall_congr' fun j ↦ ?_
  rw [Kernel.isClosedSet_iff_forall_apply_eq_one (measurableSet_blockSet block j)]
  rfl

/-- For a finite Markov kernel, block-invariance means off-block transition probabilities vanish
and within-block transition probabilities sum to $1$. -/
theorem isBlockInvariant_iff_offBlock_zero [Fintype X] [DecidableEq J] [MeasurableSpace X]
    [MeasurableSingletonClass X] (block : X → J) (T : Kernel X X) [IsMarkovKernel T] :
    IsBlockInvariant block T ↔
      (∀ x y : X, block x ≠ block y → T x {y} = 0) ∧
      (∀ x : X, ∑ y : BlockState block (block x), T x {y.1} = 1) := by
  have hsum_block (x : X) :
      (∑ y : BlockState block (block x), T x {y.1}) = T x (blockSet block (block x)) := by
    have hset : ((Finset.univ.filter (fun y ↦ block y = block x) : Finset X) : Set X) =
        blockSet block (block x) := by
      ext y; simp
    have h := sum_measure_singleton (μ := T x)
      (s := Finset.univ.filter (fun y ↦ block y = block x))
    rw [hset] at h
    rw [← h]
    refine Finset.sum_bij (fun y _ ↦ y.1) ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
    · intro y₁ _ y₂ _ h'; exact Subtype.ext h'
    · intro y hy; exact ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  constructor
  · intro hT
    refine ⟨fun x y hne ↦ ?_, fun x ↦ (hsum_block x).trans (hT (block x) x rfl)⟩
    have hx1 : T x (blockSet block (block x)) = 1 := hT (block x) x rfl
    have hcompl : T x (blockSet block (block x))ᶜ = 0 :=
      (prob_compl_eq_zero_iff (measurableSet_blockSet block (block x))).mpr hx1
    exact measure_mono_null (Set.singleton_subset_iff.mpr fun hmem ↦ hne hmem.symm) hcompl
  · rintro ⟨_, hsum⟩ j x rfl
    exact (hsum_block x).symm.trans (hsum x)

/-- Matrix-coordinate characterization of block-invariance for finite Markov kernels: off-block
entries of `T.toMatrix` vanish. -/
theorem isBlockInvariant_iff_toMatrix_eq_zero [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (block : X → J) (T : Kernel X X) [IsMarkovKernel T] :
    IsBlockInvariant block T ↔ ∀ x y : X, block x ≠ block y → T.toMatrix x y = 0 := by
  classical
  have : Fintype X := Fintype.ofFinite X
  rw [isBlockInvariant_iff_offBlock_zero]
  constructor
  · rintro ⟨hoff, _⟩ x y hxy
    have h0 := hoff x y hxy
    rw [Kernel.toMatrix_apply, h0, ENNReal.toNNReal_zero]
  · intro hm
    have hoff : ∀ x y : X, block x ≠ block y → T x {y} = 0 := fun x y hxy ↦ by
      rw [← Kernel.coe_toMatrix_apply T x y, hm x y hxy, ENNReal.coe_zero]
    refine ⟨hoff, fun x ↦ ?_⟩
    have hfull : ∑ y : X, T x {y} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← hfull, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ block y = block x)]
    have hzero : ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ block y = block x), T x {y} = 0 :=
      Finset.sum_eq_zero fun y hy ↦ hoff x y (Ne.symm (Finset.mem_filter.mp hy).2)
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun y _ ↦ y.1) ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
    · intro y₁ _ y₂ _ h'; exact Subtype.ext h'
    · intro y hy; exact ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl

/-- Block-invariance of a row-stochastic matrix kernel `toKernel M` means `M` is block diagonal. -/
theorem isBlockInvariant_toKernel_iff [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (block : X → J) (M : Matrix.rowStochastic ℝ≥0 X) :
    IsBlockInvariant block (Matrix.rowStochastic.toKernel M) ↔
      ∀ x y : X, block x ≠ block y → M.val x y = 0 := by
  rw [isBlockInvariant_iff_toMatrix_eq_zero]
  simp only [Matrix.rowStochastic.toMatrix_toKernel]

/-- Block mass $w_j(p) := p(\mathcal{X}_j)$. -/
noncomputable def blockMass [MeasurableSpace X] (block : X → J) (p : Measure X) (j : J) :
    ℝ≥0∞ :=
  p (blockSet block j)

lemma blockMass_def [MeasurableSpace X] (block : X → J) (p : Measure X) (j : J) :
    blockMass block p j = p (blockSet block j) := rfl

@[simp]
lemma blockMass_apply [MeasurableSpace X] (block : X → J) (p : Measure X) (j : J) :
    blockMass block p j = p (blockSet block j) := rfl

/-- Real-valued block mass $w_j(p) \in \mathbb{R}$. -/
noncomputable def blockMassReal [MeasurableSpace X] (block : X → J) (p : Measure X) (j : J) : ℝ :=
  (blockMass block p j).toReal

lemma blockMassReal_def [MeasurableSpace X] (block : X → J) (p : Measure X) (j : J) :
    blockMassReal block p j = (blockMass block p j).toReal := rfl

@[simp]
lemma blockMassReal_apply [MeasurableSpace X] (block : X → J) (p : Measure X) (j : J) :
    blockMassReal block p j = (blockMass block p j).toReal := rfl

lemma blockMassReal_nonneg [MeasurableSpace X] (block : X → J) (p : Measure X) (j : J) :
    0 ≤ blockMassReal block p j :=
  ENNReal.toReal_nonneg

lemma blockMass_ne_top [MeasurableSpace X] (block : X → J) (p : Measure X) [IsFiniteMeasure p]
    (j : J) : blockMass block p j ≠ ⊤ :=
  measure_ne_top p _

lemma ofReal_blockMassReal [MeasurableSpace X] (block : X → J) (p : Measure X)
    [IsFiniteMeasure p] (j : J) :
    ENNReal.ofReal (blockMassReal block p j) = blockMass block p j :=
  ENNReal.ofReal_toReal (blockMass_ne_top block p j)

lemma blockMassReal_pos_iff [MeasurableSpace X] (block : X → J) (p : Measure X)
    [IsFiniteMeasure p] (j : J) :
    0 < blockMassReal block p j ↔ blockMass block p j ≠ 0 := by
  rw [blockMassReal_apply, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ h.1.ne', fun h ↦ ⟨pos_iff_ne_zero.mpr h, measure_lt_top p _⟩⟩

/-- On a finite state space, block masses sum to the total mass of `p`. -/
theorem sum_blockMass [Finite X] [Fintype J] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (p : Measure X) :
    ∑ j : J, blockMass block p j = p Set.univ := by
  classical
  simp only [blockMass_apply]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset J) (blockSet block) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  rw [← measure_biUnion_finset hdisj (fun j _ ↦ measurableSet_blockSet block j)]
  congr 1
  ext x
  simp

theorem sum_blockMass_eq_one [Finite X] [Fintype J] [MeasurableSpace X]
    [MeasurableSingletonClass X] (block : X → J) (p : Measure X) [IsProbabilityMeasure p] :
    ∑ j : J, blockMass block p j = 1 := by
  rw [sum_blockMass, measure_univ]

theorem sum_blockMassReal_eq_one [Finite X] [Fintype J] [MeasurableSpace X]
    [MeasurableSingletonClass X] (block : X → J) (p : Measure X) [IsProbabilityMeasure p] :
    ∑ j : J, blockMassReal block p j = 1 := by
  have h := congrArg ENNReal.toReal (sum_blockMass_eq_one block p)
  rw [ENNReal.toReal_sum (fun j _ ↦ blockMass_ne_top block p j), ENNReal.toReal_one] at h
  exact h

/-- Conditional distribution $p^{(j)}$ supported on block $\mathcal{X}_j$ (`BlockState block j`),
defined when $w_j(p) > 0$. Returns `0` when $w_j(p) = 0$. -/
noncomputable def condBlockMeasure [MeasurableSpace X] (block : X → J) (p : Measure X)
    (j : J) : Measure (BlockState block j) :=
  if blockMass block p j = 0 then 0 else (blockMass block p j)⁻¹ • p.comap Subtype.val

lemma condBlockMeasure_def [MeasurableSpace X] (block : X → J) (p : Measure X) (j : J) :
    condBlockMeasure block p j =
      if blockMass block p j = 0 then 0 else (blockMass block p j)⁻¹ • p.comap Subtype.val :=
  rfl

lemma condBlockMeasure_of_eq_zero [MeasurableSpace X] (block : X → J) (p : Measure X)
    {j : J} (hj : blockMass block p j = 0) :
    condBlockMeasure block p j = 0 :=
  ite_eq_left hj

lemma condBlockMeasure_of_ne_zero [MeasurableSpace X] (block : X → J) (p : Measure X)
    {j : J} (hj : blockMass block p j ≠ 0) :
    condBlockMeasure block p j = (blockMass block p j)⁻¹ • p.comap Subtype.val :=
  ite_eq_right hj

private lemma comap_subtype_apply [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (p : Measure X) (j : J) (s : Set (BlockState block j)) :
    (p.comap (Subtype.val : BlockState block j → X)) s = p (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_blockSet block j)).comap_apply p s

private lemma map_subtype_apply [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) {j : J} (ν : Measure (BlockState block j)) (s : Set X) :
    (ν.map Subtype.val) s = ν (Subtype.val ⁻¹' s) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_blockSet block j)).map_apply ν s

lemma condBlockMeasure_apply_singleton [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (block : X → J) (p : Measure X) {j : J}
    (hj : blockMass block p j ≠ 0) (x : BlockState block j) :
    condBlockMeasure block p j {x} = p {x.1} / blockMass block p j := by
  rw [condBlockMeasure_of_ne_zero block p hj, smul_apply, smul_eq_mul,
    comap_subtype_apply, Set.image_singleton, div_eq_mul_inv, mul_comm]

/-- When $w_j(p) > 0$ and $p$ is finite, the within-block conditional measure $p^{(j)}$ is a
probability measure. -/
theorem isProbabilityMeasure_condBlockMeasure [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (block : X → J) (p : Measure X) [IsFiniteMeasure p]
    {j : J} (hj : blockMass block p j ≠ 0) :
    IsProbabilityMeasure (condBlockMeasure block p j) := by
  refine ⟨?_⟩
  have himg : Subtype.val '' (Set.univ : Set (BlockState block j)) = blockSet block j := by
    ext x; simp
  rw [condBlockMeasure_of_ne_zero block p hj, smul_apply, smul_eq_mul,
    comap_subtype_apply, himg]
  exact ENNReal.inv_mul_cancel hj (blockMass_ne_top block p j)

/-- The conditional block measure is always finite when `p` is finite (either a probability
measure or `0`). -/
instance instIsFiniteMeasureCondBlockMeasure [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (block : X → J) (p : Measure X) [IsFiniteMeasure p] (j : J) :
    IsFiniteMeasure (condBlockMeasure block p j) := by
  by_cases hj : blockMass block p j = 0
  · rw [condBlockMeasure_of_eq_zero block p hj]; infer_instance
  · have := isProbabilityMeasure_condBlockMeasure block p hj; infer_instance

/-- Ambient conditional distribution $p^{(j)}$ on $\mathcal{X}$, assigning $p(x)/w_j(p)$ on
$\mathcal{X}_j$ and $0$ outside $\mathcal{X}_j$. -/
noncomputable def condMeasure [MeasurableSpace X] (block : X → J) (p : Measure X) (j : J) :
    Measure X :=
  (condBlockMeasure block p j).map Subtype.val

lemma condMeasure_def [MeasurableSpace X] (block : X → J) (p : Measure X) (j : J) :
    condMeasure block p j = (condBlockMeasure block p j).map Subtype.val := rfl

theorem condMeasure_apply_singleton [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (p : Measure X) {j : J} (hj : blockMass block p j ≠ 0) (x : X)
    [Decidable (block x = j)] :
    condMeasure block p j {x} = if block x = j then p {x} / blockMass block p j else 0 := by
  rw [condMeasure_def, map_subtype_apply]
  split_ifs with hx
  · have himg : Subtype.val ⁻¹' {x} = ({⟨x, hx⟩} : Set (BlockState block j)) := by
      ext y; simp [Subtype.ext_iff]
    rw [himg, condBlockMeasure_apply_singleton block p hj ⟨x, hx⟩]
  · have himg : Subtype.val ⁻¹' {x} = (∅ : Set (BlockState block j)) := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      rintro rfl; exact hx y.2
    rw [himg, measure_empty]

/-- Ambient convex mixture decomposition $p = \sum_{j} w_j(p)\, p^{(j)}$. -/
theorem sum_smul_condMeasure [Finite X] [Fintype J] [MeasurableSpace X]
    [MeasurableSingletonClass X] (block : X → J) (p : Measure X) [IsFiniteMeasure p] :
    ∑ j : J, blockMass block p j • condMeasure block p j = p := by
  classical
  have : Countable X := Finite.to_countable
  apply Measure.ext_iff_singleton.mpr
  intro x
  rw [finset_sum_measure_apply]
  simp_rw [smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (block x)]
  · by_cases hj : blockMass block p (block x) = 0
    · have hx0 : p {x} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr rfl) hj
      rw [hj, zero_mul, hx0]
    · rw [condMeasure_apply_singleton block p hj x, ite_eq_left rfl,
        ENNReal.mul_div_cancel hj (blockMass_ne_top block p (block x))]
  · intro j _ hne
    by_cases hj : blockMass block p j = 0
    · rw [hj, zero_mul]
    · rw [condMeasure_apply_singleton block p hj x, ite_eq_right (Ne.symm hne), mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Restriction $T_j$ of a kernel $T$ to block $\mathcal{X}_j$ (`BlockState block j`). -/
noncomputable def blockKernel [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (T : Kernel X X) (j : J) :
    Kernel (BlockState block j) (BlockState block j) :=
  T.subtype (measurableSet_blockSet block j)

lemma blockKernel_def [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (T : Kernel X X) (j : J) :
    blockKernel block T j = T.subtype (measurableSet_blockSet block j) := rfl

@[simp]
lemma blockKernel_apply_singleton [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (T : Kernel X X) (j : J) (x y : BlockState block j) :
    blockKernel block T j x {y} = T x.1 {y.1} :=
  Kernel.subtype_apply_singleton T (measurableSet_blockSet block j) x y

/-- When $T$ is block-invariant, each block restriction $T_j$ is a Markov kernel. -/
theorem isMarkovKernel_blockKernel [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (T : Kernel X X) [IsMarkovKernel T] (hT : IsBlockInvariant block T)
    (j : J) : IsMarkovKernel (blockKernel block T j) :=
  (Kernel.isMarkovKernel_subtype_iff_isClosedSet (measurableSet_blockSet block j)).mpr
    ((isBlockInvariant_iff_forall_isClosedSet block T).mp hT j)

/-- The set $\mathcal{I}_j := \{\pi \in \mathcal{P}(\mathcal{X}_j) : \pi T_j = \pi\}$ of
$T_j$-invariant probability measures on block $j$. -/
def blockInvariantSet [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (T : Kernel X X) (j : J) : Set (Measure (BlockState block j)) :=
  {π | IsProbabilityMeasure π ∧ (blockKernel block T j).Invariant π}

lemma blockInvariantSet_def [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (T : Kernel X X) (j : J) :
    blockInvariantSet block T j =
      {π | IsProbabilityMeasure π ∧ (blockKernel block T j).Invariant π} := rfl

@[simp]
lemma mem_blockInvariantSet_iff [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (T : Kernel X X) (j : J) (π : Measure (BlockState block j)) :
    π ∈ blockInvariantSet block T j ↔
      IsProbabilityMeasure π ∧ (blockKernel block T j).Invariant π := Iff.rfl

/-- Every finite Markov kernel on a nonempty finite state space admits at least one invariant
probability measure. -/
theorem exists_invariant_probabilityMeasure_of_finite {S : Type*} [Finite S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π := by
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨w, _, hw_closed⟩ := κ.exists_reaches_isClosedSet_communicatingClass x
  have hw_meas := κ.measurableSet_communicatingClass w
  have : Nonempty (κ.communicatingClass w) :=
    ⟨⟨w, (Kernel.mem_communicatingClass_iff w w).mpr (Kernel.Communicates.refl w)⟩⟩
  have : IsMarkovKernel (κ.subtype hw_meas) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hw_meas).mpr hw_closed
  have : Kernel.IsIrreducible Measure.count (κ.subtype hw_meas) :=
    κ.isIrreducible_subtype_communicatingClass w
  obtain ⟨πw, ⟨hπw_prob, hπw_inv⟩, _⟩ :=
    (κ.subtype hw_meas).existsUnique_invariant_probabilityMeasure
  obtain ⟨π, hπ_prob, hπ_inv, _⟩ :=
    (Kernel.exists_invariant_probability_subtype_iff κ hw_meas hw_closed).mp
      ⟨πw, hπw_prob, hπw_inv⟩
  exact ⟨π, hπ_prob, hπ_inv⟩

/-- When block $j$ is nonempty and $T$ is block-invariant, $\mathcal{I}_j$ is nonempty. -/
theorem blockInvariantSet_nonempty [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (T : Kernel X X) [IsMarkovKernel T] (hT : IsBlockInvariant block T)
    (j : J) [Nonempty (BlockState block j)] :
    (blockInvariantSet block T j).Nonempty := by
  have := isMarkovKernel_blockKernel block T hT j
  exact exists_invariant_probabilityMeasure_of_finite (blockKernel block T j)

/-- The reachable steady set $\Pi(p_0) := \{\sum_j w_j(p_0) \pi_j : \pi_j \in \mathcal{I}_j\}$
preserving the initial block masses of $p_0$. -/
def reachableSteadySet [Countable X] [Fintype J] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (T : Kernel X X) (p₀ : Measure X) : Set (Measure X) :=
  {π | ∃ πj : ∀ j, Measure (BlockState block j),
    (∀ j, πj j ∈ blockInvariantSet block T j) ∧
    π = ∑ j : J, blockMass block p₀ j • (πj j).map Subtype.val}

lemma reachableSteadySet_def [Countable X] [Fintype J] [MeasurableSpace X]
    [MeasurableSingletonClass X] (block : X → J) (T : Kernel X X) (p₀ : Measure X) :
    reachableSteadySet block T p₀ =
      {π | ∃ πj : ∀ j, Measure (BlockState block j),
        (∀ j, πj j ∈ blockInvariantSet block T j) ∧
        π = ∑ j : J, blockMass block p₀ j • (πj j).map Subtype.val} := rfl

@[simp]
lemma mem_reachableSteadySet_iff [Countable X] [Fintype J] [MeasurableSpace X]
    [MeasurableSingletonClass X] (block : X → J) (T : Kernel X X) (p₀ π : Measure X) :
    π ∈ reachableSteadySet block T p₀ ↔
      ∃ πj : ∀ j, Measure (BlockState block j),
        (∀ j, πj j ∈ blockInvariantSet block T j) ∧
        π = ∑ j : J, blockMass block p₀ j • (πj j).map Subtype.val := Iff.rfl

/-- Every element of $\Pi(p_0)$ is a probability measure whenever $p_0$ is a probability
measure. -/
theorem isProbabilityMeasure_of_mem_reachableSteadySet [Finite X] [Fintype J]
    [MeasurableSpace X] [MeasurableSingletonClass X] {block : X → J} {T : Kernel X X}
    {p₀ π : Measure X} [IsProbabilityMeasure p₀] (hπ : π ∈ reachableSteadySet block T p₀) :
    IsProbabilityMeasure π := by
  obtain ⟨πj, hmem, rfl⟩ := hπ
  refine ⟨?_⟩
  rw [finset_sum_measure_apply]
  simp_rw [smul_apply, smul_eq_mul]
  have h1 : ∀ j : J, ((πj j).map Subtype.val) Set.univ = 1 := fun j ↦ by
    have := (hmem j).1
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  simp_rw [h1, mul_one, sum_blockMass_eq_one]

/-- Every element of $\Pi(p_0)$ is $T$-invariant when $T$ is block-invariant. -/
theorem invariant_of_mem_reachableSteadySet [Countable X] [Fintype J] [MeasurableSpace X]
    [MeasurableSingletonClass X] {block : X → J} {T : Kernel X X} [IsMarkovKernel T]
    (hT : IsBlockInvariant block T) {p₀ π : Measure X}
    (hπ : π ∈ reachableSteadySet block T p₀) : T.Invariant π := by
  obtain ⟨πj, hmem, rfl⟩ := hπ
  have hclosed := (isBlockInvariant_iff_forall_isClosedSet block T).mp hT
  have hinv_j : ∀ j : J, T.Invariant ((πj j).map Subtype.val) := fun j ↦
    (Kernel.invariant_subtype_iff T (measurableSet_blockSet block j) (hclosed j) (πj j)).mp
      (hmem j).2
  change T ∘ₘ (∑ j : J, blockMass block p₀ j • (πj j).map Subtype.val) =
    ∑ j : J, blockMass block p₀ j • (πj j).map Subtype.val
  ext s hs
  rw [Measure.bind_apply hs T.aemeasurable, finset_sum_measure_apply]
  simp_rw [smul_apply, smul_eq_mul]
  have hlint : ∀ j : J, ∫⁻ x, T x s ∂((πj j).map Subtype.val) = ((πj j).map Subtype.val) s := by
    intro j
    rw [← Measure.bind_apply hs T.aemeasurable]
    exact Measure.ext_iff.mp (hinv_j j) s hs
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp
  | @insert j F hjF ih =>
    rw [Finset.sum_insert hjF, Finset.sum_insert hjF, lintegral_add_measure, lintegral_smul_measure,
      smul_eq_mul, hlint j, ih]

/-- When all blocks are nonempty (`Function.Surjective block`), $\Pi(p_0)$ is nonempty. -/
theorem reachableSteadySet_nonempty [Finite X] [Fintype J] [MeasurableSpace X]
    [MeasurableSingletonClass X] (block : X → J) (hsurj : Function.Surjective block)
    (T : Kernel X X) [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X) :
    (reachableSteadySet block T p₀).Nonempty := by
  have hne : ∀ j : J, Nonempty (BlockState block j) := fun j ↦
    let ⟨x, hx⟩ := hsurj j; ⟨⟨x, hx⟩⟩
  choose πj hπj using fun j ↦ blockInvariantSet_nonempty block T hT j
  exact ⟨_, πj, hπj, rfl⟩

/-- The Kullback-Leibler divergence (KLD) potential
$V(p) := \inf_{\pi \in \Pi(p_0)} D_{\mathrm{KL}}(p \| \pi)$. -/
noncomputable def kldPotential [Countable X] [Fintype J] [MeasurableSpace X]
    [MeasurableSingletonClass X] (block : X → J) (T : Kernel X X) (p₀ p : Measure X) : ℝ≥0∞ :=
  ⨅ π ∈ reachableSteadySet block T p₀, klDiv p π

lemma kldPotential_def [Countable X] [Fintype J] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (T : Kernel X X) (p₀ p : Measure X) :
    kldPotential block T p₀ p = ⨅ π ∈ reachableSteadySet block T p₀, klDiv p π := rfl

/-- Upper bound on the KLD potential by the divergence to any member of $\Pi(p_0)$. -/
theorem kldPotential_le [Countable X] [Fintype J] [MeasurableSpace X] [MeasurableSingletonClass X]
    (block : X → J) (T : Kernel X X) (p₀ p : Measure X) {π : Measure X}
    (hπ : π ∈ reachableSteadySet block T p₀) :
    kldPotential block T p₀ p ≤ klDiv p π :=
  biInf_le (fun π ↦ klDiv p π) hπ

/-- Discrete-time Markov evolution $p_n = T^n p_0$ starting from $p_0$. -/
noncomputable def trajectory [MeasurableSpace X] (T : Kernel X X) (p₀ : Measure X) (n : ℕ) :
    Measure X :=
  (T ^ n : Kernel X X) ∘ₘ p₀

lemma trajectory_def [MeasurableSpace X] (T : Kernel X X) (p₀ : Measure X) (n : ℕ) :
    trajectory T p₀ n = (T ^ n : Kernel X X) ∘ₘ p₀ := rfl

@[simp]
lemma trajectory_zero [MeasurableSpace X] (T : Kernel X X) (p₀ : Measure X) :
    trajectory T p₀ 0 = p₀ := by
  rw [trajectory_def, pow_zero]
  exact Measure.id_comp

@[simp]
lemma trajectory_succ [MeasurableSpace X] (T : Kernel X X) (p₀ : Measure X) (n : ℕ) :
    trajectory T p₀ (n + 1) = T ∘ₘ trajectory T p₀ n := by
  rw [trajectory_def, trajectory_def, pow_succ', Measure.comp_assoc]
  rfl

/-- Every iterate along a Markov kernel trajectory is a probability measure when `p₀` is. -/
instance instIsProbabilityMeasureTrajectory [MeasurableSpace X] (T : Kernel X X)
    [IsMarkovKernel T] (p₀ : Measure X) [IsProbabilityMeasure p₀] (n : ℕ) :
    IsProbabilityMeasure (trajectory T p₀ n) := by
  rw [trajectory_def]
  infer_instance

/-- Every iterate along a Markov kernel trajectory is a finite measure when `p₀` is. -/
instance instIsFiniteMeasureTrajectory [MeasurableSpace X] (T : Kernel X X)
    [IsMarkovKernel T] (p₀ : Measure X) [IsFiniteMeasure p₀] (n : ℕ) :
    IsFiniteMeasure (trajectory T p₀ n) := by
  rw [trajectory_def]
  infer_instance

end BlockDefinitions

section BlockPreservationAndDecomp

variable {X J : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- For any block-invariant Markov kernel $T$, one step preserves every block mass
$w_j(Tp) = w_j(p)$. -/
theorem blockMass_comp_eq [Countable X] (block : X → J) {T : Kernel X X} [IsMarkovKernel T]
    (hT : IsBlockInvariant block T) (p : Measure X) (j : J) :
    blockMass block (T ∘ₘ p) j = blockMass block p j := by
  rw [blockMass_apply, blockMass_apply,
    Measure.bind_apply (measurableSet_blockSet block j) T.aemeasurable]
  have hfun : (fun x ↦ T x (blockSet block j)) = (blockSet block j).indicator 1 := by
    ext x
    by_cases hx : block x = j
    · rw [Set.indicator_of_mem ((mem_blockSet_iff block j x).mpr hx), Pi.one_apply]
      exact hT j x hx
    · rw [Set.indicator_of_notMem ((mem_blockSet_iff block j x).not.mpr hx)]
      have hcompl : T x (blockSet block (block x))ᶜ = 0 :=
        (prob_compl_eq_zero_iff (measurableSet_blockSet block (block x))).mpr
          (hT (block x) x rfl)
      exact measure_mono_null (fun y hy ↦ fun hy' ↦ hx (hy'.symm.trans hy)) hcompl
  rw [hfun, lintegral_indicator_one (measurableSet_blockSet block j)]

/-- Along a trajectory $p_n = T^n p_0$, all block masses remain constant: $w_j(p_n) = w_j(p_0)$. -/
theorem blockMass_trajectory_eq [Countable X] (block : X → J) {T : Kernel X X} [IsMarkovKernel T]
    (hT : IsBlockInvariant block T) (p₀ : Measure X) (n : ℕ) (j : J) :
    blockMass block (trajectory T p₀ n) j = blockMass block p₀ j := by
  induction n with
  | zero => rw [trajectory_zero]
  | succ n ih => rw [trajectory_succ, blockMass_comp_eq block hT, ih]

/-- Along a trajectory $p_n = T^n p_0$, real-valued block masses remain constant. -/
theorem blockMassReal_trajectory_eq [Countable X] (block : X → J) {T : Kernel X X}
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X) (n : ℕ) (j : J) :
    blockMassReal block (trajectory T p₀ n) j = blockMassReal block p₀ j := by
  rw [blockMassReal_apply, blockMass_trajectory_eq block hT, blockMassReal_apply]

/-- Whenever $w_j(p) > 0$ and $T$ is block-invariant, conditioning commutes with evolution:
$(Tp)^{(j)} = T_j p^{(j)}$. -/
theorem condBlockMeasure_comp_eq [Finite X] (block : X → J) {T : Kernel X X} [IsMarkovKernel T]
    (hT : IsBlockInvariant block T) (p : Measure X)
    {j : J} (hj : blockMass block p j ≠ 0) :
    condBlockMeasure block (T ∘ₘ p) j = blockKernel block T j ∘ₘ condBlockMeasure block p j := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have hj' : blockMass block (T ∘ₘ p) j ≠ 0 := by rwa [blockMass_comp_eq block hT]
  apply Measure.ext_iff_singleton.mpr
  intro y
  rw [condBlockMeasure_apply_singleton block (T ∘ₘ p) hj' y, blockMass_comp_eq block hT,
    Measure.bind_apply (measurableSet_singleton y) (blockKernel block T j).aemeasurable,
    lintegral_fintype]
  simp_rw [blockKernel_apply_singleton, condBlockMeasure_apply_singleton block p hj]
  rw [Measure.bind_apply (measurableSet_singleton y.1) T.aemeasurable, lintegral_fintype]
  have hoff : ∀ x : X, block x ≠ j → T x {y.1} = 0 := fun x hx ↦
    ((isBlockInvariant_iff_offBlock_zero block T).mp hT).1 x y.1 (fun h ↦ hx (h.trans y.2))
  have hsum : (∑ x : X, T x {y.1} * p {x}) =
      ∑ x : BlockState block j, T x.1 {y.1} * p {x.1} := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset X) (fun x ↦ block x = j)]
    have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ block x = j), T x {y.1} * p {x} = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [hoff x (Finset.mem_filter.mp hx).2, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro x _; exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩
    · intro _ _; rfl
  rw [hsum, ENNReal.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [div_eq_mul_inv, mul_assoc, mul_left_comm]

/-- Along a trajectory $p_n = T^n p_0$, conditional distributions evolve by
$p_n^{(j)} = T_j^n p_0^{(j)}$. -/
theorem condBlockMeasure_trajectory_eq [Finite X] (block : X → J) {T : Kernel X X}
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X)
    {j : J} (hj : blockMass block p₀ j ≠ 0) (n : ℕ) :
    condBlockMeasure block (trajectory T p₀ n) j =
      ((blockKernel block T j ^ n : Kernel _ _) ∘ₘ condBlockMeasure block p₀ j) := by
  induction n with
  | zero =>
    rw [trajectory_zero, pow_zero]
    exact Measure.id_comp.symm
  | succ n ih =>
    have hjn : blockMass block (trajectory T p₀ n) j ≠ 0 := by
      rwa [blockMass_trajectory_eq block hT]
    rw [trajectory_succ, condBlockMeasure_comp_eq block hT _ hjn, ih, pow_succ',
      Measure.comp_assoc]
    rfl

/-- Ambient version of conditional evolution: $(Tp)^{(j)} = T p^{(j)}$ on $\mathcal{X}$. -/
theorem condMeasure_comp_eq [Finite X] (block : X → J) {T : Kernel X X} [IsMarkovKernel T]
    (hT : IsBlockInvariant block T) (p : Measure X)
    {j : J} (hj : blockMass block p j ≠ 0) :
    condMeasure block (T ∘ₘ p) j = T ∘ₘ condMeasure block p j := by
  rw [condMeasure_def, condBlockMeasure_comp_eq block hT p hj, condMeasure_def]
  exact Kernel.map_comp_subtype T (measurableSet_blockSet block j)
    ((isBlockInvariant_iff_forall_isClosedSet block T).mp hT j) (condBlockMeasure block p j)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma sum_fiberwise_block [Fintype X] [Fintype J] [DecidableEq J]
    (block : X → J) (f : X → ℝ) :
    ∑ x : X, f x = ∑ j : J, ∑ x : BlockState block j, f x.1 :=
  (Fintype.sum_fiberwise block f).symm

private lemma singleton_map_subtype_eq [Countable X] {j : J} (block : X → J)
    (ν : Measure (BlockState block j)) (x : X) [Decidable (block x = j)] :
    (ν.map Subtype.val) {x} = if hx : block x = j then ν {⟨x, hx⟩} else 0 := by
  rw [map_subtype_apply]
  split_ifs with hx
  · have himg : Subtype.val ⁻¹' {x} = ({⟨x, hx⟩} : Set (BlockState block j)) := by
      ext y; simp [Subtype.ext_iff]
    rw [himg]
  · have himg : Subtype.val ⁻¹' {x} = (∅ : Set (BlockState block j)) := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      rintro rfl; exact hx y.2
    rw [himg, measure_empty]

private theorem klDiv_block_decomp_aux [Finite X] [Fintype J] (block : X → J) (p : Measure X)
    [IsProbabilityMeasure p] (w : J → ℝ≥0) (hw_sum : ∑ j : J, w j = 1)
    (hw_supp : ∀ j : J, w j = 0 → blockMass block p j = 0)
    (πj : ∀ j, Measure (BlockState block j)) [∀ j, IsProbabilityMeasure (πj j)] :
    klDiv p (∑ j : J, (w j : ℝ≥0∞) • (πj j).map Subtype.val) =
      (∑ j : J, blockMass block p j * klDiv (condBlockMeasure block p j) (πj j)) +
      ENNReal.ofReal (∑ j : J,
        blockMassReal block p j * Real.log (blockMassReal block p j / (w j : ℝ))) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  set π : Measure X := ∑ j : J, (w j : ℝ≥0∞) • (πj j).map Subtype.val
  have hπ_prob : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    change (∑ j : J, (w j : ℝ≥0∞) • (πj j).map Subtype.val) Set.univ = 1
    rw [finset_sum_measure_apply]
    simp_rw [smul_apply, smul_eq_mul]
    have hmap : ∀ j : J, ((πj j).map Subtype.val) Set.univ = 1 := fun j ↦ by
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    simp_rw [hmap, mul_one]
    exact_mod_cast hw_sum
  have hπ_sing (x : X) : π {x} = (w (block x) : ℝ≥0∞) * (πj (block x)) {⟨x, rfl⟩} := by
    change (∑ j : J, (w j : ℝ≥0∞) • (πj j).map Subtype.val) {x} = _
    rw [finset_sum_measure_apply]
    simp_rw [smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (block x)]
    · rw [singleton_map_subtype_eq, dite_eq_left rfl]
    · intro j _ hne
      rw [singleton_map_subtype_eq, dite_eq_right (Ne.symm hne), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  by_cases hac : p ≪ π
  · have hac_j : ∀ j : J, blockMass block p j ≠ 0 → condBlockMeasure block p j ≪ πj j := by
      intro j hj
      refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
      rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
      apply Finset.sum_eq_zero
      intro y hy
      have hy_s : y ∈ s := (Set.toFinite s).mem_toFinset.mp hy
      have hπy0 : πj j {y} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hy_s) hs
      have hπx0 : π {y.1} = 0 := by
        rw [hπ_sing y.1]
        rcases y with ⟨yval, rfl⟩
        rw [hπy0, mul_zero]
      rw [condBlockMeasure_apply_singleton block p hj y, hac hπx0, ENNReal.zero_div]
    rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
      integral_fintype (f := llr p π) (μ := p) Integrable.of_finite,
      probReal_univ, probReal_univ, add_sub_cancel_right]
    have hlog_p : (∑ x : X, p.real {x} • llr p π x) =
        ∑ x : X, p.real {x} * Real.log (p.real {x} / π.real {x}) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [smul_eq_mul, llr]
      by_cases hx : p {x} = 0
      · have hrx : p.real {x} = 0 := by rw [Measure.real, hx, ENNReal.toReal_zero]
        rw [hrx, zero_mul, zero_mul]
      · have hπx_ne : π {x} ≠ 0 := fun h0 ↦ hx (hac h0)
        rw [Measure.rnDeriv_eq_measure_singleton_div hπx_ne (measure_ne_top π _),
          ENNReal.toReal_div]
        rfl
    rw [hlog_p, sum_fiberwise_block block]
    have hkl_j : ∀ j : J, blockMass block p j * klDiv (condBlockMeasure block p j) (πj j) =
        ENNReal.ofReal (blockMassReal block p j * ∑ x : BlockState block j,
          (condBlockMeasure block p j).real {x} *
            Real.log ((condBlockMeasure block p j).real {x} / (πj j).real {x})) := by
      intro j
      by_cases hj : blockMass block p j = 0
      · have hrj : blockMassReal block p j = 0 := by
          rw [blockMassReal_apply, hj, ENNReal.toReal_zero]
        rw [hj, hrj, zero_mul, zero_mul, ENNReal.ofReal_zero]
      · have hprob_j := isProbabilityMeasure_condBlockMeasure block p hj
        rw [klDiv_of_ac_of_integrable (hac_j j hj) Integrable.of_finite,
          integral_fintype (f := llr (condBlockMeasure block p j) (πj j))
            (μ := condBlockMeasure block p j) Integrable.of_finite,
          probReal_univ, probReal_univ, add_sub_cancel_right,
          ← ofReal_blockMassReal block p j,
          ← ENNReal.ofReal_mul (blockMassReal_nonneg block p j)]
        congr 2
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [smul_eq_mul, llr]
        by_cases hx : condBlockMeasure block p j {x} = 0
        · have hrx : (condBlockMeasure block p j).real {x} = 0 := by
            rw [Measure.real, hx, ENNReal.toReal_zero]
          rw [hrx, zero_mul, zero_mul]
        · have hπx_ne : πj j {x} ≠ 0 := fun h0 ↦ hx (hac_j j hj h0)
          rw [Measure.rnDeriv_eq_measure_singleton_div hπx_ne (measure_ne_top (πj j) _),
            ENNReal.toReal_div]
          rfl
    simp_rw [hkl_j]
    have hnonneg_j : ∀ j : J, 0 ≤ blockMassReal block p j * ∑ x : BlockState block j,
        (condBlockMeasure block p j).real {x} *
          Real.log ((condBlockMeasure block p j).real {x} / (πj j).real {x}) := by
      intro j
      by_cases hj : blockMass block p j = 0
      · have hrj : blockMassReal block p j = 0 := by
          rw [blockMassReal_apply, hj, ENNReal.toReal_zero]
        rw [hrj, zero_mul]
      · have hprob_j := isProbabilityMeasure_condBlockMeasure block p hj
        refine mul_nonneg (blockMassReal_nonneg block p j) ?_
        have hkl := discreteKLDiv_nonneg
          (p := fun x : BlockState block j ↦ (condBlockMeasure block p j).real {x})
          (q := fun x : BlockState block j ↦ (πj j).real {x})
          (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
          (by simp) (by simp)
          (fun x hx ↦ by
            have h0 : πj j {x} = 0 :=
              ((ENNReal.toReal_eq_zero_iff _).mp hx).resolve_right (measure_ne_top _ _)
            rw [Measure.real, hac_j j hj h0, ENNReal.toReal_zero])
        rwa [discreteKLDiv_eq_sum] at hkl
    have hnonneg_coarse : 0 ≤ ∑ j : J,
        blockMassReal block p j * Real.log (blockMassReal block p j / (w j : ℝ)) := by
      have hkl := discreteKLDiv_nonneg
        (p := blockMassReal block p) (q := fun j ↦ (w j : ℝ))
        (blockMassReal_nonneg block p) (fun j ↦ (w j).coe_nonneg)
        (sum_blockMassReal_eq_one block p) (by exact_mod_cast hw_sum)
        (fun j hj ↦ by
          rw [blockMassReal_apply, hw_supp j (NNReal.coe_eq_zero.mp hj), ENNReal.toReal_zero])
      rwa [discreteKLDiv_eq_sum] at hkl
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnonneg_j j),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ ↦ hnonneg_j j) hnonneg_coarse,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : blockMass block p j = 0
    · have hrj : blockMassReal block p j = 0 := by
        rw [blockMassReal_apply, hj, ENNReal.toReal_zero]
      have hx0 : ∀ x : BlockState block j, p.real {x.1} = 0 := fun x ↦ by
        have hp0 : p {x.1} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr x.2) hj
        rw [Measure.real, hp0, ENNReal.toReal_zero]
      simp_rw [hx0, zero_mul, Finset.sum_const_zero, hrj, zero_mul, add_zero]
    · have hprob_j := isProbabilityMeasure_condBlockMeasure block p hj
      have hwj_ne : w j ≠ 0 := fun h0 ↦ hj (hw_supp j h0)
      have hwj_pos : (0 : ℝ) < w j := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hwj_ne)
      have hrj_pos : 0 < blockMassReal block p j := (blockMassReal_pos_iff block p j).mpr hj
      have hterm : ∀ x : BlockState block j,
          p.real {x.1} * Real.log (p.real {x.1} / π.real {x.1}) =
          blockMassReal block p j * ((condBlockMeasure block p j).real {x} *
            Real.log ((condBlockMeasure block p j).real {x} / (πj j).real {x})) +
          (condBlockMeasure block p j).real {x} *
            (blockMassReal block p j * Real.log (blockMassReal block p j / (w j : ℝ))) := by
        intro x
        have hx_cond : (condBlockMeasure block p j).real {x} =
            p.real {x.1} / blockMassReal block p j := by
          rw [Measure.real, Measure.real, blockMassReal_apply,
            condBlockMeasure_apply_singleton block p hj x, ENNReal.toReal_div]
        have hx_π : π.real {x.1} = (w j : ℝ) * (πj j).real {x} := by
          have hsing : π {x.1} = (w j : ℝ≥0∞) * πj j {x} := by
            rcases x with ⟨xval, rfl⟩
            exact hπ_sing xval
          rw [Measure.real, hsing, ENNReal.toReal_mul, ENNReal.coe_toReal, Measure.real]
        by_cases hpx : p {x.1} = 0
        · have hprx : p.real {x.1} = 0 := by rw [Measure.real, hpx, ENNReal.toReal_zero]
          have hcrx : (condBlockMeasure block p j).real {x} = 0 := by
            rw [hx_cond, hprx, zero_div]
          simp [hprx, hcrx]
        · have hprx_pos : 0 < p.real {x.1} :=
            ENNReal.toReal_pos hpx (measure_ne_top p _)
          have hcrx_pos : 0 < (condBlockMeasure block p j).real {x} := by
            rw [hx_cond]; exact div_pos hprx_pos hrj_pos
          have hπx_ne : π {x.1} ≠ 0 := fun h0 ↦ hpx (hac h0)
          have hπrx_pos : 0 < π.real {x.1} :=
            ENNReal.toReal_pos hπx_ne (measure_ne_top π _)
          have hπjrx_pos : 0 < (πj j).real {x} := by
            by_contra! hle
            have h0 : (πj j).real {x} = 0 := le_antisymm hle ENNReal.toReal_nonneg
            rw [hx_π, h0, mul_zero] at hπrx_pos
            exact lt_irrefl 0 hπrx_pos
          have hratio : p.real {x.1} / π.real {x.1} =
              ((condBlockMeasure block p j).real {x} / (πj j).real {x}) *
              (blockMassReal block p j / (w j : ℝ)) := by
            rw [hx_cond, hx_π]
            field_simp [hrj_pos.ne', hwj_pos.ne', hπjrx_pos.ne']
          rw [hratio, Real.log_mul (div_pos hcrx_pos hπjrx_pos).ne'
            (div_pos hrj_pos hwj_pos).ne']
          have hpx_eq : p.real {x.1} =
              blockMassReal block p j * (condBlockMeasure block p j).real {x} := by
            rw [hx_cond, mul_div_cancel₀ _ hrj_pos.ne']
          rw [hpx_eq]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hsum1 : ∑ x : BlockState block j, (condBlockMeasure block p j).real {x} = 1 := by
        simp
      rw [hsum1, one_mul]
  · rw [klDiv_of_not_ac hac]
    have hex : ∃ x : X, p {x} ≠ 0 ∧ π {x} = 0 := by
      by_contra! hall
      apply hac
      refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
      rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      by_contra hpx
      exact hall x hpx (measure_mono_null (Set.singleton_subset_iff.mpr
        ((Set.toFinite s).mem_toFinset.mp hx)) hs)
    obtain ⟨x, hpx, hπx⟩ := hex
    set j := block x
    have hj : blockMass block p j ≠ 0 := fun h0 ↦
      hpx (measure_mono_null (Set.singleton_subset_iff.mpr rfl) h0)
    have hwj_ne : w j ≠ 0 := fun h0 ↦ hj (hw_supp j h0)
    have hπjx : πj j {⟨x, rfl⟩} = 0 := by
      have hmul : (w j : ℝ≥0∞) * (πj j) {⟨x, rfl⟩} = 0 := (hπ_sing x).symm.trans hπx
      exact (mul_eq_zero.mp hmul).resolve_left (ENNReal.coe_ne_zero.mpr hwj_ne)
    have hnotac_j : ¬ condBlockMeasure block p j ≪ πj j := by
      intro hacj
      have h0 := hacj hπjx
      rw [condBlockMeasure_apply_singleton block p hj ⟨x, rfl⟩,
        ENNReal.div_eq_zero_iff] at h0
      exact h0.elim hpx (blockMass_ne_top block p j)
    have hterm_top : blockMass block p j * klDiv (condBlockMeasure block p j) (πj j) = ⊤ := by
      rw [klDiv_of_not_ac hnotac_j, ENNReal.mul_top hj]
    have hsum_top : (∑ i : J, blockMass block p i * klDiv (condBlockMeasure block p i) (πj i)) =
        ⊤ :=
      top_unique (hterm_top ▸ Finset.single_le_sum
        (f := fun i ↦ blockMass block p i * klDiv (condBlockMeasure block p i) (πj i))
        (fun _ _ ↦ zero_le) (Finset.mem_univ j))
    rw [hsum_top, top_add]

/-- For $\pi = \sum_j w_j \pi_j$ with $w_j > 0$ and $\pi_j \in \mathcal{P}(\mathcal{X}_j)$,
the Kullback-Leibler divergence decomposes into within-block divergences plus coarse-mass
divergence, stated in `ℝ≥0∞` (covering both finite and `⊤` values). -/
theorem klDiv_block_decomp [Finite X] [Fintype J] (block : X → J) (p : Measure X)
    [IsProbabilityMeasure p] (w : J → ℝ≥0) (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j : J, w j = 1)
    (πj : ∀ j, Measure (BlockState block j)) [∀ j, IsProbabilityMeasure (πj j)] :
    klDiv p (∑ j : J, (w j : ℝ≥0∞) • (πj j).map Subtype.val) =
      (∑ j : J, blockMass block p j * klDiv (condBlockMeasure block p j) (πj j)) +
      ENNReal.ofReal (∑ j : J,
        blockMassReal block p j * Real.log (blockMassReal block p j / (w j : ℝ))) :=
  klDiv_block_decomp_aux block p w hw_sum (fun j hj ↦ absurd hj (hw_pos j).ne') πj

/-- Block decomposition of KLD for $\pi = \sum_j w_j(p_0) \pi_j \in \Pi(p_0)$ when
$w_j(p) = w_j(p_0)$ (for instance along any trajectory $p = p_n$):
$D_{\mathrm{KL}}(p \| \pi) = \sum_j w_j(p_0) D_{\mathrm{KL}}(p^{(j)} \| \pi_j)$. -/
theorem klDiv_eq_sum_of_mem_reachableSteadySet [Finite X] [Fintype J] (block : X → J)
    {p₀ p : Measure X} [IsProbabilityMeasure p₀] [IsProbabilityMeasure p]
    (hw : ∀ j, blockMass block p j = blockMass block p₀ j)
    (πj : ∀ j, Measure (BlockState block j)) [∀ j, IsProbabilityMeasure (πj j)] :
    klDiv p (∑ j : J, blockMass block p₀ j • (πj j).map Subtype.val) =
      ∑ j : J, blockMass block p₀ j * klDiv (condBlockMeasure block p j) (πj j) := by
  let w : J → ℝ≥0 := fun j ↦ (blockMass block p₀ j).toNNReal
  have hw_coe : ∀ j : J, (w j : ℝ≥0∞) = blockMass block p₀ j := fun j ↦
    ENNReal.coe_toNNReal (blockMass_ne_top block p₀ j)
  have hw_sum : ∑ j : J, w j = 1 := by
    apply ENNReal.coe_injective
    rw [ENNReal.ofNNReal_finsetSum, ENNReal.coe_one]
    simp_rw [hw_coe, sum_blockMass_eq_one]
  have hw_supp : ∀ j : J, w j = 0 → blockMass block p j = 0 := fun j hj ↦ by
    have hj0 : blockMass block p₀ j = 0 := by rw [← hw_coe j, hj, ENNReal.coe_zero]
    exact (hw j).trans hj0
  have haux := klDiv_block_decomp_aux block p w hw_sum hw_supp πj
  simp_rw [hw_coe] at haux
  have hcoarse : ∑ j : J,
      blockMassReal block p j * Real.log (blockMassReal block p j / (w j : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hreal : blockMassReal block p j = (w j : ℝ) := by
      rw [blockMassReal_apply, hw j, ← hw_coe j, ENNReal.coe_toReal]
    rw [hreal]
    by_cases h0 : (w j : ℝ) = 0
    · simp [h0]
    · rw [div_self h0, Real.log_one, mul_zero]
  rw [hcoarse, ENNReal.ofReal_zero, add_zero] at haux
  rw [haux]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hw j]

/-- Real-valued block decomposition of KLD when all block KLD terms are finite. -/
theorem toReal_klDiv_block_decomp [Finite X] [Fintype J] (block : X → J) (p : Measure X)
    [IsProbabilityMeasure p] (w : J → ℝ≥0) (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j : J, w j = 1)
    (πj : ∀ j, Measure (BlockState block j)) [∀ j, IsProbabilityMeasure (πj j)]
    (hfin : ∀ j, blockMass block p j ≠ 0 → klDiv (condBlockMeasure block p j) (πj j) ≠ ⊤) :
    (klDiv p (∑ j : J, (w j : ℝ≥0∞) • (πj j).map Subtype.val)).toReal =
      (∑ j : J, blockMassReal block p j * (klDiv (condBlockMeasure block p j) (πj j)).toReal) +
      ∑ j : J, blockMassReal block p j * Real.log (blockMassReal block p j / (w j : ℝ)) := by
  rw [klDiv_block_decomp block p w hw_pos hw_sum πj]
  have hterm_ne : ∀ j : J,
      blockMass block p j * klDiv (condBlockMeasure block p j) (πj j) ≠ ⊤ := fun j ↦ by
    by_cases hj : blockMass block p j = 0
    · rw [hj, zero_mul]; exact ENNReal.zero_ne_top
    · exact ENNReal.mul_ne_top (blockMass_ne_top block p j) (hfin j hj)
  have hsum_ne : (∑ j : J, blockMass block p j * klDiv (condBlockMeasure block p j) (πj j)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ ↦ hterm_ne j
  rw [ENNReal.toReal_add hsum_ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_sum (fun j _ ↦ hterm_ne j)]
  simp_rw [ENNReal.toReal_mul, blockMassReal_apply]
  congr 1
  exact ENNReal.toReal_ofReal (by
    have hkl := discreteKLDiv_nonneg
      (p := blockMassReal block p) (q := fun j ↦ (w j : ℝ))
      (blockMassReal_nonneg block p) (fun j ↦ (hw_pos j).le)
      (sum_blockMassReal_eq_one block p) (by exact_mod_cast hw_sum)
      (fun j hj ↦ absurd (NNReal.coe_eq_zero.mp hj) (hw_pos j).ne')
    rwa [discreteKLDiv_eq_sum] at hkl)

end BlockPreservationAndDecomp

end Papers.arxiv_2508_19894
