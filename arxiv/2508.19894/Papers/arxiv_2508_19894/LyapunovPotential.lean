module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatsuaki Tsuruyama, "Kullback-Leibler
   Potential for Non-Ergodic Replication Dynamics:An Information-Theoretic Second Law",
   arXiv:2508.19894 (v2), https://arxiv.org/abs/2508.19894. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Irreducible
public import Papers.arxiv_2508_19894.BlockMarkov
public import TauCeti.Probability.MarkovChain.Period

import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.Probability.MarkovChain.PositiveRecurrence
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.ClosedClass.Invariance
import TauCeti.Probability.MarkovChain.Equilibrium

/-!
# Lyapunov Property of the KLD Potential and Primitive Convergence

Formalizes Section 1.3 (`\label{thm:V-Lyapunov}`, `arXiv:2508.19894v2`) under standard Lean axioms,
building on `Papers.«arxiv-2508.19894».BlockMarkov`.

## Main declarations

* `Papers.«arxiv-2508.19894».klDiv_blockKernel_comp_le`,
  `Papers.«arxiv-2508.19894».klDiv_comp_le_of_mem_reachableSteadySet`,
  `Papers.«arxiv-2508.19894».kldPotential_comp_le`,
  `Papers.«arxiv-2508.19894».kldPotential_trajectory_succ_le`,
  `Papers.«arxiv-2508.19894».kldPotential_trajectory_antitone`,
  `Papers.«arxiv-2508.19894».toReal_kldPotential_trajectory_succ_le`,
  `Papers.«arxiv-2508.19894».toReal_kldPotential_trajectory_antitone`:
  first part of Theorem 1 (`\label{thm:V-Lyapunov}`, `\label{eq:V-monotone}`), Lyapunov
  monotonicity of $V$ along block-invariant trajectories.
* `Papers.«arxiv-2508.19894».isIrreducible_toKernel_of_matrix`,
  `Papers.«arxiv-2508.19894».isPrimitive_iff_isIrreducible_and_isAperiodic_toKernel`,
  `Papers.«arxiv-2508.19894».uniqueBlockInvariant`,
  `Papers.«arxiv-2508.19894».reachableSteadySet_eq_singleton`,
  `Papers.«arxiv-2508.19894».kldPotential_eq_sum_of_primitive`,
  `Papers.«arxiv-2508.19894».tendsto_kldPotential_trajectory_zero`,
  `Papers.«arxiv-2508.19894».tendsto_toReal_kldPotential_trajectory_zero`:
  second part of Theorem 1 (`\label{thm:V-Lyapunov}`, `\label{eq:V-vanish}`), unique block
  invariants and convergence $V(p_n) \to 0$ when each block kernel $T_j$ is primitive
  (irreducible and aperiodic).

## Source correspondence

* `iopjournal-template.tex`, Section 1.3 (`\label{thm:V-Lyapunov}`,
  `\label{eq:V-monotone}`, `\label{eq:V-vanish}`, `\label{eq:KL-after-step}`,
  `\label{eq:KL-contract}`, `\label{eq:one-step-KL}`).
-/

@[expose] public section

namespace Papers.arxiv_2508_19894

open Filter MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal NNReal BigOperators Topology

section LyapunovMonotonicity

variable {X J : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Blockwise data-processing inequality: for $\pi_j \in \mathcal{I}_j$,
$D_{\mathrm{KL}}(T_j r \| \pi_j) \le D_{\mathrm{KL}}(r \| \pi_j)$. -/
theorem klDiv_blockKernel_comp_le [Countable X] (block : X → J) {T : Kernel X X}
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) (j : J)
    (r πj : Measure (BlockState block j)) [IsFiniteMeasure r]
    (hπj : πj ∈ blockInvariantSet block T j) :
    klDiv (blockKernel block T j ∘ₘ r) πj ≤ klDiv r πj := by
  have := isMarkovKernel_blockKernel block T hT j
  have : IsProbabilityMeasure πj := hπj.1
  calc klDiv (blockKernel block T j ∘ₘ r) πj
      = klDiv (blockKernel block T j ∘ₘ r) (blockKernel block T j ∘ₘ πj) := by
        rw [hπj.2.def]
    _ ≤ klDiv r πj := klDiv_comp_right_le r πj (blockKernel block T j)

/-- One-step KL contraction against any steady state $\pi \in \Pi(p_0)$ when $p$ shares the
initial block masses of $p_0$: $D_{\mathrm{KL}}(Tp \| \pi) \le D_{\mathrm{KL}}(p \| \pi)$. -/
theorem klDiv_comp_le_of_mem_reachableSteadySet [Finite X] [Fintype J] (block : X → J)
    {T : Kernel X X} [IsMarkovKernel T] (hT : IsBlockInvariant block T)
    {p₀ p π : Measure X} [IsProbabilityMeasure p₀] [IsProbabilityMeasure p]
    (hw : ∀ j, blockMass block p j = blockMass block p₀ j)
    (hπ : π ∈ reachableSteadySet block T p₀) :
    klDiv (T ∘ₘ p) π ≤ klDiv p π := by
  have : Countable X := Finite.to_countable
  obtain ⟨πj, hmem, rfl⟩ := hπ
  have : ∀ j, IsProbabilityMeasure (πj j) := fun j ↦ (hmem j).1
  have hw_comp : ∀ j, blockMass block (T ∘ₘ p) j = blockMass block p₀ j := fun j ↦
    (blockMass_comp_eq block hT p j).trans (hw j)
  rw [klDiv_eq_sum_of_mem_reachableSteadySet block hw_comp πj,
    klDiv_eq_sum_of_mem_reachableSteadySet block hw πj]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj0 : blockMass block p₀ j = 0
  · rw [hj0, zero_mul, zero_mul]
  · have hj : blockMass block p j ≠ 0 := by rwa [hw j]
    have := isProbabilityMeasure_condBlockMeasure block p hj
    rw [condBlockMeasure_comp_eq block hT p hj]
    exact mul_le_mul' le_rfl (klDiv_blockKernel_comp_le block hT j _ _ (hmem j))

/-- One-step potential monotonicity: $V(Tp) \le V(p)$ whenever $w_j(p) = w_j(p_0)$ for all
$j$. -/
theorem kldPotential_comp_le [Finite X] [Fintype J] (block : X → J) {T : Kernel X X}
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) {p₀ p : Measure X}
    [IsProbabilityMeasure p₀] [IsProbabilityMeasure p]
    (hw : ∀ j, blockMass block p j = blockMass block p₀ j) :
    kldPotential block T p₀ (T ∘ₘ p) ≤ kldPotential block T p₀ p := by
  have : Countable X := Finite.to_countable
  refine le_iInf₂ fun π hπ ↦ ?_
  exact (kldPotential_le block T p₀ (T ∘ₘ p) hπ).trans
    (klDiv_comp_le_of_mem_reachableSteadySet block hT hw hπ)

/-- Per-step Lyapunov monotonicity along a block-invariant trajectory:
$V(p_{n+1}) \le V(p_n)$. -/
theorem kldPotential_trajectory_succ_le [Finite X] [Fintype J] (block : X → J) {T : Kernel X X}
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X)
    [IsProbabilityMeasure p₀] (n : ℕ) :
    kldPotential block T p₀ (trajectory T p₀ (n + 1)) ≤
      kldPotential block T p₀ (trajectory T p₀ n) := by
  have : Countable X := Finite.to_countable
  rw [trajectory_succ]
  exact kldPotential_comp_le block hT (blockMass_trajectory_eq block hT p₀ n)

/-- Lyapunov monotonicity of the KLD potential along a block-invariant Markov trajectory:
$n \mapsto V(p_n)$ is antitone on $\mathbb{N}$. -/
theorem kldPotential_trajectory_antitone [Finite X] [Fintype J] (block : X → J) {T : Kernel X X}
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X)
    [IsProbabilityMeasure p₀] :
    Antitone (fun n : ℕ ↦ kldPotential block T p₀ (trajectory T p₀ n)) :=
  antitone_nat_of_succ_le (kldPotential_trajectory_succ_le block hT p₀)

/-- Real-valued one-step Lyapunov inequality $V(p_{n+1}).\mathrm{toReal} \le V(p_n).\mathrm{toReal}$
when $V(p_n) < \infty$. -/
theorem toReal_kldPotential_trajectory_succ_le [Finite X] [Fintype J] (block : X → J)
    {T : Kernel X X} [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X)
    [IsProbabilityMeasure p₀] {n : ℕ}
    (hfin : kldPotential block T p₀ (trajectory T p₀ n) ≠ ⊤) :
    (kldPotential block T p₀ (trajectory T p₀ (n + 1))).toReal ≤
      (kldPotential block T p₀ (trajectory T p₀ n)).toReal :=
  ENNReal.toReal_mono hfin (kldPotential_trajectory_succ_le block hT p₀ n)

/-- Real-valued Lyapunov antitonicity along a trajectory when $V(p_0) < \infty$. -/
theorem toReal_kldPotential_trajectory_antitone [Finite X] [Fintype J] (block : X → J)
    {T : Kernel X X} [IsMarkovKernel T] (hT : IsBlockInvariant block T) (p₀ : Measure X)
    [IsProbabilityMeasure p₀] (hfin : kldPotential block T p₀ p₀ ≠ ⊤) :
    Antitone (fun n : ℕ ↦ (kldPotential block T p₀ (trajectory T p₀ n)).toReal) := by
  intro m n hmn
  have hle : kldPotential block T p₀ (trajectory T p₀ m) ≤ kldPotential block T p₀ p₀ := by
    simpa [trajectory_zero] using kldPotential_trajectory_antitone block hT p₀ (Nat.zero_le m)
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top hfin hle)
    (kldPotential_trajectory_antitone block hT p₀ hmn)

end LyapunovMonotonicity

section PrimitiveConvergence

private lemma map_toReal_pow {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ≥0) (n : ℕ) :
    (A.map NNReal.toReal) ^ n = (A ^ n).map NNReal.toReal := by
  induction n with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext i j
    simp [Matrix.mul_apply]

private lemma isAperiodic_map_toReal_iff {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ≥0) :
    (A.map NNReal.toReal).IsAperiodic ↔ A.IsAperiodic := by
  simp only [Matrix.isAperiodic_iff, map_toReal_pow, Matrix.map_apply, NNReal.coe_pos]

/-- Matrix irreducibility implies kernel irreducibility with respect to `Measure.count` for
`Matrix.rowStochastic.toKernel`. -/
theorem isIrreducible_toKernel_of_matrix {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (M : Matrix.rowStochastic ℝ≥0 S)
    (hIrr : (M.val.map NNReal.toReal).IsIrreducible) :
    (Matrix.rowStochastic.toKernel M).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  have hnonneg : ∀ i j : S, 0 ≤ (M.val.map NNReal.toReal) i j := fun i j ↦ by simp
  obtain ⟨n, _, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hnonneg).mp hIrr x y
  rw [Kernel.reaches_def]
  refine ⟨n, ?_⟩
  rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
    SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos]
  simpa [map_toReal_pow] using hn

/-- Matrix primitivity of `M.val.map NNReal.toReal` is equivalent to kernel irreducibility and
aperiodicity of `Matrix.rowStochastic.toKernel M`. -/
theorem isPrimitive_iff_isIrreducible_and_isAperiodic_toKernel {S : Type*} [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : Matrix.rowStochastic ℝ≥0 S) :
    (M.val.map NNReal.toReal).IsPrimitive ↔
      (Matrix.rowStochastic.toKernel M).IsIrreducible Measure.count ∧
      (Matrix.rowStochastic.toKernel M).IsAperiodic := by
  rw [Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic, isAperiodic_map_toReal_iff,
    ← Matrix.isAperiodic_iff_isAperiodic_toKernel]
  constructor
  · rintro ⟨hIrr, hAp⟩
    exact ⟨isIrreducible_toKernel_of_matrix M hIrr, hAp⟩
  · rintro ⟨hIrr, hAp⟩
    have hκ : (Matrix.rowStochastic.toKernel M).IsIrreducible Measure.count := hIrr
    rw [Kernel.isIrreducible_count_iff_forall_reaches] at hκ
    have hstoch : IsStochasticMatrix (M.val.map NNReal.toReal) :=
      ⟨fun i j ↦ by simp, fun i ↦ by
        simp [← NNReal.coe_sum, Matrix.sum_row_of_mem_rowStochastic M.2]⟩
    refine ⟨(Matrix.isIrreducible_iff_exists_pow_pos hstoch.nonneg).mpr fun x y ↦ ?_, hAp⟩
    obtain ⟨n, hn⟩ := (Kernel.reaches_def x y).mp (hκ x y)
    rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
      SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos] at hn
    have hn' : 0 < ((M.val.map NNReal.toReal) ^ n) x y := by simpa [map_toReal_pow] using hn
    by_cases hn0 : n = 0
    · subst hn0
      have hxy : x = y := by by_contra hne; simp [hne] at hn'
      subst hxy
      obtain ⟨z, hz⟩ : ∃ z, 0 < (M.val.map NNReal.toReal) x z := by
        by_contra! hle
        have hsum0 : ∑ z : S, (M.val.map NNReal.toReal) x z = 0 :=
          Finset.sum_eq_zero fun z _ ↦ le_antisymm (hle z) (hstoch.nonneg x z)
        linarith [hstoch.row_sum x]
      obtain ⟨m, hm⟩ := (Kernel.reaches_def z x).mp (hκ z x)
      rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
        SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos] at hm
      have hm' : 0 < ((M.val.map NNReal.toReal) ^ m) z x := by simpa [map_toReal_pow] using hm
      refine ⟨m + 1, Nat.succ_pos m, ?_⟩
      rw [pow_succ', Matrix.mul_apply]
      refine lt_of_lt_of_le (mul_pos hz hm') ?_
      exact Finset.single_le_sum
        (f := fun w ↦ (M.val.map NNReal.toReal) x w * ((M.val.map NNReal.toReal) ^ m) w x)
        (fun w _ ↦ mul_nonneg (hstoch.nonneg x w)
          (by rw [map_toReal_pow]; exact NNReal.coe_nonneg _)) (Finset.mem_univ z)
    · exact ⟨n, Nat.pos_of_ne_zero hn0, hn'⟩

private lemma klDiv_tendsto_zero_of_tendsto_tvDist {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : ℕ → Measure S) [∀ n, IsProbabilityMeasure (μ n)]
    (π : Measure S) [IsProbabilityMeasure π] (hπ : ∀ x : S, 0 < π {x})
    (htv : Tendsto (fun n : ℕ ↦ tvDist (μ n) π) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ klDiv (μ n) π) atTop (𝓝 0) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  have hformula : ∀ n : ℕ, klDiv (μ n) π =
      ∑ x : S, ENNReal.ofReal (klFun (((μ n) {x} / π {x}).toReal)) * π {x} := fun n ↦
    TauCeti.klDiv_eq_sum_klFun_singleton (fun x ↦ (hπ x).ne')
  simp_rw [hformula]
  have hzero : (0 : ℝ≥0∞) = ∑ x : S, ENNReal.ofReal (klFun 1) * π {x} := by
    simp [klFun_one]
  rw [hzero]
  refine tendsto_finsetSum Finset.univ fun x _ ↦ ?_
  have hreal_x : Tendsto (fun n : ℕ ↦ (μ n).real {x}) atTop (𝓝 (π.real {x})) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) htv)
    rw [Real.norm_eq_abs]
    exact abs_measureReal_sub_le_tvDist (measurableSet_singleton x)
  have hπ_pos : 0 < π.real {x} := ENNReal.toReal_pos (hπ x).ne' (measure_ne_top π _)
  have hratio : Tendsto (fun n : ℕ ↦ ((μ n) {x} / π {x}).toReal) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (μ n).real {x} / π.real {x}) atTop
        (𝓝 (π.real {x} / π.real {x})) := hreal_x.div_const (π.real {x})
    rw [div_self hπ_pos.ne'] at hdiv
    refine hdiv.congr fun n ↦ ?_
    rw [ENNReal.toReal_div]; rfl
  have hkl : Tendsto (fun n : ℕ ↦ klFun (((μ n) {x} / π {x}).toReal)) atTop (𝓝 (klFun 1)) :=
    (continuous_klFun.continuousAt.tendsto).comp hratio
  have hof : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (klFun (((μ n) {x} / π {x}).toReal)))
      atTop (𝓝 (ENNReal.ofReal (klFun 1))) := ENNReal.tendsto_ofReal hkl
  exact ENNReal.Tendsto.mul_const hof (Or.inr (measure_ne_top π _))

variable {X J : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- When block $j$ is nonempty and $T_j$ is irreducible (`IsIrreducible Measure.count`),
$\mathcal{I}_j$ has a unique element `uniqueBlockInvariant`. -/
noncomputable def uniqueBlockInvariant [Finite X] (block : X → J) (T : Kernel X X)
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) (j : J) [Nonempty (BlockState block j)]
    [hIrr : (blockKernel block T j).IsIrreducible Measure.count] :
    Measure (BlockState block j) :=
  let _ := isMarkovKernel_blockKernel block T hT j
  (blockKernel block T j).existsUnique_invariant_probabilityMeasure.choose

/-- `uniqueBlockInvariant` belongs to $\mathcal{I}_j$. -/
theorem uniqueBlockInvariant_mem [Finite X] (block : X → J) (T : Kernel X X) [IsMarkovKernel T]
    (hT : IsBlockInvariant block T) (j : J) [Nonempty (BlockState block j)]
    [hIrr : (blockKernel block T j).IsIrreducible Measure.count] :
    uniqueBlockInvariant block T hT j ∈ blockInvariantSet block T j := by
  have := isMarkovKernel_blockKernel block T hT j
  exact (blockKernel block T j).existsUnique_invariant_probabilityMeasure.choose_spec.1

/-- `uniqueBlockInvariant` is the unique member of $\mathcal{I}_j$. -/
theorem eq_uniqueBlockInvariant [Finite X] (block : X → J) (T : Kernel X X) [IsMarkovKernel T]
    (hT : IsBlockInvariant block T) (j : J) [Nonempty (BlockState block j)]
    [hIrr : (blockKernel block T j).IsIrreducible Measure.count]
    {π : Measure (BlockState block j)} (hπ : π ∈ blockInvariantSet block T j) :
    π = uniqueBlockInvariant block T hT j := by
  have := isMarkovKernel_blockKernel block T hT j
  exact (blockKernel block T j).existsUnique_invariant_probabilityMeasure.choose_spec.2 π hπ

/-- `uniqueBlockInvariant` assigns strictly positive probability to every state in block $j$. -/
theorem uniqueBlockInvariant_apply_singleton_pos [Finite X] (block : X → J) (T : Kernel X X)
    [IsMarkovKernel T] (hT : IsBlockInvariant block T) (j : J) [Nonempty (BlockState block j)]
    [hIrr : (blockKernel block T j).IsIrreducible Measure.count] (x : BlockState block j) :
    0 < uniqueBlockInvariant block T hT j {x} := by
  have := isMarkovKernel_blockKernel block T hT j
  have hmem := uniqueBlockInvariant_mem block T hT j
  have := hmem.1
  exact hmem.2.apply_singleton_pos_of_isIrreducible x

/-- When all blocks are nonempty and irreducible, the reachable steady set $\Pi(p_0)$ is the
singleton $\{\sum_j w_j(p_0)\,\pi_j^\ast\}$. -/
theorem reachableSteadySet_eq_singleton [Finite X] [Fintype J] (block : X → J)
    (hsurj : Function.Surjective block) {T : Kernel X X} [IsMarkovKernel T]
    (hT : IsBlockInvariant block T)
    (hIrr : ∀ j : J, (blockKernel block T j).IsIrreducible Measure.count) (p₀ : Measure X) :
    reachableSteadySet block T p₀ =
      {∑ j : J, blockMass block p₀ j •
        (@uniqueBlockInvariant X J _ _ _ block T _ hT j
          ⟨⟨(hsurj j).choose, (hsurj j).choose_spec⟩⟩ (hIrr j)).map Subtype.val} := by
  have : Countable X := Finite.to_countable
  ext π
  simp only [mem_reachableSteadySet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨πj, hmem, rfl⟩
    congr 1
    refine funext fun j ↦ ?_
    have : Nonempty (BlockState block j) := ⟨⟨(hsurj j).choose, (hsurj j).choose_spec⟩⟩
    have := hIrr j
    rw [eq_uniqueBlockInvariant block T hT j (hmem j)]
  · rintro rfl
    refine ⟨fun j ↦ @uniqueBlockInvariant X J _ _ _ block T _ hT j
      ⟨⟨(hsurj j).choose, (hsurj j).choose_spec⟩⟩ (hIrr j), fun j ↦ ?_, rfl⟩
    have : Nonempty (BlockState block j) := ⟨⟨(hsurj j).choose, (hsurj j).choose_spec⟩⟩
    have := hIrr j
    exact uniqueBlockInvariant_mem block T hT j

/-- Explicit KLD potential formula when every block kernel $T_j$ is irreducible:
$V(p) = \sum_j w_j(p_0)\, D_{\mathrm{KL}}(p^{(j)} \| \pi_j^\ast)$ whenever $w_j(p) = w_j(p_0)$. -/
theorem kldPotential_eq_sum_of_primitive [Finite X] [Fintype J] (block : X → J)
    (hsurj : Function.Surjective block) {T : Kernel X X} [IsMarkovKernel T]
    (hT : IsBlockInvariant block T)
    (hIrr : ∀ j : J, (blockKernel block T j).IsIrreducible Measure.count)
    {p₀ p : Measure X} [IsProbabilityMeasure p₀] [IsProbabilityMeasure p]
    (hw : ∀ j, blockMass block p j = blockMass block p₀ j) :
    kldPotential block T p₀ p =
      ∑ j : J, blockMass block p₀ j *
        klDiv (condBlockMeasure block p j)
          (@uniqueBlockInvariant X J _ _ _ block T _ hT j
            ⟨⟨(hsurj j).choose, (hsurj j).choose_spec⟩⟩ (hIrr j)) := by
  have : Countable X := Finite.to_countable
  have hsing := reachableSteadySet_eq_singleton block hsurj hT hIrr p₀
  rw [kldPotential_def, hsing, _root_.iInf_singleton]
  let πj : ∀ j : J, Measure (BlockState block j) := fun j ↦
    @uniqueBlockInvariant X J _ _ _ block T _ hT j
      ⟨⟨(hsurj j).choose, (hsurj j).choose_spec⟩⟩ (hIrr j)
  have : ∀ j : J, IsProbabilityMeasure (πj j) := fun j ↦ by
    have : Nonempty (BlockState block j) := ⟨⟨(hsurj j).choose, (hsurj j).choose_spec⟩⟩
    have := hIrr j
    exact (uniqueBlockInvariant_mem block T hT j).1
  exact klDiv_eq_sum_of_mem_reachableSteadySet block hw πj

/-- Convergence $V(p_n) \to 0$ as $n \to \infty$ in `ℝ≥0∞` when every block kernel $T_j$ is
primitive (irreducible and aperiodic) on nonempty blocks. -/
theorem tendsto_kldPotential_trajectory_zero [Finite X] [Fintype J] (block : X → J)
    (hsurj : Function.Surjective block) {T : Kernel X X} [IsMarkovKernel T]
    (hT : IsBlockInvariant block T)
    (hIrr : ∀ j : J, (blockKernel block T j).IsIrreducible Measure.count)
    (hAp : ∀ j : J, (blockKernel block T j).IsAperiodic)
    (p₀ : Measure X) [IsProbabilityMeasure p₀] :
    Tendsto (fun n : ℕ ↦ kldPotential block T p₀ (trajectory T p₀ n)) atTop (𝓝 0) := by
  have : Countable X := Finite.to_countable
  have hform : ∀ n : ℕ, kldPotential block T p₀ (trajectory T p₀ n) =
      ∑ j : J, blockMass block p₀ j *
        klDiv (condBlockMeasure block (trajectory T p₀ n) j)
          (@uniqueBlockInvariant X J _ _ _ block T _ hT j
            ⟨⟨(hsurj j).choose, (hsurj j).choose_spec⟩⟩ (hIrr j)) := fun n ↦
    kldPotential_eq_sum_of_primitive block hsurj hT hIrr
      (blockMass_trajectory_eq block hT p₀ n)
  simp_rw [hform]
  have hzero : (0 : ℝ≥0∞) = ∑ _j : J, (0 : ℝ≥0∞) := by simp
  rw [hzero]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  by_cases hj0 : blockMass block p₀ j = 0
  · simp only [hj0, zero_mul]
    exact tendsto_const_nhds
  · have : Nonempty (BlockState block j) := ⟨⟨(hsurj j).choose, (hsurj j).choose_spec⟩⟩
    have := isMarkovKernel_blockKernel block T hT j
    have := hIrr j
    let πj := uniqueBlockInvariant block T hT j
    have hmem := uniqueBlockInvariant_mem block T hT j
    have : IsProbabilityMeasure πj := hmem.1
    have : IsProbabilityMeasure (condBlockMeasure block p₀ j) :=
      isProbabilityMeasure_condBlockMeasure block p₀ hj0
    have : ∀ n : ℕ, IsProbabilityMeasure (condBlockMeasure block (trajectory T p₀ n) j) :=
      fun n ↦ by
        have hjn : blockMass block (trajectory T p₀ n) j ≠ 0 := by
          rwa [blockMass_trajectory_eq block hT]
        exact isProbabilityMeasure_condBlockMeasure block (trajectory T p₀ n) hjn
    have htv : Tendsto (fun n : ℕ ↦
        tvDist (condBlockMeasure block (trajectory T p₀ n) j) πj) atTop (𝓝 0) := by
      have hconv := hmem.2.tendsto_tvDist_pow_comp (hAp j) (condBlockMeasure block p₀ j)
      refine hconv.congr fun n ↦ ?_
      rw [condBlockMeasure_trajectory_eq block hT p₀ hj0 n]
    have hkl : Tendsto (fun n : ℕ ↦
        klDiv (condBlockMeasure block (trajectory T p₀ n) j) πj) atTop (𝓝 0) :=
      klDiv_tendsto_zero_of_tendsto_tvDist _ πj
        (uniqueBlockInvariant_apply_singleton_pos block T hT j) htv
    simpa [mul_zero] using (ENNReal.Tendsto.const_mul hkl (Or.inr (blockMass_ne_top block p₀ j)))

/-- Real-valued convergence $V(p_n).\mathrm{toReal} \to 0$ when each block kernel $T_j$ is
primitive. -/
theorem tendsto_toReal_kldPotential_trajectory_zero [Finite X] [Fintype J] (block : X → J)
    (hsurj : Function.Surjective block) {T : Kernel X X} [IsMarkovKernel T]
    (hT : IsBlockInvariant block T)
    (hIrr : ∀ j : J, (blockKernel block T j).IsIrreducible Measure.count)
    (hAp : ∀ j : J, (blockKernel block T j).IsAperiodic)
    (p₀ : Measure X) [IsProbabilityMeasure p₀] :
    Tendsto (fun n : ℕ ↦ (kldPotential block T p₀ (trajectory T p₀ n)).toReal) atTop (𝓝 0) := by
  have h := tendsto_kldPotential_trajectory_zero block hsurj hT hIrr hAp p₀
  have hcont : ContinuousAt ENNReal.toReal (0 : ℝ≥0∞) :=
    ENNReal.continuousAt_toReal ENNReal.zero_ne_top
  exact (hcont.tendsto.comp h).trans (by simp)

end PrimitiveConvergence

end Papers.arxiv_2508_19894
