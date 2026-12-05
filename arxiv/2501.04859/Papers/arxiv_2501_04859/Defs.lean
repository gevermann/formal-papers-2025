module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import CslibFrontier.GameTheory.LoadBalancing.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Core Definitions and Encodings for Makespan Minimization on Uniform Machines

This module defines the four combinatorial optimization problems and machine encodings studied in
Lars Rohwedder, *ETH-Tight FPT Algorithm for Makespan Minimization on Uniform Machines*
(`arXiv:2501.04859`):

## Main definitions

* `Papers.arxiv_2501_04859.UniformMachineInstance`: Makespan Minimization on Uniform Machines
  (`main.tex:103-110`), bridged to `Cslib.GameTheory.LoadBalancingGame`.
* `Papers.arxiv_2501_04859.MultiwayPartitionInstance`: Multiway Partitioning
  (`main.tex:168-179`), together with `smallMachines`, `bigMachines`, and `IsModIPSolution`
  (`main.tex:259-269`).
* `Papers.arxiv_2501_04859.MultiChoiceILP`: Multi-Choice Integer Programming in both equality
  (`main.tex:184-188`) and inequality (`main.tex:484-497`) forms.
* `Papers.arxiv_2501_04859.HighMultInstance`: High-Multiplicity Makespan Minimization on
  Uniform Machines (`main.tex:612-621`).
* Raw list-based representations and canonical multi-tape Turing machine encodings
  (`encRawUniform`, `encRawHighMult`, `encRawMultiway`, `encRawModIP`, `encRawMCILP`).

## Main results

* `Papers.arxiv_2501_04859.UniformMachineInstance.makespan_le_div_iff`: exact equivalence
  between real-valued uniform makespan `≤ num / den` and integer capacities `⌊s_i * num / den⌋`.
* `Papers.arxiv_2501_04859.MultiwayPartitionInstance.isModIPSolution_iff_binaryMatrix`:
  1-to-1 equivalence between functional assignments `σ : Fin n → Fin m` and the `{0, 1}` matrix
  formulation `(1)–(4)` of `mod-IP(a)`.
-/

public section

namespace Papers.arxiv_2501_04859

open Turing.MultiTapeTM

/-! ### 1. Makespan Minimization on Uniform Machines -/

/-- An instance of **Makespan Minimization on Uniform Machines** (`main.tex:103-110`):
`n` jobs with positive integer processing times `p : Fin n → ℕ` and `m ≤ n` machines (`m ≥ 1`)
with positive integer speeds `s : Fin m → ℕ`. -/
@[ext]
structure UniformMachineInstance where
  /-- Number of jobs. -/
  n : ℕ
  /-- Number of machines. -/
  m : ℕ
  /-- Processing time `p_j ∈ ℕ_{≥ 1}` of job `j`. -/
  p : Fin n → ℕ
  /-- Speed `s_i ∈ ℕ_{≥ 1}` of machine `i`. -/
  s : Fin m → ℕ
  /-- There is at least one machine. -/
  hm : 0 < m
  /-- The number of machines does not exceed the number of jobs (`m ≤ n`). -/
  hmn : m ≤ n
  /-- Every job has positive processing time. -/
  hp : ∀ j, 0 < p j
  /-- Every machine has positive speed. -/
  hs : ∀ i, 0 < s i

namespace UniformMachineInstance

variable (I : UniformMachineInstance)

/-- Nonemptiness of the machine index type `Fin I.m`. -/
theorem nonempty_machines : Nonempty (Fin I.m) :=
  ⟨⟨0, I.hm⟩⟩

/-- Nonemptiness of the job index type `Fin I.n`. -/
theorem nonempty_jobs : Nonempty (Fin I.n) :=
  ⟨⟨0, Nat.lt_of_lt_of_le I.hm I.hmn⟩⟩

/-- View a uniform-machine scheduling instance as a `Cslib.GameTheory.LoadBalancingGame`. -/
@[expose]
noncomputable def toLoadBalancingGame :
    Cslib.GameTheory.LoadBalancingGame (Fin I.n) (Fin I.m) where
  weight j := (I.p j : ℝ)
  speed i := (I.s i : ℝ)
  weight_nonneg j := Nat.cast_nonneg (I.p j)
  speed_pos i := Nat.cast_pos.mpr (I.hs i)

/-- The integer processing-time load of machine `i` under assignment `σ`. -/
def intLoad (σ : Fin I.n → Fin I.m) (i : Fin I.m) : ℕ :=
  ∑ j : Fin I.n with σ j = i, I.p j

/-- Total processing time `∑ j, p_j` of all jobs. -/
def totalProcTime : ℕ :=
  ∑ j : Fin I.n, I.p j

/-- Maximum processing time `p_max = max_j p_j`. -/
def pMax : ℕ :=
  Finset.univ.sup I.p

/-- The finite set of distinct processing times `{p_1, …, p_n}`. -/
def distinctSizes : Finset ℕ :=
  Finset.univ.image I.p

/-- The number `d = |{p_1, …, p_n}|` of distinct processing times. -/
def numDistinct : ℕ :=
  I.distinctSizes.card

/-- The real-valued **makespan** `max_i (∑_{σ(j) = i} p_j / s_i)` of assignment `σ`, defined
directly via `Cslib.GameTheory.LoadBalancingGame.makespan`. -/
noncomputable def makespan (σ : Fin I.n → Fin I.m) : ℝ :=
  let _ : Nonempty (Fin I.m) := I.nonempty_machines
  I.toLoadBalancingGame.makespan σ

/-- The **optimal makespan** over all job-to-machine assignments `Fin I.n → Fin I.m`, defined
directly via `Cslib.GameTheory.LoadBalancingGame.optMakespan`. -/
noncomputable def optMakespan : ℝ :=
  let _ : Nonempty (Fin I.m) := I.nonempty_machines
  I.toLoadBalancingGame.optMakespan

/-- An assignment `σ` is **optimal** if its makespan achieves `I.optMakespan`. -/
def IsOptimalSchedule (σ : Fin I.n → Fin I.m) : Prop :=
  I.makespan σ = I.optMakespan

theorem le_pMax (j : Fin I.n) : I.p j ≤ I.pMax :=
  Finset.le_sup (f := I.p) (Finset.mem_univ j)

/-- Unfolding identity for `UniformMachineInstance.pMax`. -/
theorem pMax_eq : I.pMax = Finset.univ.sup I.p := by
  rfl

theorem intLoad_eq (σ : Fin I.n → Fin I.m) (i : Fin I.m) :
    I.intLoad σ i = ∑ j : Fin I.n with σ j = i, I.p j := by
  rfl

theorem totalProcTime_eq : I.totalProcTime = ∑ j : Fin I.n, I.p j := by
  rfl

theorem mem_distinctSizes {a : ℕ} : a ∈ I.distinctSizes ↔ ∃ j : Fin I.n, I.p j = a := by
  simp [distinctSizes]

theorem card_distinctSizes : I.distinctSizes.card = I.numDistinct := by
  rfl

theorem pMax_pos : 0 < I.pMax := by
  obtain ⟨j⟩ := I.nonempty_jobs
  exact Nat.lt_of_lt_of_le (I.hp j) (I.le_pMax j)

theorem numDistinct_pos : 0 < I.numDistinct := by
  obtain ⟨j⟩ := I.nonempty_jobs
  exact Finset.card_pos.mpr ⟨I.p j, Finset.mem_image_of_mem I.p (Finset.mem_univ j)⟩

theorem numDistinct_le_pMax : I.numDistinct ≤ I.pMax := by
  have hsub : I.distinctSizes ⊆ Finset.Icc 1 I.pMax := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨I.hp j, I.le_pMax j⟩
  calc I.numDistinct = I.distinctSizes.card := rfl
    _ ≤ (Finset.Icc 1 I.pMax).card := Finset.card_le_card hsub
    _ = I.pMax := by simp

theorem sum_intLoad (σ : Fin I.n → Fin I.m) :
    ∑ i : Fin I.m, I.intLoad σ i = I.totalProcTime := by
  unfold intLoad totalProcTime
  exact Finset.sum_fiberwise Finset.univ σ I.p

theorem intLoad_le_totalProcTime (σ : Fin I.n → Fin I.m) (i : Fin I.m) :
    I.intLoad σ i ≤ I.totalProcTime := by
  rw [← I.sum_intLoad σ]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem load_eq_intLoad_div (σ : Fin I.n → Fin I.m) (i : Fin I.m) :
    I.toLoadBalancingGame.load σ i = (I.intLoad σ i : ℝ) / (I.s i : ℝ) := by
  rw [Cslib.GameTheory.LoadBalancingGame.load_eq_sum_div]
  simp only [toLoadBalancingGame, intLoad, Nat.cast_sum]

theorem makespan_le_iff (σ : Fin I.n → Fin I.m) {U : ℝ} :
    I.makespan σ ≤ U ↔ ∀ i : Fin I.m, (I.intLoad σ i : ℝ) / (I.s i : ℝ) ≤ U := by
  have : Nonempty (Fin I.m) := I.nonempty_machines
  unfold makespan
  rw [I.toLoadBalancingGame.makespan_le_iff σ]
  simp only [I.load_eq_intLoad_div]

theorem makespan_le_div_iff (σ : Fin I.n → Fin I.m) {num den : ℕ} (hden : 0 < den) :
    I.makespan σ ≤ (num : ℝ) / (den : ℝ) ↔
      ∀ i : Fin I.m, I.intLoad σ i ≤ (I.s i * num) / den := by
  rw [I.makespan_le_iff σ]
  refine forall_congr' fun i => ?_
  have hs : (0 : ℝ) < (I.s i : ℝ) := Nat.cast_pos.mpr (I.hs i)
  have hd : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  rw [div_le_div_iff₀ hs hd]
  have hcast :
      (I.intLoad σ i : ℝ) * (den : ℝ) ≤ (num : ℝ) * (I.s i : ℝ) ↔
        I.intLoad σ i * den ≤ I.s i * num := by
    have h1 : (I.intLoad σ i : ℝ) * (den : ℝ) = ((I.intLoad σ i * den : ℕ) : ℝ) := by
      simp [Nat.cast_mul]
    have h2 : (num : ℝ) * (I.s i : ℝ) = ((I.s i * num : ℕ) : ℝ) := by
      simp [Nat.cast_mul, mul_comm]
    rw [h1, h2, Nat.cast_le]
  rw [hcast, Nat.le_div_iff_mul_le hden]

theorem optMakespan_le (σ : Fin I.n → Fin I.m) : I.optMakespan ≤ I.makespan σ := by
  have : Nonempty (Fin I.m) := I.nonempty_machines
  exact I.toLoadBalancingGame.optMakespan_le σ

theorem exists_isOptimalSchedule : ∃ σ : Fin I.n → Fin I.m, I.IsOptimalSchedule σ := by
  have : Nonempty (Fin I.m) := I.nonempty_machines
  exact I.toLoadBalancingGame.exists_makespan_eq_optMakespan

theorem isOptimalSchedule_iff (σ : Fin I.n → Fin I.m) :
    I.IsOptimalSchedule σ ↔ ∀ τ : Fin I.n → Fin I.m, I.makespan σ ≤ I.makespan τ := by
  constructor
  · intro h τ
    rw [h]
    exact I.optMakespan_le τ
  · intro h
    refine le_antisymm ?_ (I.optMakespan_le σ)
    obtain ⟨τ, hτ⟩ := I.exists_isOptimalSchedule
    rw [← hτ]
    exact h τ

theorem exists_optMakespan_eq_div :
    ∃ (i : Fin I.m) (L : ℕ), L ≤ I.totalProcTime ∧ I.optMakespan = (L : ℝ) / (I.s i : ℝ) := by
  have : Nonempty (Fin I.m) := I.nonempty_machines
  obtain ⟨σ, hσ⟩ := I.exists_isOptimalSchedule
  obtain ⟨i, hi⟩ := I.toLoadBalancingGame.exists_load_eq_makespan σ
  refine ⟨i, I.intLoad σ i, I.intLoad_le_totalProcTime σ i, ?_⟩
  rw [← hσ]
  unfold makespan
  rw [← hi, I.load_eq_intLoad_div]

end UniformMachineInstance

/-! ### 2. Multiway Partitioning and Modulo Integer Programming (`mod-IP(a)`) -/

/-- An instance of **Multiway Partitioning** (`main.tex:168-179`):
`n` jobs with positive integer processing times `p : Fin n → ℕ` and `m ≤ n` machines (`m ≥ 1`)
with nonnegative integer target loads `T : Fin m → ℕ` satisfying `∑ j, p_j = ∑ i, T_i`.
Allowing `T_i = 0` generalizes the positive-target case and directly accommodates `T_i = ⌊s_i U⌋`
in the uniform-machine makespan reduction (`main.tex:600`). -/
@[ext]
structure MultiwayPartitionInstance where
  /-- Number of jobs. -/
  n : ℕ
  /-- Number of machines. -/
  m : ℕ
  /-- Processing time `p_j ∈ ℕ_{≥ 1}` of job `j`. -/
  p : Fin n → ℕ
  /-- Target load `T_i ∈ ℕ` of machine `i`. -/
  T : Fin m → ℕ
  /-- There is at least one machine. -/
  hm : 0 < m
  /-- The number of machines does not exceed the number of jobs. -/
  hmn : m ≤ n
  /-- Every job has positive processing time. -/
  hp : ∀ j, 0 < p j
  /-- Total job processing time equals total target load. -/
  hsum : ∑ j : Fin n, p j = ∑ i : Fin m, T i

namespace MultiwayPartitionInstance

variable (I : MultiwayPartitionInstance)

/-- Nonemptiness of the machine index type. -/
theorem nonempty_machines : Nonempty (Fin I.m) :=
  ⟨⟨0, I.hm⟩⟩

/-- Nonemptiness of the job index type. -/
theorem nonempty_jobs : Nonempty (Fin I.n) :=
  ⟨⟨0, Nat.lt_of_lt_of_le I.hm I.hmn⟩⟩

/-- Maximum processing time `p_max = max_j p_j`. -/
def pMax : ℕ :=
  Finset.univ.sup I.p

/-- The finite set of distinct processing times `{p_1, …, p_n}`. -/
def distinctSizes : Finset ℕ :=
  Finset.univ.image I.p

/-- Number `d = |{p_1, …, p_n}|` of distinct processing times. -/
def numDistinct : ℕ :=
  I.distinctSizes.card

/-- Load of machine `i` under assignment `σ`. -/
def load (σ : Fin I.n → Fin I.m) (i : Fin I.m) : ℕ :=
  ∑ j : Fin I.n with σ j = i, I.p j

/-- An assignment `σ : Fin I.n → Fin I.m` is a **feasible solution** to Multiway Partitioning
if every machine `i` receives total processing time exactly `T_i` (`main.tex:174-179`). -/
def IsFeasiblePartition (σ : Fin I.n → Fin I.m) : Prop :=
  ∀ i : Fin I.m, I.load σ i = I.T i

/-- Feasibility of a Multiway Partitioning instance. -/
def IsFeasible : Prop :=
  ∃ σ : Fin I.n → Fin I.m, I.IsFeasiblePartition σ

/-- The set `S` of **small machines**: `T_i < p_max ^ 4` (`main.tex:259-260`). -/
def smallMachines : Finset (Fin I.m) :=
  Finset.univ.filter fun i => I.T i < I.pMax ^ 4

/-- The set `B` of **big machines**: `T_i ≥ p_max ^ 4` (`main.tex:259-260`). -/
def bigMachines : Finset (Fin I.m) :=
  Finset.univ.filter fun i => I.pMax ^ 4 ≤ I.T i

/-- Number of jobs of processing time `a` assigned to big machines under `σ`. -/
def bigPivotCount (a : ℕ) (σ : Fin I.n → Fin I.m) : ℕ :=
  (Finset.univ.filter fun j => I.p j = a ∧ σ j ∈ I.bigMachines).card

/-- A job-to-machine assignment `σ : Fin I.n → Fin I.m` is a **feasible solution to `mod-IP(a)`**
(`main.tex:261-269`) if:
1. every small machine `i ∈ S` has exact load `T_i`,
2. every big machine `i ∈ B` has load congruent to `T_i` modulo `a`, and
3. at least `p_max ^ 2 * |B|` jobs of processing time `a` are assigned to big machines. -/
structure IsModIPSolution (a : ℕ) (σ : Fin I.n → Fin I.m) : Prop where
  /-- Small machines achieve exact target load (`eq:mod-small`). -/
  small_eq : ∀ i ∈ I.smallMachines, I.load σ i = I.T i
  /-- Big machines achieve target load modulo `a` (`eq:mod-big`). -/
  big_modEq : ∀ i ∈ I.bigMachines, I.load σ i ≡ I.T i [MOD a]
  /-- Enough jobs of pivot size `a` are assigned to big machines (`eq:mod-pivot`). -/
  pivot_ge : I.pMax ^ 2 * I.bigMachines.card ≤ I.bigPivotCount a σ

/-- Feasibility of `mod-IP(a)`. -/
def IsModIPFeasible (a : ℕ) : Prop :=
  ∃ σ : Fin I.n → Fin I.m, I.IsModIPSolution a σ

/-- Direct `{0, 1}` binary-matrix formulation of `mod-IP(a)` (`main.tex:262-269`). -/
structure IsModIPBinaryMatrix (a : ℕ) (x : Fin I.m → Fin I.n → ℕ) : Prop where
  /-- Each variable `x_{ij}` lies in `{0, 1}`. -/
  binary : ∀ i j, x i j = 0 ∨ x i j = 1
  /-- Each job `j` is assigned to exactly one machine (`eq:mod-assign`). -/
  assign_one : ∀ j, ∑ i : Fin I.m, x i j = 1
  /-- Small machines achieve exact target load (`eq:mod-small`). -/
  small_eq : ∀ i ∈ I.smallMachines, ∑ j : Fin I.n, I.p j * x i j = I.T i
  /-- Big machines achieve target load modulo `a` (`eq:mod-big`). -/
  big_modEq : ∀ i ∈ I.bigMachines, (∑ j : Fin I.n, I.p j * x i j) ≡ I.T i [MOD a]
  /-- Enough pivot jobs are assigned to big machines (`eq:mod-pivot`). -/
  pivot_ge :
    I.pMax ^ 2 * I.bigMachines.card ≤
      ∑ j : Fin I.n with I.p j = a, ∑ i ∈ I.bigMachines, x i j

theorem le_pMax (j : Fin I.n) : I.p j ≤ I.pMax :=
  Finset.le_sup (f := I.p) (Finset.mem_univ j)

/-- Unfolding identity for `MultiwayPartitionInstance.pMax`. -/
theorem pMax_eq : I.pMax = Finset.univ.sup I.p := by
  rfl

theorem load_eq_sum (σ : Fin I.n → Fin I.m) (i : Fin I.m) :
    I.load σ i = ∑ j : Fin I.n with σ j = i, I.p j := by
  rfl

theorem isFeasiblePartition_iff (σ : Fin I.n → Fin I.m) :
    I.IsFeasiblePartition σ ↔ ∀ i : Fin I.m, I.load σ i = I.T i := by
  rfl

theorem isFeasible_iff : I.IsFeasible ↔ ∃ σ : Fin I.n → Fin I.m, I.IsFeasiblePartition σ := by
  rfl

theorem isModIPFeasible_iff (a : ℕ) :
    I.IsModIPFeasible a ↔ ∃ σ : Fin I.n → Fin I.m, I.IsModIPSolution a σ := by
  rfl

theorem mem_distinctSizes {a : ℕ} : a ∈ I.distinctSizes ↔ ∃ j : Fin I.n, I.p j = a := by
  simp [distinctSizes]

theorem card_distinctSizes : I.distinctSizes.card = I.numDistinct := by
  rfl

theorem bigMachines_eq_filter :
    I.bigMachines = Finset.univ.filter (fun i : Fin I.m => I.pMax ^ 4 ≤ I.T i) := by
  rfl

theorem smallMachines_eq_filter :
    I.smallMachines = Finset.univ.filter (fun i : Fin I.m => I.T i < I.pMax ^ 4) := by
  rfl

theorem bigPivotCount_eq_card (a : ℕ) (σ : Fin I.n → Fin I.m) :
    I.bigPivotCount a σ =
      (Finset.univ.filter fun j : Fin I.n => I.p j = a ∧ σ j ∈ I.bigMachines).card := by
  rfl

theorem pMax_pos : 0 < I.pMax := by
  obtain ⟨j⟩ := I.nonempty_jobs
  exact Nat.lt_of_lt_of_le (I.hp j) (I.le_pMax j)

theorem numDistinct_pos : 0 < I.numDistinct := by
  obtain ⟨j⟩ := I.nonempty_jobs
  exact Finset.card_pos.mpr ⟨I.p j, Finset.mem_image_of_mem I.p (Finset.mem_univ j)⟩

theorem numDistinct_le_pMax : I.numDistinct ≤ I.pMax := by
  have hsub : I.distinctSizes ⊆ Finset.Icc 1 I.pMax := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨I.hp j, I.le_pMax j⟩
  calc I.numDistinct = I.distinctSizes.card := rfl
    _ ≤ (Finset.Icc 1 I.pMax).card := Finset.card_le_card hsub
    _ = I.pMax := by simp

theorem mem_smallMachines {i : Fin I.m} : i ∈ I.smallMachines ↔ I.T i < I.pMax ^ 4 := by
  simp [smallMachines]

theorem mem_bigMachines {i : Fin I.m} : i ∈ I.bigMachines ↔ I.pMax ^ 4 ≤ I.T i := by
  simp [bigMachines]

theorem disjoint_small_big : Disjoint I.smallMachines I.bigMachines := by
  rw [Finset.disjoint_left]
  intro i hs hb
  rw [mem_smallMachines] at hs
  rw [mem_bigMachines] at hb
  omega

theorem small_union_big : I.smallMachines ∪ I.bigMachines = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_smallMachines, mem_bigMachines, Finset.mem_univ, iff_true]
  omega

theorem sum_load (σ : Fin I.n → Fin I.m) :
    ∑ i : Fin I.m, I.load σ i = ∑ j : Fin I.n, I.p j := by
  unfold load
  exact Finset.sum_fiberwise Finset.univ σ I.p

theorem sum_small_add_sum_big (f : Fin I.m → ℕ) :
    (∑ i ∈ I.smallMachines, f i) + (∑ i ∈ I.bigMachines, f i) = ∑ i : Fin I.m, f i := by
  rw [← Finset.sum_union I.disjoint_small_big, I.small_union_big]

/-- The `{0, 1}` indicator matrix associated to a job-to-machine assignment `σ`. -/
def assignMatrix (σ : Fin I.n → Fin I.m) (i : Fin I.m) (j : Fin I.n) : ℕ :=
  if σ j = i then 1 else 0

theorem isModIPSolution_iff_binaryMatrix (a : ℕ) :
    I.IsModIPFeasible a ↔ ∃ x : Fin I.m → Fin I.n → ℕ, I.IsModIPBinaryMatrix a x := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨I.assignMatrix σ, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      unfold assignMatrix
      split_ifs <;> simp
    · intro j
      simp [assignMatrix]
    · intro i hi
      have hload : ∑ j : Fin I.n, I.p j * I.assignMatrix σ i j = I.load σ i := by
        simp [assignMatrix, load, Finset.sum_filter]
      rw [hload]
      exact hσ.small_eq i hi
    · intro i hi
      have hload : ∑ j : Fin I.n, I.p j * I.assignMatrix σ i j = I.load σ i := by
        simp [assignMatrix, load, Finset.sum_filter]
      rw [hload]
      exact hσ.big_modEq i hi
    · have hpiv :
          ∑ j : Fin I.n with I.p j = a, ∑ i ∈ I.bigMachines, I.assignMatrix σ i j =
            I.bigPivotCount a σ := by
        unfold assignMatrix bigPivotCount
        have hinner : ∀ j : Fin I.n,
            (∑ i ∈ I.bigMachines, if σ j = i then (1 : ℕ) else 0) =
              if σ j ∈ I.bigMachines then 1 else 0 := by
          intro j
          rw [Finset.sum_ite_eq]
        simp_rw [hinner]
        rw [Finset.sum_boole, Finset.filter_filter]
        rfl
      rw [hpiv]
      exact hσ.pivot_ge
  · rintro ⟨x, hx⟩
    have hex : ∀ j : Fin I.n, ∃ i : Fin I.m, x i j = 1 ∧ ∀ i' ≠ i, x i' j = 0 := by
      intro j
      have hsum1 := hx.assign_one j
      have hne : ∃ i ∈ Finset.univ, x i j ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ i : Fin I.m, x i j = 0 := Finset.sum_eq_zero hall
        omega
      obtain ⟨i, _, hi0⟩ := hne
      have hi1 : x i j = 1 := by
        rcases hx.binary i j with h0 | h1
        · exact absurd h0 hi0
        · exact h1
      refine ⟨i, hi1, fun i' hi' => ?_⟩
      have hle : x i j + x i' j ≤ ∑ k : Fin I.m, x k j := by
        have hpair : ({i, i'} : Finset (Fin I.m)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset (f := fun k => x k j) hpair
        rwa [Finset.sum_pair hi'.symm] at hsum_le
      omega
    choose σ hσ1 hσ0 using hex
    have hx_eq : ∀ i j, x i j = I.assignMatrix σ i j := by
      intro i j
      unfold assignMatrix
      by_cases h : σ j = i
      · subst h
        simp only [↓reduceIte]
        exact hσ1 j
      · simp only [h, ↓reduceIte]
        exact hσ0 j i (Ne.symm h)
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro i hi
      have hload : I.load σ i = ∑ j : Fin I.n, I.p j * x i j := by
        simp [hx_eq, assignMatrix, load, Finset.sum_filter]
      rw [hload]
      exact hx.small_eq i hi
    · intro i hi
      have hload : I.load σ i = ∑ j : Fin I.n, I.p j * x i j := by
        simp [hx_eq, assignMatrix, load, Finset.sum_filter]
      rw [hload]
      exact hx.big_modEq i hi
    · have hpiv :
          I.bigPivotCount a σ =
            ∑ j : Fin I.n with I.p j = a, ∑ i ∈ I.bigMachines, x i j := by
        simp_rw [hx_eq]
        unfold assignMatrix bigPivotCount
        have hinner : ∀ j : Fin I.n,
            (∑ i ∈ I.bigMachines, if σ j = i then (1 : ℕ) else 0) =
              if σ j ∈ I.bigMachines then 1 else 0 := by
          intro j
          rw [Finset.sum_ite_eq]
        simp_rw [hinner]
        rw [Finset.sum_boole, Finset.filter_filter]
        rfl
      rw [hpiv]
      exact hx.pivot_ge

end MultiwayPartitionInstance

/-! ### 3. Multi-Choice Integer Programming -/

/-- An instance of **Multi-Choice Integer Programming** (`main.tex:184-188`, `484-497`):
a `d × n` integer matrix `A` with `|A_{ij}| ≤ Δ`, right-hand side `b ∈ ℤ^d`, objective `c ∈ ℤ^n`,
and a partition of `Fin n` into `numParts` labeled blocks `part : Fin n → Fin numParts` with
cardinality requirements `target : Fin numParts → ℕ`. -/
@[ext]
structure MultiChoiceILP where
  /-- Number of linear constraints (`d`). -/
  d : ℕ
  /-- Number of variables (`n`). -/
  n : ℕ
  /-- Upper bound `Δ` on `|A_{rj}|`. -/
  Δ : ℕ
  /-- Number of blocks `|P|` in the partition of variables. -/
  numParts : ℕ
  /-- Constraint matrix `A ∈ ℤ^{d × n}`. -/
  A : Matrix (Fin d) (Fin n) ℤ
  /-- Right-hand side vector `b ∈ ℤ^d`. -/
  b : Fin d → ℤ
  /-- Objective vector `c ∈ ℤ^n`. -/
  c : Fin n → ℤ
  /-- Block membership `part j ∈ Fin numParts` of variable `j`. -/
  part : Fin n → Fin numParts
  /-- Required sum `t_S ∈ ℕ` for each block `S`. -/
  target : Fin numParts → ℕ
  /-- Entry bound `|A_{rj}| ≤ Δ`. -/
  hA : ∀ r j, (A r j).natAbs ≤ Δ

namespace MultiChoiceILP

variable (I : MultiChoiceILP)

/-- Total cardinality target `t = ∑_{S ∈ P} t_S`. -/
def totalTarget : ℕ :=
  ∑ q : Fin I.numParts, I.target q

/-- Evaluation of the `r`-th linear constraint `(A x)_r`. -/
def evalA (x : Fin I.n → ℕ) (r : Fin I.d) : ℤ :=
  ∑ j : Fin I.n, I.A r j * (x j : ℤ)

/-- Evaluation of the linear objective `cᵀ x`. -/
def evalObj (x : Fin I.n → ℕ) : ℤ :=
  ∑ j : Fin I.n, I.c j * (x j : ℤ)

/-- Partition cardinality constraints `∑_{i ∈ S} x_i = t_S` for all `S ∈ P`. -/
def SatisfiesParts (x : Fin I.n → ℕ) : Prop :=
  ∀ q : Fin I.numParts, ∑ j : Fin I.n with I.part j = q, x j = I.target q

/-- Feasibility for equality Multi-Choice ILP (`Ax = b`, `∑_{i ∈ S} x_i = t_S`). -/
def IsFeasibleEq (x : Fin I.n → ℕ) : Prop :=
  (∀ r : Fin I.d, I.evalA x r = I.b r) ∧ I.SatisfiesParts x

/-- Feasibility for inequality Multi-Choice ILP (`Ax ≤ b`, `∑_{i ∈ S} x_i = t_S`). -/
def IsFeasibleLe (x : Fin I.n → ℕ) : Prop :=
  (∀ r : Fin I.d, I.evalA x r ≤ I.b r) ∧ I.SatisfiesParts x

/-- Optimality for equality Multi-Choice ILP (`main.tex:187`). -/
def IsOptimalEq (x : Fin I.n → ℕ) : Prop :=
  I.IsFeasibleEq x ∧ ∀ y : Fin I.n → ℕ, I.IsFeasibleEq y → I.evalObj y ≤ I.evalObj x

/-- Optimality for inequality Multi-Choice ILP (`main.tex:492-497`). -/
def IsOptimalLe (x : Fin I.n → ℕ) : Prop :=
  I.IsFeasibleLe x ∧ ∀ y : Fin I.n → ℕ, I.IsFeasibleLe y → I.evalObj y ≤ I.evalObj x

theorem sum_eq_totalTarget {x : Fin I.n → ℕ} (hx : I.SatisfiesParts x) :
    ∑ j : Fin I.n, x j = I.totalTarget := by
  calc ∑ j : Fin I.n, x j
      = ∑ q : Fin I.numParts, ∑ j : Fin I.n with I.part j = q, x j :=
        (Finset.sum_fiberwise Finset.univ I.part x).symm
    _ = ∑ q : Fin I.numParts, I.target q := Finset.sum_congr rfl fun q _ => hx q
    _ = I.totalTarget := rfl

theorem totalTarget_eq : I.totalTarget = ∑ q : Fin I.numParts, I.target q := by
  rfl

theorem evalA_eq (x : Fin I.n → ℕ) (r : Fin I.d) :
    I.evalA x r = ∑ j : Fin I.n, I.A r j * (x j : ℤ) := by
  rfl

theorem evalObj_eq (x : Fin I.n → ℕ) :
    I.evalObj x = ∑ j : Fin I.n, I.c j * (x j : ℤ) := by
  rfl

theorem satisfiesParts_iff (x : Fin I.n → ℕ) :
    I.SatisfiesParts x ↔
      ∀ q : Fin I.numParts, ∑ j : Fin I.n with I.part j = q, x j = I.target q := by
  rfl

theorem isFeasibleEq_iff (x : Fin I.n → ℕ) :
    I.IsFeasibleEq x ↔ (∀ r : Fin I.d, I.evalA x r = I.b r) ∧ I.SatisfiesParts x := by
  rfl

theorem isFeasibleLe_iff (x : Fin I.n → ℕ) :
    I.IsFeasibleLe x ↔ (∀ r : Fin I.d, I.evalA x r ≤ I.b r) ∧ I.SatisfiesParts x := by
  rfl

theorem isOptimalEq_iff (x : Fin I.n → ℕ) :
    I.IsOptimalEq x ↔
      I.IsFeasibleEq x ∧ ∀ y : Fin I.n → ℕ, I.IsFeasibleEq y → I.evalObj y ≤ I.evalObj x := by
  rfl

theorem isOptimalLe_iff (x : Fin I.n → ℕ) :
    I.IsOptimalLe x ↔
      I.IsFeasibleLe x ∧ ∀ y : Fin I.n → ℕ, I.IsFeasibleLe y → I.evalObj y ≤ I.evalObj x := by
  rfl

theorem evalA_natAbs_le {x : Fin I.n → ℕ} (hx : I.SatisfiesParts x) (r : Fin I.d) :
    (I.evalA x r).natAbs ≤ I.Δ * I.totalTarget := by
  unfold evalA
  have htri : ∀ (s : Finset (Fin I.n)) (f : Fin I.n → ℤ),
      (∑ j ∈ s, f j).natAbs ≤ ∑ j ∈ s, (f j).natAbs := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  calc (∑ j : Fin I.n, I.A r j * (x j : ℤ)).natAbs
      ≤ ∑ j : Fin I.n, (I.A r j * (x j : ℤ)).natAbs := htri _ _
    _ = ∑ j : Fin I.n, (I.A r j).natAbs * x j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ ∑ j : Fin I.n, I.Δ * x j :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right (x j) (I.hA r j)
    _ = I.Δ * ∑ j : Fin I.n, x j := (Finset.mul_sum ..).symm
    _ = I.Δ * I.totalTarget := by rw [I.sum_eq_totalTarget hx]

end MultiChoiceILP

/-! ### 4. High-Multiplicity Makespan Minimization on Uniform Machines -/

/-- A **High-Multiplicity** instance of Makespan Minimization on Uniform Machines
(`main.tex:612-621`): `d` distinct positive processing times `p : Fin d → ℕ` with multiplicities
`mult : Fin d → ℕ` and `m` machines with positive speeds `s : Fin m → ℕ`. -/
@[ext]
structure HighMultInstance where
  /-- Number of distinct processing times `d`. -/
  d : ℕ
  /-- Number of machines `m`. -/
  m : ℕ
  /-- Distinct positive processing times `p_1, …, p_d`. -/
  p : Fin d → ℕ
  /-- Job multiplicities `n_1, …, n_d`. -/
  mult : Fin d → ℕ
  /-- Positive machine speeds `s_1, …, s_m`. -/
  s : Fin m → ℕ
  /-- At least one processing-time type. -/
  hd : 0 < d
  /-- At least one machine. -/
  hm : 0 < m
  /-- Every processing time is positive. -/
  hp : ∀ k, 0 < p k
  /-- Every machine speed is positive. -/
  hs : ∀ i, 0 < s i
  /-- Processing times are pairwise distinct. -/
  hinj : Function.Injective p

namespace HighMultInstance

variable (I : HighMultInstance)

/-- Nonemptiness of the machine index type. -/
theorem nonempty_machines : Nonempty (Fin I.m) :=
  ⟨⟨0, I.hm⟩⟩

/-- Maximum processing time `p_max = max_k p_k`. -/
def pMax : ℕ :=
  Finset.univ.sup I.p

/-- Total number of jobs `n = ∑_k n_k`. -/
def totalJobs : ℕ :=
  ∑ k : Fin I.d, I.mult k

/-- Total processing time `∑_k n_k p_k`. -/
def totalProcTime : ℕ :=
  ∑ k : Fin I.d, I.mult k * I.p k

/-- Feasibility of a high-multiplicity assignment `x : Fin I.m → Fin I.d → ℕ` (`main.tex:620`):
every job type `k` is fully distributed across the machines (`∑_i x_{i,k} = n_k`). -/
def IsFeasibleAssignment (x : Fin I.m → Fin I.d → ℕ) : Prop :=
  ∀ k : Fin I.d, ∑ i : Fin I.m, x i k = I.mult k

/-- Integer processing-time load `∑_k p_k x_{i,k}` of machine `i`. -/
def intLoad (x : Fin I.m → Fin I.d → ℕ) (i : Fin I.m) : ℕ :=
  ∑ k : Fin I.d, I.p k * x i k

/-- Real-valued makespan `max_i (intLoad x i / s_i)` of a high-multiplicity assignment `x`. -/
noncomputable def makespan (x : Fin I.m → Fin I.d → ℕ) : ℝ :=
  let _ : Nonempty (Fin I.m) := I.nonempty_machines
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin I.m => (I.intLoad x i : ℝ) / (I.s i : ℝ)

/-- Optimality of a high-multiplicity schedule `x`. -/
def IsOptimalSchedule (x : Fin I.m → Fin I.d → ℕ) : Prop :=
  I.IsFeasibleAssignment x ∧
    ∀ y : Fin I.m → Fin I.d → ℕ, I.IsFeasibleAssignment y → I.makespan x ≤ I.makespan y

theorem le_pMax (k : Fin I.d) : I.p k ≤ I.pMax :=
  Finset.le_sup (f := I.p) (Finset.mem_univ k)

/-- Unfolding identity for `HighMultInstance.pMax`. -/
theorem pMax_eq : I.pMax = Finset.univ.sup I.p := by
  rfl

theorem intLoad_eq (x : Fin I.m → Fin I.d → ℕ) (i : Fin I.m) :
    I.intLoad x i = ∑ k : Fin I.d, I.p k * x i k := by
  rfl

theorem totalJobs_eq : I.totalJobs = ∑ k : Fin I.d, I.mult k := by
  rfl

theorem totalProcTime_eq : I.totalProcTime = ∑ k : Fin I.d, I.mult k * I.p k := by
  rfl

theorem isFeasibleAssignment_iff (x : Fin I.m → Fin I.d → ℕ) :
    I.IsFeasibleAssignment x ↔ ∀ k : Fin I.d, ∑ i : Fin I.m, x i k = I.mult k := by
  rfl

theorem isOptimalSchedule_iff (x : Fin I.m → Fin I.d → ℕ) :
    I.IsOptimalSchedule x ↔
      I.IsFeasibleAssignment x ∧
        ∀ y : Fin I.m → Fin I.d → ℕ, I.IsFeasibleAssignment y → I.makespan x ≤ I.makespan y := by
  rfl

theorem pMax_pos : 0 < I.pMax :=
  Nat.lt_of_lt_of_le (I.hp ⟨0, I.hd⟩) (I.le_pMax ⟨0, I.hd⟩)

theorem d_le_pMax : I.d ≤ I.pMax := by
  have hsub : Finset.univ.image I.p ⊆ Finset.Icc 1 I.pMax := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨I.hp k, I.le_pMax k⟩
  calc I.d = (Finset.univ : Finset (Fin I.d)).card := by simp
    _ = (Finset.univ.image I.p).card := (Finset.card_image_of_injective _ I.hinj).symm
    _ ≤ (Finset.Icc 1 I.pMax).card := Finset.card_le_card hsub
    _ = I.pMax := by simp

theorem makespan_le_iff (x : Fin I.m → Fin I.d → ℕ) {U : ℝ} :
    I.makespan x ≤ U ↔ ∀ i : Fin I.m, (I.intLoad x i : ℝ) / (I.s i : ℝ) ≤ U := by
  unfold makespan
  simp only [Finset.sup'_le_iff, Finset.mem_univ, true_implies]

theorem makespan_le_div_iff (x : Fin I.m → Fin I.d → ℕ) {num den : ℕ} (hden : 0 < den) :
    I.makespan x ≤ (num : ℝ) / (den : ℝ) ↔
      ∀ i : Fin I.m, I.intLoad x i ≤ (I.s i * num) / den := by
  rw [I.makespan_le_iff x]
  refine forall_congr' fun i => ?_
  have hs : (0 : ℝ) < (I.s i : ℝ) := Nat.cast_pos.mpr (I.hs i)
  have hd : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  rw [div_le_div_iff₀ hs hd]
  have hcast :
      (I.intLoad x i : ℝ) * (den : ℝ) ≤ (num : ℝ) * (I.s i : ℝ) ↔
        I.intLoad x i * den ≤ I.s i * num := by
    have h1 : (I.intLoad x i : ℝ) * (den : ℝ) = ((I.intLoad x i * den : ℕ) : ℝ) := by
      simp [Nat.cast_mul]
    have h2 : (num : ℝ) * (I.s i : ℝ) = ((I.s i * num : ℕ) : ℝ) := by
      simp [Nat.cast_mul, mul_comm]
    rw [h1, h2, Nat.cast_le]
  rw [hcast, Nat.le_div_iff_mul_le hden]

theorem sum_intLoad {x : Fin I.m → Fin I.d → ℕ} (hx : I.IsFeasibleAssignment x) :
    ∑ i : Fin I.m, I.intLoad x i = I.totalProcTime := by
  unfold intLoad totalProcTime
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, hx k, mul_comm]

theorem intLoad_le_totalProcTime {x : Fin I.m → Fin I.d → ℕ} (hx : I.IsFeasibleAssignment x)
    (i : Fin I.m) : I.intLoad x i ≤ I.totalProcTime := by
  rw [← I.sum_intLoad hx]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

end HighMultInstance

/-! ### 5. Raw Algorithmic Representations and Turing-Machine Encodings -/

/-- Raw list-based input `(p, s)` for Makespan Minimization on Uniform Machines. -/
abbrev RawUniformInput : Type := List ℕ × List ℕ

/-- Canonical binary multi-tape Turing-machine encoding of `RawUniformInput`. -/
@[expose]
def encRawUniform : RawUniformInput ↪ List Bool :=
  encPair (encList encNat) (encList encNat)

/-- Raw list-based input `(jobTypes, speeds)` for High-Multiplicity Makespan Minimization, where
`jobTypes` lists pairs `(p_k, n_k)` of processing times and multiplicities. -/
abbrev RawHighMultInput : Type := List (ℕ × ℕ) × List ℕ

/-- Canonical binary multi-tape Turing-machine encoding of `RawHighMultInput`. -/
@[expose]
def encRawHighMult : RawHighMultInput ↪ List Bool :=
  encPair (encList (encPair encNat encNat)) (encList encNat)

/-- Canonical binary encoding of a high-multiplicity schedule `x : List (List ℕ)`. -/
@[expose]
def encHMSchedule : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- Raw list-based input `(p, T)` for Multiway Partitioning. -/
abbrev RawMultiwayInput : Type := List ℕ × List ℕ

/-- Canonical binary encoding of `RawMultiwayInput`. -/
@[expose]
def encRawMultiway : RawMultiwayInput ↪ List Bool :=
  encPair (encList encNat) (encList encNat)

/-- Raw list-based input `((p, T), (a, σ))` for the `mod-IP(a)`-to-Multiway-Partitioning
procedure (`main.tex:283-372`). -/
abbrev RawModIPInput : Type := (List ℕ × List ℕ) × (ℕ × List ℕ)

/-- Canonical binary encoding of `RawModIPInput`. -/
@[expose]
def encRawModIP : RawModIPInput ↪ List Bool :=
  encPair encRawMultiway (encPair encNat (encList encNat))

/-- Raw list-based input for Multi-Choice Integer Programming, storing:
`((d, Δ), (b, cols), (c, part, targets))` where `cols` lists the `n` columns of `A`. -/
abbrev RawMCILP : Type :=
  (ℕ × ℕ) × (List ℤ × List (List ℤ)) × (List ℤ × List ℕ × List ℕ)

/-- Canonical binary multi-tape Turing-machine encoding of `RawMCILP`. -/
@[expose]
def encRawMCILP : RawMCILP ↪ List Bool :=
  encPair (encPair encNat encNat)
    (encPair (encPair (encList encIntBin) (encList (encList encIntBin)))
      (encPair (encList encIntBin) (encPair (encList encNat) (encList encNat))))

/-- Encode a structured `UniformMachineInstance` as a `RawUniformInput`. -/
def UniformMachineInstance.toRaw (I : UniformMachineInstance) : RawUniformInput :=
  (List.ofFn I.p, List.ofFn I.s)

/-- Encode a structured `HighMultInstance` as a `RawHighMultInput`. -/
def HighMultInstance.toRaw (I : HighMultInstance) : RawHighMultInput :=
  (List.ofFn fun k => (I.p k, I.mult k), List.ofFn I.s)

/-- Encode a structured `MultiwayPartitionInstance` as a `RawMultiwayInput`. -/
def MultiwayPartitionInstance.toRaw (I : MultiwayPartitionInstance) : RawMultiwayInput :=
  (List.ofFn I.p, List.ofFn I.T)

/-- Encode a structured `MultiChoiceILP` as a `RawMCILP`. -/
def MultiChoiceILP.toRaw (I : MultiChoiceILP) : RawMCILP :=
  ((I.d, I.Δ),
   (List.ofFn I.b, List.ofFn fun j => List.ofFn fun r => I.A r j),
   (List.ofFn I.c, List.ofFn fun j => (I.part j).val, List.ofFn I.target))

theorem UniformMachineInstance.toRaw_eq (I : UniformMachineInstance) :
    I.toRaw = (List.ofFn I.p, List.ofFn I.s) := by
  rfl

theorem HighMultInstance.toRaw_eq (I : HighMultInstance) :
    I.toRaw = (List.ofFn fun k => (I.p k, I.mult k), List.ofFn I.s) := by
  rfl

theorem MultiwayPartitionInstance.toRaw_eq (I : MultiwayPartitionInstance) :
    I.toRaw = (List.ofFn I.p, List.ofFn I.T) := by
  rfl

theorem MultiChoiceILP.toRaw_eq (I : MultiChoiceILP) :
    I.toRaw =
      ((I.d, I.Δ),
       (List.ofFn I.b, List.ofFn fun j => List.ofFn fun r => I.A r j),
       (List.ofFn I.c, List.ofFn fun j => (I.part j).val, List.ofFn I.target)) := by
  rfl

/-- Bit-length equality between `encHMSchedule` and `encList (encList encNat)`. -/
theorem length_encHMSchedule (mat : List (List ℕ)) :
    (encHMSchedule mat).length = (encList (encList encNat) mat).length := by
  rfl

/-- Encoding length bound for `HighMultInstance.toRaw` (`main.tex:618`):
`|enc(I)| ≤ O(d * log(p_max + 1) + d * log(n_max + 1) + m * log(s_max + 1) + d + m + 1)`. -/
theorem HighMultInstance.length_encRawHighMult_le (I : HighMultInstance)
    {M S : ℕ} (hM : ∀ k, I.mult k ≤ M) (hS : ∀ i, I.s i ≤ S) :
    (encRawHighMult I.toRaw).length ≤
      8 * I.d * (I.pMax.size + M.size + 1) + 2 * I.m * (S.size + 1) + 2 := by
  unfold encRawHighMult HighMultInstance.toRaw
  rw [length_encPair]
  have hlen1 :
      (encList (encPair encNat encNat) (List.ofFn fun k => (I.p k, I.mult k))).length ≤
        I.d * (4 * I.pMax.size + 2 * M.size + 3) := by
    have hbound := length_encList_le (encPair encNat encNat)
      (List.ofFn fun k => (I.p k, I.mult k))
      (b := 2 * I.pMax.size + M.size + 1) fun q hq => by
        rcases List.mem_ofFn.mp hq with ⟨k, rfl⟩
        rw [length_encPair]
        dsimp only
        have hp : (encNat (I.p k)).length ≤ I.pMax.size := by
          simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (I.le_pMax k)
        have hm : (encNat (I.mult k)).length ≤ M.size := by
          simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hM k)
        omega
    rw [List.length_ofFn] at hbound
    exact hbound.trans (by
      have : 2 * (2 * I.pMax.size + M.size + 1) + 1 = 4 * I.pMax.size + 2 * M.size + 3 := by omega
      rw [this])
  have hlen2 :
      (encList encNat (List.ofFn I.s)).length ≤ I.m * (2 * S.size + 1) := by
    have hbound := length_encList_le encNat (List.ofFn I.s) (b := S.size) fun x hx => by
      rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
      simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hS i)
    rwa [List.length_ofFn] at hbound
  nlinarith

end Papers.arxiv_2501_04859
