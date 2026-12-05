module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Beilina, I. Gainova, G. Bocharov, "A
   time-adaptive optimization approach for reconstructing immune response in a mathematical
   model of acute HIV infection using clinical data", arXiv:2508.13123 (v1),
   https://arxiv.org/abs/2508.13123v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalAverage

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Finite-Element Time Meshes, Broken $P^0$ Spaces, and Poincaré--Wirtinger Interpolation

This module formalizes in Lean under standard Lean axioms the finite-element time discretization of
$\Omega_t = [0, T]$, the broken piecewise-constant ($P^0$) trial and test spaces, the discrete
interface-jump and residual indicators, the cell-average $L^2$-projection interpolant $E_\tau^I$,
its sharp $O(\tau)$ Poincaré--Wirtinger interpolation estimate with explicit constant
$C_I = 1 / \pi$, and the Sobolev non-conformity witness for broken $P^0$ spaces on partitions with
$N \ge 2$ cells.

## Main declarations

* `Papers.arxiv_2508_13123.TimePartition`: finite-element partitions
  $0 = t_0 < t_1 < \dots < t_N = T$ of $[0, T]$ with $N \ge 1$ half-open subcells
  $J_k = (t_{k-1}, t_k]$, local time steps $\tau_k = t_k - t_{k-1} > 0$, maximum step `maxStep`,
  piecewise-constant step function `meshStepFun`, uniform partitions `uniformTimePartition`, the
  364-node clinical benchmark `initialClinicalMesh`, and cellwise interval-integral decomposition
  `TimePartition.integral_eq_sum_cell`.
* `Papers.arxiv_2508_13123.TimePartition.IsPiecewiseConstOn`,
  `Papers.arxiv_2508_13123.TimePartition.piecewiseConstSpace`,
  `Papers.arxiv_2508_13123.TimePartition.initialPinnedPiecewiseConstSet`,
  `Papers.arxiv_2508_13123.TimePartition.terminalZeroPiecewiseConstSpace`,
  `Papers.arxiv_2508_13123.TimePartition.stateFEMSet`,
  `Papers.arxiv_2508_13123.TimePartition.adjointFEMSpace`: broken $P^0$ spaces $V_\tau^E$,
  $V_\tau^u$, and $V_\tau^\lambda$, choice-free cell-value extraction `cellValue`, assembly
  `assemblePiecewiseConst`, exact quadrature formulas, interior interface jumps `interfaceJump`,
  jump $L^2$-sum `jumpL2Sum`, and combined indicator `discreteMeshIndicator`.
* `Papers.arxiv_2508_13123.TimePartition.cellAverageInterp`: cell-average $P^0$ interpolant
  $E_\tau^I$, box-constraint preservation `cellAverageInterp_mem_Icc`, $L^2$ Galerkin orthogonality
  `integral_sub_cellAverageInterp_mul_eq_zero`, $L^2$ Pythagorean minimization
  `integral_sub_sq_eq_pythagorean`, uniform-mesh oscillatory cosine orthogonality, and sharp
  Poincaré--Wirtinger bounds with $C_I = 1 / \pi$ for both $C^1([0, T])$ and $H^1(0, T)$ functions.
* `Papers.arxiv_2508_13123.TimePartition.not_exists_w1p_ae_eq_two_step`: non-conformity witness
  showing that for $N \ge 2$ and $c_0 \ne c_1$, a broken $P^0$ step function does not represent any
  Sobolev class in $H^1(0, T)$.

## Source correspondence

* `HIV_2025_v14.tex`, Section 5, lines 985--1015, and Section 8, line 1758: `TimePartition`,
  `TimePartition.meshStepFun`, `uniformTimePartition`, `initialClinicalMesh`,
  `TimePartition.IsPiecewiseConstOn`, `TimePartition.piecewiseConstSpace`,
  `TimePartition.stateFEMSet`, `TimePartition.adjointFEMSpace`.
* `HIV_2025_v14.tex`, Section 6.1, lines
  1304--1348: `TimePartition.cellAverageInterp`,
  `TimePartition.interfaceJump`, `TimePartition.jumpL2Sum`,
  `TimePartition.discreteMeshIndicator`, and the $C_I = 1 / \pi$ Poincaré--Wirtinger estimates.

## Formalization Notes

* In `arXiv:2508.13123v1`, Section 5, lines 997--1005, the broken $P^0$
  spaces $V_\tau^u$ and $V_\tau^\lambda$ are written with $V_\tau^u \subset H_u^1(\Omega_t)$ and
  $V_\tau^\lambda \subset H_\lambda^1(\Omega_t)$. Because $H^1(0, T)$ functions admit a unique
  continuous representative on $[0, T]$, non-constant broken $P^0$ functions on meshes with
  $N \ge 2$ cells jump at interior nodes and do not belong to $H^1(0, T)$ (witnessed by
  `TimePartition.not_exists_w1p_ae_eq_two_step`). Here $V_\tau^E$, $V_\tau^u$, and $V_\tau^\lambda$
  are modeled directly as broken $P^0$ spaces in $L^2(\Omega_t)$ with pinned endpoint values.
* In `arXiv:2508.13123v1`, Section 6.1, line 1326, $\|\tau E\|_{H^1(\Omega_t)}$
  denotes the cellwise-weighted broken $H^1$ expression expanded on $J_k$ in line 1333, since
  $\tau(t)$ jumps across non-uniform cells. Both $(1/\pi)\sqrt{\int_0^T (\tau(t) E'(t))^2\,dt}$ and
  $(1/\pi)\sqrt{\int_0^T ((\tau(t) E(t))^2 + (\tau(t) E'(t))^2)\,dt}$ are proved.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Real Topology

namespace Papers.arxiv_2508_13123

/-! ### 1. Finite-Element Time Partitions $J_\tau$ of $[0, T]$ -/

/-- A strictly increasing finite-element partition $0 = t_0 < t_1 < \dots < t_N = T$ of $[0, T]$
into $N \ge 1$ half-open subintervals $J_k = (t_{k-1}, t_k]$. -/
@[ext]
structure TimePartition (T : ℝ) where
  /-- Number of time subintervals $N \ge 1$ (so the mesh has $N + 1$ nodes). -/
  N : ℕ
  /-- Positivity of the number of subintervals. -/
  N_pos : 0 < N
  /-- Ordered mesh nodes $t_0, t_1, \dots, t_N \in [0, T]$. -/
  nodes : Fin (N + 1) → ℝ
  /-- Left endpoint condition $t_0 = 0$. -/
  nodes_zero : nodes 0 = 0
  /-- Right endpoint condition $t_N = T$. -/
  nodes_last : nodes (Fin.last N) = T
  /-- Strict monotonicity $t_i < t_j$ for $i < j$. -/
  strictMono_nodes : StrictMono nodes

namespace TimePartition

variable {T : ℝ}

/-- Every time partition of $[0, T]$ forces a strictly positive horizon $0 < T$. -/
theorem pos_horizon (P : TimePartition T) : 0 < T := by
  simpa only [P.nodes_zero, P.nodes_last] using
    P.strictMono_nodes (Fin.lt_def.mpr P.N_pos : (0 : Fin (P.N + 1)) < Fin.last P.N)

/-- Every mesh node lies in $[0, T]$. -/
theorem nodes_mem_Icc (P : TimePartition T) (j : Fin (P.N + 1)) : P.nodes j ∈ Set.Icc 0 T :=
  ⟨by simpa only [P.nodes_zero] using P.strictMono_nodes.monotone (Fin.zero_le j),
   by simpa only [P.nodes_last] using P.strictMono_nodes.monotone (Fin.le_last j)⟩

/-- Consecutive mesh nodes satisfy $t_k < t_{k+1}$. -/
theorem nodes_castSucc_lt_succ (P : TimePartition T) (k : Fin P.N) :
    P.nodes k.castSucc < P.nodes k.succ := P.strictMono_nodes k.castSucc_lt_succ

/-- The $k$-th half-open time cell $J_k = (t_k, t_{k+1}]$ (0-indexed over `Fin P.N`). -/
def cell (P : TimePartition T) (k : Fin P.N) : Set ℝ :=
  Set.Ioc (P.nodes k.castSucc) (P.nodes k.succ)

/-- Unfolding lemma for `TimePartition.cell`. -/
theorem cell_def (P : TimePartition T) (k : Fin P.N) :
    P.cell k = Set.Ioc (P.nodes k.castSucc) (P.nodes k.succ) := rfl

/-- Each right node $t_{k+1}$ belongs to its own half-open cell $J_k = (t_k, t_{k+1}]$. -/
@[simp]
theorem nodes_succ_mem_cell (P : TimePartition T) (k : Fin P.N) : P.nodes k.succ ∈ P.cell k :=
  ⟨P.nodes_castSucc_lt_succ k, le_rfl⟩

/-- Every cell $J_k$ is contained in $(0, T]$. -/
theorem cell_subset_Ioc (P : TimePartition T) (k : Fin P.N) : P.cell k ⊆ Set.Ioc 0 T :=
  Set.Ioc_subset_Ioc (P.nodes_mem_Icc k.castSucc).1 (P.nodes_mem_Icc k.succ).2

private lemma Ioo_nodes_subset_Ioo (P : TimePartition T) (k : Fin P.N) :
    Set.Ioo (P.nodes k.castSucc) (P.nodes k.succ) ⊆ Set.Ioo 0 T :=
  Set.Ioo_subset_Ioo (P.nodes_mem_Icc k.castSucc).1 (P.nodes_mem_Icc k.succ).2

private lemma uIoc_nodes_eq_cell (P : TimePartition T) (k : Fin P.N) :
    Set.uIoc (P.nodes k.castSucc) (P.nodes k.succ) = P.cell k :=
  Set.uIoc_of_le (P.nodes_castSucc_lt_succ k).le

/-- Local time step $\tau_k = t_{k+1} - t_k$ on the $k$-th cell $J_k$. -/
def step (P : TimePartition T) (k : Fin P.N) : ℝ := P.nodes k.succ - P.nodes k.castSucc

/-- Unfolding lemma for `TimePartition.step`. -/
theorem step_def (P : TimePartition T) (k : Fin P.N) :
    P.step k = P.nodes k.succ - P.nodes k.castSucc := rfl

/-- Strict positivity of every local time step $\tau_k$. -/
theorem step_pos (P : TimePartition T) (k : Fin P.N) : 0 < P.step k :=
  sub_pos.mpr (P.nodes_castSucc_lt_succ k)

/-- The local time steps telescope to the total horizon $\sum_k \tau_k = T$. -/
@[simp]
theorem sum_step (P : TimePartition T) : ∑ k : Fin P.N, P.step k = T := by
  let f : ℕ → ℝ := fun i ↦ if h : i < P.N + 1 then P.nodes ⟨i, h⟩ else T
  have hstep : ∀ k : Fin P.N, P.step k = f (k.1 + 1) - f k.1 := fun k ↦ by
    simp only [f, Nat.add_lt_add_right k.2 1, Nat.lt_succ_of_lt k.2, ↓reduceDIte, step]; rfl
  rw [Finset.sum_congr rfl fun k _ ↦ hstep k,
    Fin.sum_univ_eq_sum_range (fun i ↦ f (i + 1) - f i) P.N, Finset.sum_range_sub f P.N]
  simp only [f, Nat.lt_succ_self P.N, Nat.succ_pos P.N, ↓reduceDIte]
  change P.nodes (Fin.last P.N) - P.nodes 0 = T
  rw [P.nodes_last, P.nodes_zero, sub_zero]

/-- Distinct cells $J_j$ and $J_k$ of a time partition are disjoint. -/
theorem disjoint_cell (P : TimePartition T) {j k : Fin P.N} (hjk : j ≠ k) :
    Disjoint (P.cell j) (P.cell k) := by
  rw [Set.disjoint_left]; intro t htj htk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · linarith [htj.2, htk.1, P.strictMono_nodes.monotone (Fin.le_def.mpr hlt : j.succ ≤ k.castSucc)]
  · linarith [htk.2, htj.1, P.strictMono_nodes.monotone (Fin.le_def.mpr hgt : k.succ ≤ j.castSucc)]

/-- Pairwise disjointness of the family of cells $\{J_k\}_{k \in \mathrm{Fin}\,N}$. -/
theorem pairwiseDisjoint_cell (P : TimePartition T) :
    (Set.univ : Set (Fin P.N)).PairwiseDisjoint P.cell := fun _ _ _ _ hjk ↦ P.disjoint_cell hjk

/-- Uniqueness of cell membership: $t \in J_j$ and $t \in J_k$ imply $j = k$. -/
theorem eq_of_mem_cell (P : TimePartition T) {j k : Fin P.N} {t : ℝ}
    (hj : t ∈ P.cell j) (hk : t ∈ P.cell k) : j = k := by
  by_contra hjk; exact Set.disjoint_left.mp (P.disjoint_cell hjk) hj hk

/-- The cells $J_k = (t_k, t_{k+1}]$ form an exact cover of $(0, T]$. -/
@[simp]
theorem iUnion_cell (P : TimePartition T) : (⋃ k : Fin P.N, P.cell k) = Set.Ioc 0 T := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_subset fun k ↦ P.cell_subset_Ioc k) fun t ht ↦ ?_
  let S : Finset (Fin (P.N + 1)) := Finset.univ.filter fun j ↦ t ≤ P.nodes j
  have hlast : Fin.last P.N ∈ S := by simp [S, P.nodes_last, ht.2]
  let m : Fin (P.N + 1) := S.min' ⟨Fin.last P.N, hlast⟩
  have htm : t ≤ P.nodes m := (Finset.mem_filter.mp (Finset.min'_mem S ⟨Fin.last P.N, hlast⟩)).2
  have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0, P.nodes_zero] at htm; linarith [ht.1]
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hm0
  have htk : t ≤ P.nodes k.succ := hk.symm ▸ htm
  have hlt : k.castSucc < m := hk ▸ k.castSucc_lt_succ
  have hgt : P.nodes k.castSucc < t := not_le.mp fun hle ↦
    not_le_of_gt hlt (Finset.min'_le S k.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
  exact Set.mem_iUnion.mpr ⟨k, hgt, htk⟩

/-- Every $t \in (0, T]$ belongs to some cell $J_k$. -/
theorem exists_mem_cell_of_mem_Ioc (P : TimePartition T) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    ∃ k : Fin P.N, t ∈ P.cell k := Set.mem_iUnion.mp (P.iUnion_cell.symm ▸ ht)

/-- Adjoining $\{0\}$ to the union of cells $J_k$ recovers the closed horizon $[0, T]$. -/
theorem zero_union_iUnion_cell (P : TimePartition T) :
    ({0} : Set ℝ) ∪ (⋃ k : Fin P.N, P.cell k) = Set.Icc 0 T := by
  rw [P.iUnion_cell]; ext t
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc, Set.mem_Icc]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨h0.ge, h0 ▸ P.pos_horizon.le⟩) fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩,
    fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (Or.inl ∘ Eq.symm) fun hp ↦ Or.inr ⟨hp, h2⟩⟩

private lemma mem_Icc_cases (P : TimePartition T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    t = 0 ∨ ∃ k : Fin P.N, t ∈ P.cell k := by
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · exact Or.inl h0.symm
  · exact Or.inr (P.exists_mem_cell_of_mem_Ioc ⟨hpos, ht.2⟩)

/-- Maximum time step $\tau_{\max} = \max_{0 \le k < N} \tau_k$ of a time partition. -/
def maxStep (P : TimePartition T) : ℝ := Finset.univ.sup' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩ P.step

/-- Unfolding lemma for `TimePartition.maxStep`. -/
theorem maxStep_def (P : TimePartition T) :
    P.maxStep = Finset.univ.sup' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩ P.step := rfl

/-- Every local time step is bounded above by `P.maxStep`. -/
theorem step_le_maxStep (P : TimePartition T) (k : Fin P.N) : P.step k ≤ P.maxStep :=
  Finset.le_sup' P.step (Finset.mem_univ k)

/-- Strict positivity of `P.maxStep`. -/
theorem maxStep_pos (P : TimePartition T) : 0 < P.maxStep :=
  (P.step_pos ⟨0, P.N_pos⟩).trans_le (P.step_le_maxStep ⟨0, P.N_pos⟩)

/-- Upper-bound characterization of `P.maxStep`. -/
@[simp, grind =]
theorem maxStep_le_iff (P : TimePartition T) {M : ℝ} :
    P.maxStep ≤ M ↔ ∀ k : Fin P.N, P.step k ≤ M :=
  ⟨fun h k ↦ (P.step_le_maxStep k).trans h,
    fun h ↦ Finset.sup'_le ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩ P.step fun k _ ↦ h k⟩

private lemma intervalIntegrable_of_measurable_bound {g : ℝ → ℝ} (hg : Measurable g)
    {M : ℝ} (hbound : ∀ t, |g t| ≤ M) (a b : ℝ) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  let _ : Fact (volume (Set.uIoc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
  have hmem : MemLp g ⊤ (volume.restrict (Set.uIoc a b)) :=
    memLp_top_of_bound hg.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hbound t)
  exact hmem.integrable le_top

/-- Explicit piecewise-constant assembler building a function on $\mathbb{R}$ equal to $v_0$ at
$t = 0$, to $c_k$ on each cell $J_k = (t_k, t_{k+1}]$, and to $0$ outside $[0, T]$. -/
noncomputable def assemblePiecewiseConst (P : TimePartition T) (v₀ : ℝ) (c : Fin P.N → ℝ)
    (t : ℝ) : ℝ :=
  Set.indicator ({0} : Set ℝ) (fun _ ↦ v₀) t +
    ∑ k : Fin P.N, Set.indicator (P.cell k) (fun _ ↦ c k) t

/-- Unfolding lemma for `TimePartition.assemblePiecewiseConst`. -/
theorem assemblePiecewiseConst_def (P : TimePartition T) (v₀ : ℝ) (c : Fin P.N → ℝ) (t : ℝ) :
    P.assemblePiecewiseConst v₀ c t =
      Set.indicator ({0} : Set ℝ) (fun _ ↦ v₀) t +
        ∑ k : Fin P.N, Set.indicator (P.cell k) (fun _ ↦ c k) t := rfl

/-- Evaluation of `assemblePiecewiseConst` at $t = 0$. -/
@[simp]
theorem assemblePiecewiseConst_zero (P : TimePartition T) (v₀ : ℝ) (c : Fin P.N → ℝ) :
    P.assemblePiecewiseConst v₀ c 0 = v₀ := by
  have h0 : ∀ k : Fin P.N, (0 : ℝ) ∉ P.cell k := fun k hk ↦
    lt_irrefl (0 : ℝ) (P.cell_subset_Ioc k hk).1
  simp [assemblePiecewiseConst, h0]

/-- Evaluation of `assemblePiecewiseConst` on the $k$-th cell $J_k$. -/
theorem assemblePiecewiseConst_of_mem_cell (P : TimePartition T) (v₀ : ℝ) (c : Fin P.N → ℝ)
    {k : Fin P.N} {t : ℝ} (ht : t ∈ P.cell k) : P.assemblePiecewiseConst v₀ c t = c k := by
  have ht0 : t ≠ 0 := (P.cell_subset_Ioc k ht).1.ne'
  rw [assemblePiecewiseConst, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr ht0),
    zero_add, Finset.sum_eq_single k (fun j _ hjk ↦
      Set.indicator_of_notMem (fun htj ↦ hjk (P.eq_of_mem_cell htj ht)) _)
      (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem), Set.indicator_of_mem ht]

/-- Evaluation of `assemblePiecewiseConst` at the right cell endpoint $t_{k+1}$. -/
@[simp]
theorem assemblePiecewiseConst_nodes_succ (P : TimePartition T) (v₀ : ℝ) (c : Fin P.N → ℝ)
    (k : Fin P.N) : P.assemblePiecewiseConst v₀ c (P.nodes k.succ) = c k :=
  P.assemblePiecewiseConst_of_mem_cell v₀ c (P.nodes_succ_mem_cell k)

/-- Outside $[0, T]$, `assemblePiecewiseConst` vanishes. -/
theorem assemblePiecewiseConst_of_notMem_Icc (P : TimePartition T) (v₀ : ℝ) (c : Fin P.N → ℝ)
    {t : ℝ} (ht : t ∉ Set.Icc 0 T) : P.assemblePiecewiseConst v₀ c t = 0 := by
  have ht0 : t ≠ 0 := fun h ↦ ht ⟨h.ge, h.le.trans P.pos_horizon.le⟩
  have hcell : ∀ k : Fin P.N, t ∉ P.cell k := fun k hk ↦
    ht (Set.Ioc_subset_Icc_self (P.cell_subset_Ioc k hk))
  simp [assemblePiecewiseConst, ht0, hcell]

/-- Borel measurability of `assemblePiecewiseConst`. -/
theorem measurable_assemblePiecewiseConst (P : TimePartition T) (v₀ : ℝ) (c : Fin P.N → ℝ) :
    Measurable (P.assemblePiecewiseConst v₀ c) :=
  (measurable_const.indicator (measurableSet_singleton 0)).add <|
    Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc

private lemma abs_assemblePiecewiseConst_le (P : TimePartition T) (v₀ : ℝ) (c : Fin P.N → ℝ)
    (t : ℝ) :
    |P.assemblePiecewiseConst v₀ c t| ≤
      max |v₀| (Finset.univ.sup' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩ fun k ↦ |c k|) := by
  by_cases htIcc : t ∈ Set.Icc 0 T
  · rcases P.mem_Icc_cases htIcc with rfl | ⟨k, hk⟩
    · rw [P.assemblePiecewiseConst_zero]; exact le_max_left _ _
    · rw [P.assemblePiecewiseConst_of_mem_cell v₀ c hk]
      exact (Finset.le_sup' (fun j ↦ |c j|) (Finset.mem_univ k)).trans (le_max_right _ _)
  · rw [P.assemblePiecewiseConst_of_notMem_Icc v₀ c htIcc, abs_zero]
    exact (abs_nonneg v₀).trans (le_max_left _ _)

/-- Interval integrability of `assemblePiecewiseConst` on any interval $[a, b]$. -/
theorem intervalIntegrable_assemblePiecewiseConst (P : TimePartition T) (v₀ : ℝ)
    (c : Fin P.N → ℝ) (a b : ℝ) :
    IntervalIntegrable (P.assemblePiecewiseConst v₀ c) volume a b :=
  intervalIntegrable_of_measurable_bound (P.measurable_assemblePiecewiseConst v₀ c)
    (P.abs_assemblePiecewiseConst_le v₀ c) a b

/-- Piecewise-constant mesh-step function $\tau : \mathbb{R} \to \mathbb{R}$, equal to $\tau_k$ on
each cell $J_k = (t_k, t_{k+1}]$, to $\tau_0$ at $t = 0$, and to $0$ outside $[0, T]$. -/
noncomputable def meshStepFun (P : TimePartition T) : ℝ → ℝ :=
  P.assemblePiecewiseConst (P.step ⟨0, P.N_pos⟩) P.step

/-- Unfolding lemma for `TimePartition.meshStepFun`. -/
theorem meshStepFun_def (P : TimePartition T) :
    P.meshStepFun = P.assemblePiecewiseConst (P.step ⟨0, P.N_pos⟩) P.step := rfl

/-- Evaluation of `meshStepFun` at $t = 0$. -/
@[simp]
theorem meshStepFun_zero (P : TimePartition T) : P.meshStepFun 0 = P.step ⟨0, P.N_pos⟩ :=
  P.assemblePiecewiseConst_zero _ _

/-- Evaluation of `meshStepFun` on the $k$-th cell $J_k$: $\tau(t) = \tau_k$. -/
theorem meshStepFun_of_mem_cell (P : TimePartition T) {k : Fin P.N} {t : ℝ}
    (ht : t ∈ P.cell k) : P.meshStepFun t = P.step k := P.assemblePiecewiseConst_of_mem_cell _ _ ht

/-- Outside $[0, T]$, `meshStepFun` vanishes. -/
theorem meshStepFun_of_notMem_Icc (P : TimePartition T) {t : ℝ} (ht : t ∉ Set.Icc 0 T) :
    P.meshStepFun t = 0 := P.assemblePiecewiseConst_of_notMem_Icc _ _ ht

/-- Global nonnegativity of `meshStepFun`. -/
theorem meshStepFun_nonneg (P : TimePartition T) (t : ℝ) : 0 ≤ P.meshStepFun t := by
  by_cases htIcc : t ∈ Set.Icc 0 T
  · rcases P.mem_Icc_cases htIcc with rfl | ⟨k, hk⟩
    · rw [P.meshStepFun_zero]; exact (P.step_pos _).le
    · rw [P.meshStepFun_of_mem_cell hk]; exact (P.step_pos k).le
  · rw [P.meshStepFun_of_notMem_Icc htIcc]

/-- Global upper bound $\tau(t) \le \tau_{\max}$ for `meshStepFun`. -/
theorem meshStepFun_le_maxStep (P : TimePartition T) (t : ℝ) : P.meshStepFun t ≤ P.maxStep := by
  by_cases htIcc : t ∈ Set.Icc 0 T
  · rcases P.mem_Icc_cases htIcc with rfl | ⟨k, hk⟩
    · rw [P.meshStepFun_zero]; exact P.step_le_maxStep _
    · rw [P.meshStepFun_of_mem_cell hk]; exact P.step_le_maxStep k
  · rw [P.meshStepFun_of_notMem_Icc htIcc]; exact P.maxStep_pos.le

/-- Strong measurability of `meshStepFun` with respect to any measure on $\mathbb{R}$. -/
theorem aestronglyMeasurable_meshStepFun (P : TimePartition T)
    (μ : Measure ℝ := by volume_tac) : AEStronglyMeasurable P.meshStepFun μ :=
  (P.measurable_assemblePiecewiseConst _ _).aestronglyMeasurable

/-- Interval integrability of `meshStepFun` on any interval $[a, b]$. -/
theorem intervalIntegrable_meshStepFun (P : TimePartition T) (a b : ℝ) :
    IntervalIntegrable P.meshStepFun volume a b :=
  P.intervalIntegrable_assemblePiecewiseConst _ _ a b

/-- Uniform time partition of $[0, T]$ ($T > 0$) into $N \ge 1$ equal cells of length $T / N$. -/
noncomputable def uniformTimePartition (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    TimePartition T where
  N := N
  N_pos := by exact hN
  nodes j := (j : ℝ) * T / (N : ℝ)
  nodes_zero := by simp
  nodes_last := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [Fin.val_last]; field_simp [hN0]
  strictMono_nodes i j hij := by
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hT) (Nat.cast_pos.mpr hN)

/-- Cell count of `uniformTimePartition`. -/
@[simp]
theorem uniformTimePartition_N (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    (uniformTimePartition T hT N hN).N = N := rfl

/-- Node coordinates of `uniformTimePartition`. -/
@[simp]
theorem uniformTimePartition_nodes (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (j : Fin (N + 1)) :
    (uniformTimePartition T hT N hN).nodes j = (j : ℝ) * T / (N : ℝ) := rfl

/-- Every cell of `uniformTimePartition` has constant step $T / N$. -/
@[simp]
theorem uniformTimePartition_step (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) (k : Fin N) :
    (uniformTimePartition T hT N hN).step k = T / (N : ℝ) := by
  change ((k.succ : Fin (N + 1)) : ℝ) * T / (N : ℝ) -
    ((k.castSucc : Fin (N + 1)) : ℝ) * T / (N : ℝ) = T / (N : ℝ)
  rw [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- Maximum step of `uniformTimePartition` equals $T / N$. -/
@[simp]
theorem uniformTimePartition_maxStep (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    (uniformTimePartition T hT N hN).maxStep = T / (N : ℝ) :=
  le_antisymm ((maxStep_le_iff _).mpr fun k ↦ (uniformTimePartition_step T hT N hN k).le)
    (by simpa [uniformTimePartition_step] using
      (uniformTimePartition T hT N hN).step_le_maxStep ⟨0, hN⟩)

/-- Initial uniform clinical time mesh $J_\tau^0$ on $[0, 363]$ with $363$ unit-day cells and
$364$ nodes ($t_j = j$ for $0 \le j \le 363$). -/
noncomputable def initialClinicalMesh : TimePartition 363 :=
  uniformTimePartition 363 (by norm_num) 363 (by norm_num)

/-- Number of subintervals in `initialClinicalMesh` is $363$. -/
@[simp] theorem initialClinicalMesh_N : initialClinicalMesh.N = 363 := rfl

/-- Every cell of `initialClinicalMesh` has unit step $\tau_k = 1$. -/
@[simp] theorem initialClinicalMesh_step (k : Fin 363) : initialClinicalMesh.step k = 1 := by
  simp [initialClinicalMesh]

/-- Maximum step of `initialClinicalMesh` is $1$. -/
@[simp] theorem initialClinicalMesh_maxStep : initialClinicalMesh.maxStep = 1 := by
  simp [initialClinicalMesh]

/-- Restriction of interval integrability from $[0, T]$ to any cell $[t_k, t_{k+1}]$. -/
theorem intervalIntegrable_cell_of_Icc (P : TimePartition T) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 T) (k : Fin P.N) :
    IntervalIntegrable g volume (P.nodes k.castSucc) (P.nodes k.succ) := by
  refine hg.mono_set ?_
  rw [Set.uIcc_of_le (P.nodes_castSucc_lt_succ k).le, Set.uIcc_of_le P.pos_horizon.le]
  exact Set.Icc_subset_Icc (P.nodes_mem_Icc k.castSucc).1 (P.nodes_mem_Icc k.succ).2

/-- Interval integrability on $[0, T]$ is equivalent to cellwise interval integrability. -/
theorem intervalIntegrable_iff_forall_cell (P : TimePartition T) {g : ℝ → ℝ} :
    IntervalIntegrable g volume 0 T ↔
      ∀ k : Fin P.N, IntervalIntegrable g volume (P.nodes k.castSucc) (P.nodes k.succ) := by
  refine ⟨P.intervalIntegrable_cell_of_Icc, fun hcell ↦ ?_⟩
  suffices h : ∀ (n : ℕ) (hn : n ≤ P.N),
      IntervalIntegrable g volume 0 (P.nodes ⟨n, Nat.lt_succ_of_le hn⟩) by
    have hlast : (⟨P.N, Nat.lt_succ_self P.N⟩ : Fin (P.N + 1)) = Fin.last P.N := rfl
    simpa only [hlast, P.nodes_last] using h P.N le_rfl
  intro n; induction n with
  | zero =>
    intro _
    have hz : (⟨0, Nat.succ_pos P.N⟩ : Fin (P.N + 1)) = 0 := rfl
    simpa only [hz, P.nodes_zero] using IntervalIntegrable.refl
  | succ m ih =>
    intro hm; exact (ih (Nat.lt_of_succ_le hm).le).trans (hcell ⟨m, Nat.lt_of_succ_le hm⟩)

/-- Cellwise decomposition of an interval integral on $[0, T]$ across the partition $J_\tau$:
$\int_0^T g(t)\,dt = \sum_{k=0}^{N-1} \int_{t_k}^{t_{k+1}} g(t)\,dt$. -/
theorem integral_eq_sum_cell (P : TimePartition T) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 T) :
    ∫ t in (0 : ℝ)..T, g t =
      ∑ k : Fin P.N, ∫ t in P.nodes k.castSucc..P.nodes k.succ, g t := by
  let f : ℕ → ℝ := fun i ↦ if h : i < P.N + 1 then P.nodes ⟨i, h⟩ else T
  have hf_eq : ∀ (i : ℕ) (hi : i < P.N + 1), f i = P.nodes ⟨i, hi⟩ := fun i hi ↦ by
    simp only [f, hi, ↓reduceDIte]
  have hf_int : ∀ i < P.N, IntervalIntegrable g volume (f i) (f (i + 1)) := fun i hi ↦ by
    rw [hf_eq i (Nat.lt_succ_of_lt hi), hf_eq (i + 1) (Nat.add_lt_add_right hi 1)]
    exact P.intervalIntegrable_cell_of_Icc hg ⟨i, hi⟩
  have hadj := intervalIntegral.sum_integral_adjacent_intervals hf_int
  have hf0 : f 0 = 0 := (hf_eq 0 (Nat.succ_pos P.N)).trans P.nodes_zero
  have hfN : f P.N = T := (hf_eq P.N (Nat.lt_succ_self P.N)).trans P.nodes_last
  rw [hf0, hfN] at hadj
  have hsum : ∑ k : Fin P.N, ∫ t in P.nodes k.castSucc..P.nodes k.succ, g t =
      ∑ k : Fin P.N, ∫ t in f k.1..f (k.1 + 1), g t :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hf_eq k.1 (Nat.lt_succ_of_lt k.2), hf_eq (k.1 + 1) (Nat.add_lt_add_right k.2 1)]; rfl
  rw [← hadj, hsum, Fin.sum_univ_eq_sum_range (fun i ↦ ∫ t in f i..f (i + 1), g t) P.N]

/-! ### 2. Broken $P^0$ Finite-Element Spaces $V_\tau^E$, $V_\tau^u$, $V_\tau^\lambda$ and Jumps -/

/-- A function $v : \mathbb{R} \to \mathbb{R}$ is broken $P^0$ (piecewise constant) on $P$ when
its restriction to each half-open cell $J_k = (t_k, t_{k+1}]$ is constant. -/
def IsPiecewiseConstOn (P : TimePartition T) (v : ℝ → ℝ) : Prop :=
  ∀ k : Fin P.N, ∃ c : ℝ, ∀ t ∈ P.cell k, v t = c

/-- Unfolding lemma for `TimePartition.IsPiecewiseConstOn`. -/
theorem isPiecewiseConstOn_def (P : TimePartition T) (v : ℝ → ℝ) :
    P.IsPiecewiseConstOn v ↔ ∀ k : Fin P.N, ∃ c : ℝ, ∀ t ∈ P.cell k, v t = c := Iff.rfl

/-- Explicit choice-free cell-value extractor evaluating $v$ at the right node $t_{k+1} \in J_k$. -/
noncomputable def cellValue (P : TimePartition T) (v : ℝ → ℝ) (k : Fin P.N) : ℝ :=
  v (P.nodes k.succ)

/-- Unfolding lemma for `TimePartition.cellValue`. -/
theorem cellValue_def (P : TimePartition T) (v : ℝ → ℝ) (k : Fin P.N) :
    P.cellValue v k = v (P.nodes k.succ) := rfl

/-- On any cell $J_k$, a broken $P^0$ function $v$ takes the value `P.cellValue v k`. -/
theorem IsPiecewiseConstOn.apply_eq_cellValue_of_mem_cell {P : TimePartition T} {v : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) {k : Fin P.N} {t : ℝ} (ht : t ∈ P.cell k) :
    v t = P.cellValue v k := by
  obtain ⟨c, hc⟩ := hv k
  rw [hc t ht, cellValue, hc (P.nodes k.succ) (P.nodes_succ_mem_cell k)]

/-- Choice-free characterization of `IsPiecewiseConstOn` via `cellValue`. -/
@[grind =]
theorem isPiecewiseConstOn_iff (P : TimePartition T) (v : ℝ → ℝ) :
    P.IsPiecewiseConstOn v ↔ ∀ k : Fin P.N, ∀ t ∈ P.cell k, v t = P.cellValue v k :=
  ⟨fun hv _ _ ht ↦ hv.apply_eq_cellValue_of_mem_cell ht, fun h k ↦ ⟨P.cellValue v k, h k⟩⟩

/-- Constant functions are broken $P^0$ on every time partition. -/
theorem isPiecewiseConstOn_const (P : TimePartition T) (c : ℝ) :
    P.IsPiecewiseConstOn (fun _ ↦ c) := fun _ ↦ ⟨c, fun _ _ ↦ rfl⟩

/-- The zero function is broken $P^0$ on every time partition. -/
theorem isPiecewiseConstOn_zero (P : TimePartition T) : P.IsPiecewiseConstOn 0 :=
  P.isPiecewiseConstOn_const 0

/-- Sum closure of `IsPiecewiseConstOn`. -/
theorem IsPiecewiseConstOn.add {P : TimePartition T} {v w : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) (hw : P.IsPiecewiseConstOn w) :
    P.IsPiecewiseConstOn (v + w) := fun k ↦
  ⟨P.cellValue v k + P.cellValue w k, fun _ ht ↦ by
    simp [hv.apply_eq_cellValue_of_mem_cell ht, hw.apply_eq_cellValue_of_mem_cell ht]⟩

/-- Negation closure of `IsPiecewiseConstOn`. -/
theorem IsPiecewiseConstOn.neg {P : TimePartition T} {v : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) : P.IsPiecewiseConstOn (-v) := fun k ↦
  ⟨-P.cellValue v k, fun _ ht ↦ by simp [hv.apply_eq_cellValue_of_mem_cell ht]⟩

/-- Difference closure of `IsPiecewiseConstOn`. -/
theorem IsPiecewiseConstOn.sub {P : TimePartition T} {v w : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) (hw : P.IsPiecewiseConstOn w) :
    P.IsPiecewiseConstOn (v - w) := fun k ↦
  ⟨P.cellValue v k - P.cellValue w k, fun _ ht ↦ by
    simp [hv.apply_eq_cellValue_of_mem_cell ht, hw.apply_eq_cellValue_of_mem_cell ht]⟩

/-- Scalar-multiplication closure of `IsPiecewiseConstOn`. -/
theorem IsPiecewiseConstOn.smul {P : TimePartition T} (c : ℝ) {v : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) : P.IsPiecewiseConstOn (c • v) := fun k ↦
  ⟨c * P.cellValue v k, fun _ ht ↦ by
    simp [Pi.smul_apply, smul_eq_mul, hv.apply_eq_cellValue_of_mem_cell ht]⟩

/-- Pointwise product closure of `IsPiecewiseConstOn`. -/
theorem IsPiecewiseConstOn.mul {P : TimePartition T} {v w : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) (hw : P.IsPiecewiseConstOn w) :
    P.IsPiecewiseConstOn (fun t ↦ v t * w t) := fun k ↦
  ⟨P.cellValue v k * P.cellValue w k, fun _ ht ↦ by
    simp [hv.apply_eq_cellValue_of_mem_cell ht, hw.apply_eq_cellValue_of_mem_cell ht]⟩

/-- Natural-power closure of `IsPiecewiseConstOn`. -/
theorem IsPiecewiseConstOn.pow {P : TimePartition T} {v : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) (n : ℕ) : P.IsPiecewiseConstOn (fun t ↦ v t ^ n) := fun k ↦
  ⟨P.cellValue v k ^ n, fun _ ht ↦ by simp [hv.apply_eq_cellValue_of_mem_cell ht]⟩

/-- Pointwise absolute-value closure of `IsPiecewiseConstOn`. -/
theorem IsPiecewiseConstOn.abs {P : TimePartition T} {v : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) : P.IsPiecewiseConstOn (fun t ↦ |v t|) := fun k ↦
  ⟨|P.cellValue v k|, fun _ ht ↦ by simp [hv.apply_eq_cellValue_of_mem_cell ht]⟩

/-- Every assembled function satisfies `IsPiecewiseConstOn`. -/
theorem isPiecewiseConstOn_assemblePiecewiseConst (P : TimePartition T) (v₀ : ℝ)
    (c : Fin P.N → ℝ) : P.IsPiecewiseConstOn (P.assemblePiecewiseConst v₀ c) :=
  fun k ↦ ⟨c k, fun _ ht ↦ P.assemblePiecewiseConst_of_mem_cell v₀ c ht⟩

/-- Extracting `cellValue` from `assemblePiecewiseConst` recovers `c`. -/
@[simp]
theorem cellValue_assemblePiecewiseConst (P : TimePartition T) (v₀ : ℝ) (c : Fin P.N → ℝ)
    (k : Fin P.N) : P.cellValue (P.assemblePiecewiseConst v₀ c) k = c k :=
  P.assemblePiecewiseConst_nodes_succ v₀ c k

/-- The mesh-step function `P.meshStepFun` is broken $P^0$ on $P$. -/
theorem isPiecewiseConstOn_meshStepFun (P : TimePartition T) :
    P.IsPiecewiseConstOn P.meshStepFun := P.isPiecewiseConstOn_assemblePiecewiseConst _ _

/-- Cell value of `0`. -/
@[simp] theorem cellValue_zero (P : TimePartition T) (k : Fin P.N) : P.cellValue 0 k = 0 := rfl

/-- Cell value of a constant function. -/
@[simp] theorem cellValue_const (P : TimePartition T) (c : ℝ) (k : Fin P.N) :
    P.cellValue (fun _ ↦ c) k = c := rfl

/-- Subtraction law for `cellValue`. -/
@[simp] theorem cellValue_sub (P : TimePartition T) (v w : ℝ → ℝ) (k : Fin P.N) :
    P.cellValue (v - w) k = P.cellValue v k - P.cellValue w k := rfl

/-- Product law for `cellValue`. -/
@[simp] theorem cellValue_mul (P : TimePartition T) (v w : ℝ → ℝ) (k : Fin P.N) :
    P.cellValue (fun t ↦ v t * w t) k = P.cellValue v k * P.cellValue w k := rfl

/-- Power law for `cellValue`. -/
@[simp] theorem cellValue_pow (P : TimePartition T) (v : ℝ → ℝ) (n : ℕ) (k : Fin P.N) :
    P.cellValue (fun t ↦ v t ^ n) k = P.cellValue v k ^ n := rfl

/-- Cell value of `meshStepFun` on $J_k$ equals `P.step k`. -/
@[simp] theorem cellValue_meshStepFun (P : TimePartition T) (k : Fin P.N) :
    P.cellValue P.meshStepFun k = P.step k := P.cellValue_assemblePiecewiseConst _ _ k

/-- Broken $P^0$ control finite-element submodule $V_\tau^E \le (\mathbb{R} \to \mathbb{R})$. -/
def piecewiseConstSpace (P : TimePartition T) : Submodule ℝ (ℝ → ℝ) where
  carrier := {v | P.IsPiecewiseConstOn v}
  zero_mem' := by exact P.isPiecewiseConstOn_zero
  add_mem' ha hb := by exact ha.add hb
  smul_mem' c _ hv := by exact hv.smul c

/-- Membership in `piecewiseConstSpace` is `IsPiecewiseConstOn`. -/
@[simp, grind =]
theorem mem_piecewiseConstSpace_iff (P : TimePartition T) {v : ℝ → ℝ} :
    v ∈ P.piecewiseConstSpace ↔ P.IsPiecewiseConstOn v := Iff.rfl

/-- Scalar broken $P^0$ subset pinned at $t = 0$ to $u_0$. -/
def initialPinnedPiecewiseConstSet (P : TimePartition T) (u₀ : ℝ) : Set (ℝ → ℝ) :=
  {u | P.IsPiecewiseConstOn u ∧ u 0 = u₀}

/-- Membership characterization for `initialPinnedPiecewiseConstSet`. -/
@[simp, grind =]
theorem mem_initialPinnedPiecewiseConstSet_iff (P : TimePartition T) (u₀ : ℝ) {u : ℝ → ℝ} :
    u ∈ P.initialPinnedPiecewiseConstSet u₀ ↔ P.IsPiecewiseConstOn u ∧ u 0 = u₀ := Iff.rfl

/-- Scalar broken $P^0$ submodule pinned to $0$ at the terminal horizon $t = T$. -/
def terminalZeroPiecewiseConstSpace (P : TimePartition T) : Submodule ℝ (ℝ → ℝ) where
  carrier := {lam | P.IsPiecewiseConstOn lam ∧ lam T = 0}
  zero_mem' := by exact ⟨P.isPiecewiseConstOn_zero, rfl⟩
  add_mem' ha hb := by exact ⟨ha.1.add hb.1, by simp [ha.2, hb.2]⟩
  smul_mem' c _ ha := by exact ⟨ha.1.smul c, by simp [ha.2]⟩

/-- Membership characterization for `terminalZeroPiecewiseConstSpace`. -/
@[simp, grind =]
theorem mem_terminalZeroPiecewiseConstSpace_iff (P : TimePartition T) {lam : ℝ → ℝ} :
    lam ∈ P.terminalZeroPiecewiseConstSpace ↔ P.IsPiecewiseConstOn lam ∧ lam T = 0 := Iff.rfl

/-- Three-component broken $P^0$ state trial set $V_\tau^u$ pinned at $u(0) = u_0$. -/
def stateFEMSet (P : TimePartition T) (u₀ : Fin 3 → ℝ) : Set (ℝ → Fin 3 → ℝ) :=
  {u | (∀ j : Fin 3, P.IsPiecewiseConstOn (fun t ↦ u t j)) ∧ u 0 = u₀}

/-- Membership characterization for `stateFEMSet`. -/
@[simp, grind =]
theorem mem_stateFEMSet_iff (P : TimePartition T) (u₀ : Fin 3 → ℝ) {u : ℝ → Fin 3 → ℝ} :
    u ∈ P.stateFEMSet u₀ ↔
      (∀ j : Fin 3, P.IsPiecewiseConstOn (fun t ↦ u t j)) ∧ u 0 = u₀ := Iff.rfl

/-- Non-emptiness witness for `stateFEMSet` on any initial state $u_0 \in \mathbb{R}^3$. -/
theorem stateFEMSet_nonempty (P : TimePartition T) (u₀ : Fin 3 → ℝ) :
    (P.stateFEMSet u₀).Nonempty := ⟨fun _ j ↦ u₀ j, fun j ↦ P.isPiecewiseConstOn_const (u₀ j), rfl⟩

/-- Three-component broken $P^0$ adjoint submodule $V_\tau^\lambda$ pinned at $\lambda(T) = 0$. -/
def adjointFEMSpace (P : TimePartition T) : Submodule ℝ (ℝ → Fin 3 → ℝ) where
  carrier := {lam | (∀ j : Fin 3, P.IsPiecewiseConstOn (fun t ↦ lam t j)) ∧ lam T = 0}
  zero_mem' := by exact ⟨fun _ ↦ P.isPiecewiseConstOn_zero, rfl⟩
  add_mem' ha hb := by exact ⟨fun j ↦ (ha.1 j).add (hb.1 j), by simp [ha.2, hb.2]⟩
  smul_mem' c _ ha := by exact ⟨fun j ↦ (ha.1 j).smul c, by simp [ha.2]⟩

/-- Membership characterization for `adjointFEMSpace`. -/
@[simp, grind =]
theorem mem_adjointFEMSpace_iff (P : TimePartition T) {lam : ℝ → Fin 3 → ℝ} :
    lam ∈ P.adjointFEMSpace ↔
      (∀ j : Fin 3, P.IsPiecewiseConstOn (fun t ↦ lam t j)) ∧ lam T = 0 := Iff.rfl

/-- Combined all-at-once finite-element product set $U_\tau = V_\tau^u \times V_\tau^\lambda \times
V_\tau^E$. -/
def allAtOnceFEMSet (P : TimePartition T) (u₀ : Fin 3 → ℝ) :
    Set ((ℝ → Fin 3 → ℝ) × (ℝ → Fin 3 → ℝ) × (ℝ → ℝ)) :=
  P.stateFEMSet u₀ ×ˢ (P.adjointFEMSpace : Set (ℝ → Fin 3 → ℝ)) ×ˢ
    (P.piecewiseConstSpace : Set (ℝ → ℝ))

/-- Every broken $P^0$ function $v$ coincides on $[0, T]$ with its canonical reassembly from
$v(0)$ and `P.cellValue v`. -/
theorem IsPiecewiseConstOn.eqOn_Icc_assemblePiecewiseConst {P : TimePartition T} {v : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) :
    Set.EqOn v (P.assemblePiecewiseConst (v 0) (P.cellValue v)) (Set.Icc 0 T) := fun t ht ↦ by
  rcases P.mem_Icc_cases ht with rfl | ⟨k, hk⟩
  · rw [P.assemblePiecewiseConst_zero]
  · rw [hv.apply_eq_cellValue_of_mem_cell hk, P.assemblePiecewiseConst_of_mem_cell _ _ hk]

/-- Every broken $P^0$ function $v$ belongs to $L^p((0, T])$ for all $p \in [0, \infty]$. -/
theorem IsPiecewiseConstOn.memLp {P : TimePartition T} {v : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) (p : ℝ≥0∞) :
    MemLp v p (volume.restrict (Set.Ioc 0 T)) := by
  let M := max |v 0|
    (Finset.univ.sup' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩ fun k ↦ |P.cellValue v k|)
  have hw_top : MemLp (P.assemblePiecewiseConst (v 0) (P.cellValue v)) ⊤
      (volume.restrict (Set.Ioc 0 T)) :=
    memLp_top_of_bound (P.measurable_assemblePiecewiseConst _ _).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; exact P.abs_assemblePiecewiseConst_le (v 0) (P.cellValue v) t)
  refine (hw_top.mono_exponent le_top).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (hv.eqOn_Icc_assemblePiecewiseConst (Set.Ioc_subset_Icc_self ht)).symm

/-- Every broken $P^0$ function $v$ is interval integrable on $[0, T]$. -/
theorem IsPiecewiseConstOn.intervalIntegrable {P : TimePartition T} {v : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) : IntervalIntegrable v volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le P.pos_horizon.le).mpr <|
    (hv.memLp 1).integrable le_rfl

/-- Exact quadrature formula for a broken $P^0$ function on $[0, T]$:
$\int_0^T v(t)\,dt = \sum_{k=0}^{N-1} \tau_k v(t_{k+1})$. -/
theorem integral_of_isPiecewiseConstOn {P : TimePartition T} {v : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) :
    ∫ t in (0 : ℝ)..T, v t = ∑ k : Fin P.N, P.step k * P.cellValue v k := by
  rw [P.integral_eq_sum_cell hv.intervalIntegrable]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∫ t in P.nodes k.castSucc..P.nodes k.succ, v t =
      ∫ _ in P.nodes k.castSucc..P.nodes k.succ, P.cellValue v k := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    exact hv.apply_eq_cellValue_of_mem_cell (P.uIoc_nodes_eq_cell k ▸ ht)
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, P.step_def]

/-- Exact $L^2$ inner-product quadrature for two broken $P^0$ functions on $[0, T]$. -/
theorem integral_mul_of_isPiecewiseConstOn {P : TimePartition T} {v w : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) (hw : P.IsPiecewiseConstOn w) :
    ∫ t in (0 : ℝ)..T, v t * w t =
      ∑ k : Fin P.N, P.step k * (P.cellValue v k * P.cellValue w k) :=
  integral_of_isPiecewiseConstOn (hv.mul hw)

/-- Exact squared $L^2$-norm quadrature for a broken $P^0$ function on $[0, T]$. -/
theorem integral_sq_of_isPiecewiseConstOn {P : TimePartition T} {v : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) :
    ∫ t in (0 : ℝ)..T, v t ^ 2 = ∑ k : Fin P.N, P.step k * P.cellValue v k ^ 2 :=
  integral_of_isPiecewiseConstOn (hv.pow 2)

/-- Exact quadrature for the step-weighted $L^2$ energy $\int_0^T (\tau(t) v(t))^2\,dt =
\sum_k \tau_k^3 v(t_{k+1})^2$. -/
theorem integral_meshStepFun_mul_sq_of_isPiecewiseConstOn {P : TimePartition T} {v : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) :
    ∫ t in (0 : ℝ)..T, (P.meshStepFun t * v t) ^ 2 =
      ∑ k : Fin P.N, P.step k ^ 3 * P.cellValue v k ^ 2 := by
  rw [integral_sq_of_isPiecewiseConstOn (P.isPiecewiseConstOn_meshStepFun.mul hv)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cellValue_mul, cellValue_meshStepFun]; ring

/-- For a constant function $v \equiv c$, $\|\tau c\|_{L^2(0, T)} \le \tau_{\max} |c| \sqrt{T}$. -/
theorem sqrt_integral_meshStepFun_mul_const_sq_le (P : TimePartition T) (c : ℝ) :
    Real.sqrt (∫ t in (0 : ℝ)..T, (P.meshStepFun t * c) ^ 2) ≤
      P.maxStep * |c| * Real.sqrt T := by
  have hle : ∫ t in (0 : ℝ)..T, (P.meshStepFun t * c) ^ 2 ≤
      (P.maxStep * |c| * Real.sqrt T) ^ 2 := by
    rw [integral_meshStepFun_mul_sq_of_isPiecewiseConstOn (P.isPiecewiseConstOn_const c)]
    have hsum : ∑ k : Fin P.N, P.step k ^ 3 * P.cellValue (fun _ ↦ c) k ^ 2 ≤
        ∑ k : Fin P.N, P.step k * (P.maxStep ^ 2 * c ^ 2) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [cellValue_const]
      have hst : P.step k ^ 2 ≤ P.maxStep ^ 2 :=
        pow_le_pow_left₀ (P.step_pos k).le (P.step_le_maxStep k) 2
      calc P.step k ^ 3 * c ^ 2 = P.step k * (P.step k ^ 2 * c ^ 2) := by ring
        _ ≤ P.step k * (P.maxStep ^ 2 * c ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hst (sq_nonneg c)) (P.step_pos k).le
    refine hsum.trans_eq ?_
    rw [← Finset.sum_mul, P.sum_step, mul_pow, mul_pow, sq_abs, Real.sq_sqrt P.pos_horizon.le]
    ring
  have hpos : 0 ≤ P.maxStep * |c| * Real.sqrt T :=
    mul_nonneg (mul_nonneg P.maxStep_pos.le (abs_nonneg c)) (Real.sqrt_nonneg T)
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hpos)

/-- Exact evaluation of $\|\tau c\|_{L^2(0, T)}$ on a uniform mesh with $K$ cells:
$\sqrt{\int_0^T (\tau(t) c)^2\,dt} = (T / K) |c| \sqrt{T}$. -/
@[simp]
theorem sqrt_integral_meshStepFun_mul_const_sq_uniform (T : ℝ) (hT : 0 < T) (K : ℕ)
    (hK : 0 < K) (c : ℝ) :
    Real.sqrt (∫ t in (0 : ℝ)..T, ((uniformTimePartition T hT K hK).meshStepFun t * c) ^ 2) =
      (T / (K : ℝ)) * |c| * Real.sqrt T := by
  let U := uniformTimePartition T hT K hK
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have heq : ∫ t in (0 : ℝ)..T, (U.meshStepFun t * c) ^ 2 =
      ((T / (K : ℝ)) * |c| * Real.sqrt T) ^ 2 := by
    rw [integral_meshStepFun_mul_sq_of_isPiecewiseConstOn (U.isPiecewiseConstOn_const c)]
    have hcongr : ∑ k : Fin U.N, U.step k ^ 3 * U.cellValue (fun _ ↦ c) k ^ 2 =
        ∑ _ : Fin U.N, (T / (K : ℝ)) ^ 3 * c ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [U.cellValue_const c k, uniformTimePartition_step T hT K hK k]
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, uniformTimePartition_N,
      nsmul_eq_mul, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hT.le]
    field_simp [hK0]
  rw [heq, Real.sqrt_sq (by positivity)]

/-- Interior interface jump $[v]_i = v|_{J_{i+1}} - v|_{J_i}$ across the interior node
$t_{i+1}$ for $i \in \mathrm{Fin}(N - 1)$. -/
noncomputable def interfaceJump (P : TimePartition T) (v : ℝ → ℝ) (i : Fin (P.N - 1)) : ℝ :=
  P.cellValue v ⟨i.1 + 1, by omega⟩ - P.cellValue v ⟨i.1, by omega⟩

/-- Unfolding lemma for `TimePartition.interfaceJump`. -/
theorem interfaceJump_def (P : TimePartition T) (v : ℝ → ℝ) (i : Fin (P.N - 1)) :
    P.interfaceJump v i =
      P.cellValue v ⟨i.1 + 1, by omega⟩ - P.cellValue v ⟨i.1, by omega⟩ := rfl

/-- Discrete interface-jump $L^2$-norm sum $\sum_{i=0}^{N-2} \sqrt{\tau_i}\,|[v]_i| =
\sum_{k=1}^{N-1} \|[v]\|_{L^2(J_k)}$. -/
noncomputable def jumpL2Sum (P : TimePartition T) (v : ℝ → ℝ) : ℝ :=
  ∑ i : Fin (P.N - 1), Real.sqrt (P.step ⟨i.1, by omega⟩) * |P.interfaceJump v i|

/-- Unfolding lemma for `TimePartition.jumpL2Sum`. -/
theorem jumpL2Sum_def (P : TimePartition T) (v : ℝ → ℝ) :
    P.jumpL2Sum v =
      ∑ i : Fin (P.N - 1), Real.sqrt (P.step ⟨i.1, by omega⟩) * |P.interfaceJump v i| := rfl

/-- Identification of `jumpL2Sum` with the sum of cell $L^2(J_i)$ norms of $[v]_i$. -/
theorem jumpL2Sum_eq_sum_sqrt_integral (P : TimePartition T) (v : ℝ → ℝ) :
    P.jumpL2Sum v =
      ∑ i : Fin (P.N - 1),
        Real.sqrt (∫ _ in P.nodes (⟨i.1, by omega⟩ : Fin P.N).castSucc..
          P.nodes (⟨i.1, by omega⟩ : Fin P.N).succ, P.interfaceJump v i ^ 2) := by
  rw [jumpL2Sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, ← P.step_def ⟨i.1, by omega⟩,
    Real.sqrt_mul (P.step_pos _).le, Real.sqrt_sq_eq_abs]

/-- Nonnegativity of `jumpL2Sum`. -/
theorem jumpL2Sum_nonneg (P : TimePartition T) (v : ℝ → ℝ) : 0 ≤ P.jumpL2Sum v :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)

/-- Whenever `cellValue v` is constant across all cells, `jumpL2Sum` vanishes. -/
theorem jumpL2Sum_eq_zero_of_all_cellValue_eq (P : TimePartition T) {v : ℝ → ℝ} {c : ℝ}
    (hc : ∀ k : Fin P.N, P.cellValue v k = c) : P.jumpL2Sum v = 0 := by
  simp [jumpL2Sum, interfaceJump, hc]

/-- For a constant function $v \equiv c$, `jumpL2Sum` vanishes. -/
@[simp]
theorem jumpL2Sum_const (P : TimePartition T) (c : ℝ) : P.jumpL2Sum (fun _ ↦ c) = 0 :=
  P.jumpL2Sum_eq_zero_of_all_cellValue_eq fun _ ↦ rfl

/-- For the zero function, `jumpL2Sum` vanishes. -/
@[simp]
theorem jumpL2Sum_zero (P : TimePartition T) : P.jumpL2Sum 0 = 0 := P.jumpL2Sum_const 0

/-- Exact vanishing characterization of `jumpL2Sum`: all cell values of $v$ agree. -/
theorem jumpL2Sum_eq_zero_iff (P : TimePartition T) (v : ℝ → ℝ) :
    P.jumpL2Sum v = 0 ↔ ∀ k : Fin P.N, P.cellValue v k = P.cellValue v ⟨0, P.N_pos⟩ := by
  refine ⟨fun hsum ↦ ?_, fun hc ↦ P.jumpL2Sum_eq_zero_of_all_cellValue_eq hc⟩
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (Real.sqrt_nonneg (P.step ⟨i.1, by omega⟩)) (abs_nonneg (P.interfaceJump v i))).mp
    hsum
  have hall : ∀ i : Fin (P.N - 1), P.interfaceJump v i = 0 := fun i ↦ by
    rcases mul_eq_zero.mp (h0 i (Finset.mem_univ i)) with hs | habs
    · exact absurd hs (Real.sqrt_pos.mpr (P.step_pos ⟨i.1, by omega⟩)).ne'
    · exact abs_eq_zero.mp habs
  intro ⟨k, hk⟩; induction k with
  | zero => rfl
  | succ m ih => exact (sub_eq_zero.mp (hall ⟨m, by omega⟩)).trans (ih (by omega))

/-- Combined discrete residual-mesh factor
$\|\tau v\|_{L^2(0, T)} + \sum_i \|[v]_i\|_{L^2(J_i)}$. -/
noncomputable def discreteMeshIndicator (P : TimePartition T) (v : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..T, (P.meshStepFun t * v t) ^ 2) + P.jumpL2Sum v

/-- Unfolding lemma for `TimePartition.discreteMeshIndicator`. -/
theorem discreteMeshIndicator_def (P : TimePartition T) (v : ℝ → ℝ) :
    P.discreteMeshIndicator v =
      Real.sqrt (∫ t in (0 : ℝ)..T, (P.meshStepFun t * v t) ^ 2) + P.jumpL2Sum v := rfl

/-- Nonnegativity of `discreteMeshIndicator`. -/
theorem discreteMeshIndicator_nonneg (P : TimePartition T) (v : ℝ → ℝ) :
    0 ≤ P.discreteMeshIndicator v := add_nonneg (Real.sqrt_nonneg _) (P.jumpL2Sum_nonneg v)

/-- Vanishing of `discreteMeshIndicator` on `0`. -/
@[simp]
theorem discreteMeshIndicator_zero (P : TimePartition T) : P.discreteMeshIndicator 0 = 0 := by
  simp [discreteMeshIndicator]

/-- Upper bound for `discreteMeshIndicator` on a constant function $v \equiv c$. -/
theorem discreteMeshIndicator_const_le (P : TimePartition T) (c : ℝ) :
    P.discreteMeshIndicator (fun _ ↦ c) ≤ P.maxStep * |c| * Real.sqrt T := by
  rw [discreteMeshIndicator, P.jumpL2Sum_const c, add_zero]
  exact P.sqrt_integral_meshStepFun_mul_const_sq_le c

/-- Exact evaluation of `discreteMeshIndicator` on $v \equiv c$ over a uniform $K$-cell mesh. -/
@[simp]
theorem discreteMeshIndicator_const_uniform (T : ℝ) (hT : 0 < T) (K : ℕ) (hK : 0 < K) (c : ℝ) :
    (uniformTimePartition T hT K hK).discreteMeshIndicator (fun _ ↦ c) =
      (T / (K : ℝ)) * |c| * Real.sqrt T := by
  rw [discreteMeshIndicator, jumpL2Sum_const, add_zero,
    sqrt_integral_meshStepFun_mul_const_sq_uniform]

/-! ### 3. Cell-Average $P^0$ Interpolant $E_\tau^I$ and Poincaré--Wirtinger Bounds -/

/-- Cell-average broken $P^0$ interpolant $E_\tau^I$, equal to $E(0)$ at $t = 0$, to the cell
mean $\fint_{t_k}^{t_{k+1}} E(s)\,ds$ on each cell $J_k = (t_k, t_{k+1}]$, and to $0$ outside
$[0, T]$. -/
noncomputable def cellAverageInterp (P : TimePartition T) (E : ℝ → ℝ) : ℝ → ℝ :=
  P.assemblePiecewiseConst (E 0) fun k ↦ ⨍ s in P.nodes k.castSucc..P.nodes k.succ, E s

/-- Unfolding lemma for `TimePartition.cellAverageInterp`. -/
theorem cellAverageInterp_def (P : TimePartition T) (E : ℝ → ℝ) :
    P.cellAverageInterp E =
      P.assemblePiecewiseConst (E 0) fun k ↦ ⨍ s in P.nodes k.castSucc..P.nodes k.succ, E s := rfl

/-- Evaluation of `cellAverageInterp` at $t = 0$. -/
@[simp]
theorem cellAverageInterp_zero_apply (P : TimePartition T) (E : ℝ → ℝ) :
    P.cellAverageInterp E 0 = E 0 := by
  rw [cellAverageInterp, P.assemblePiecewiseConst_zero]

/-- Evaluation of `cellAverageInterp` on the $k$-th cell $J_k$. -/
theorem cellAverageInterp_of_mem_cell (P : TimePartition T) (E : ℝ → ℝ) {k : Fin P.N} {t : ℝ}
    (ht : t ∈ P.cell k) :
    P.cellAverageInterp E t = ⨍ s in P.nodes k.castSucc..P.nodes k.succ, E s := by
  rw [cellAverageInterp, P.assemblePiecewiseConst_of_mem_cell _ _ ht]

/-- Cell value of `cellAverageInterp E` on $J_k$ is the cell average of $E$. -/
@[simp]
theorem cellValue_cellAverageInterp (P : TimePartition T) (E : ℝ → ℝ) (k : Fin P.N) :
    P.cellValue (P.cellAverageInterp E) k = ⨍ s in P.nodes k.castSucc..P.nodes k.succ, E s := by
  rw [cellAverageInterp, P.cellValue_assemblePiecewiseConst]

/-- The cell-average interpolant $E_\tau^I$ belongs to the broken $P^0$ class. -/
theorem isPiecewiseConstOn_cellAverageInterp (P : TimePartition T) (E : ℝ → ℝ) :
    P.IsPiecewiseConstOn (P.cellAverageInterp E) :=
  P.isPiecewiseConstOn_assemblePiecewiseConst (E 0) _

/-- Pointwise interpolation splitting $E - E_\tau = (E - E_\tau^I) + (E_\tau^I - E_\tau)$. -/
theorem sub_eq_sub_cellAverageInterp_add (P : TimePartition T) (E E_tau : ℝ → ℝ) (t : ℝ) :
    E t - E_tau t = (E t - P.cellAverageInterp E t) + (P.cellAverageInterp E t - E_tau t) := by ring

/-- Idempotence of `cellAverageInterp` on broken $P^0$ functions over $[0, T]$. -/
theorem cellAverageInterp_of_isPiecewiseConstOn_Icc {P : TimePartition T} {v : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    P.cellAverageInterp v t = v t := by
  rcases P.mem_Icc_cases ht with rfl | ⟨k, hk⟩
  · rw [P.cellAverageInterp_zero_apply]
  · rw [P.cellAverageInterp_of_mem_cell v hk, hv.apply_eq_cellValue_of_mem_cell hk,
      interval_average_eq]
    have hcongr : ∫ s in P.nodes k.castSucc..P.nodes k.succ, v s =
        ∫ _ in P.nodes k.castSucc..P.nodes k.succ, P.cellValue v k := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      exact hv.apply_eq_cellValue_of_mem_cell (P.uIoc_nodes_eq_cell k ▸ hs)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, ← P.step_def k,
      inv_mul_cancel_left₀ (P.step_pos k).ne']

/-- Idempotence of `cellAverageInterp` on broken $P^0$ functions over $(0, T]$. -/
theorem cellAverageInterp_of_isPiecewiseConstOn {P : TimePartition T} {v : ℝ → ℝ}
    (hv : P.IsPiecewiseConstOn v) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    P.cellAverageInterp v t = v t :=
  P.cellAverageInterp_of_isPiecewiseConstOn_Icc hv (Set.Ioc_subset_Icc_self ht)

/-- On $[0, T]$, the cell-average interpolant reproduces constant functions identically. -/
theorem cellAverageInterp_const (P : TimePartition T) (c : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : P.cellAverageInterp (fun _ ↦ c) t = c :=
  P.cellAverageInterp_of_isPiecewiseConstOn_Icc (P.isPiecewiseConstOn_const c) ht

/-- Box-constraint preservation: if an interval-integrable function $E$ takes values in $[a, b]$
throughout $[0, T]$, then so does its cell-average interpolant $E_\tau^I$. -/
theorem cellAverageInterp_mem_Icc (P : TimePartition T) {E : ℝ → ℝ} {a b : ℝ}
    (hE : IntervalIntegrable E volume 0 T) (hmem : ∀ t ∈ Set.Icc 0 T, E t ∈ Set.Icc a b)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : P.cellAverageInterp E t ∈ Set.Icc a b := by
  rcases P.mem_Icc_cases ht with rfl | ⟨k, hk⟩
  · rw [P.cellAverageInterp_zero_apply]
    exact hmem 0 ⟨le_rfl, P.pos_horizon.le⟩
  · rw [P.cellAverageInterp_of_mem_cell E hk, interval_average_eq, smul_eq_mul, ← P.step_def k]
    have hab_k : P.nodes k.castSucc ≤ P.nodes k.succ := (P.nodes_castSucc_lt_succ k).le
    have hE_k := P.intervalIntegrable_cell_of_Icc hE k
    have hsub : Set.Icc (P.nodes k.castSucc) (P.nodes k.succ) ⊆ Set.Icc 0 T :=
      Set.Icc_subset_Icc (P.nodes_mem_Icc k.castSucc).1 (P.nodes_mem_Icc k.succ).2
    have hlow := intervalIntegral.integral_mono_on hab_k intervalIntegrable_const hE_k
      fun s hs ↦ (hmem s (hsub hs)).1
    have hhigh := intervalIntegral.integral_mono_on hab_k hE_k intervalIntegrable_const
      fun s hs ↦ (hmem s (hsub hs)).2
    rw [intervalIntegral.integral_const, smul_eq_mul, ← P.step_def k] at hlow hhigh
    have hinv : 0 ≤ (P.step k)⁻¹ := (inv_pos.mpr (P.step_pos k)).le
    exact ⟨(inv_mul_cancel_left₀ (P.step_pos k).ne' a).symm.trans_le
      (mul_le_mul_of_nonneg_left hlow hinv),
      (mul_le_mul_of_nonneg_left hhigh hinv).trans_eq
        (inv_mul_cancel_left₀ (P.step_pos k).ne' b)⟩

/-- Box-constraint preservation for continuous functions on $[0, T]$. -/
theorem cellAverageInterp_mem_Icc_of_continuousOn (P : TimePartition T) {E : ℝ → ℝ} {a b : ℝ}
    (hE : ContinuousOn E (Set.Icc 0 T)) (hmem : ∀ t ∈ Set.Icc 0 T, E t ∈ Set.Icc a b)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : P.cellAverageInterp E t ∈ Set.Icc a b :=
  P.cellAverageInterp_mem_Icc (hE.intervalIntegrable_of_Icc P.pos_horizon.le) hmem ht

/-- Cellwise zero-mean property of the interpolation error $E - E_\tau^I$. -/
theorem integral_sub_cellAverageInterp_cell (P : TimePartition T) {E : ℝ → ℝ}
    (hE : IntervalIntegrable E volume 0 T) (k : Fin P.N) :
    ∫ t in P.nodes k.castSucc..P.nodes k.succ, (E t - P.cellAverageInterp E t) = 0 := by
  set m : ℝ := ⨍ s in P.nodes k.castSucc..P.nodes k.succ, E s
  have hcongr : ∫ t in P.nodes k.castSucc..P.nodes k.succ, (E t - P.cellAverageInterp E t) =
      ∫ t in P.nodes k.castSucc..P.nodes k.succ, (E t - m) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [P.cellAverageInterp_of_mem_cell E (P.uIoc_nodes_eq_cell k ▸ ht)]
  rw [hcongr, intervalIntegral.integral_sub (P.intervalIntegrable_cell_of_Icc hE k)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  simp only [m, interval_average_eq, smul_eq_mul, ← P.step_def k]
  rw [mul_inv_cancel_left₀ (P.step_pos k).ne', sub_self]

/-- $L^2$ Galerkin orthogonality of the cell-average interpolant: $E - E_\tau^I$ is $L^2(0, T)$
orthogonal to every broken $P^0$ function $v \in V_\tau^E$. -/
theorem integral_sub_cellAverageInterp_mul_eq_zero (P : TimePartition T) {E v : ℝ → ℝ}
    (hE : IntervalIntegrable E volume 0 T) (hv : P.IsPiecewiseConstOn v) :
    ∫ t in (0 : ℝ)..T, (E t - P.cellAverageInterp E t) * v t = 0 := by
  have hii : IntervalIntegrable (fun t ↦ (E t - P.cellAverageInterp E t) * v t) volume 0 T := by
    rw [P.intervalIntegrable_iff_forall_cell]; intro k
    let m : ℝ := ⨍ s in P.nodes k.castSucc..P.nodes k.succ, E s
    refine (((P.intervalIntegrable_cell_of_Icc hE k).sub
      (intervalIntegrable_const (c := m))).mul_const (P.cellValue v k)).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have htk : t ∈ P.cell k := P.uIoc_nodes_eq_cell k ▸ ht
    change (E t - m) * P.cellValue v k = (E t - P.cellAverageInterp E t) * v t
    rw [P.cellAverageInterp_of_mem_cell E htk, hv.apply_eq_cellValue_of_mem_cell htk]
  rw [P.integral_eq_sum_cell hii]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hcongr : ∫ t in P.nodes k.castSucc..P.nodes k.succ,
      (E t - P.cellAverageInterp E t) * v t =
      ∫ t in P.nodes k.castSucc..P.nodes k.succ,
        (E t - P.cellAverageInterp E t) * P.cellValue v k := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [hv.apply_eq_cellValue_of_mem_cell (P.uIoc_nodes_eq_cell k ▸ ht)]
  rw [hcongr, intervalIntegral.integral_mul_const, P.integral_sub_cellAverageInterp_cell hE k,
    zero_mul]

/-- $L^2$ Pythagorean identity for the cell-average projection $E_\tau^I$: for every
$E \in L^2((0, T])$ and every broken $P^0$ function $v$,
$\|E - v\|_{L^2}^2 = \|E - E_\tau^I\|_{L^2}^2 + \|E_\tau^I - v\|_{L^2}^2$. -/
theorem integral_sub_sq_eq_pythagorean (P : TimePartition T) {E v : ℝ → ℝ}
    (hE : MemLp E 2 (volume.restrict (Set.Ioc 0 T))) (hv : P.IsPiecewiseConstOn v) :
    ∫ t in (0 : ℝ)..T, (E t - v t) ^ 2 =
      (∫ t in (0 : ℝ)..T, (E t - P.cellAverageInterp E t) ^ 2) +
        ∫ t in (0 : ℝ)..T, (P.cellAverageInterp E t - v t) ^ 2 := by
  have hE_ii : IntervalIntegrable E volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le P.pos_horizon.le).mpr (hE.integrable one_le_two)
  have hEI_pc := P.isPiecewiseConstOn_cellAverageInterp E
  have hdiff_pc := hEI_pc.sub hv
  have hsq1_ii : IntervalIntegrable (fun t ↦ (E t - P.cellAverageInterp E t) ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le P.pos_horizon.le).mpr
      (hE.sub (hEI_pc.memLp 2)).integrable_sq
  have hsq2_ii : IntervalIntegrable (fun t ↦ (P.cellAverageInterp E t - v t) ^ 2) volume 0 T :=
    (hdiff_pc.pow 2).intervalIntegrable
  have hcross_ii : IntervalIntegrable
      (fun t ↦ 2 * ((E t - P.cellAverageInterp E t) * (P.cellAverageInterp E t - v t)))
      volume 0 T := by
    refine IntervalIntegrable.const_mul (P.intervalIntegrable_iff_forall_cell.mpr fun k ↦ ?_) 2
    let m : ℝ := ⨍ s in P.nodes k.castSucc..P.nodes k.succ, E s
    refine (((P.intervalIntegrable_cell_of_Icc hE_ii k).sub
      (intervalIntegrable_const (c := m))).mul_const
      (P.cellValue (P.cellAverageInterp E - v) k)).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have htk : t ∈ P.cell k := P.uIoc_nodes_eq_cell k ▸ ht
    have h1 : E t - P.cellAverageInterp E t = E t - m := by
      rw [P.cellAverageInterp_of_mem_cell E htk]
    have h2 : P.cellAverageInterp E t - v t = P.cellValue (P.cellAverageInterp E - v) k :=
      hdiff_pc.apply_eq_cellValue_of_mem_cell htk
    change (E t - m) * P.cellValue (P.cellAverageInterp E - v) k =
      (E t - P.cellAverageInterp E t) * (P.cellAverageInterp E t - v t)
    rw [h1, h2]
  have hpt : ∀ t, (E t - v t) ^ 2 =
      ((E t - P.cellAverageInterp E t) ^ 2 + (P.cellAverageInterp E t - v t) ^ 2) +
        2 * ((E t - P.cellAverageInterp E t) * (P.cellAverageInterp E t - v t)) := fun _ ↦ by ring
  calc ∫ t in (0 : ℝ)..T, (E t - v t) ^ 2
      = ∫ t in (0 : ℝ)..T,
          (((E t - P.cellAverageInterp E t) ^ 2 + (P.cellAverageInterp E t - v t) ^ 2) +
            2 * ((E t - P.cellAverageInterp E t) * (P.cellAverageInterp E t - v t))) :=
        intervalIntegral.integral_congr fun t _ ↦ hpt t
    _ = (∫ t in (0 : ℝ)..T,
          ((E t - P.cellAverageInterp E t) ^ 2 + (P.cellAverageInterp E t - v t) ^ 2)) +
        ∫ t in (0 : ℝ)..T,
          2 * ((E t - P.cellAverageInterp E t) * (P.cellAverageInterp E t - v t)) :=
        intervalIntegral.integral_add (hsq1_ii.add hsq2_ii) hcross_ii
    _ = (∫ t in (0 : ℝ)..T, (E t - P.cellAverageInterp E t) ^ 2) +
          ∫ t in (0 : ℝ)..T, (P.cellAverageInterp E t - v t) ^ 2 := by
        rw [intervalIntegral.integral_add hsq1_ii hsq2_ii, intervalIntegral.integral_const_mul]
        have horth := P.integral_sub_cellAverageInterp_mul_eq_zero hE_ii hdiff_pc
        simpa only [Pi.sub_apply, mul_zero, add_zero] using
          congrArg (fun z ↦ (∫ t in (0 : ℝ)..T, (E t - P.cellAverageInterp E t) ^ 2) +
            (∫ t in (0 : ℝ)..T, (P.cellAverageInterp E t - v t) ^ 2) + 2 * z) horth

/-- $L^2$ best-approximation minimization property of `cellAverageInterp`. -/
theorem integral_sub_cellAverageInterp_sq_le (P : TimePartition T) {E v : ℝ → ℝ}
    (hE : MemLp E 2 (volume.restrict (Set.Ioc 0 T))) (hv : P.IsPiecewiseConstOn v) :
    ∫ t in (0 : ℝ)..T, (E t - P.cellAverageInterp E t) ^ 2 ≤
      ∫ t in (0 : ℝ)..T, (E t - v t) ^ 2 := by
  rw [P.integral_sub_sq_eq_pythagorean hE hv]
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, (P.cellAverageInterp E t - v t) ^ 2 :=
    intervalIntegral.integral_nonneg P.pos_horizon.le fun t _ ↦ sq_nonneg _
  linarith

/-- $L^2$ Pythagorean identity specialized to continuous functions $E \in C([0, T])$. -/
theorem integral_sub_sq_eq_pythagorean_of_continuousOn (P : TimePartition T) {E v : ℝ → ℝ}
    (hE : ContinuousOn E (Set.Icc 0 T)) (hv : P.IsPiecewiseConstOn v) :
    ∫ t in (0 : ℝ)..T, (E t - v t) ^ 2 =
      (∫ t in (0 : ℝ)..T, (E t - P.cellAverageInterp E t) ^ 2) +
        ∫ t in (0 : ℝ)..T, (P.cellAverageInterp E t - v t) ^ 2 :=
  P.integral_sub_sq_eq_pythagorean
    ((memLp_two_iff_integrable_sq
      ((hE.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).2
      ((hE.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)) hv

/-- Uniform-mesh cell-average projection of an oscillatory mode
$w(t) = c_0 + \alpha \cos(2\pi K t / T)$ collapses on every cell to the constant mean $c_0$. -/
theorem cellValue_cellAverageInterp_oscillatory_cos (T : ℝ) (hT : 0 < T) (K : ℕ) (hK : 0 < K)
    (c₀ α : ℝ) (k : Fin K) :
    let U := uniformTimePartition T hT K hK
    let w : ℝ → ℝ := fun t ↦ c₀ + α * Real.cos (2 * Real.pi * (K : ℝ) * t / T)
    U.cellValue (U.cellAverageInterp w) k = c₀ := by
  intro U w
  let kU : Fin U.N := k
  set freq : ℝ := 2 * Real.pi * (K : ℝ) / T
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hfreq : freq ≠ 0 := by positivity
  let Φ : ℝ → ℝ := fun t ↦ Real.sin (freq * t) / freq
  have hderiv : ∀ t ∈ Set.uIcc (U.nodes kU.castSucc) (U.nodes kU.succ),
      HasDerivAt Φ (Real.cos (freq * t)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s ↦ freq * s) freq t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul freq
    exact (hlin.sin.div_const freq).congr_deriv (by field_simp [hfreq])
  have hcont_cos : ContinuousOn (fun t ↦ Real.cos (freq * t))
      (Set.uIcc (U.nodes kU.castSucc) (U.nodes kU.succ)) := by fun_prop
  have hint_cos : ∫ t in U.nodes kU.castSucc..U.nodes kU.succ, Real.cos (freq * t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_cos.intervalIntegrable]
    have ha : freq * U.nodes kU.castSucc = ((2 * k.1 : ℕ) : ℝ) * Real.pi := by
      change freq * ((uniformTimePartition T hT K hK).nodes k.castSucc) =
        ((2 * k.1 : ℕ) : ℝ) * Real.pi
      rw [uniformTimePartition_nodes, Fin.val_castSucc]
      simp only [freq, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hT.ne', hK_pos.ne']
    have hb : freq * U.nodes kU.succ = ((2 * (k.1 + 1) : ℕ) : ℝ) * Real.pi := by
      change freq * ((uniformTimePartition T hT K hK).nodes k.succ) =
        ((2 * (k.1 + 1) : ℕ) : ℝ) * Real.pi
      rw [uniformTimePartition_nodes, Fin.val_succ]
      simp only [freq, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      field_simp [hT.ne', hK_pos.ne']
    dsimp only [Φ]
    rw [ha, hb, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi, zero_div, sub_self]
  have hw_eq : ∀ t, w t = c₀ + α * Real.cos (freq * t) := fun t ↦ by
    dsimp only [w, freq]
    rw [show 2 * Real.pi * (K : ℝ) * t / T = 2 * Real.pi * (K : ℝ) / T * t by ring]
  change U.cellValue (U.cellAverageInterp w) kU = c₀
  rw [U.cellValue_cellAverageInterp w kU, interval_average_eq,
    intervalIntegral.integral_congr fun s _ ↦ hw_eq s,
    intervalIntegral.integral_add intervalIntegrable_const
      (hcont_cos.intervalIntegrable.const_mul α),
    intervalIntegral.integral_const_mul, hint_cos, mul_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, ← U.step_def kU,
    inv_mul_cancel_left₀ (U.step_pos kU).ne']

/-- Uniform-mesh oscillatory cosine orthogonality and non-vanishing $L^2$ norm: for
$w(t) = c_0 + \alpha \cos(2\pi K t / T)$ on `U := uniformTimePartition T hT K hK`, $w - c_0$ is
$L^2(0, T)$-orthogonal to every broken $P^0$ function $v$, while $\|w - c_0\|_{L^2(0, T)}^2 =
\alpha^2 T / 2$. -/
theorem oscillatory_cos_orthogonal_and_l2_sq (T : ℝ) (hT : 0 < T) (K : ℕ) (hK : 0 < K)
    (c₀ α : ℝ) :
    let U := uniformTimePartition T hT K hK
    let w : ℝ → ℝ := fun t ↦ c₀ + α * Real.cos (2 * Real.pi * (K : ℝ) * t / T)
    (∀ {v : ℝ → ℝ}, U.IsPiecewiseConstOn v → ∫ t in (0 : ℝ)..T, (w t - c₀) * v t = 0) ∧
      ∫ t in (0 : ℝ)..T, (w t - c₀) ^ 2 = α ^ 2 * T / 2 := by
  intro U w; refine ⟨fun {v} hv ↦ ?_, ?_⟩
  · have hw_cont : Continuous w := by fun_prop
    have hcongr : ∫ t in (0 : ℝ)..T, (w t - c₀) * v t =
        ∫ t in (0 : ℝ)..T, (w t - U.cellAverageInterp w t) * v t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      obtain ⟨k, hk⟩ := U.exists_mem_cell_of_mem_Ioc (Set.uIoc_of_le hT.le ▸ ht)
      have hcell := cellValue_cellAverageInterp_oscillatory_cos T hT K hK c₀ α k
      rw [(U.isPiecewiseConstOn_cellAverageInterp w).apply_eq_cellValue_of_mem_cell hk]
      dsimp only [U, w] at hcell ⊢; rw [hcell]
    rw [hcongr]
    exact U.integral_sub_cellAverageInterp_mul_eq_zero (hw_cont.intervalIntegrable 0 T) hv
  · set freq : ℝ := 2 * Real.pi * (K : ℝ) / T
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hfreq : freq ≠ 0 := by positivity
    let Ψ : ℝ → ℝ := fun t ↦ t / 2 + Real.sin (2 * freq * t) / (4 * freq)
    have hderiv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt Ψ (Real.cos (freq * t) ^ 2) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s ↦ 2 * freq * s) (2 * freq) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * freq)
      refine (((hasDerivAt_id' t).div_const 2).add (hlin.sin.div_const (4 * freq))).congr_deriv ?_
      rw [show 2 * freq * t = 2 * (freq * t) by ring, Real.cos_two_mul]
      field_simp [hfreq]; ring
    have hcont : ContinuousOn (fun t ↦ Real.cos (freq * t) ^ 2) (Set.uIcc 0 T) := by fun_prop
    have hint_sq : ∫ t in (0 : ℝ)..T, Real.cos (freq * t) ^ 2 = T / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      have harg : 2 * freq * T = ((4 * K : ℕ) : ℝ) * Real.pi := by
        dsimp only [freq]
        rw [Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hT.ne']
        ring
      dsimp only [Ψ]
      rw [harg, Real.sin_nat_mul_pi]
      simp
    have hpt : ∀ t, (w t - c₀) ^ 2 = α ^ 2 * Real.cos (freq * t) ^ 2 := fun t ↦ by
      dsimp only [w, freq]
      rw [show 2 * Real.pi * (K : ℝ) * t / T = 2 * Real.pi * (K : ℝ) / T * t by ring]; ring
    rw [intervalIntegral.integral_congr fun t _ ↦ hpt t,
      intervalIntegral.integral_const_mul (α ^ 2), hint_sq]; ring

private lemma intervalIntegrable_meshStepFun_mul_sq_of_memLp (P : TimePartition T) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo 0 T))) :
    IntervalIntegrable (fun t ↦ (P.meshStepFun t * g t) ^ 2) volume 0 T := by
  have hg_ii : IntervalIntegrable (fun t ↦ g t ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le P.pos_horizon.le).2 hg.integrable_sq
  refine P.intervalIntegrable_iff_forall_cell.mpr fun k ↦
    ((P.intervalIntegrable_cell_of_Icc hg_ii k).const_mul (P.step k ^ 2)).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [P.meshStepFun_of_mem_cell (P.uIoc_nodes_eq_cell k ▸ ht)]; ring

/-- Sharp cellwise-weighted Poincaré--Wirtinger interpolation inequality in $H^1(0, T)$ (squared
integral form) with optimal constant $(1 / \pi)^2$:
$\int_0^T (u(t) - u_\tau^I(t))^2\,dt \le \frac{1}{\pi^2} \int_0^T (\tau(t) u'(t))^2\,dt$. -/
theorem integral_sub_cellAverageInterp_sq_le_wirtinger_w1p (P : TimePartition T)
    (u : TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    ∫ t in (0 : ℝ)..T,
        (TauCeti.W1p.value u t - P.cellAverageInterp (TauCeti.W1p.value u) t) ^ 2 ≤
      (1 / Real.pi) ^ 2 *
        ∫ t in (0 : ℝ)..T, (P.meshStepFun t * TauCeti.W1p.gradient u t) ^ 2 := by
  let f : ℝ → ℝ := TauCeti.W1p.value u
  let g : ℝ → ℝ := TauCeti.W1p.gradient u
  have hf_memLp : MemLp f 2 (volume.restrict (Set.Ioc 0 T)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]; exact Lp.memLp _
  have hLHS_ii : IntervalIntegrable (fun t ↦ (f t - P.cellAverageInterp f t) ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le P.pos_horizon.le).2
      (hf_memLp.sub ((P.isPiecewiseConstOn_cellAverageInterp f).memLp 2)).integrable_sq
  have hRHS_ii := P.intervalIntegrable_meshStepFun_mul_sq_of_memLp (g := g) (Lp.memLp _)
  change ∫ t in (0 : ℝ)..T, (f t - P.cellAverageInterp f t) ^ 2 ≤
    (1 / Real.pi) ^ 2 * ∫ t in (0 : ℝ)..T, (P.meshStepFun t * g t) ^ 2
  rw [P.integral_eq_sum_cell hLHS_ii, P.integral_eq_sum_cell hRHS_ii, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  set a_k := P.nodes k.castSucc; set b_k := P.nodes k.succ
  have hab_k : a_k < b_k := P.nodes_castSucc_lt_succ k
  have hU_k : (⟨Set.Ioo a_k b_k, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Set.Ioo 0 T, isOpen_Ioo⟩ :=
    P.Ioo_nodes_subset_Ioo k
  let u_k := TauCeti.W1p.restrictL hU_k u
  have hval_ae : (TauCeti.W1p.value u_k : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a_k b_k)] f :=
    TauCeti.W1p.value_restrictL_ae hU_k u
  have hgrad_ae : (TauCeti.W1p.gradient u_k : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a_k b_k)] g :=
    TauCeti.W1p.gradient_restrictL_ae hU_k u
  have hm_eq : (⨍ s in a_k..b_k, (TauCeti.W1p.value u_k : ℝ → ℝ) s) = ⨍ s in a_k..b_k, f s := by
    simp only [interval_average_eq]; congr 1
    rw [intervalIntegral.integral_of_le hab_k.le, intervalIntegral.integral_of_le hab_k.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae hval_ae
  have hL_eq : ∫ t in a_k..b_k, (f t - P.cellAverageInterp f t) ^ 2 =
      ∫ t in a_k..b_k,
        (TauCeti.W1p.value u_k t - ⨍ s in a_k..b_k, (TauCeti.W1p.value u_k : ℝ → ℝ) s) ^ 2 := by
    rw [hm_eq, intervalIntegral.integral_of_le hab_k.le, intervalIntegral.integral_of_le hab_k.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hval_ae, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    rw [ht, P.cellAverageInterp_of_mem_cell f (Set.Ioo_subset_Ioc_self htIoo)]
  have hstep_pull : ∫ t in a_k..b_k, (P.meshStepFun t * g t) ^ 2 =
      (b_k - a_k) ^ 2 * ∫ t in a_k..b_k, TauCeti.W1p.gradient u_k t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab_k.le,
      intervalIntegral.integral_of_le hab_k.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_ae, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    rw [ht, P.meshStepFun_of_mem_cell (Set.Ioo_subset_Ioc_self htIoo), P.step_def]; ring
  rw [hL_eq, hstep_pull, show (1 / Real.pi) ^ 2 * ((b_k - a_k) ^ 2 *
    ∫ t in a_k..b_k, TauCeti.W1p.gradient u_k t ^ 2) =
    ((b_k - a_k) / Real.pi) ^ 2 * ∫ t in a_k..b_k, TauCeti.W1p.gradient u_k t ^ 2 by ring]
  exact TauCeti.W1p.integral_sub_average_sq_le_wirtinger hab_k u_k

private lemma integral_sub_cellAverageInterp_sq_congr_ae (P : TimePartition T)
    {E₁ E₂ : ℝ → ℝ} (hae : E₁ =ᵐ[volume.restrict (Set.Ioo 0 T)] E₂) :
    ∫ t in (0 : ℝ)..T, (E₁ t - P.cellAverageInterp E₁ t) ^ 2 =
      ∫ t in (0 : ℝ)..T, (E₂ t - P.cellAverageInterp E₂ t) ^ 2 := by
  have hm : ∀ k : Fin P.N, (⨍ s in P.nodes k.castSucc..P.nodes k.succ, E₁ s) =
      ⨍ s in P.nodes k.castSucc..P.nodes k.succ, E₂ s := fun k ↦ by
    have hab_k := (P.nodes_castSucc_lt_succ k).le
    simp only [interval_average_eq]; congr 1
    rw [intervalIntegral.integral_of_le hab_k, intervalIntegral.integral_of_le hab_k,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (P.Ioo_nodes_subset_Ioo k) hae)
  rw [intervalIntegral.integral_of_le P.pos_horizon.le,
    intervalIntegral.integral_of_le P.pos_horizon.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
  obtain ⟨k, hk⟩ := P.exists_mem_cell_of_mem_Ioc (Set.Ioo_subset_Ioc_self htIoo)
  rw [ht, P.cellAverageInterp_of_mem_cell E₁ hk, P.cellAverageInterp_of_mem_cell E₂ hk, hm k]

/-- Sharp Poincaré--Wirtinger interpolation inequality for the continuous representative
`TauCeti.W1p.intervalRepresentativeL` of any $u \in H^1(0, T)$. -/
theorem integral_sub_cellAverageInterp_sq_le_wirtinger_intervalRepresentativeL
    (P : TimePartition T) (u : TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    let E : ℝ → ℝ := fun t ↦
      TauCeti.W1p.intervalRepresentativeL P.pos_horizon u (Set.projIcc 0 T P.pos_horizon.le t)
    ∫ t in (0 : ℝ)..T, (E t - P.cellAverageInterp E t) ^ 2 ≤
      (1 / Real.pi) ^ 2 *
        ∫ t in (0 : ℝ)..T, (P.meshStepFun t * TauCeti.W1p.gradient u t) ^ 2 := by
  intro E
  rw [← P.integral_sub_cellAverageInterp_sq_congr_ae
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL P.pos_horizon u)]
  exact P.integral_sub_cellAverageInterp_sq_le_wirtinger_w1p u

/-- Sharp cellwise-weighted Poincaré--Wirtinger interpolation inequality for $E \in C^1([0, T])$
(squared integral form) with explicit constant $(1 / \pi)^2$. -/
theorem integral_sub_cellAverageInterp_sq_le_wirtinger_of_contDiffOn (P : TimePartition T)
    {E : ℝ → ℝ} (hE : ContDiffOn ℝ 1 E (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, (E t - P.cellAverageInterp E t) ^ 2 ≤
      (1 / Real.pi) ^ 2 * ∫ t in (0 : ℝ)..T, (P.meshStepFun t * deriv E t) ^ 2 := by
  obtain ⟨u, hu_val, hu_grad⟩ := TauCeti.W1p.exists_of_contDiffOn_Icc P.pos_horizon hE
  rw [← P.integral_sub_cellAverageInterp_sq_congr_ae hu_val]
  have hgrad_eq : ∫ t in (0 : ℝ)..T, (P.meshStepFun t * TauCeti.W1p.gradient u t) ^ 2 =
      ∫ t in (0 : ℝ)..T, (P.meshStepFun t * deriv E t) ^ 2 := by
    rw [intervalIntegral.integral_of_le P.pos_horizon.le,
      intervalIntegral.integral_of_le P.pos_horizon.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hu_grad.mono fun t ht ↦
      congrArg (fun z ↦ (P.meshStepFun t * z) ^ 2) ht)
  rw [← hgrad_eq]; exact P.integral_sub_cellAverageInterp_sq_le_wirtinger_w1p u

/-- Square-root $L^2$-norm Poincaré--Wirtinger interpolation bound in $H^1(0, T)$ with explicit
constant $C_I = 1 / \pi$. -/
theorem sqrt_integral_sub_cellAverageInterp_sq_le_wirtinger_w1p (P : TimePartition T)
    (u : TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    Real.sqrt (∫ t in (0 : ℝ)..T,
        (TauCeti.W1p.value u t - P.cellAverageInterp (TauCeti.W1p.value u) t) ^ 2) ≤
      (1 / Real.pi) *
        Real.sqrt (∫ t in (0 : ℝ)..T, (P.meshStepFun t * TauCeti.W1p.gradient u t) ^ 2) :=
  (Real.sqrt_le_sqrt (P.integral_sub_cellAverageInterp_sq_le_wirtinger_w1p u)).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])

/-- Square-root $L^2$-norm Poincaré--Wirtinger interpolation bound in $H^1(0, T)$ bounded by the
full cellwise-weighted Sobolev norm $\|\tau u\|_{H^1(\Omega_t)}$. -/
theorem sqrt_integral_sub_cellAverageInterp_sq_le_weighted_h1_w1p (P : TimePartition T)
    (u : TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    Real.sqrt (∫ t in (0 : ℝ)..T,
        (TauCeti.W1p.value u t - P.cellAverageInterp (TauCeti.W1p.value u) t) ^ 2) ≤
      (1 / Real.pi) * Real.sqrt (∫ t in (0 : ℝ)..T,
        ((P.meshStepFun t * TauCeti.W1p.value u t) ^ 2 +
          (P.meshStepFun t * TauCeti.W1p.gradient u t) ^ 2)) := by
  refine (P.sqrt_integral_sub_cellAverageInterp_sq_le_wirtinger_w1p u).trans ?_
  have hval_ii := P.intervalIntegrable_meshStepFun_mul_sq_of_memLp
    (g := TauCeti.W1p.value u) (Lp.memLp _)
  have hgrad_ii := P.intervalIntegrable_meshStepFun_mul_sq_of_memLp
    (g := TauCeti.W1p.gradient u) (Lp.memLp _)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <|
    intervalIntegral.integral_mono_on P.pos_horizon.le hgrad_ii (hval_ii.add hgrad_ii)
      fun _ _ ↦ le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

/-- Global `maxStep` $L^2$-norm Poincaré--Wirtinger bound in $H^1(0, T)$:
$\|u - u_\tau^I\|_{L^2(0, T)} \le (\tau_{\max} / \pi) \|u'\|_{L^2(0, T)}$. -/
theorem sqrt_integral_sub_cellAverageInterp_sq_le_maxStep_w1p (P : TimePartition T)
    (u : TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    Real.sqrt (∫ t in (0 : ℝ)..T,
        (TauCeti.W1p.value u t - P.cellAverageInterp (TauCeti.W1p.value u) t) ^ 2) ≤
      (P.maxStep / Real.pi) *
        Real.sqrt (∫ t in (0 : ℝ)..T, TauCeti.W1p.gradient u t ^ 2) := by
  have hg_memLp : MemLp (TauCeti.W1p.gradient u) 2 (volume.restrict (Set.Ioo 0 T)) := Lp.memLp _
  have hgrad_ii : IntervalIntegrable (fun t ↦ TauCeti.W1p.gradient u t ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le P.pos_horizon.le).2 hg_memLp.integrable_sq
  have hw_ii := P.intervalIntegrable_meshStepFun_mul_sq_of_memLp hg_memLp
  have hmono : ∫ t in (0 : ℝ)..T, (P.meshStepFun t * TauCeti.W1p.gradient u t) ^ 2 ≤
      P.maxStep ^ 2 * ∫ t in (0 : ℝ)..T, TauCeti.W1p.gradient u t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on P.pos_horizon.le hw_ii
      (hgrad_ii.const_mul (P.maxStep ^ 2)) fun t _ ↦ ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (P.meshStepFun_nonneg t) (P.meshStepFun_le_maxStep t) 2) (sq_nonneg _)
  refine (P.sqrt_integral_sub_cellAverageInterp_sq_le_wirtinger_w1p u).trans <|
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono) (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq P.maxStep_pos.le]; ring

/-- Square-root $L^2$-norm Poincaré--Wirtinger interpolation bound for $E \in C^1([0, T])$ with
explicit constant $C_I = 1 / \pi$. -/
theorem sqrt_integral_sub_cellAverageInterp_sq_le_wirtinger_of_contDiffOn (P : TimePartition T)
    {E : ℝ → ℝ} (hE : ContDiffOn ℝ 1 E (Set.Icc 0 T)) :
    Real.sqrt (∫ t in (0 : ℝ)..T, (E t - P.cellAverageInterp E t) ^ 2) ≤
      (1 / Real.pi) * Real.sqrt (∫ t in (0 : ℝ)..T, (P.meshStepFun t * deriv E t) ^ 2) :=
  (Real.sqrt_le_sqrt (P.integral_sub_cellAverageInterp_sq_le_wirtinger_of_contDiffOn hE)).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])

/-- Square-root $L^2$-norm Poincaré--Wirtinger interpolation bound for $E \in C^1([0, T])$ bounded
by the full cellwise-weighted Sobolev norm
$\sqrt{\int_0^T ((\tau(t) E(t))^2 + (\tau(t) E'(t))^2)\,dt}$. -/
theorem sqrt_integral_sub_cellAverageInterp_sq_le_weighted_h1_of_contDiffOn (P : TimePartition T)
    {E : ℝ → ℝ} (hE : ContDiffOn ℝ 1 E (Set.Icc 0 T)) :
    Real.sqrt (∫ t in (0 : ℝ)..T, (E t - P.cellAverageInterp E t) ^ 2) ≤
      (1 / Real.pi) * Real.sqrt (∫ t in (0 : ℝ)..T,
        ((P.meshStepFun t * E t) ^ 2 + (P.meshStepFun t * deriv E t) ^ 2)) := by
  obtain ⟨u, hu_val, hu_grad⟩ := TauCeti.W1p.exists_of_contDiffOn_Icc P.pos_horizon hE
  have hval_ii := P.intervalIntegrable_meshStepFun_mul_sq_of_memLp
    ((Lp.memLp (TauCeti.W1p.value u)).ae_eq hu_val)
  have hgrad_ii := P.intervalIntegrable_meshStepFun_mul_sq_of_memLp
    ((Lp.memLp (TauCeti.W1p.gradient u)).ae_eq hu_grad)
  exact (P.sqrt_integral_sub_cellAverageInterp_sq_le_wirtinger_of_contDiffOn hE).trans <|
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <|
      intervalIntegral.integral_mono_on P.pos_horizon.le hgrad_ii (hval_ii.add hgrad_ii)
        fun _ _ ↦ le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

/-- Global `maxStep` $L^2$-norm Poincaré--Wirtinger bound for $E \in C^1([0, T])$:
$\|E - E_\tau^I\|_{L^2(0, T)} \le (\tau_{\max} / \pi) \|E'\|_{L^2(0, T)}$. -/
theorem sqrt_integral_sub_cellAverageInterp_sq_le_maxStep_of_contDiffOn (P : TimePartition T)
    {E : ℝ → ℝ} (hE : ContDiffOn ℝ 1 E (Set.Icc 0 T)) :
    Real.sqrt (∫ t in (0 : ℝ)..T, (E t - P.cellAverageInterp E t) ^ 2) ≤
      (P.maxStep / Real.pi) * Real.sqrt (∫ t in (0 : ℝ)..T, deriv E t ^ 2) := by
  obtain ⟨u, hu_val, hu_grad⟩ := TauCeti.W1p.exists_of_contDiffOn_Icc P.pos_horizon hE
  have hL := P.integral_sub_cellAverageInterp_sq_congr_ae hu_val
  have hR : ∫ t in (0 : ℝ)..T, TauCeti.W1p.gradient u t ^ 2 =
      ∫ t in (0 : ℝ)..T, deriv E t ^ 2 := by
    rw [intervalIntegral.integral_of_le P.pos_horizon.le,
      intervalIntegral.integral_of_le P.pos_horizon.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hu_grad.mono fun _ hx ↦ congrArg (· ^ 2) hx)
  simpa only [hL, hR] using P.sqrt_integral_sub_cellAverageInterp_sq_le_maxStep_w1p u

/-! ### 4. Sobolev Non-Conformity Witness ($V_\tau \not\subset H^1(0, T)$ for $N \ge 2$) -/

/-- Non-conformity of broken $P^0$ finite-element spaces on partitions with $N \ge 2$ cells: for
any distinct values $c_0 \ne c_1$, the broken $P^0$ step function equal to $c_0$ on $\{0\} \cup J_0$
and $c_1$ on $\bigcup_{k \ge 1} J_k$ belongs to `P.piecewiseConstSpace`, yet no Sobolev class
$w \in H^1(0, T)$ agrees with it almost everywhere on $(0, T)$. -/
theorem not_exists_w1p_ae_eq_two_step (P : TimePartition T) (hN : 2 ≤ P.N) {c₀ c₁ : ℝ}
    (hc : c₀ ≠ c₁) :
    let v := P.assemblePiecewiseConst c₀ fun k ↦ if k.1 = 0 then c₀ else c₁
    P.IsPiecewiseConstOn v ∧
      ¬ ∃ w : TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2,
        (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)] v := by
  intro v; refine ⟨P.isPiecewiseConstOn_assemblePiecewiseConst _ _, ?_⟩
  rintro ⟨w, hw⟩
  let g : ℝ → ℝ := fun t ↦
    TauCeti.W1p.intervalRepresentativeL P.pos_horizon w (Set.projIcc 0 T P.pos_horizon.le t)
  have hg_cont : Continuous g :=
    (TauCeti.W1p.intervalRepresentativeL P.pos_horizon w).continuous.comp continuous_projIcc
  have hg_ae : g =ᵐ[volume.restrict (Set.Ioo 0 T)] v :=
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL P.pos_horizon w).symm.trans hw
  let k₀ : Fin P.N := ⟨0, by omega⟩; let k₁ : Fin P.N := ⟨1, by omega⟩
  have hk01 : P.nodes k₀.succ = P.nodes k₁.castSucc := rfl
  have ht01 := P.nodes_castSucc_lt_succ k₀; have ht12 := P.nodes_castSucc_lt_succ k₁
  have hae0 : g =ᵐ[volume.restrict (Set.Icc (P.nodes k₀.castSucc) (P.nodes k₀.succ))]
      fun _ ↦ c₀ := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (P.Ioo_nodes_subset_Ioo k₀) hg_ae,
      ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    rw [ht]; dsimp only [v]
    rw [P.assemblePiecewiseConst_of_mem_cell _ _ (Set.Ioo_subset_Ioc_self htIoo)]; simp [k₀]
  have hae1 : g =ᵐ[volume.restrict (Set.Icc (P.nodes k₁.castSucc) (P.nodes k₁.succ))]
      fun _ ↦ c₁ := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (P.Ioo_nodes_subset_Ioo k₁) hg_ae,
      ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    rw [ht]; dsimp only [v]
    rw [P.assemblePiecewiseConst_of_mem_cell _ _ (Set.Ioo_subset_Ioc_self htIoo)]; simp [k₁]
  have heq0 := Measure.eqOn_Icc_of_ae_eq volume ht01.ne hae0 hg_cont.continuousOn
    continuousOn_const ⟨ht01.le, le_rfl⟩
  have heq1 := Measure.eqOn_Icc_of_ae_eq volume ht12.ne hae1 hg_cont.continuousOn
    continuousOn_const ⟨le_rfl, ht12.le⟩
  rw [hk01] at heq0; exact hc (heq0.symm.trans heq1)

/-- Boundary-pinned non-conformity witness: for $N \ge 2$, there exists a broken $P^0$ function
belonging simultaneously to `P.initialPinnedPiecewiseConstSet 1` and
`P.terminalZeroPiecewiseConstSpace` that admits no $H^1(0, T)$ representative. -/
theorem exists_mem_terminalZeroPiecewiseConstSpace_not_w1p (P : TimePartition T)
    (hN : 2 ≤ P.N) :
    ∃ v : ℝ → ℝ, v ∈ P.initialPinnedPiecewiseConstSet 1 ∧
      v ∈ P.terminalZeroPiecewiseConstSpace ∧
      ¬ ∃ w : TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2,
        (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)] v := by
  let v := P.assemblePiecewiseConst 1 fun k ↦ if k.1 = 0 then (1 : ℝ) else 0
  obtain ⟨hv_pc, hv_not⟩ := P.not_exists_w1p_ae_eq_two_step hN one_ne_zero
  let k_last : Fin P.N := ⟨P.N - 1, by omega⟩
  have hlast_eq : k_last.succ = Fin.last P.N := by
    ext; simp only [Fin.val_succ, Fin.val_last, k_last]; omega
  have hT_eq : P.nodes k_last.succ = T := by rw [hlast_eq, P.nodes_last]
  have hT_mem : T ∈ P.cell k_last :=
    ⟨by simpa only [hT_eq] using P.nodes_castSucc_lt_succ k_last, hT_eq.ge⟩
  have hvT : v T = 0 := by
    dsimp only [v]
    rw [P.assemblePiecewiseConst_of_mem_cell _ _ hT_mem]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simp only [k_last]; omega)
  exact ⟨v, ⟨hv_pc, P.assemblePiecewiseConst_zero _ _⟩, ⟨hv_pc, hvT⟩, hv_not⟩

end TimePartition

end Papers.arxiv_2508_13123
