module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Rani, Rattan Lal, "Some Analytical
   Properties of Multivariate Fractal Functions in Lebesgue Spaces", arXiv:2504.06117 (v1),
   https://arxiv.org/abs/2504.06117v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.ReadBajraktarevic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.Order.IntermediateValue

/-!
# Rectangular Grid Iterated Function Systems and Multivariate Fractal Interpolation

This module formalizes Section 2 of Kiran Rani and Rattan Lal, *"Some Analytical Properties of
Multivariate Fractal Functions in Lebesgue Spaces"*, `arXiv:2504.06117v1` (in Lean with standard
axioms):
1. **Rectangular Grid IFS (`GridIFS`)**: $n$-dimensional partitions ($n \ge 2$) of $\mathcal{I}^n =
   \prod_{k=1}^n [y_{k,0}, y_{k, N_k}]$ into subrectangles $R_{\mathbf{j}} = \prod_{k=1}^n
   [y_{k, j_k - 1}, y_{k, j_k}]$, alternating coordinate contractions $v_{k, j_k}$ with
   contraction factors $\gamma_{k, j_k} \in (0, 1)$, automatic deduction $2 \le N_k$
   (`GridIFS.two_le_N`), the alternating boundary index map `GridIFS.tau`, adjacent-node inverse
   agreement `GridIFS.vInv_adjacent_eq`, and coordinate bijections `GridIFS.bijOn_v` and
   `GridIFS.bijOn_vInv`.
2. **Canonical Affine Alternating Family (`GridIFS.ofAffine`)**: explicit construction and
   verification of the affine alternating contractions from eq. (2) (`\eqref{D5}`), together with
   a concrete two-dimensional witness `GridIFS.canonicalUnitGrid`.
3. **Hyperbolic IFS on $\mathcal{I}^n$**: the compact domain `GridIFS.Domain` in
   `EuclideanSpace ℝ (Fin G.n)` (`CompactSpace`, `CompleteSpace`, `BorelSpace`,
   `SecondCountableTopology`), subrectangles `GridIFS.subrect`, branch maps `GridIFS.branchMap`,
   branch inverses `GridIFS.branchInv`, hyperbolicity `GridIFS.isHyperbolicIFSWith_branchMap`,
   and attractor identification `GridIFS.attractor_branchMap_eq_univ`.
4. **Continuous Read–Bajraktarević Operator and Skew-Product Graph Attractor**: the closed
   interpolation subspace `GridIFS.interpContinuousSpace` of $C(\mathcal{I}^n, \mathbb{R})$
   inhabited by the explicit multilinear hat-basis interpolant `GridIFS.multilinearInterpolant`,
   vertical contraction data `GridRBData`, strict contraction `GridIFS.contractingWith_contRBOp`
   and unique continuous fixed point `GridIFS.contFIF`, connection with `Dynamics.IsRBCompatible`
   and `Set.piecewiseCover`, and skew-product graph invariance and weighted attractor
   identifications on `Dynamics.WeightedSkewProd G.Domain ℝ θ`.

## Main declarations

- `GridIFS`, `GridIFS.two_le_N`, `GridIFS.tau`, `GridIFS.v_boundary_eq_tau`,
  `GridIFS.vInv_adjacent_eq`, `GridIFS.bijOn_v`, `GridIFS.bijOn_vInv`, `GridIFS.ofAffine`,
  `GridIFS.canonicalUnitGrid`.
- `GridIFS.Domain`, `GridIFS.SubrectIndex`, `GridIFS.subrect`, `GridIFS.branchMap`,
  `GridIFS.branchInv`, `GridIFS.isHyperbolicIFSWith_branchMap`, `GridIFS.iUnion_subrect_eq_univ`,
  `GridIFS.range_branchMap_eq_subrect`, `GridIFS.attractor_branchMap_eq_univ`,
  `GridIFS.injective_branchMap`.
- `GridIFS.gridNode`, `GridIFS.interpContinuousSpace`, `GridIFS.multilinearInterpolant`,
  `GridIFS.nonempty_interpContinuousSpace`, `GridRBData`, `GridRBData.ofInterp`,
  `GridIFS.contRBOp`, `GridIFS.contractingWith_contRBOp`, `GridIFS.contFIF`,
  `GridIFS.existsUnique_contFIF`, `GridIFS.iUnion_skewMap_contFIFGraph_eq`,
  `GridIFS.exists_pos_weight_isHyperbolicIFS_weightedSkewMap`,
  `GridIFS.weightedContFIFGraphCompacts_eq_attractor`,
  `GridIFS.toProd_image_attractor_eq_contFIFGraph`.

## Source correspondence

- `SAPMFFLS.tex`, Section 2 (lines 157–221): eq. (1) (`\eqref{D1}`:
  `GridIFS`), line 173 (`GridIFS.vInv_adjacent_eq`), lines 176–191 (`GridIFS.tau`,
  `GridIFS.v_boundary_eq_tau`, `GridRBData`), lines 192–207 (`GridIFS.interpContinuousSpace`,
  `GridIFS.contRBOp`, `GridIFS.contractingWith_contRBOp`, `GridIFS.contFIF`), lines 208–210
  (`GridIFS.iUnion_skewMap_contFIFGraph_eq`, `GridIFS.weightedContFIFGraphCompacts_eq_attractor`,
  `GridIFS.toProd_image_attractor_eq_contFIFGraph`), eq. (2) (`\eqref{D5}`: `GridIFS.ofAffine`).

## Formalization Notes

- In eq. (2) (`\eqref{D5}`, line 219), the printed numerators of $\beta_{k, j_k}$ swap
  $y_{k, j_k}$ and $y_{k, j_k - 1}$; `GridIFS.ofAffine` uses
  $(y_{k, j_k - 1} y_{k, N_k} - y_{k, j_k} y_{k, 0}) / (y_{k, N_k} - y_{k, 0})$ for odd $j_k$ and
  $(y_{k, j_k} y_{k, N_k} - y_{k, j_k - 1} y_{k, 0}) / (y_{k, N_k} - y_{k, 0})$ for even $j_k$
  to satisfy eq. `\eqref{D1}` (see `README.md#formalization-notes`).
- In `GridRBData`, adjacent subrectangle face compatibility (`hH_glue`) ensures continuity of the
  piecewise Read–Bajraktarević operator $T$ (line 200), and base-variable Lipschitz continuity
  ensures hyperbolicity of $S_{\mathbf{j}}$ on `Dynamics.WeightedSkewProd G.Domain ℝ θ`.
-/

@[expose] public section

namespace Papers.arxiv_2504_06117

open Set
open scoped NNReal

/-! ### 1. Rectangular Grid Iterated Function Systems -/

/-- An $n$-dimensional rectangular grid iterated function system ($n \ge 2$) on
$\mathcal{I}^n = \prod_{k=1}^n [y_{k,0}, y_{k, N_k}]$ with alternating coordinate contractions
$v_{k, j_k}$ ($0$-based index $j_k \in \mathrm{Fin}\,N_k$, where `Even j.1` corresponds to
$1$-based odd indices and `Odd j.1` corresponds to $1$-based even indices). -/
structure GridIFS where
  /-- Ambient dimension $n \ge 2$. -/
  n : ℕ
  /-- Dimension bound $2 \le n$. -/
  hn : 2 ≤ n
  /-- Number of subdivisions $N_k \ge 1$ along coordinate $k \in \mathrm{Fin}\,n$. -/
  N : Fin n → ℕ
  /-- Positivity bound $1 \le N_k$ along each coordinate. -/
  hN : ∀ k, 1 ≤ N k
  /-- Strictly increasing grid nodes $y_{k,0} < y_{k,1} < \cdots < y_{k, N_k}$. -/
  y : ∀ k, Fin (N k + 1) → ℝ
  /-- Strict monotonicity of grid nodes along each coordinate. -/
  hy : ∀ k, StrictMono (y k)
  /-- Coordinate contraction maps $v_{k, j_k} : \mathbb{R} \to \mathbb{R}$. -/
  v : ∀ k, Fin (N k) → ℝ → ℝ
  /-- Coordinate inverse maps $v_{k, j_k}^{-1} : \mathbb{R} \to \mathbb{R}$. -/
  vInv : ∀ k, Fin (N k) → ℝ → ℝ
  /-- Coordinate contraction factors $\gamma_{k, j_k} \in (0, 1)$. -/
  γ : ∀ k, Fin (N k) → ℝ
  /-- Positivity of coordinate contraction factors. -/
  hγ_pos : ∀ k j, 0 < γ k j
  /-- Strict sub-unit bound $\gamma_{k, j_k} < 1$. -/
  hγ_lt : ∀ k j, γ k j < 1
  /-- Lipschitz contraction bound on $[y_{k,0}, y_{k, N_k}]$. -/
  hv_lip : ∀ k j z z',
    z ∈ Set.Icc (y k 0) (y k ⟨N k, Nat.lt_succ_self _⟩) →
    z' ∈ Set.Icc (y k 0) (y k ⟨N k, Nat.lt_succ_self _⟩) →
    |v k j z - v k j z'| ≤ γ k j * |z - z'|
  /-- Orientation-preserving endpoint condition for $0$-based even ($1$-based odd) indices. -/
  hv_odd : ∀ k (j : Fin (N k)), Even j.1 →
    v k j (y k 0) = y k ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ∧
    v k j (y k ⟨N k, Nat.lt_succ_self _⟩) = y k ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
  /-- Orientation-reversing endpoint condition for $0$-based odd ($1$-based even) indices. -/
  hv_even : ∀ k (j : Fin (N k)), Odd j.1 →
    v k j (y k 0) = y k ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∧
    v k j (y k ⟨N k, Nat.lt_succ_self _⟩) = y k ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  /-- Interval mapping
  $v_{k, j_k}([y_{k,0}, y_{k, N_k}]) \subseteq [y_{k, j_k}, y_{k, j_k + 1}]$. -/
  hv_mapsTo : ∀ k (j : Fin (N k)),
    Set.MapsTo (v k j) (Set.Icc (y k 0) (y k ⟨N k, Nat.lt_succ_self _⟩))
      (Set.Icc (y k ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (y k ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))
  /-- Injectivity of $v_{k, j_k}$ on $[y_{k, 0}, y_{k, N_k}]$. -/
  hv_inj : ∀ k (j : Fin (N k)),
    Set.InjOn (v k j) (Set.Icc (y k 0) (y k ⟨N k, Nat.lt_succ_self _⟩))
  /-- Left inverse identity $v_{k, j_k}^{-1}(v_{k, j_k}(z)) = z$ on $[y_{k, 0}, y_{k, N_k}]$. -/
  hvInv_left : ∀ k (j : Fin (N k)),
    ∀ z ∈ Set.Icc (y k 0) (y k ⟨N k, Nat.lt_succ_self _⟩), vInv k j (v k j z) = z
  /-- Right inverse identity $v_{k, j_k}(v_{k, j_k}^{-1}(w)) = w$ on
  $[y_{k, j_k}, y_{k, j_k + 1}]$. -/
  hvInv_right : ∀ k (j : Fin (N k)),
    ∀ w ∈ Set.Icc (y k ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (y k ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩),
      v k j (vInv k j w) = w
  /-- Continuity of $v_{k, j_k}^{-1}$ on $[y_{k, j_k}, y_{k, j_k + 1}]$. -/
  hvInv_cont : ∀ k (j : Fin (N k)),
    ContinuousOn (vInv k j)
      (Set.Icc (y k ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (y k ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))

namespace GridIFS

section GridIntervalsAndTau

variable (G : GridIFS)

/-- Left endpoint $y_{k, 0}$ of the $k$-th coordinate interval $I_k$. -/
def leftEnd (k : Fin G.n) : ℝ := G.y k 0
lemma leftEnd_def (k : Fin G.n) : G.leftEnd k = G.y k 0 := rfl
/-- Right endpoint $y_{k, N_k}$ of the $k$-th coordinate interval $I_k$. -/
def rightEnd (k : Fin G.n) : ℝ := G.y k ⟨G.N k, Nat.lt_succ_self _⟩
lemma rightEnd_def (k : Fin G.n) : G.rightEnd k = G.y k ⟨G.N k, Nat.lt_succ_self _⟩ := rfl
/-- The $k$-th coordinate interval $I_k = [y_{k, 0}, y_{k, N_k}]$. -/
def coordInterval (k : Fin G.n) : Set ℝ := Set.Icc (G.leftEnd k) (G.rightEnd k)

@[simp, grind =]
lemma mem_coordInterval_iff (k : Fin G.n) {z : ℝ} :
    z ∈ G.coordInterval k ↔ G.leftEnd k ≤ z ∧ z ≤ G.rightEnd k := Iff.rfl

/-- The $j$-th subinterval $I_{k, j} = [y_{k, j}, y_{k, j + 1}]$ along coordinate $k$. -/
def subInterval (k : Fin G.n) (j : Fin (G.N k)) : Set ℝ :=
  Set.Icc (G.y k ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (G.y k ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)

@[simp, grind =]
lemma mem_subInterval_iff (k : Fin G.n) (j : Fin (G.N k)) {w : ℝ} :
    w ∈ G.subInterval k j ↔
      G.y k ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ≤ w ∧ w ≤ G.y k ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ :=
  Iff.rfl

/-- Along every coordinate $k$, $y_{k, 0} < y_{k, N_k}$. -/
lemma leftEnd_lt_rightEnd (k : Fin G.n) : G.leftEnd k < G.rightEnd k :=
  G.hy k (Fin.mk_lt_mk.mpr (G.hN k))

/-- Every grid node $y_{k, m}$ belongs to $I_k = [y_{k, 0}, y_{k, N_k}]$. -/
lemma y_mem_coordInterval (k : Fin G.n) (m : Fin (G.N k + 1)) :
    G.y k m ∈ G.coordInterval k :=
  ⟨(G.hy k).monotone (Fin.zero_le m),
    (G.hy k).monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp m.2))⟩

lemma leftEnd_mem_coordInterval (k : Fin G.n) : G.leftEnd k ∈ G.coordInterval k :=
  G.y_mem_coordInterval k 0

lemma rightEnd_mem_coordInterval (k : Fin G.n) : G.rightEnd k ∈ G.coordInterval k :=
  G.y_mem_coordInterval k ⟨G.N k, Nat.lt_succ_self _⟩

lemma subInterval_subset_coordInterval (k : Fin G.n) (j : Fin (G.N k)) :
    G.subInterval k j ⊆ G.coordInterval k := fun _ ⟨hw₁, hw₂⟩ ↦
  ⟨(G.y_mem_coordInterval k ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1.trans hw₁,
    hw₂.trans (G.y_mem_coordInterval k ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).2⟩

/-- Strict contraction $\gamma_{k, j} < 1$ forces at least two subdivisions ($2 \le N_k$) along
every coordinate $k$. -/
theorem two_le_N (k : Fin G.n) : 2 ≤ G.N k := by
  by_contra! hlt
  have hN1 : G.N k = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (G.hN k)
  let j : Fin (G.N k) := ⟨0, G.hN k⟩
  have hodd := G.hv_odd k j ⟨0, rfl⟩
  have h0_eq : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (G.N k + 1)) = 0 := Fin.ext rfl
  have h1_eq : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (G.N k + 1)) =
      ⟨G.N k, Nat.lt_succ_self _⟩ := Fin.ext (by simp [j, hN1])
  rw [h0_eq, h1_eq] at hodd
  have hlip := G.hv_lip k j (G.leftEnd k) (G.rightEnd k)
    (G.leftEnd_mem_coordInterval k) (G.rightEnd_mem_coordInterval k)
  change |G.v k j (G.y k 0) - G.v k j (G.y k ⟨G.N k, Nat.lt_succ_self _⟩)| ≤
    G.γ k j * |G.leftEnd k - G.rightEnd k| at hlip
  rw [hodd.1, hodd.2] at hlip
  change |G.leftEnd k - G.rightEnd k| ≤ G.γ k j * |G.leftEnd k - G.rightEnd k| at hlip
  have hpos : 0 < |G.leftEnd k - G.rightEnd k| :=
    abs_pos.mpr (sub_ne_zero.mpr (G.leftEnd_lt_rightEnd k).ne)
  nlinarith [G.hγ_lt k j]

private lemma mem_subInterval_of_le_y (k : Fin G.n) :
    ∀ m : ℕ, (hm : m ≤ G.N k) → 1 ≤ m → ∀ z : ℝ,
      G.leftEnd k ≤ z → z ≤ G.y k ⟨m, Nat.lt_succ_of_le hm⟩ →
      ∃ j : Fin (G.N k), z ∈ G.subInterval k j
  | 0, _, hm1, _, _, _ => absurd hm1 (by omega)
  | m + 1, hm, _, z, hz0, hzm => by
    rcases eq_or_lt_of_le (show 1 ≤ m + 1 by omega) with hm_eq | _
    · obtain rfl : m = 0 := by omega
      exact ⟨⟨0, hm⟩, hz0, hzm⟩
    · have hm_le : m ≤ G.N k := Nat.le_of_succ_le hm
      rcases le_total z (G.y k ⟨m, Nat.lt_succ_of_le hm_le⟩) with hle | hge
      · exact mem_subInterval_of_le_y k m hm_le (by omega) z hz0 hle
      · exact ⟨⟨m, hm⟩, hge, hzm⟩

/-- The subintervals $I_{k, j}$ ($j \in \mathrm{Fin}\,N_k$) cover $I_k = [y_{k,0}, y_{k, N_k}]$. -/
theorem iUnion_subInterval_eq (k : Fin G.n) :
    (⋃ j : Fin (G.N k), G.subInterval k j) = G.coordInterval k := by
  ext z; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ ↦ G.subInterval_subset_coordInterval k j hj,
    fun ⟨hz0, hzN⟩ ↦ G.mem_subInterval_of_le_y k (G.N k) le_rfl (G.hN k) z hz0 hzN⟩

/-- Alternating boundary index map $\tau$ sending a $0$-based subinterval index
$j \in \mathrm{Fin}\,N_k$ and boundary node $m \in \{0, N_k\}$ to the corresponding endpoint index
in $\{j, j + 1\} \subseteq \mathrm{Fin}\,(N_k + 1)$. -/
def tau (k : Fin G.n) (j : Fin (G.N k)) (m : Fin (G.N k + 1)) : Fin (G.N k + 1) :=
  if m.1 = 0 then
    if Even j.1 then ⟨j.1, Nat.lt_succ_of_lt j.2⟩ else ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
  else
    if Even j.1 then ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ else ⟨j.1, Nat.lt_succ_of_lt j.2⟩

@[simp]
lemma tau_zero (k : Fin G.n) (j : Fin (G.N k)) :
    G.tau k j 0 =
      if Even j.1 then ⟨j.1, Nat.lt_succ_of_lt j.2⟩ else ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ :=
  ite_eq_left_iff.mpr fun h ↦ absurd (Fin.val_zero _) h

@[simp]
lemma tau_last (k : Fin G.n) (j : Fin (G.N k)) :
    G.tau k j ⟨G.N k, Nat.lt_succ_self _⟩ =
      if Even j.1 then ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ else ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt (G.hN k))

/-- Endpoint evaluation identity $v_{k, j}(y_{k, m}) = y_{k, \tau(j, m)}$ for boundary indices
$m \in \{0, N_k\}$. -/
theorem v_boundary_eq_tau (k : Fin G.n) (j : Fin (G.N k)) (m : Fin (G.N k + 1))
    (hm : m.1 = 0 ∨ m.1 = G.N k) :
    G.v k j (G.y k m) = G.y k (G.tau k j m) := by
  rcases hm with hm0 | hmN
  · obtain rfl : m = 0 := Fin.ext hm0
    rw [tau_zero]
    split_ifs with hev
    · exact (G.hv_odd k j hev).1
    · exact (G.hv_even k j (Nat.not_even_iff_odd.mp hev)).1
  · obtain rfl : m = ⟨G.N k, Nat.lt_succ_self _⟩ := Fin.ext hmN
    rw [tau_last]
    split_ifs with hev
    · exact (G.hv_odd k j hev).2
    · exact (G.hv_even k j (Nat.not_even_iff_odd.mp hev)).2

/-- Inverse evaluation at $\tau$-images of boundary nodes:
$v_{k, j}^{-1}(y_{k, \tau(j, m)}) = y_{k, m}$ for $m \in \{0, N_k\}$. -/
lemma vInv_tau_eq (k : Fin G.n) (j : Fin (G.N k)) (m : Fin (G.N k + 1))
    (hm : m.1 = 0 ∨ m.1 = G.N k) :
    G.vInv k j (G.y k (G.tau k j m)) = G.y k m := by
  rw [← G.v_boundary_eq_tau k j m hm]
  exact G.hvInv_left k j (G.y k m) (G.y_mem_coordInterval k m)

/-- Adjacent-interval inverse agreement at every interior grid node:
$v_{k, j}^{-1}(y_{k, j + 1}) = v_{k, j + 1}^{-1}(y_{k, j + 1})$ for $j + 1 < N_k$. -/
theorem vInv_adjacent_eq (k : Fin G.n) {j : ℕ} (hj : j + 1 < G.N k) :
    G.vInv k ⟨j, Nat.lt_of_succ_lt hj⟩ (G.y k ⟨j + 1, Nat.lt_succ_of_lt hj⟩) =
      G.vInv k ⟨j + 1, hj⟩ (G.y k ⟨j + 1, Nat.lt_succ_of_lt hj⟩) := by
  let j₀ : Fin (G.N k) := ⟨j, Nat.lt_of_succ_lt hj⟩
  let j₁ : Fin (G.N k) := ⟨j + 1, hj⟩
  let node : Fin (G.N k + 1) := ⟨j + 1, Nat.lt_succ_of_lt hj⟩
  rcases Nat.even_or_odd j with hev | hodd
  · have hodd1 : Odd j₁.1 := by obtain ⟨m, rfl⟩ := hev; exact ⟨m, by dsimp [j₁]; ring⟩
    have h0 : G.tau k j₀ ⟨G.N k, Nat.lt_succ_self _⟩ = node := by
      rw [tau_last, ite_eq_left_iff.mpr fun h ↦ absurd hev h]
    have h1 : G.tau k j₁ ⟨G.N k, Nat.lt_succ_self _⟩ = node := by
      rw [tau_last, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd1)]
    have hv0 := G.vInv_tau_eq k j₀ ⟨G.N k, Nat.lt_succ_self _⟩ (Or.inr rfl)
    have hv1 := G.vInv_tau_eq k j₁ ⟨G.N k, Nat.lt_succ_self _⟩ (Or.inr rfl)
    rw [h0] at hv0; rw [h1] at hv1
    exact hv0.trans hv1.symm
  · have hev1 : Even j₁.1 := by obtain ⟨m, rfl⟩ := hodd; exact ⟨m + 1, by dsimp [j₁]; ring⟩
    have h0 : G.tau k j₀ 0 = node := by
      rw [tau_zero, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd)]
    have h1 : G.tau k j₁ 0 = node := by
      rw [tau_zero, ite_eq_left_iff.mpr fun h ↦ absurd hev1 h]
    have hv0 := G.vInv_tau_eq k j₀ 0 (Or.inl rfl)
    have hv1 := G.vInv_tau_eq k j₁ 0 (Or.inl rfl)
    rw [h0] at hv0; rw [h1] at hv1
    exact hv0.trans hv1.symm

/-- Every grid node lying in $I_{k, j}$ is the $\tau$-image of a boundary index
$m \in \{0, N_k\}$. -/
lemma exists_tau_eq_of_mem_subInterval (k : Fin G.n) (j : Fin (G.N k)) (r : Fin (G.N k + 1))
    (hr : G.y k r ∈ G.subInterval k j) :
    ∃ m : Fin (G.N k + 1), (m.1 = 0 ∨ m.1 = G.N k) ∧ G.tau k j m = r := by
  rw [mem_subInterval_iff] at hr
  have hle₁ : j.1 ≤ r.1 := Fin.mk_le_mk.mp ((G.hy k).le_iff_le.mp hr.1)
  have hle₂ : r.1 ≤ j.1 + 1 := Fin.mk_le_mk.mp ((G.hy k).le_iff_le.mp hr.2)
  rcases Nat.even_or_odd j.1 with hev | hodd
  · rcases eq_or_lt_of_le hle₁ with hjr | hjr
    · refine ⟨0, Or.inl rfl, Fin.ext ?_⟩
      rw [tau_zero, ite_eq_left_iff.mpr fun h ↦ absurd hev h]; exact hjr
    · refine ⟨⟨G.N k, Nat.lt_succ_self _⟩, Or.inr rfl, Fin.ext ?_⟩
      rw [tau_last, ite_eq_left_iff.mpr fun h ↦ absurd hev h]; change j.1 + 1 = r.1; omega
  · have hnot : ¬ Even j.1 := Nat.not_even_iff_odd.mpr hodd
    rcases eq_or_lt_of_le hle₁ with hjr | hjr
    · refine ⟨⟨G.N k, Nat.lt_succ_self _⟩, Or.inr rfl, Fin.ext ?_⟩
      rw [tau_last, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; exact hjr
    · refine ⟨0, Or.inl rfl, Fin.ext ?_⟩
      rw [tau_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; change j.1 + 1 = r.1; omega

/-- Each coordinate contraction $v_{k, j}$ is continuous on $I_k = [y_{k,0}, y_{k, N_k}]$. -/
lemma continuousOn_v (k : Fin G.n) (j : Fin (G.N k)) :
    ContinuousOn (G.v k j) (G.coordInterval k) := by
  let c : ℝ≥0 := ⟨G.γ k j, (G.hγ_pos k j).le⟩
  have hlip : LipschitzOnWith c (G.v k j) (G.coordInterval k) := by
    intro z hz z' hz'
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal (p := c)]
    exact (ENNReal.ofReal_le_ofReal (G.hv_lip k j z z' hz hz')).trans_eq
      (ENNReal.ofReal_mul c.2)
  exact hlip.continuousOn

/-- Each coordinate contraction $v_{k, j}$ maps $I_k$ surjectively onto $I_{k, j}$. -/
lemma surjOn_v (k : Fin G.n) (j : Fin (G.N k)) :
    Set.SurjOn (G.v k j) (G.coordInterval k) (G.subInterval k j) := by
  intro w hw
  have hle : G.leftEnd k ≤ G.rightEnd k := (G.leftEnd_lt_rightEnd k).le
  rcases Nat.even_or_odd j.1 with hev | hodd
  · have hivt := intermediate_value_Icc hle (G.continuousOn_v k j)
    change Set.Icc (G.v k j (G.y k 0)) (G.v k j (G.y k ⟨G.N k, Nat.lt_succ_self _⟩)) ⊆
      G.v k j '' G.coordInterval k at hivt
    rw [(G.hv_odd k j hev).1, (G.hv_odd k j hev).2] at hivt
    exact hivt hw
  · have hivt := intermediate_value_Icc' hle (G.continuousOn_v k j)
    change Set.Icc (G.v k j (G.y k ⟨G.N k, Nat.lt_succ_self _⟩)) (G.v k j (G.y k 0)) ⊆
      G.v k j '' G.coordInterval k at hivt
    rw [(G.hv_even k j hodd).1, (G.hv_even k j hodd).2] at hivt
    exact hivt hw

/-- Each coordinate contraction $v_{k, j}$ is a bijection from $I_k$ onto $I_{k, j}$. -/
theorem bijOn_v (k : Fin G.n) (j : Fin (G.N k)) :
    Set.BijOn (G.v k j) (G.coordInterval k) (G.subInterval k j) :=
  ⟨G.hv_mapsTo k j, G.hv_inj k j, G.surjOn_v k j⟩

/-- For $w \in I_{k, j}$, the inverse image $v_{k, j}^{-1}(w)$ lies in $I_k$. -/
lemma vInv_mem_coordInterval (k : Fin G.n) (j : Fin (G.N k)) {w : ℝ} (hw : w ∈ G.subInterval k j) :
    G.vInv k j w ∈ G.coordInterval k := by
  obtain ⟨z, hz, hzw⟩ := G.surjOn_v k j hw
  rw [← hzw, G.hvInv_left k j z hz]
  exact hz

/-- Each coordinate inverse $v_{k, j}^{-1}$ is a bijection from $I_{k, j}$ onto $I_k$. -/
theorem bijOn_vInv (k : Fin G.n) (j : Fin (G.N k)) :
    Set.BijOn (G.vInv k j) (G.subInterval k j) (G.coordInterval k) := by
  refine ⟨fun w hw ↦ G.vInv_mem_coordInterval k j hw, fun w₁ hw₁ w₂ hw₂ h ↦ ?_,
    fun z hz ↦ ⟨G.v k j z, G.hv_mapsTo k j hz, G.hvInv_left k j z hz⟩⟩
  calc w₁ = G.v k j (G.vInv k j w₁) := (G.hvInv_right k j w₁ hw₁).symm
    _ = G.v k j (G.vInv k j w₂) := congrArg (G.v k j) h
    _ = w₂ := G.hvInv_right k j w₂ hw₂

end GridIntervalsAndTau

/-! ### 2. Canonical Affine Alternating Contraction Family -/

section AffineGridIFS

/-- Affine scaling coefficient $\alpha_{k, j}$ for the alternating affine contraction family. -/
noncomputable def affineAlpha (N : ℕ) (y : Fin (N + 1) → ℝ) (j : Fin N) : ℝ :=
  if Even j.1 then
    (y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ - y ⟨j.1, Nat.lt_succ_of_lt j.2⟩) /
      (y ⟨N, Nat.lt_succ_self _⟩ - y 0)
  else
    (y ⟨j.1, Nat.lt_succ_of_lt j.2⟩ - y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) /
      (y ⟨N, Nat.lt_succ_self _⟩ - y 0)

/-- Affine translation coefficient $\beta_{k, j}$ for the alternating affine contraction
family. -/
noncomputable def affineBeta (N : ℕ) (y : Fin (N + 1) → ℝ) (j : Fin N) : ℝ :=
  if Even j.1 then
    (y ⟨j.1, Nat.lt_succ_of_lt j.2⟩ * y ⟨N, Nat.lt_succ_self _⟩ -
        y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ * y 0) /
      (y ⟨N, Nat.lt_succ_self _⟩ - y 0)
  else
    (y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ * y ⟨N, Nat.lt_succ_self _⟩ -
        y ⟨j.1, Nat.lt_succ_of_lt j.2⟩ * y 0) /
      (y ⟨N, Nat.lt_succ_self _⟩ - y 0)

/-- Affine alternating contraction map $v_{k, j}(z) = \alpha_{k, j} z + \beta_{k, j}$. -/
noncomputable def affineMap (N : ℕ) (y : Fin (N + 1) → ℝ) (j : Fin N) (z : ℝ) : ℝ :=
  affineAlpha N y j * z + affineBeta N y j

/-- Inverse map $v_{k, j}^{-1}(w) = (w - \beta_{k, j}) / \alpha_{k, j}$ for `affineMap`. -/
noncomputable def affineInvMap (N : ℕ) (y : Fin (N + 1) → ℝ) (j : Fin N) (w : ℝ) : ℝ :=
  (w - affineBeta N y j) / affineAlpha N y j

/-- Contraction ratio $\gamma_{k, j} = (y_{k, j + 1} - y_{k, j}) / (y_{k, N_k} - y_{k, 0})$ for
`affineMap`. -/
noncomputable def affineScale (N : ℕ) (y : Fin (N + 1) → ℝ) (j : Fin N) : ℝ :=
  (y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ - y ⟨j.1, Nat.lt_succ_of_lt j.2⟩) /
    (y ⟨N, Nat.lt_succ_self _⟩ - y 0)

lemma affineScale_pos {N : ℕ} (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ} (hy : StrictMono y)
    (j : Fin N) :
    0 < affineScale N y j := by
  have hnum : 0 < y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ - y ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
    sub_pos.mpr (hy (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
  have hden : 0 < y ⟨N, Nat.lt_succ_self _⟩ - y 0 :=
    sub_pos.mpr (hy (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (N + 1)) < ⟨N, Nat.lt_succ_self _⟩ from
      Fin.mk_lt_mk.mpr (by omega)))
  exact div_pos hnum hden

lemma affineScale_lt_one {N : ℕ} (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ} (hy : StrictMono y)
    (j : Fin N) :
    affineScale N y j < 1 := by
  have hden : 0 < y ⟨N, Nat.lt_succ_self _⟩ - y 0 :=
    sub_pos.mpr (hy (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (N + 1)) < ⟨N, Nat.lt_succ_self _⟩ from
      Fin.mk_lt_mk.mpr (by omega)))
  rw [affineScale, div_lt_one hden]
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
  · have hlt : j.1 + 1 < N := by omega
    have h0 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (N + 1)) = 0 := Fin.ext hj0
    have h1 : y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ < y ⟨N, Nat.lt_succ_self _⟩ :=
      hy (Fin.mk_lt_mk.mpr hlt)
    rw [h0]; linarith
  · have h0 : y 0 < y ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
      hy (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (N + 1)) < ⟨j.1, Nat.lt_succ_of_lt j.2⟩ from
        Fin.mk_lt_mk.mpr hj_pos)
    have h1 : y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ≤ y ⟨N, Nat.lt_succ_self _⟩ :=
      hy.monotone (Fin.mk_le_mk.mpr j.2)
    linarith

lemma abs_affineAlpha_eq {N : ℕ} (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ} (hy : StrictMono y)
    (j : Fin N) :
    |affineAlpha N y j| = affineScale N y j := by
  have hpos := affineScale_pos hN hy j
  rcases Nat.even_or_odd j.1 with hev | hodd
  · have hEq : affineAlpha N y j = affineScale N y j := by simp [affineAlpha, affineScale, hev]
    rw [hEq, abs_of_pos hpos]
  · have hEq : affineAlpha N y j = -affineScale N y j := by
      simp only [affineAlpha, affineScale, Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]; ring
    rw [hEq, abs_neg, abs_of_pos hpos]

lemma affineAlpha_ne_zero {N : ℕ} (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ} (hy : StrictMono y)
    (j : Fin N) :
    affineAlpha N y j ≠ 0 := by
  intro h0
  have hpos := affineScale_pos hN hy j
  rw [← abs_affineAlpha_eq hN hy j, h0, abs_zero] at hpos
  exact lt_irrefl 0 hpos

lemma affineMap_endpoints {N : ℕ} (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ} (hy : StrictMono y)
    (j : Fin N) :
    (Even j.1 →
      affineMap N y j (y 0) = y ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ∧
      affineMap N y j (y ⟨N, Nat.lt_succ_self _⟩) = y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) ∧
    (Odd j.1 →
      affineMap N y j (y 0) = y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∧
      affineMap N y j (y ⟨N, Nat.lt_succ_self _⟩) = y ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
  have hne : y ⟨N, Nat.lt_succ_self _⟩ - y 0 ≠ 0 :=
    sub_ne_zero.mpr (hy (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (N + 1)) < ⟨N, Nat.lt_succ_self _⟩
      from Fin.mk_lt_mk.mpr (by omega))).ne'
  refine ⟨fun hev ↦ ⟨?_, ?_⟩, fun hodd ↦ ⟨?_, ?_⟩⟩
  · simp only [affineMap, affineAlpha, affineBeta, hev, ↓reduceIte]; field_simp; ring
  · simp only [affineMap, affineAlpha, affineBeta, hev, ↓reduceIte]; field_simp; ring
  · have hnot : ¬ Even j.1 := Nat.not_even_iff_odd.mpr hodd
    simp only [affineMap, affineAlpha, affineBeta, hnot, ↓reduceIte]; field_simp; ring
  · have hnot : ¬ Even j.1 := Nat.not_even_iff_odd.mpr hodd
    simp only [affineMap, affineAlpha, affineBeta, hnot, ↓reduceIte]; field_simp; ring

/-- Canonical `GridIFS` built from the affine alternating contractions $v_{k, j}(z) =
\alpha_{k, j} z + \beta_{k, j}$ for any dimension $n \ge 2$, subdivision counts $N_k \ge 2$,
and strictly monotone grid nodes $y_{k, 0} < \cdots < y_{k, N_k}$. -/
noncomputable def ofAffine (n : ℕ) (hn : 2 ≤ n) (N : Fin n → ℕ) (hN : ∀ k, 2 ≤ N k)
    (y : ∀ k, Fin (N k + 1) → ℝ) (hy : ∀ k, StrictMono (y k)) : GridIFS where
  n := n
  hn := hn
  N := N
  hN := fun k ↦ Nat.one_le_of_lt (hN k)
  y := y
  hy := hy
  v := fun k j ↦ affineMap (N k) (y k) j
  vInv := fun k j ↦ affineInvMap (N k) (y k) j
  γ := fun k j ↦ affineScale (N k) (y k) j
  hγ_pos := fun k j ↦ affineScale_pos (hN k) (hy k) j
  hγ_lt := fun k j ↦ affineScale_lt_one (hN k) (hy k) j
  hv_lip := fun k j z z' _ _ ↦ by
    have hsub : affineMap (N k) (y k) j z - affineMap (N k) (y k) j z' =
        affineAlpha (N k) (y k) j * (z - z') := by
      simp only [affineMap]; ring
    rw [hsub, abs_mul, abs_affineAlpha_eq (hN k) (hy k) j]
  hv_odd := fun k j hev ↦ (affineMap_endpoints (hN k) (hy k) j).1 hev
  hv_even := fun k j hodd ↦ (affineMap_endpoints (hN k) (hy k) j).2 hodd
  hv_mapsTo := fun k j z ⟨hz0, hzN⟩ ↦ by
    have hkN := hN k
    have hden : 0 < y k ⟨N k, Nat.lt_succ_self _⟩ - y k 0 :=
      sub_pos.mpr (hy k (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (N k + 1)) <
        ⟨N k, Nat.lt_succ_self _⟩ from Fin.mk_lt_mk.mpr (by omega)))
    have hep := affineMap_endpoints hkN (hy k) j
    rcases Nat.even_or_odd j.1 with hev | hodd
    · have hα : 0 ≤ affineAlpha (N k) (y k) j := by
        simp only [affineAlpha, hev, ↓reduceIte]
        exact div_nonneg (sub_nonneg.mpr ((hy k).monotone (Fin.mk_le_mk.mpr (Nat.le_succ _))))
          hden.le
      have h0 : affineAlpha (N k) (y k) j * y k 0 + affineBeta (N k) (y k) j =
          y k ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := (hep.1 hev).1
      have h1 : affineAlpha (N k) (y k) j * y k ⟨N k, Nat.lt_succ_self _⟩ +
          affineBeta (N k) (y k) j = y k ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := (hep.1 hev).2
      refine ⟨?_, ?_⟩
      · rw [← h0]; exact add_le_add (mul_le_mul_of_nonneg_left hz0 hα) le_rfl
      · rw [← h1]; exact add_le_add (mul_le_mul_of_nonneg_left hzN hα) le_rfl
    · have hα : affineAlpha (N k) (y k) j ≤ 0 := by
        simp only [affineAlpha, Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr ((hy k).monotone (Fin.mk_le_mk.mpr (Nat.le_succ _)))) hden.le
      have h0 : affineAlpha (N k) (y k) j * y k ⟨N k, Nat.lt_succ_self _⟩ +
          affineBeta (N k) (y k) j = y k ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := (hep.2 hodd).2
      have h1 : affineAlpha (N k) (y k) j * y k 0 + affineBeta (N k) (y k) j =
          y k ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := (hep.2 hodd).1
      refine ⟨?_, ?_⟩
      · rw [← h0]; exact add_le_add (mul_le_mul_of_nonpos_left hzN hα) le_rfl
      · rw [← h1]; exact add_le_add (mul_le_mul_of_nonpos_left hz0 hα) le_rfl
  hv_inj := fun k j z _ z' _ h ↦ by
    simp only [affineMap] at h
    exact mul_left_cancel₀ (affineAlpha_ne_zero (hN k) (hy k) j) (add_right_cancel h)
  hvInv_left := fun k j z _ ↦ by
    have hne := affineAlpha_ne_zero (hN k) (hy k) j
    simp only [affineMap, affineInvMap]; field_simp; ring
  hvInv_right := fun k j w _ ↦ by
    have hne := affineAlpha_ne_zero (hN k) (hy k) j
    simp only [affineMap, affineInvMap]; field_simp; ring
  hvInv_cont := fun k j ↦
    (continuousOn_id.sub continuousOn_const).div_const (affineAlpha (N k) (y k) j)

/-- Concrete $2$-dimensional `GridIFS` on $[0, 2]^2$ with $2 \times 2$ uniform subdivisions. -/
noncomputable def canonicalUnitGrid : GridIFS :=
  ofAffine 2 le_rfl (fun _ ↦ 2) (fun _ ↦ le_rfl) (fun _ i ↦ (i : ℝ))
    (fun _ _ _ h ↦ Nat.cast_lt.mpr h)

@[simp, grind =]
lemma canonicalUnitGrid_y (k : Fin canonicalUnitGrid.n) (i : Fin (canonicalUnitGrid.N k + 1)) :
    canonicalUnitGrid.y k i = (i.1 : ℝ) := rfl

end AffineGridIFS

/-! ### 3. Rectangular Domain and Hyperbolic Iterated Function System -/

section DomainAndHyperbolicIFS

variable (G : GridIFS)

/-- The compact rectangular domain $\mathcal{I}^n = \prod_{k=1}^n [y_{k,0}, y_{k, N_k}]$ as a
subset of `EuclideanSpace ℝ (Fin G.n)`. -/
def domainSet : Set (EuclideanSpace ℝ (Fin G.n)) :=
  {x | ∀ k, x k ∈ G.coordInterval k}

@[simp, grind =]
lemma mem_domainSet_iff {x : EuclideanSpace ℝ (Fin G.n)} :
    x ∈ G.domainSet ↔ ∀ k, x k ∈ G.coordInterval k := Iff.rfl

lemma isClosed_domainSet : IsClosed G.domainSet := by
  rw [show G.domainSet = ⋂ k : Fin G.n, {x : EuclideanSpace ℝ (Fin G.n) | x k ∈ G.coordInterval k}
    from by ext x; simp]
  exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ k)

/-- The rectangular domain `G.domainSet` is compact in `EuclideanSpace ℝ (Fin G.n)`. -/
theorem isCompact_domainSet : IsCompact G.domainSet := by
  let e := (PiLp.homeomorph 2 (fun _ : Fin G.n ↦ ℝ)).symm
  have h_eq : G.domainSet = e '' Set.pi Set.univ (fun k ↦ G.coordInterval k) := by
    ext x
    simp only [mem_domainSet_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨f, hf, hfx⟩ k ↦ hfx ▸ hf k⟩
  rw [h_eq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous

/-- The compact domain subtype $\mathcal{I}^n$ in `EuclideanSpace ℝ (Fin G.n)`. -/
abbrev Domain : Type := ↥G.domainSet

instance instNonemptyDomain : Nonempty G.Domain :=
  ⟨⟨WithLp.toLp 2 (fun k ↦ G.leftEnd k), fun k ↦ G.leftEnd_mem_coordInterval k⟩⟩

instance instCompactSpaceDomain : CompactSpace G.Domain :=
  isCompact_iff_compactSpace.mp G.isCompact_domainSet

instance instCompleteSpaceDomain : CompleteSpace G.Domain :=
  G.isClosed_domainSet.completeSpace_coe

lemma secondCountableTopology_domain : SecondCountableTopology G.Domain := inferInstance

/-- Multi-index type $\prod_{k=1}^n \mathrm{Fin}\,N_k$ indexing the grid subrectangles. -/
abbrev SubrectIndex : Type := ∀ k : Fin G.n, Fin (G.N k)

instance instNonemptySubrectIndex : Nonempty G.SubrectIndex := ⟨fun k ↦ ⟨0, G.hN k⟩⟩

/-- The closed grid subrectangle $R_{\mathbf{j}} = \prod_{k=1}^n I_{k, j_k} \subseteq
\mathcal{I}^n$. -/
def subrect (j : G.SubrectIndex) : Set G.Domain :=
  {x : G.Domain | ∀ k, x.1 k ∈ G.subInterval k (j k)}

@[simp, grind =]
lemma mem_subrect_iff (j : G.SubrectIndex) {x : G.Domain} :
    x ∈ G.subrect j ↔ ∀ k, x.1 k ∈ G.subInterval k (j k) := Iff.rfl

lemma isClosed_subrect (j : G.SubrectIndex) : IsClosed (G.subrect j) := by
  rw [show G.subrect j = ⋂ k : Fin G.n, {x : G.Domain | x.1 k ∈ G.subInterval k (j k)}
    from by ext x; simp]
  exact isClosed_iInter fun k ↦
    isClosed_Icc.preimage ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val)

/-- Coordinatewise branch contraction $\Theta_{\mathbf{j}}(x) = (v_{1, j_1}(x_1), \dots,
v_{n, j_n}(x_n))$ on `G.Domain`. -/
def branchMap (j : G.SubrectIndex) (x : G.Domain) : G.Domain :=
  ⟨WithLp.toLp 2 (fun k ↦ G.v k (j k) (x.1 k)),
    fun k ↦ G.subInterval_subset_coordInterval k (j k) (G.hv_mapsTo k (j k) (x.2 k))⟩

@[simp, grind =]
lemma branchMap_apply (j : G.SubrectIndex) (x : G.Domain) (k : Fin G.n) :
    (G.branchMap j x).1 k = G.v k (j k) (x.1 k) := rfl

/-- Branch inverse map $\Theta_{\mathbf{j}}^{-1}(y) = (v_{1, j_1}^{-1}(y_1), \dots,
v_{n, j_n}^{-1}(y_n))$ on `G.Domain` (returning `G.leftEnd k` outside $I_{k, j_k}$). -/
noncomputable def branchInv (j : G.SubrectIndex) (x : G.Domain) : G.Domain := by
  classical
  exact ⟨WithLp.toLp 2 (fun k ↦
      if x.1 k ∈ G.subInterval k (j k) then G.vInv k (j k) (x.1 k) else G.leftEnd k),
    fun k ↦ by
      dsimp only
      split_ifs with hk
      · exact G.vInv_mem_coordInterval k (j k) hk
      · exact G.leftEnd_mem_coordInterval k⟩

@[simp, grind =]
lemma branchInv_apply_of_mem (j : G.SubrectIndex) {x : G.Domain} (hx : x ∈ G.subrect j)
    (k : Fin G.n) :
    (G.branchInv j x).1 k = G.vInv k (j k) (x.1 k) := by
  classical
  dsimp only [branchInv]
  split_ifs with h
  · rfl
  · exact False.elim (h (hx k))

lemma branchMap_mem_subrect (j : G.SubrectIndex) (x : G.Domain) :
    G.branchMap j x ∈ G.subrect j :=
  fun k ↦ G.hv_mapsTo k (j k) (x.2 k)

/-- Left inverse identity $\Theta_{\mathbf{j}}^{-1}(\Theta_{\mathbf{j}}(x)) = x$ on `G.Domain`. -/
@[simp]
theorem branchInv_branchMap (j : G.SubrectIndex) (x : G.Domain) :
    G.branchInv j (G.branchMap j x) = x := by
  ext k
  rw [G.branchInv_apply_of_mem j (G.branchMap_mem_subrect j x) k, branchMap_apply]
  exact G.hvInv_left k (j k) (x.1 k) (x.2 k)

/-- Right inverse identity $\Theta_{\mathbf{j}}(\Theta_{\mathbf{j}}^{-1}(y)) = y$ for
$y \in R_{\mathbf{j}}$. -/
@[simp]
theorem branchMap_branchInv (j : G.SubrectIndex) {y : G.Domain} (hy : y ∈ G.subrect j) :
    G.branchMap j (G.branchInv j y) = y := by
  ext k
  rw [branchMap_apply, G.branchInv_apply_of_mem j hy k]
  exact G.hvInv_right k (j k) (y.1 k) (hy k)

/-- Each branch inverse $\Theta_{\mathbf{j}}^{-1}$ is continuous on the subrectangle
$R_{\mathbf{j}}$. -/
theorem continuousOn_branchInv (j : G.SubrectIndex) :
    ContinuousOn (G.branchInv j) (G.subrect j) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcoord :
      Continuous (fun x : G.subrect j ↦ fun k : Fin G.n ↦ G.vInv k (j k) (x.1.1 k)) :=
    continuous_pi fun k ↦ continuousOn_iff_continuous_domRestrict.mp ((G.hvInv_cont k (j k)).comp
      ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val).continuousOn
      (fun _ (hx : _ ∈ G.subrect j) ↦ hx k))
  have hsub : Continuous (fun x : G.subrect j ↦
      (⟨WithLp.toLp 2 (fun k : Fin G.n ↦ G.vInv k (j k) (x.1.1 k)),
        fun k ↦ G.vInv_mem_coordInterval k (j k) (x.2 k)⟩ : G.Domain)) :=
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp hcoord) _
  exact hsub.congr fun x ↦
    Subtype.ext (PiLp.ext fun k ↦ (G.branchInv_apply_of_mem j x.2 k).symm)

/-- Maximum coordinate contraction factor
$\gamma_{\max} := \sup_{k, i} \gamma_{k, i} \in \mathbb{R}_{\ge 0}$. -/
noncomputable def maxCoordScale : ℝ≥0 :=
  Finset.univ.sup fun p : (k : Fin G.n) × Fin (G.N k) ↦ ⟨G.γ p.1 p.2, (G.hγ_pos p.1 p.2).le⟩

lemma le_maxCoordScale (k : Fin G.n) (i : Fin (G.N k)) :
    G.γ k i ≤ (G.maxCoordScale : ℝ) :=
  Subtype.mk_le_mk.mp (Finset.le_sup
    (f := fun p : (k : Fin G.n) × Fin (G.N k) ↦ (⟨G.γ p.1 p.2, (G.hγ_pos p.1 p.2).le⟩ : ℝ≥0))
    (Finset.mem_univ ⟨k, i⟩))

theorem maxCoordScale_lt_one : G.maxCoordScale < 1 :=
  (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun p _ ↦
    Subtype.mk_lt_mk.mpr (G.hγ_lt p.1 p.2)

/-- Euclidean distance contraction bound for $\Theta_{\mathbf{j}}$ on `G.Domain`. -/
theorem dist_branchMap_le (j : G.SubrectIndex) (x y : G.Domain) :
    dist (G.branchMap j x) (G.branchMap j y) ≤ G.maxCoordScale * dist x y := by
  have hsq : dist (G.branchMap j x) (G.branchMap j y) ^ 2 ≤
      ((G.maxCoordScale : ℝ) * dist x y) ^ 2 := by
    rw [Subtype.dist_eq, Subtype.dist_eq, mul_pow, PiLp.dist_sq_eq_of_L2,
      PiLp.dist_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    rw [Real.dist_eq, Real.dist_eq, branchMap_apply, branchMap_apply]
    exact (G.hv_lip k (j k) (x.1 k) (y.1 k) (x.2 k) (y.2 k)).trans
      (mul_le_mul_of_nonneg_right (G.le_maxCoordScale k (j k)) (abs_nonneg _))
  simpa only [Real.sqrt_sq dist_nonneg,
    Real.sqrt_sq (mul_nonneg G.maxCoordScale.coe_nonneg dist_nonneg)] using Real.sqrt_le_sqrt hsq

/-- Each branch map $\Theta_{\mathbf{j}}$ is `G.maxCoordScale`-Lipschitz on `G.Domain`. -/
theorem lipschitzWith_branchMap (j : G.SubrectIndex) :
    LipschitzWith G.maxCoordScale (G.branchMap j) :=
  LipschitzWith.of_dist_le_mul (G.dist_branchMap_le j)

/-- The branch maps $\Theta_{\mathbf{j}}$ form a hyperbolic IFS on `G.Domain`. -/
theorem isHyperbolicIFSWith_branchMap :
    Dynamics.IsHyperbolicIFSWith G.maxCoordScale G.branchMap :=
  ⟨G.maxCoordScale_lt_one, G.lipschitzWith_branchMap⟩

/-- The grid subrectangles $R_{\mathbf{j}}$ cover `G.Domain`. -/
theorem iUnion_subrect_eq_univ : (⋃ j : G.SubrectIndex, G.subrect j) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_subrect_iff, Set.mem_univ, iff_true]
  have hcoord : ∀ k : Fin G.n, ∃ i : Fin (G.N k), x.1 k ∈ G.subInterval k i := fun k ↦ by
    have hx := x.2 k; rw [← G.iUnion_subInterval_eq k, Set.mem_iUnion] at hx; exact hx
  exact ⟨fun k ↦ (hcoord k).choose, fun k ↦ (hcoord k).choose_spec⟩

/-- The range of $\Theta_{\mathbf{j}}$ on `G.Domain` equals the subrectangle $R_{\mathbf{j}}$. -/
theorem range_branchMap_eq_subrect (j : G.SubrectIndex) :
    Set.range (G.branchMap j) = G.subrect j := by
  ext y
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ G.branchMap_mem_subrect j x,
    fun hy ↦ ⟨G.branchInv j y, G.branchMap_branchInv j hy⟩⟩

/-- The Hutchinson attractor of `G.branchMap` on `G.Domain` is `Set.univ`. -/
theorem attractor_branchMap_eq_univ :
    (G.isHyperbolicIFSWith_branchMap.isHyperbolicIFS.attractor : Set G.Domain) = Set.univ := by
  have hunion : (⋃ j : G.SubrectIndex,
      G.branchMap j '' ((⊤ : TopologicalSpace.NonemptyCompacts G.Domain) : Set G.Domain)) =
      ((⊤ : TopologicalSpace.NonemptyCompacts G.Domain) : Set G.Domain) := by
    simp only [TopologicalSpace.NonemptyCompacts.coe_top, Set.image_univ,
      G.range_branchMap_eq_subrect, G.iUnion_subrect_eq_univ]
  exact congr_arg SetLike.coe (Dynamics.eq_attractor_of_iUnion_image_eq
    G.isHyperbolicIFSWith_branchMap.isHyperbolicIFS hunion).symm

/-- Every branch map $\Theta_{\mathbf{j}} : G.\mathrm{Domain} \to G.\mathrm{Domain}$ is
injective. -/
theorem injective_branchMap (j : G.SubrectIndex) : Function.Injective (G.branchMap j) :=
  Function.LeftInverse.injective (G.branchInv_branchMap j)

end DomainAndHyperbolicIFS

/-! ### 4. Continuous Read–Bajraktarević Operator and Skew-Product Graph Attractor -/

section ContinuousRBOperator

variable (G : GridIFS)

/-- Multi-index type $\prod_{k=1}^n \mathrm{Fin}\,(N_k + 1)$ indexing the grid interpolation
nodes. -/
abbrev GridNodeIndex : Type := ∀ k : Fin G.n, Fin (G.N k + 1)

/-- Grid interpolation node $(y_{1, m_1}, \dots, y_{n, m_n}) \in G.\mathrm{Domain}$. -/
def gridNode (m : G.GridNodeIndex) : G.Domain :=
  ⟨WithLp.toLp 2 (fun k ↦ G.y k (m k)), fun k ↦ G.y_mem_coordInterval k (m k)⟩

@[simp, grind =]
lemma gridNode_apply (m : G.GridNodeIndex) (k : Fin G.n) :
    (G.gridNode m).1 k = G.y k (m k) := rfl

/-- The grid-node map `G.gridNode` is injective. -/
theorem injective_gridNode : Function.Injective G.gridNode := fun _ _ h ↦
  funext fun k ↦ (G.hy k).injective (congrArg (fun u : G.Domain ↦ u.1 k) h)

lemma branchMap_gridNode (j : G.SubrectIndex) (m : G.GridNodeIndex)
    (hm : ∀ k, (m k).1 = 0 ∨ (m k).1 = G.N k) :
    G.branchMap j (G.gridNode m) = G.gridNode (fun k ↦ G.tau k (j k) (m k)) :=
  Subtype.ext (PiLp.ext fun k ↦ G.v_boundary_eq_tau k (j k) (m k) (hm k))

lemma exists_corner_gridNode_of_mem_subrect (j : G.SubrectIndex) (r : G.GridNodeIndex)
    (hr : G.gridNode r ∈ G.subrect j) :
    ∃ m : G.GridNodeIndex,
      (∀ k, (m k).1 = 0 ∨ (m k).1 = G.N k) ∧
      (fun k ↦ G.tau k (j k) (m k)) = r ∧
      G.branchInv j (G.gridNode r) = G.gridNode m := by
  have hcoord : ∀ k : Fin G.n,
      ∃ mk : Fin (G.N k + 1), (mk.1 = 0 ∨ mk.1 = G.N k) ∧ G.tau k (j k) mk = r k :=
    fun k ↦ G.exists_tau_eq_of_mem_subInterval k (j k) (r k) (hr k)
  refine ⟨fun k ↦ (hcoord k).choose, fun k ↦ (hcoord k).choose_spec.1,
    funext fun k ↦ (hcoord k).choose_spec.2, Subtype.ext (PiLp.ext fun k ↦ ?_)⟩
  rw [G.branchInv_apply_of_mem j hr k, gridNode_apply, gridNode_apply]
  conv_lhs => rw [← (hcoord k).choose_spec.2]
  exact G.vInv_tau_eq k (j k) (hcoord k).choose (hcoord k).choose_spec.1

/-- Closed affine subspace $\mathcal{C}_*(\mathcal{I}^n) \subseteq C(G.\mathrm{Domain}, \mathbb{R})$
of continuous functions interpolating $x$ at all grid nodes `G.gridNode m`. -/
def interpContinuousSpace (x : G.GridNodeIndex → ℝ) : Set C(G.Domain, ℝ) :=
  {g : C(G.Domain, ℝ) | ∀ m : G.GridNodeIndex, g (G.gridNode m) = x m}

@[simp, grind =]
lemma mem_interpContinuousSpace_iff {x : G.GridNodeIndex → ℝ} {g : C(G.Domain, ℝ)} :
    g ∈ G.interpContinuousSpace x ↔ ∀ m : G.GridNodeIndex, g (G.gridNode m) = x m := Iff.rfl

/-- `G.interpContinuousSpace x` is closed in $C(G.\mathrm{Domain}, \mathbb{R})$. -/
theorem isClosed_interpContinuousSpace (x : G.GridNodeIndex → ℝ) :
    IsClosed (G.interpContinuousSpace x) := by
  rw [show G.interpContinuousSpace x =
      ⋂ m : G.GridNodeIndex, {g : C(G.Domain, ℝ) | g (G.gridNode m) = x m}
    from by ext g; simp]
  exact isClosed_iInter fun m ↦ isClosed_eq (continuous_eval_const (G.gridNode m)) continuous_const

/-- `G.interpContinuousSpace x` is a complete metric space under the induced uniform metric. -/
instance instCompleteSpaceInterpContinuousSpace (x : G.GridNodeIndex → ℝ) :
    CompleteSpace (G.interpContinuousSpace x) :=
  (G.isClosed_interpContinuousSpace x).completeSpace_coe

/-- One-dimensional piecewise-linear hat basis function along coordinate `k` centered at `m`. -/
noncomputable def coordHat (k : Fin G.n) (m : Fin (G.N k + 1)) (t : ℝ) : ℝ :=
  if hm0 : m.1 = 0 then
    max 0 (min 1 ((G.y k ⟨1, Nat.succ_lt_succ (G.hN k)⟩ - t) /
      (G.y k ⟨1, Nat.succ_lt_succ (G.hN k)⟩ - G.y k 0)))
  else if hmN : m.1 = G.N k then
    max 0 (min 1 ((t - G.y k ⟨G.N k - 1, Nat.lt_succ_of_lt (Nat.sub_lt (G.hN k) one_pos)⟩) /
      (G.y k ⟨G.N k, Nat.lt_succ_self _⟩ -
        G.y k ⟨G.N k - 1, Nat.lt_succ_of_lt (Nat.sub_lt (G.hN k) one_pos)⟩)))
  else
    have hm_lt : m.1 < G.N k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp m.2) hmN
    have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero hm0
    have hlt₁ : m.1 - 1 < G.N k := Nat.lt_trans (Nat.sub_lt hm_pos one_pos) hm_lt
    max 0 (min
      ((t - G.y k ⟨m.1 - 1, Nat.lt_succ_of_lt hlt₁⟩) /
        (G.y k m - G.y k ⟨m.1 - 1, Nat.lt_succ_of_lt hlt₁⟩))
      ((G.y k ⟨m.1 + 1, Nat.succ_lt_succ hm_lt⟩ - t) /
        (G.y k ⟨m.1 + 1, Nat.succ_lt_succ hm_lt⟩ - G.y k m)))

@[fun_prop]
lemma continuous_coordHat (k : Fin G.n) (m : Fin (G.N k + 1)) :
    Continuous (G.coordHat k m) := by
  unfold coordHat; split_ifs <;> fun_prop

lemma coordHat_y_self (k : Fin G.n) (m : Fin (G.N k + 1)) :
    G.coordHat k m (G.y k m) = 1 := by
  unfold coordHat
  split_ifs with hm0 hmN
  · obtain rfl : m = 0 := Fin.ext hm0
    have hpos : G.y k ⟨1, Nat.succ_lt_succ (G.hN k)⟩ - G.y k 0 ≠ 0 :=
      sub_ne_zero.mpr (G.hy k (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (G.N k + 1)) <
        ⟨1, Nat.succ_lt_succ (G.hN k)⟩ from Fin.mk_lt_mk.mpr one_pos)).ne'
    rw [div_self hpos, min_self, max_eq_right zero_le_one]
  · obtain rfl : m = ⟨G.N k, Nat.lt_succ_self _⟩ := Fin.ext hmN
    have hlt : G.N k - 1 < G.N k := Nat.sub_lt (G.hN k) one_pos
    have hpos : G.y k ⟨G.N k, Nat.lt_succ_self _⟩ -
        G.y k ⟨G.N k - 1, Nat.lt_succ_of_lt hlt⟩ ≠ 0 :=
      sub_ne_zero.mpr (G.hy k (Fin.mk_lt_mk.mpr hlt)).ne'
    rw [div_self hpos, min_self, max_eq_right zero_le_one]
  · dsimp only
    have hm_lt : m.1 < G.N k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp m.2) hmN
    have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero hm0
    have hlt₁ : m.1 - 1 < G.N k := Nat.lt_trans (Nat.sub_lt hm_pos one_pos) hm_lt
    have hpos₁ : G.y k m - G.y k ⟨m.1 - 1, Nat.lt_succ_of_lt hlt₁⟩ ≠ 0 :=
      sub_ne_zero.mpr (G.hy k (Fin.mk_lt_mk.mpr (Nat.sub_lt hm_pos one_pos))).ne'
    have hpos₂ : G.y k ⟨m.1 + 1, Nat.succ_lt_succ hm_lt⟩ - G.y k m ≠ 0 :=
      sub_ne_zero.mpr (G.hy k (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))).ne'
    rw [div_self hpos₁, div_self hpos₂, min_self, max_eq_right zero_le_one]

lemma coordHat_y_ne (k : Fin G.n) {m r : Fin (G.N k + 1)} (hmr : m ≠ r) :
    G.coordHat k m (G.y k r) = 0 := by
  have hval_ne : m.1 ≠ r.1 := fun h ↦ hmr (Fin.ext h)
  unfold coordHat
  split_ifs with hm0 hmN
  · have hnum : G.y k ⟨1, Nat.succ_lt_succ (G.hN k)⟩ - G.y k r ≤ 0 :=
      sub_nonpos.mpr ((G.hy k).monotone (Fin.mk_le_mk.mpr (by omega)))
    have hden : 0 < G.y k ⟨1, Nat.succ_lt_succ (G.hN k)⟩ - G.y k 0 :=
      sub_pos.mpr (G.hy k (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (G.N k + 1)) <
        ⟨1, Nat.succ_lt_succ (G.hN k)⟩ from Fin.mk_lt_mk.mpr one_pos))
    exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg hnum hden.le))
  · have hlt : G.N k - 1 < G.N k := Nat.sub_lt (G.hN k) one_pos
    have hnum : G.y k r - G.y k ⟨G.N k - 1, Nat.lt_succ_of_lt hlt⟩ ≤ 0 :=
      sub_nonpos.mpr ((G.hy k).monotone (Fin.mk_le_mk.mpr (by have := r.2; omega)))
    have hden : 0 < G.y k ⟨G.N k, Nat.lt_succ_self _⟩ -
        G.y k ⟨G.N k - 1, Nat.lt_succ_of_lt hlt⟩ :=
      sub_pos.mpr (G.hy k (Fin.mk_lt_mk.mpr hlt))
    exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg hnum hden.le))
  · dsimp only
    have hm_lt : m.1 < G.N k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp m.2) hmN
    have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero hm0
    have hlt₁ : m.1 - 1 < G.N k := Nat.lt_trans (Nat.sub_lt hm_pos one_pos) hm_lt
    rcases lt_or_gt_of_ne hval_ne with hlt_mr | hgt_mr
    · have hnum : G.y k ⟨m.1 + 1, Nat.succ_lt_succ hm_lt⟩ - G.y k r ≤ 0 :=
        sub_nonpos.mpr ((G.hy k).monotone (Fin.mk_le_mk.mpr hlt_mr))
      have hden : 0 < G.y k ⟨m.1 + 1, Nat.succ_lt_succ hm_lt⟩ - G.y k m :=
        sub_pos.mpr (G.hy k (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
      exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg hnum hden.le))
    · have hnum : G.y k r - G.y k ⟨m.1 - 1, Nat.lt_succ_of_lt hlt₁⟩ ≤ 0 :=
        sub_nonpos.mpr ((G.hy k).monotone (Fin.mk_le_mk.mpr (by omega)))
      have hden : 0 < G.y k m - G.y k ⟨m.1 - 1, Nat.lt_succ_of_lt hlt₁⟩ :=
        sub_pos.mpr (G.hy k (Fin.mk_lt_mk.mpr (Nat.sub_lt hm_pos one_pos)))
      exact max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg hnum hden.le))

/-- Explicit multilinear hat-basis tensor-product interpolant on `G.Domain` matching `x` at all
grid nodes `G.gridNode m`. -/
noncomputable def multilinearInterpolant (x : G.GridNodeIndex → ℝ) : C(G.Domain, ℝ) where
  toFun u := ∑ m : G.GridNodeIndex, x m * ∏ k : Fin G.n, G.coordHat k (m k) (u.1 k)
  continuous_toFun := by
    have hcoord : ∀ k : Fin G.n, Continuous (fun u : G.Domain ↦ u.1 k) := fun k ↦
      (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
    fun_prop

/-- `G.multilinearInterpolant x` belongs to `G.interpContinuousSpace x`. -/
theorem multilinearInterpolant_mem (x : G.GridNodeIndex → ℝ) :
    G.multilinearInterpolant x ∈ G.interpContinuousSpace x := by
  intro r
  dsimp only [multilinearInterpolant, ContinuousMap.coe_mk, gridNode_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.prod_eq_one (fun k _ ↦ G.coordHat_y_self k (r k)), mul_one]
  · intro m _ hmr
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hmr
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (G.coordHat_y_ne k hk), mul_zero]
  · intro hr
    exact False.elim (hr (Finset.mem_univ r))

/-- The continuous interpolation space $\mathcal{C}_*(\mathcal{I}^n)$ is nonempty for every
choice of grid data `x`. -/
theorem nonempty_interpContinuousSpace (x : G.GridNodeIndex → ℝ) :
    Nonempty (G.interpContinuousSpace x) :=
  ⟨⟨G.multilinearInterpolant x, G.multilinearInterpolant_mem x⟩⟩

/-- Boundary-vanishing polynomial bubble $\psi(w) = \prod_{k=1}^n \frac{4(w_k - y_{k,0})
(y_{k, N_k} - w_k)}{(y_{k, N_k} - y_{k,0})^2} \in [0, 1]$ on `G.Domain`. -/
noncomputable def boundaryBubble (w : G.Domain) : ℝ :=
  ∏ k : Fin G.n,
    4 * (w.1 k - G.leftEnd k) * (G.rightEnd k - w.1 k) / (G.rightEnd k - G.leftEnd k) ^ 2

@[fun_prop]
lemma continuous_boundaryBubble : Continuous G.boundaryBubble := by
  unfold boundaryBubble; fun_prop

lemma boundaryBubble_nonneg (w : G.Domain) : 0 ≤ G.boundaryBubble w :=
  Finset.prod_nonneg fun k _ ↦
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (w.2 k).1))
      (sub_nonneg.mpr (w.2 k).2)) (sq_nonneg _)

private lemma fin_prod_le_one : ∀ (m : ℕ) (f : Fin m → ℝ),
    (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) → ∏ i : Fin m, f i ≤ 1
  | 0, _, _, _ => by simp
  | m + 1, f, h0, h1 => by
    rw [Fin.prod_univ_succ]
    calc f 0 * ∏ i : Fin m, f i.succ
        ≤ 1 * ∏ i : Fin m, f i.succ :=
          mul_le_mul_of_nonneg_right (h1 0) (Finset.prod_nonneg fun i _ ↦ h0 i.succ)
      _ = ∏ i : Fin m, f i.succ := one_mul _
      _ ≤ 1 := fin_prod_le_one m (fun i ↦ f i.succ) (fun i ↦ h0 i.succ) (fun i ↦ h1 i.succ)

lemma boundaryBubble_le_one (w : G.Domain) : G.boundaryBubble w ≤ 1 := by
  refine fin_prod_le_one G.n _
    (fun k ↦ div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (w.2 k).1))
      (sub_nonneg.mpr (w.2 k).2)) (sq_nonneg _))
    fun k ↦ ?_
  rw [div_le_one (sq_pos_of_pos (sub_pos.mpr (G.leftEnd_lt_rightEnd k)))]
  nlinarith [sq_nonneg (G.rightEnd k + G.leftEnd k - 2 * w.1 k)]

lemma boundaryBubble_eq_zero_of_endpoint {w : G.Domain} {k : Fin G.n}
    (hk : w.1 k = G.leftEnd k ∨ w.1 k = G.rightEnd k) :
    G.boundaryBubble w = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ k) (by rcases hk with h | h <;> simp [h])

lemma vInv_endpoint_of_mem_inter {i j : G.SubrectIndex} {u : G.Domain}
    (hi : u ∈ G.subrect i) (hj : u ∈ G.subrect j) {k : Fin G.n} (hij : i k ≠ j k) :
    (G.branchInv i u).1 k = G.leftEnd k ∨ (G.branchInv i u).1 k = G.rightEnd k := by
  rw [G.branchInv_apply_of_mem i hi k]
  have hne : (i k).1 ≠ (j k).1 := fun h ↦ hij (Fin.ext h)
  have hiu := hi k; have hju := hj k
  rw [mem_subInterval_iff] at hiu hju
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hle : G.y k ⟨(i k).1 + 1, Nat.succ_lt_succ (i k).2⟩ ≤
        G.y k ⟨(j k).1, Nat.lt_succ_of_lt (j k).2⟩ := (G.hy k).monotone (Fin.mk_le_mk.mpr hab)
    have hu_eq : u.1 k = G.y k ⟨(i k).1 + 1, Nat.succ_lt_succ (i k).2⟩ := by linarith
    rw [hu_eq]
    rcases Nat.even_or_odd (i k).1 with hev | hodd
    · exact Or.inr (by
        rw [← (G.hv_odd k (i k) hev).2]
        exact G.hvInv_left k (i k) (G.rightEnd k) (G.rightEnd_mem_coordInterval k))
    · exact Or.inl (by
        rw [← (G.hv_even k (i k) hodd).1]
        exact G.hvInv_left k (i k) (G.leftEnd k) (G.leftEnd_mem_coordInterval k))
  · have hle : G.y k ⟨(j k).1 + 1, Nat.succ_lt_succ (j k).2⟩ ≤
        G.y k ⟨(i k).1, Nat.lt_succ_of_lt (i k).2⟩ := (G.hy k).monotone (Fin.mk_le_mk.mpr hba)
    have hu_eq : u.1 k = G.y k ⟨(i k).1, Nat.lt_succ_of_lt (i k).2⟩ := by linarith
    rw [hu_eq]
    rcases Nat.even_or_odd (i k).1 with hev | hodd
    · exact Or.inl (by
        rw [← (G.hv_odd k (i k) hev).1]
        exact G.hvInv_left k (i k) (G.leftEnd k) (G.leftEnd_mem_coordInterval k))
    · exact Or.inr (by
        rw [← (G.hv_even k (i k) hodd).2]
        exact G.hvInv_left k (i k) (G.rightEnd k) (G.rightEnd_mem_coordInterval k))

end ContinuousRBOperator

/-- Continuous vertical contraction family $\{H_{\mathbf{j}}\}_{\mathbf{j}}$ on
$G.\mathrm{Domain} \times \mathbb{R}$ for the Read–Bajraktarević operator on
$\mathcal{C}_*(\mathcal{I}^n)$. -/
structure GridRBData (G : GridIFS) (x : G.GridNodeIndex → ℝ) where
  /-- Continuous branch map
  $H_{\mathbf{j}} : G.\mathrm{Domain} \times \mathbb{R} \to \mathbb{R}$. -/
  H : G.SubrectIndex → G.Domain × ℝ → ℝ
  /-- Continuity of each $H_{\mathbf{j}}$ on $G.\mathrm{Domain} \times \mathbb{R}$. -/
  hH_cont : ∀ j, Continuous (H j)
  /-- Vertical contraction factor $\delta_{\mathbf{j}} \in (0, 1)$. -/
  δ : G.SubrectIndex → ℝ
  /-- Positivity $\delta_{\mathbf{j}} > 0$. -/
  hδ_pos : ∀ j, 0 < δ j
  /-- Strict sub-unit bound $\delta_{\mathbf{j}} < 1$. -/
  hδ_lt : ∀ j, δ j < 1
  /-- Vertical Lipschitz contraction $|H_{\mathbf{j}}(u, z) - H_{\mathbf{j}}(u, z')| \le
  \delta_{\mathbf{j}} |z - z'|$. -/
  hH_lip : ∀ j (u : G.Domain) (z z' : ℝ), |H j (u, z) - H j (u, z')| ≤ δ j * |z - z'|
  /-- Corner interpolation condition:
  $H_{\mathbf{j}}(y_{\mathbf{m}}, x_{\mathbf{m}}) = x_{\tau(\mathbf{j}, \mathbf{m})}$ for all
  corner indices $\mathbf{m}$. -/
  hH_corner : ∀ (j : G.SubrectIndex) (m : G.GridNodeIndex),
    (∀ k, (m k).1 = 0 ∨ (m k).1 = G.N k) →
    H j (G.gridNode m, x m) = x (fun k ↦ G.tau k (j k) (m k))
  /-- Adjacent-face gluing compatibility along shared subrectangles $R_{\mathbf{i}} \cap
  R_{\mathbf{j}}$ for functions $g \in \mathcal{C}_*(\mathcal{I}^n)$. -/
  hH_glue : ∀ (g : C(G.Domain, ℝ)), g ∈ G.interpContinuousSpace x →
    ∀ (i j : G.SubrectIndex) (u : G.Domain), u ∈ G.subrect i → u ∈ G.subrect j →
    H i (G.branchInv i u, g (G.branchInv i u)) = H j (G.branchInv j u, g (G.branchInv j u))

namespace GridRBData

/-- Canonical inhabitant of `GridRBData G x` for any `G : GridIFS` and any interpolation data `x`,
constructed from `G.multilinearInterpolant x` and `G.boundaryBubble` with $\delta_{\mathbf{j}} =
1/2$. -/
noncomputable def ofInterp (G : GridIFS) (x : G.GridNodeIndex → ℝ) : GridRBData G x where
  H j p := (1 / 2 : ℝ) * G.boundaryBubble p.1 * (p.2 - G.multilinearInterpolant x p.1) +
    G.multilinearInterpolant x (G.branchMap j p.1)
  hH_cont j := by
    have hb : Continuous (fun p : G.Domain × ℝ ↦ G.boundaryBubble p.1) :=
      G.continuous_boundaryBubble.comp continuous_fst
    have hf : Continuous (fun p : G.Domain × ℝ ↦ G.multilinearInterpolant x p.1) :=
      (G.multilinearInterpolant x).continuous.comp continuous_fst
    have hbr : Continuous (fun p : G.Domain × ℝ ↦
        G.multilinearInterpolant x (G.branchMap j p.1)) :=
      (G.multilinearInterpolant x).continuous.comp
        ((G.lipschitzWith_branchMap j).continuous.comp continuous_fst)
    fun_prop
  δ _ := 1 / 2
  hδ_pos _ := by norm_num
  hδ_lt _ := by norm_num
  hH_lip j u z z' := by
    dsimp only
    have hsub :
        (1 / 2 : ℝ) * G.boundaryBubble u * (z - G.multilinearInterpolant x u) +
            G.multilinearInterpolant x (G.branchMap j u) -
          ((1 / 2 : ℝ) * G.boundaryBubble u * (z' - G.multilinearInterpolant x u) +
            G.multilinearInterpolant x (G.branchMap j u)) =
        (1 / 2 : ℝ) * G.boundaryBubble u * (z - z') := by ring
    rw [hsub, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (G.boundaryBubble_nonneg u))]
    exact mul_le_mul_of_nonneg_right (by linarith [G.boundaryBubble_le_one u]) (abs_nonneg _)
  hH_corner j m hm := by
    dsimp only
    let k₀ : Fin G.n := ⟨0, lt_of_lt_of_le (by omega) G.hn⟩
    have hk₀ : (G.gridNode m).1 k₀ = G.leftEnd k₀ ∨ (G.gridNode m).1 k₀ = G.rightEnd k₀ := by
      rcases hm k₀ with h0 | hN
      · have hm0 : m k₀ = 0 := Fin.ext h0
        exact Or.inl (by simp [hm0, GridIFS.leftEnd])
      · have hmN : m k₀ = ⟨G.N k₀, Nat.lt_succ_self _⟩ := Fin.ext hN
        exact Or.inr (by simp [hmN, GridIFS.rightEnd])
    rw [G.boundaryBubble_eq_zero_of_endpoint hk₀, mul_zero, zero_mul, zero_add,
      G.branchMap_gridNode j m hm]
    exact G.multilinearInterpolant_mem x (fun k ↦ G.tau k (j k) (m k))
  hH_glue g _ i j u hi hj := by
    dsimp only
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
      rw [G.boundaryBubble_eq_zero_of_endpoint (G.vInv_endpoint_of_mem_inter hi hj hk),
        G.boundaryBubble_eq_zero_of_endpoint (G.vInv_endpoint_of_mem_inter hj hi hk.symm)]
      simp only [mul_zero, zero_mul, zero_add, G.branchMap_branchInv i hi,
        G.branchMap_branchInv j hj]

/-- Maximum vertical contraction factor
$\delta_{\max} := \sup_{\mathbf{j}} \delta_{\mathbf{j}} \in \mathbb{R}_{\ge 0}$. -/
noncomputable def maxVertScale {G : GridIFS} {x : G.GridNodeIndex → ℝ}
    (D : GridRBData G x) : ℝ≥0 :=
  Finset.univ.sup fun j : G.SubrectIndex ↦ ⟨D.δ j, (D.hδ_pos j).le⟩

lemma le_maxVertScale {G : GridIFS} {x : G.GridNodeIndex → ℝ}
    (D : GridRBData G x) (j : G.SubrectIndex) :
    D.δ j ≤ (D.maxVertScale : ℝ) :=
  Subtype.mk_le_mk.mp (Finset.le_sup
    (f := fun i : G.SubrectIndex ↦ (⟨D.δ i, (D.hδ_pos i).le⟩ : ℝ≥0)) (Finset.mem_univ j))

theorem maxVertScale_lt_one {G : GridIFS} {x : G.GridNodeIndex → ℝ}
    (D : GridRBData G x) : D.maxVertScale < 1 :=
  (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun j _ ↦
    Subtype.mk_lt_mk.mpr (D.hδ_lt j)

end GridRBData

section ContinuousRBOperatorFixedPoint

variable (G : GridIFS) (x : G.GridNodeIndex → ℝ) (D : GridRBData G x)

/-- Pointwise Read–Bajraktarević operator $T(g)$ on `G.Domain`, gluing the subrectangle branches
$u \mapsto H_{\mathbf{j}}(\Theta_{\mathbf{j}}^{-1}(u), g(\Theta_{\mathbf{j}}^{-1}(u)))$ across
$\{R_{\mathbf{j}}\}_{\mathbf{j}}$ via `Set.piecewiseCover`. -/
noncomputable def rbFun (g : G.Domain → ℝ) : G.Domain → ℝ :=
  Set.piecewiseCover G.subrect
    (fun j u ↦ D.H j (G.branchInv j u, g (G.branchInv j u))) g

/-- On $R_{\mathbf{j}}$, `G.rbFun x D g` evaluates to the $\mathbf{j}$-th branch whenever
$g \in \mathcal{C}_*(\mathcal{I}^n)$. -/
theorem rbFun_of_mem_subrect {g : C(G.Domain, ℝ)} (hg : g ∈ G.interpContinuousSpace x)
    (j : G.SubrectIndex) {u : G.Domain} (hu : u ∈ G.subrect j) :
    G.rbFun x D g u = D.H j (G.branchInv j u, g (G.branchInv j u)) :=
  Set.piecewiseCover_of_mem (S := G.subrect)
    (g := fun i v ↦ D.H i (G.branchInv i v, g (G.branchInv i v)))
    (fun _ _ _ hi hj ↦ D.hH_glue g hg _ _ _ hi hj) hu

/-- Functional evaluation $(T g)(\Theta_{\mathbf{j}}(w)) = H_{\mathbf{j}}(w, g(w))$ for
$g \in \mathcal{C}_*(\mathcal{I}^n)$ and $w \in G.\mathrm{Domain}$. -/
theorem rbFun_branchMap {g : C(G.Domain, ℝ)} (hg : g ∈ G.interpContinuousSpace x)
    (j : G.SubrectIndex) (w : G.Domain) :
    G.rbFun x D g (G.branchMap j w) = D.H j (w, g w) := by
  rw [G.rbFun_of_mem_subrect x D hg j (G.branchMap_mem_subrect j w), G.branchInv_branchMap]

/-- For $g \in \mathcal{C}_*(\mathcal{I}^n)$, `G.rbFun x D g` is globally continuous on
`G.Domain`. -/
theorem continuous_rbFun {g : C(G.Domain, ℝ)} (hg : g ∈ G.interpContinuousSpace x) :
    Continuous (G.rbFun x D g) := by
  refine Set.continuous_piecewiseCover_of_iUnion_eq_univ G.isClosed_subrect
    G.iUnion_subrect_eq_univ
    (fun _ _ _ hi hj ↦ D.hH_glue g hg _ _ _ hi hj) fun j ↦ ?_
  exact (D.hH_cont j).continuousOn.comp ((G.continuousOn_branchInv j).prodMk
    (g.continuous.continuousOn.comp (G.continuousOn_branchInv j) (Set.mapsTo_univ _ _)))
    (Set.mapsTo_univ _ _)

/-- For $g \in \mathcal{C}_*(\mathcal{I}^n)$, `G.rbFun x D g` interpolates `x` at all grid nodes
`G.gridNode r`. -/
theorem rbFun_gridNode {g : C(G.Domain, ℝ)} (hg : g ∈ G.interpContinuousSpace x)
    (r : G.GridNodeIndex) :
    G.rbFun x D g (G.gridNode r) = x r := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (G.iUnion_subrect_eq_univ.symm ▸ Set.mem_univ (G.gridNode r))
  obtain ⟨m, hm_corner, hτ, hinv⟩ := G.exists_corner_gridNode_of_mem_subrect j r hj
  rw [G.rbFun_of_mem_subrect x D hg j hj, hinv, hg m, D.hH_corner j m hm_corner, hτ]

/-- Continuous Read–Bajraktarević operator $T : \mathcal{C}_*(\mathcal{I}^n) \to
\mathcal{C}_*(\mathcal{I}^n)$. -/
noncomputable def contRBOp (g : G.interpContinuousSpace x) : G.interpContinuousSpace x :=
  ⟨⟨G.rbFun x D g.1, G.continuous_rbFun x D g.2⟩, G.rbFun_gridNode x D g.2⟩

@[simp, grind =]
lemma contRBOp_apply (g : G.interpContinuousSpace x) (u : G.Domain) :
    (G.contRBOp x D g).1 u = G.rbFun x D g.1 u := rfl

/-- Uniform Lipschitz bound $\mathrm{dist}(T g_1, T g_2) \le \delta_{\max}\, \mathrm{dist}(g_1,
g_2)$ on $\mathcal{C}_*(\mathcal{I}^n)$. -/
theorem dist_contRBOp_le (g₁ g₂ : G.interpContinuousSpace x) :
    dist (G.contRBOp x D g₁) (G.contRBOp x D g₂) ≤ D.maxVertScale * dist g₁ g₂ := by
  rw [Subtype.dist_eq, Subtype.dist_eq,
    ContinuousMap.dist_le (mul_nonneg D.maxVertScale.coe_nonneg dist_nonneg)]
  intro u
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (G.iUnion_subrect_eq_univ.symm ▸ Set.mem_univ u)
  rw [contRBOp_apply, contRBOp_apply, G.rbFun_of_mem_subrect x D g₁.2 j hj,
    G.rbFun_of_mem_subrect x D g₂.2 j hj, Real.dist_eq]
  refine (D.hH_lip j (G.branchInv j u) _ _).trans ?_
  rw [← Real.dist_eq]
  exact (mul_le_mul_of_nonneg_left
    (ContinuousMap.dist_apply_le_dist (G.branchInv j u)) (D.hδ_pos j).le).trans
    (mul_le_mul_of_nonneg_right (D.le_maxVertScale j) dist_nonneg)

/-- `G.contRBOp x D` is `D.maxVertScale`-Lipschitz on $\mathcal{C}_*(\mathcal{I}^n)$. -/
theorem lipschitzWith_contRBOp : LipschitzWith D.maxVertScale (G.contRBOp x D) :=
  LipschitzWith.of_dist_le_mul (G.dist_contRBOp_le x D)

/-- `G.contRBOp x D` is a strict contraction on $\mathcal{C}_*(\mathcal{I}^n)$ with factor
`D.maxVertScale < 1`. -/
theorem contractingWith_contRBOp : ContractingWith D.maxVertScale (G.contRBOp x D) :=
  ⟨D.maxVertScale_lt_one, G.lipschitzWith_contRBOp x D⟩

/-- Unique continuous multivariate fractal interpolation function
$h \in \mathcal{C}_*(\mathcal{I}^n)$ obtained as the Banach fixed point of `G.contRBOp x D`. -/
noncomputable def contFIF : C(G.Domain, ℝ) :=
  let : Nonempty (G.interpContinuousSpace x) := G.nonempty_interpContinuousSpace x
  (ContractingWith.fixedPoint (G.contRBOp x D) (G.contractingWith_contRBOp x D)).1

/-- The continuous FIF `G.contFIF x D` belongs to $\mathcal{C}_*(\mathcal{I}^n)$. -/
theorem contFIF_mem : G.contFIF x D ∈ G.interpContinuousSpace x := by
  let : Nonempty (G.interpContinuousSpace x) := G.nonempty_interpContinuousSpace x
  exact (ContractingWith.fixedPoint (G.contRBOp x D) (G.contractingWith_contRBOp x D)).2

/-- Interpolation property $h(y_{\mathbf{m}}) = x_{\mathbf{m}}$ for all grid nodes
$\mathbf{m}$. -/
@[simp]
theorem contFIF_node (m : G.GridNodeIndex) : G.contFIF x D (G.gridNode m) = x m :=
  G.contFIF_mem x D m

/-- Self-referential functional equation $h(\Theta_{\mathbf{j}}(u)) = H_{\mathbf{j}}(u, h(u))$ for
all $\mathbf{j}$ and $u \in G.\mathrm{Domain}$. -/
theorem contFIF_functional_eq (j : G.SubrectIndex) (u : G.Domain) :
    G.contFIF x D (G.branchMap j u) = D.H j (u, G.contFIF x D u) := by
  let : Nonempty (G.interpContinuousSpace x) := G.nonempty_interpContinuousSpace x
  have hfix : G.contRBOp x D
      (ContractingWith.fixedPoint (G.contRBOp x D) (G.contractingWith_contRBOp x D)) =
      ContractingWith.fixedPoint (G.contRBOp x D) (G.contractingWith_contRBOp x D) :=
    ContractingWith.fixedPoint_isFixedPt (G.contractingWith_contRBOp x D)
  have hmem : (ContractingWith.fixedPoint (G.contRBOp x D)
      (G.contractingWith_contRBOp x D)).1 ∈ G.interpContinuousSpace x :=
    (ContractingWith.fixedPoint (G.contRBOp x D) (G.contractingWith_contRBOp x D)).2
  have hval := congrArg (fun g : G.interpContinuousSpace x ↦ g.1 (G.branchMap j u)) hfix
  rw [contRBOp_apply, G.rbFun_branchMap x D hmem j u] at hval
  exact hval.symm

/-- Subrectangle functional equation $h(u) = H_{\mathbf{j}}(\Theta_{\mathbf{j}}^{-1}(u),
h(\Theta_{\mathbf{j}}^{-1}(u)))$ for $u \in R_{\mathbf{j}}$. -/
theorem contFIF_eq_on_subrect (j : G.SubrectIndex) {u : G.Domain} (hu : u ∈ G.subrect j) :
    G.contFIF x D u = D.H j (G.branchInv j u, G.contFIF x D (G.branchInv j u)) := by
  have h := G.contFIF_functional_eq x D j (G.branchInv j u)
  rwa [G.branchMap_branchInv j hu] at h

/-- Existence and uniqueness of the continuous multivariate FIF
$h \in \mathcal{C}_*(\mathcal{I}^n)$ satisfying
$h(\Theta_{\mathbf{j}}(u)) = H_{\mathbf{j}}(u, h(u))$ for all $\mathbf{j}$ and
$u \in G.\mathrm{Domain}$. -/
theorem existsUnique_contFIF :
    ∃! h : C(G.Domain, ℝ), h ∈ G.interpContinuousSpace x ∧
      ∀ (j : G.SubrectIndex) (u : G.Domain), h (G.branchMap j u) = D.H j (u, h u) := by
  let : Nonempty (G.interpContinuousSpace x) := G.nonempty_interpContinuousSpace x
  refine ⟨G.contFIF x D, ⟨G.contFIF_mem x D, G.contFIF_functional_eq x D⟩, ?_⟩
  rintro h ⟨hh_mem, hh_eq⟩
  have hfix : G.contRBOp x D ⟨h, hh_mem⟩ = ⟨h, hh_mem⟩ := by
    ext u
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (G.iUnion_subrect_eq_univ.symm ▸ Set.mem_univ u)
    rw [contRBOp_apply, G.rbFun_of_mem_subrect x D hh_mem j hj]
    have hbranch := hh_eq j (G.branchInv j u)
    rw [← hbranch, G.branchMap_branchInv j hj]
  exact congrArg Subtype.val
    (ContractingWith.fixedPoint_unique (G.contractingWith_contRBOp x D) hfix)

/-- Bridge to `Dynamics.IsRBCompatible`: when $H_{\mathbf{j}}(u, z) = \alpha_{\mathbf{j}} z +
Q_{\mathbf{j}}(u)$ with overlap compatibility across $R_{\mathbf{i}} \cap R_{\mathbf{j}}$, the
grid data satisfies `Dynamics.IsRBCompatible` on `G.Domain`. -/
theorem isRBCompatible_of_affineVertical {α : G.SubrectIndex → ℝ}
    {Q : G.SubrectIndex → G.Domain → ℝ} {z₀ : G.Domain → ℝ}
    (hz₀ : ∀ m : G.GridNodeIndex, z₀ (G.gridNode m) = x m)
    (hHQ : ∀ j u z, D.H j (u, z) = α j * z + Q j u)
    (hglue : ∀ f : G.Domain → ℝ, (∀ m, f (G.gridNode m) = x m) →
      ∀ i j u, u ∈ G.subrect i → u ∈ G.subrect j →
      D.H i (G.branchInv i u, f (G.branchInv i u)) =
        D.H j (G.branchInv j u, f (G.branchInv j u))) :
    Dynamics.IsRBCompatible Set.univ G.branchMap G.branchInv (Set.range G.gridNode) z₀ α Q := by
  rw [Dynamics.isRBCompatible_iff]
  refine ⟨Set.univ_nonempty, isCompact_univ, Set.subset_univ _,
    ⟨G.multilinearInterpolant x, (G.multilinearInterpolant x).continuous.continuousOn,
      fun _ ⟨m, hm⟩ ↦ hm ▸ (G.multilinearInterpolant_mem x m).trans (hz₀ m).symm⟩,
    ?_, fun j ↦ (G.lipschitzWith_branchMap j).continuous.continuousOn, ?_,
    fun j u _ ↦ G.branchInv_branchMap j u, ?_, ?_, ?_⟩
  · simp only [Set.image_univ, G.range_branchMap_eq_subrect, G.iUnion_subrect_eq_univ]
  · intro j; rw [Set.image_univ, G.range_branchMap_eq_subrect j]; exact G.continuousOn_branchInv j
  · intro j
    rw [show Q j = fun u ↦ D.H j (u, 0) from funext fun u ↦ by have := hHQ j u 0; linarith]
    exact ((D.hH_cont j).comp (continuous_id.prodMk continuous_const)).continuousOn
  · intro f hf i j u hi hj
    rw [Set.image_univ, G.range_branchMap_eq_subrect i] at hi
    rw [Set.image_univ, G.range_branchMap_eq_subrect j] at hj
    simpa only [Dynamics.rbBranch_apply, Dynamics.rbVerticalMap_apply, smul_eq_mul, ← hHQ] using
      hglue f (fun m ↦ (hf _ ⟨m, rfl⟩).trans (hz₀ m)) i j u hi hj
  · intro f hf i p hp hi
    rcases hp with ⟨r, rfl⟩
    rw [Set.image_univ, G.range_branchMap_eq_subrect i] at hi
    obtain ⟨m, hm_corner, hτ, hinv⟩ := G.exists_corner_gridNode_of_mem_subrect i r hi
    simp only [Dynamics.rbBranch_apply, Dynamics.rbVerticalMap_apply, smul_eq_mul, hinv,
      (hf _ ⟨m, rfl⟩).trans (hz₀ m), ← hHQ, D.hH_corner i m hm_corner, hτ, hz₀ r]

/-- Under the hypotheses of `G.isRBCompatible_of_affineVertical`, `G.contFIF x D` agrees on
`G.Domain` with `Dynamics.IsRBCompatible.fif`. -/
theorem contFIF_eq_fif_of_affineVertical {α : G.SubrectIndex → ℝ}
    {Q : G.SubrectIndex → G.Domain → ℝ} {z₀ : G.Domain → ℝ}
    (hz₀ : ∀ m : G.GridNodeIndex, z₀ (G.gridNode m) = x m)
    (hHQ : ∀ j u z, D.H j (u, z) = α j * z + Q j u)
    (hglue : ∀ f : G.Domain → ℝ, (∀ m, f (G.gridNode m) = x m) →
      ∀ i j u, u ∈ G.subrect i → u ∈ G.subrect j →
      D.H i (G.branchInv i u, f (G.branchInv i u)) =
        D.H j (G.branchInv j u, f (G.branchInv j u)))
    (hα : Dynamics.IsRBVerticallyContractive α) :
    ∀ u : G.Domain,
      G.contFIF x D u =
        (G.isRBCompatible_of_affineVertical x D hz₀ hHQ hglue).fif hα u := fun u ↦ by
  refine (G.isRBCompatible_of_affineVertical x D hz₀ hHQ hglue).eqOn_fif_of_functional_eq hα
    (G.contFIF x D).continuous.continuousOn
    (fun _ ⟨m, hm⟩ ↦ hm ▸ (G.contFIF_node x D m).trans (hz₀ m).symm)
    (fun j w _ ↦ ?_) (Set.mem_univ u)
  simpa only [smul_eq_mul, ← hHQ] using G.contFIF_functional_eq x D j w

end ContinuousRBOperatorFixedPoint

section SkewProductAttractor

variable (G : GridIFS) (x : G.GridNodeIndex → ℝ) (D : GridRBData G x)

/-- Skew-product map $S_{\mathbf{j}}(y, z) = (\Theta_{\mathbf{j}}(y), H_{\mathbf{j}}(y, z))$
on $G.\mathrm{Domain} \times \mathbb{R}$. -/
def skewMap (j : G.SubrectIndex) (p : G.Domain × ℝ) : G.Domain × ℝ :=
  (G.branchMap j p.1, D.H j p)

@[simp, grind =]
lemma skewMap_apply (j : G.SubrectIndex) (p : G.Domain × ℝ) :
    G.skewMap x D j p = (G.branchMap j p.1, D.H j p) := rfl

/-- Weighted skew-product map $S_{\mathbf{j}}$ lifted to
`Dynamics.WeightedSkewProd G.Domain ℝ θ`. -/
def weightedSkewMap (θ : ℝ) (j : G.SubrectIndex)
    (u : Dynamics.WeightedSkewProd G.Domain ℝ θ) :
    Dynamics.WeightedSkewProd G.Domain ℝ θ :=
  Dynamics.WeightedSkewProd.ofProd (G.branchMap j u.toProd.1, D.H j (u.toProd.1, u.toProd.2))

@[simp, grind =]
lemma weightedSkewMap_apply (θ : ℝ) (j : G.SubrectIndex)
    (u : Dynamics.WeightedSkewProd G.Domain ℝ θ) :
    G.weightedSkewMap x D θ j u =
      Dynamics.WeightedSkewProd.ofProd (G.branchMap j u.toProd.1, D.H j (u.toProd.1, u.toProd.2)) :=
  rfl

/-- Graph $G(h) = \{(y, h(y)) : y \in G.\mathrm{Domain}\} \subseteq G.\mathrm{Domain} \times
\mathbb{R}$ of the continuous FIF $h = G.\mathrm{contFIF}\,x\,D$. -/
noncomputable def contFIFGraph : Set (G.Domain × ℝ) :=
  (fun y : G.Domain ↦ (y, G.contFIF x D y)) '' Set.univ

@[simp, grind =]
lemma mem_contFIFGraph_iff {p : G.Domain × ℝ} :
    p ∈ G.contFIFGraph x D ↔ ∃ y : G.Domain, (y, G.contFIF x D y) = p := by
  simp [contFIFGraph]

theorem isCompact_contFIFGraph : IsCompact (G.contFIFGraph x D) :=
  isCompact_univ.image (continuous_id.prodMk (G.contFIF x D).continuous)

theorem nonempty_contFIFGraph : (G.contFIFGraph x D).Nonempty := Set.univ_nonempty.image _

/-- Compact graph $G(h)$ bundled in `TopologicalSpace.NonemptyCompacts (G.Domain × ℝ)`. -/
noncomputable def contFIFGraphCompacts : TopologicalSpace.NonemptyCompacts (G.Domain × ℝ) :=
  ⟨⟨G.contFIFGraph x D, G.isCompact_contFIFGraph x D⟩, G.nonempty_contFIFGraph x D⟩

@[simp, norm_cast, grind =]
lemma coe_contFIFGraphCompacts :
    (G.contFIFGraphCompacts x D : Set (G.Domain × ℝ)) = G.contFIFGraph x D := rfl

/-- Self-referential invariance $G(h) = \bigcup_{\mathbf{j}} S_{\mathbf{j}}(G(h))$ of the
continuous FIF graph. -/
theorem iUnion_skewMap_contFIFGraph_eq :
    (⋃ j : G.SubrectIndex, G.skewMap x D j '' G.contFIFGraph x D) = G.contFIFGraph x D := by
  ext ⟨y, z⟩
  simp only [Set.mem_iUnion, Set.mem_image, mem_contFIFGraph_iff, skewMap_apply, Prod.exists]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨j, _, _, ⟨u, hu⟩, hpair⟩
    rcases Prod.mk.inj hu with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact ⟨G.branchMap j u, Prod.ext rfl (G.contFIF_functional_eq x D j u)⟩
  · obtain ⟨y, hpair⟩ := h
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (G.iUnion_subrect_eq_univ.symm ▸ Set.mem_univ y)
    exact ⟨j, G.branchInv j y, G.contFIF x D (G.branchInv j y), ⟨G.branchInv j y, rfl⟩,
      Prod.ext (G.branchMap_branchInv j hj) (G.contFIF_eq_on_subrect x D j hj).symm⟩

/-- Compact graph $G(h)$ lifted to `Dynamics.WeightedSkewProd G.Domain ℝ θ` for $\theta > 0$. -/
noncomputable def weightedContFIFGraphCompacts (θ : ℝ) [Fact (0 < θ)] :
    TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd G.Domain ℝ θ) :=
  (G.contFIFGraphCompacts x D).map
    (Dynamics.WeightedSkewProd.homeomorphProd G.Domain ℝ θ).symm
    (Dynamics.WeightedSkewProd.homeomorphProd G.Domain ℝ θ).symm.continuous

@[simp, norm_cast, grind =]
lemma coe_weightedContFIFGraphCompacts (θ : ℝ) [Fact (0 < θ)] :
    (G.weightedContFIFGraphCompacts x D θ : Set (Dynamics.WeightedSkewProd G.Domain ℝ θ)) =
      Dynamics.WeightedSkewProd.ofProd '' G.contFIFGraph x D := rfl

/-- When $H_{\mathbf{j}}$ is $K$-Lipschitz in the base variable and $\gamma_{\max} + \theta K < 1$
($\theta > 0$), `G.weightedSkewMap x D θ` is a hyperbolic IFS on
`Dynamics.WeightedSkewProd G.Domain ℝ θ`. -/
theorem isHyperbolicIFSWith_weightedSkewMap {K : ℝ}
    (hK : ∀ j (u₁ u₂ : G.Domain) (z : ℝ), |D.H j (u₁, z) - D.H j (u₂, z)| ≤ K * dist u₁ u₂)
    (θ : ℝ) [Fact (0 < θ)] (hθ : (G.maxCoordScale : ℝ) + θ * K < 1) :
    Dynamics.IsHyperbolicIFSWith
      ⟨Dynamics.skewContractionFactor G.maxCoordScale D.maxVertScale θ K,
        Dynamics.skewContractionFactor_nonneg G.maxCoordScale D.maxVertScale θ K⟩
      (G.weightedSkewMap x D θ) := by
  have hα : |(D.maxVertScale : ℝ)| < 1 :=
    (abs_of_nonneg D.maxVertScale.coe_nonneg).trans_lt D.maxVertScale_lt_one
  refine ⟨Subtype.mk_lt_mk.mpr (Dynamics.skewContractionFactor_lt_one hθ hα), fun j ↦ ?_⟩
  refine (Dynamics.WeightedSkewProd.contractingWith_skewCoupling
    (F := fun (u : G.Domain) (z : ℝ) ↦ D.H j (u, z)) hθ hα
    (G.dist_branchMap_le j) fun u₁ u₂ z₁ z₂ ↦ ?_).2
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg D.maxVertScale.coe_nonneg]
  calc |D.H j (u₁, z₁) - D.H j (u₂, z₂)|
      = |(D.H j (u₁, z₁) - D.H j (u₁, z₂)) + (D.H j (u₁, z₂) - D.H j (u₂, z₂))| := by ring_nf
    _ ≤ |D.H j (u₁, z₁) - D.H j (u₁, z₂)| + |D.H j (u₁, z₂) - D.H j (u₂, z₂)| :=
        abs_add_le _ _
    _ ≤ D.δ j * |z₁ - z₂| + K * dist u₁ u₂ := add_le_add (D.hH_lip j u₁ z₁ z₂) (hK j u₁ u₂ z₂)
    _ ≤ (D.maxVertScale : ℝ) * |z₁ - z₂| + K * dist u₁ u₂ :=
        add_le_add (mul_le_mul_of_nonneg_right (D.le_maxVertScale j) (abs_nonneg _)) le_rfl

/-- Existence of a positive weight $\theta > 0$ making `G.weightedSkewMap x D θ` a hyperbolic IFS
on `Dynamics.WeightedSkewProd G.Domain ℝ θ` whenever $H_{\mathbf{j}}$ is Lipschitz in the base
coordinate. -/
theorem exists_pos_weight_isHyperbolicIFS_weightedSkewMap {K : ℝ}
    (hK : ∀ j (u₁ u₂ : G.Domain) (z : ℝ), |D.H j (u₁, z) - D.H j (u₂, z)| ≤ K * dist u₁ u₂) :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)), Dynamics.IsHyperbolicIFS (G.weightedSkewMap x D θ) := by
  let K₀ : ℝ := max K 0
  have hK₀ : ∀ j (u₁ u₂ : G.Domain) (z : ℝ),
      |D.H j (u₁, z) - D.H j (u₂, z)| ≤ K₀ * dist u₁ u₂ := fun j u₁ u₂ z ↦
    (hK j u₁ u₂ z).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) dist_nonneg)
  have hgap : 0 < 1 - (G.maxCoordScale : ℝ) := sub_pos.mpr G.maxCoordScale_lt_one
  have hex : ∃ θ : ℝ, 0 < θ ∧ (G.maxCoordScale : ℝ) + θ * K₀ < 1 := by
    refine ⟨(1 - (G.maxCoordScale : ℝ)) / (2 * (K₀ + 1)), div_pos hgap (by positivity), ?_⟩
    have hle : K₀ / (2 * (K₀ + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hmul : (1 - (G.maxCoordScale : ℝ)) / (2 * (K₀ + 1)) * K₀ ≤
        (1 - (G.maxCoordScale : ℝ)) / 2 := by
      calc (1 - (G.maxCoordScale : ℝ)) / (2 * (K₀ + 1)) * K₀
          = (1 - (G.maxCoordScale : ℝ)) * (K₀ / (2 * (K₀ + 1))) := by ring
        _ ≤ (1 - (G.maxCoordScale : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left hle hgap.le
        _ = (1 - (G.maxCoordScale : ℝ)) / 2 := by ring
    linarith
  obtain ⟨θ, hθ_pos, hθ_lt⟩ := hex
  have hθ_fact : Fact (0 < θ) := ⟨hθ_pos⟩
  exact ⟨θ, hθ_fact, (isHyperbolicIFSWith_weightedSkewMap (G := G) (x := x) (D := D)
    hK₀ θ hθ_lt).isHyperbolicIFS⟩

/-- When `G.weightedSkewMap x D θ` is hyperbolic on `Dynamics.WeightedSkewProd G.Domain ℝ θ`,
its Hutchinson attractor equals `G.weightedContFIFGraphCompacts x D θ`. -/
theorem weightedContFIFGraphCompacts_eq_attractor {θ : ℝ} [Fact (0 < θ)]
    (hw : Dynamics.IsHyperbolicIFS (G.weightedSkewMap x D θ)) :
    G.weightedContFIFGraphCompacts x D θ = hw.attractor :=
  Dynamics.map_homeomorph_attractor_eq
    (Dynamics.WeightedSkewProd.homeomorphProd G.Domain ℝ θ).symm
    (G.iUnion_skewMap_contFIFGraph_eq x D) (fun _ _ ↦ by ext <;> rfl) hw

/-- Projecting the attractor of `G.weightedSkewMap x D θ` via `Dynamics.WeightedSkewProd.toProd`
recovers the graph $G(h) = \{(y, h(y)) : y \in G.\mathrm{Domain}\}$. -/
theorem toProd_image_attractor_eq_contFIFGraph {θ : ℝ} [Fact (0 < θ)]
    (hw : Dynamics.IsHyperbolicIFS (G.weightedSkewMap x D θ)) :
    Dynamics.WeightedSkewProd.toProd ''
        (hw.attractor : Set (Dynamics.WeightedSkewProd G.Domain ℝ θ)) =
      G.contFIFGraph x D :=
  Dynamics.symm_image_attractor_eq (K := G.contFIFGraphCompacts x D)
    (Dynamics.WeightedSkewProd.homeomorphProd G.Domain ℝ θ).symm
    (G.iUnion_skewMap_contFIFGraph_eq x D) (fun _ _ ↦ by ext <;> rfl) hw

end SkewProductAttractor
end GridIFS
end Papers.arxiv_2504_06117
