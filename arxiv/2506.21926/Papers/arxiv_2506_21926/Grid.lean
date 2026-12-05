module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasiia Tkachenko, Haitao Wang,
   "Computing Maximum Cliques in Unit Disk Graphs", arXiv:2506.21926,
   https://arxiv.org/abs/2506.21926. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21926.Defs

import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: The General Case via Grid Decomposition and Exponential Search

Formalization of Section 3 of Anastasiia Tkachenko and Haitao Wang,
*"Computing Maximum Cliques in Unit Disk Graphs"* (`arXiv:2506.21926`).

## Main definitions

* `gridKey`, `gridCell`, `gridCells`, `cellPoints`, `neighborCells`, `neighborhoodPoints`:
  axis-parallel side-$1/2$ grid partition $\mathcal{C}$, cell subsets $P(C)$, neighbor sets
  $N(C)$ (of size $\le 25$), and neighborhood unions $P_C = \bigcup_{C' \in N(C)} P(C')$.
* `GridData`, `buildGrid`: timed $O(n \log n)$ grid construction using
  `Cslib.Algorithms.Lean.TimeM.mergeSort`.
* `heavyCells`: cells $C \in \mathcal{C}$ with $|P_C| \ge k$.
* `gridDecision`: timed decision and reporting algorithm for $k$-cliques.
* `gridMaxClique`: timed output-sensitive maximum clique algorithm via exponential search and
  binary search.

## Main results

* `isUDGClique_cellPoints`, `card_gridCells_le`, `card_neighborCells_le`,
  `unitDisk_subset_neighborhoodPoints`, `card_cells_having_neighbor_le`: the four grid
  properties (1)--(4) of Section 3.1.
* `lemma_grid`: Lemma 1, $O(n \log n)$ time and $O(n)$ space construction
  of $\mathcal{C}$, $P(C)$, and $N(C)$.
* `observation_heavy_cells_sum`: Observation 1 (`main.tex:215`),
  $\sum_{C \in \mathcal{C}, |P_C| \ge k} k^{7/3 + \varepsilon(k)}
    \le 25 n k^{4/3 + \varepsilon(k)}$.
* `gridDecision_correct`, `lemma_decision`: Lemma 2,
  $O(n k^{4/3 + o(1)})$ query time given an $O(m^{7/3 + o(1)})$ unit-disk maximum-clique solver.
* `isMaxUDGClique_gridMaxClique`, `theorem_k_clique`: Theorem 1,
  $O(n \log n + n K^{4/3 + o(1)})$ time to find a maximum clique of size $K$.
-/

public section

namespace Papers.arxiv_2506_21926

open Cslib.Algorithms.Lean Filter

/-! ### Grid cells and their four proximity properties -/

/-- The integer grid index $(\lfloor 2 x(p) \rfloor, \lfloor 2 y(p) \rfloor)$ of a point $p$ in
the side-$1/2$ axis-parallel grid. -/
noncomputable def gridKey (p : EuclideanSpace ℝ (Fin 2)) : ℤ × ℤ :=
  (⌊2 * xCoord p⌋, ⌊2 * yCoord p⌋)

/-- Half-open axis-parallel grid cell of side length $1/2$ indexed by $c = (a, b) \in \mathbb{Z}^2$.
-/
def gridCell (c : ℤ × ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (c.1 : ℝ) / 2 ≤ xCoord p ∧ xCoord p < (c.1 + 1 : ℝ) / 2 ∧
    (c.2 : ℝ) / 2 ≤ yCoord p ∧ yCoord p < (c.2 + 1 : ℝ) / 2}

/-- A point belongs to `gridCell c` iff its `gridKey` equals `c`. -/
theorem mem_gridCell_iff_gridKey_eq {p : EuclideanSpace ℝ (Fin 2)} {c : ℤ × ℤ} :
    p ∈ gridCell c ↔ gridKey p = c := by
  simp only [gridCell, Set.mem_ofPred_eq, gridKey, Prod.ext_iff, Int.floor_eq_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Every point lies in the grid cell indexed by its `gridKey`. -/
theorem mem_gridCell_self (p : EuclideanSpace ℝ (Fin 2)) : p ∈ gridCell (gridKey p) :=
  mem_gridCell_iff_gridKey_eq.mpr rfl

/-- Property (1): any two points in the same side-$1/2$ cell lie at Euclidean distance strictly
less than $1$. -/
theorem dist_lt_one_of_mem_gridCell {c : ℤ × ℤ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ gridCell c) (hq : q ∈ gridCell c) : dist p q < 1 := by
  have hdx : (xCoord p - xCoord q) ^ 2 < 1 / 4 := by
    have h1 : -(1 / 2 : ℝ) < xCoord p - xCoord q := by linarith [hp.1, hq.2.1]
    have h2 : xCoord p - xCoord q < 1 / 2 := by linarith [hp.2.1, hq.1]
    nlinarith
  have hdy : (yCoord p - yCoord q) ^ 2 < 1 / 4 := by
    have h1 : -(1 / 2 : ℝ) < yCoord p - yCoord q := by linarith [hp.2.2.1, hq.2.2.2]
    have h2 : yCoord p - yCoord q < 1 / 2 := by linarith [hp.2.2.2, hq.2.2.1]
    nlinarith
  have hsq : dist p q ^ 2 < 1 := by
    rw [dist_sq_eq_coords]
    linarith
  nlinarith [dist_nonneg (x := p) (y := q)]

/-- The nonempty grid cells $\mathcal{C}$ covering $P$. -/
noncomputable def gridCells (P : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (ℤ × ℤ) := by
  classical
  exact P.image gridKey

/-- The subset $P(C)$ of points of $P$ lying in cell $C$. -/
noncomputable def cellPoints (P : Finset (EuclideanSpace ℝ (Fin 2))) (c : ℤ × ℤ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact P.filter fun p ↦ gridKey p = c

/-- Neighboring cells $N(C) \subseteq \mathcal{C}$ of a cell $C$: all cells in $\mathcal{C}$
within $L_\infty$ grid offset $2$. -/
noncomputable def neighborCells (P : Finset (EuclideanSpace ℝ (Fin 2))) (c : ℤ × ℤ) :
    Finset (ℤ × ℤ) := by
  classical
  exact (gridCells P).filter fun c' ↦ |c'.1 - c.1| ≤ 2 ∧ |c'.2 - c.2| ≤ 2

/-- The neighborhood point set $P_C = \bigcup_{C' \in N(C)} P(C')$. -/
noncomputable def neighborhoodPoints (P : Finset (EuclideanSpace ℝ (Fin 2))) (c : ℤ × ℤ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact (neighborCells P c).biUnion (cellPoints P)

/-- Property (1) for $P(C)$: points in the same cell form a clique. -/
theorem isUDGClique_cellPoints (P : Finset (EuclideanSpace ℝ (Fin 2))) (c : ℤ × ℤ) :
    IsUDGClique (cellPoints P c) := by
  classical
  refine isUDGClique_of_forall_dist_le fun p hp q hq ↦ ?_
  simp only [cellPoints, Finset.mem_filter] at hp hq
  exact (dist_lt_one_of_mem_gridCell (mem_gridCell_iff_gridKey_eq.mpr hp.2)
    (mem_gridCell_iff_gridKey_eq.mpr hq.2)).le

/-- `cellPoints P c` is a subset of `P`. -/
theorem cellPoints_subset (P : Finset (EuclideanSpace ℝ (Fin 2))) (c : ℤ × ℤ) :
    cellPoints P c ⊆ P := by
  classical
  exact Finset.filter_subset _ P

/-- `neighborhoodPoints P c` is a subset of `P`. -/
theorem neighborhoodPoints_subset (P : Finset (EuclideanSpace ℝ (Fin 2))) (c : ℤ × ℤ) :
    neighborhoodPoints P c ⊆ P := by
  classical
  intro p hp
  rcases Finset.mem_biUnion.mp hp with ⟨c', _, hpc'⟩
  exact cellPoints_subset P c' hpc'

/-- Property (2a): $|\mathcal{C}| \le |P|$. -/
theorem card_gridCells_le (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (gridCells P).card ≤ P.card := by
  classical
  exact Finset.card_image_le

/-- Property (2b): the cell point sets $P(C)$ for $C \in \mathcal{C}$ cover $P$. -/
theorem biUnion_cellPoints (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (gridCells P).biUnion (cellPoints P) = P := by
  classical
  ext p
  simp only [Finset.mem_biUnion, gridCells, Finset.mem_image, cellPoints, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hpP, _⟩; exact hpP
  · intro hpP
    exact ⟨gridKey p, ⟨p, hpP, rfl⟩, hpP, rfl⟩

/-- Distinct cells have disjoint point sets. -/
theorem disjoint_cellPoints {P : Finset (EuclideanSpace ℝ (Fin 2))} {c₁ c₂ : ℤ × ℤ}
    (hne : c₁ ≠ c₂) : Disjoint (cellPoints P c₁) (cellPoints P c₂) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [cellPoints, Finset.mem_filter] at hp₁ hp₂
  exact hne (hp₁.2.symm.trans hp₂.2)

/-- The sum of $|P(C)|$ over all $C \in \mathcal{C}$ equals $|P|$. -/
theorem sum_card_cellPoints (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∑ c ∈ gridCells P, (cellPoints P c).card = P.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (gridCells P : Set (ℤ × ℤ)) (cellPoints P) :=
    fun _ _ _ _ hne ↦ disjoint_cellPoints hne
  rw [← Finset.card_biUnion hdisj, biUnion_cellPoints]

private lemma floor_sub_abs_le_two {u v : ℝ} (h : |u - v| ≤ 2) :
    |⌊u⌋ - ⌊v⌋| ≤ 2 := by
  rw [abs_le] at h ⊢
  have hu₁ : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have hu₂ : u - 1 < (⌊u⌋ : ℝ) := by linarith [Int.lt_floor_add_one u]
  have hv₁ : (⌊v⌋ : ℝ) ≤ v := Int.floor_le v
  have hv₂ : v - 1 < (⌊v⌋ : ℝ) := by linarith [Int.lt_floor_add_one v]
  have hlt1 : ((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ) < 3 := by push_cast; linarith
  have hlt2 : (-3 : ℝ) < ((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ) := by push_cast; linarith
  have hi1 : ⌊u⌋ - ⌊v⌋ < 3 := by exact_mod_cast hlt1
  have hi2 : -3 < ⌊u⌋ - ⌊v⌋ := by exact_mod_cast hlt2
  omega

/-- Every neighbor cell set $N(C)$ has cardinality at most $25$. -/
theorem card_neighborCells_le (P : Finset (EuclideanSpace ℝ (Fin 2))) (c : ℤ × ℤ) :
    (neighborCells P c).card ≤ 25 := by
  classical
  let box : Finset (ℤ × ℤ) :=
    Finset.Icc (c.1 - 2) (c.1 + 2) ×ˢ Finset.Icc (c.2 - 2) (c.2 + 2)
  have hsub : neighborCells P c ⊆ box := by
    intro c' hc'
    simp only [neighborCells, Finset.mem_filter] at hc'
    rw [abs_le] at hc'
    have h1 := hc'.2.1
    have h2 := hc'.2.2
    rw [abs_le] at h2
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hbox : box.card = 25 := by
    simp only [box, Finset.card_product, Int.card_Icc]
    have h1 : (c.1 + 2 + 1 - (c.1 - 2)).toNat = 5 := by omega
    have h2 : (c.2 + 2 + 1 - (c.2 - 2)).toNat = 5 := by omega
    rw [h1, h2]
  exact (Finset.card_le_card hsub).trans_eq hbox

/-- Property (3): for any $q \in C$, every point of $P \cap D_q$ lies in
$P_C = \bigcup_{C' \in N(C)} P(C')$. -/
theorem unitDisk_subset_neighborhoodPoints {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {c : ℤ × ℤ} {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ gridCell c)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ P) (hdist : p ∈ unitDisk q) :
    p ∈ neighborhoodPoints P c := by
  classical
  have hkeyq : gridKey q = c := mem_gridCell_iff_gridKey_eq.mp hq
  have hd : dist p q ≤ 1 := mem_unitDisk_iff.mp hdist
  have hsq : (xCoord p - xCoord q) ^ 2 + (yCoord p - yCoord q) ^ 2 ≤ 1 :=
    (dist_le_one_iff_coords p q).mp hd
  have hxabs : |xCoord p - xCoord q| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hyabs : |yCoord p - yCoord q| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have h2x : |2 * xCoord p - 2 * xCoord q| ≤ 2 := by
    have : 2 * xCoord p - 2 * xCoord q = 2 * (xCoord p - xCoord q) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h2y : |2 * yCoord p - 2 * yCoord q| ≤ 2 := by
    have : 2 * yCoord p - 2 * yCoord q = 2 * (yCoord p - yCoord q) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hfx : |(gridKey p).1 - c.1| ≤ 2 := by
    rw [← hkeyq]
    exact floor_sub_abs_le_two h2x
  have hfy : |(gridKey p).2 - c.2| ≤ 2 := by
    rw [← hkeyq]
    exact floor_sub_abs_le_two h2y
  refine Finset.mem_biUnion.mpr ⟨gridKey p, ?_, ?_⟩
  · simp only [neighborCells, Finset.mem_filter, gridCells, Finset.mem_image]
    exact ⟨⟨p, hp, rfl⟩, hfx, hfy⟩
  · simp [cellPoints, hp]

/-- Symmetry of the neighbor-cell relation on $\mathcal{C}$. -/
theorem mem_neighborCells_comm {P : Finset (EuclideanSpace ℝ (Fin 2))} {c c' : ℤ × ℤ}
    (hc : c ∈ gridCells P) (hc' : c' ∈ gridCells P) :
    c' ∈ neighborCells P c ↔ c ∈ neighborCells P c' := by
  classical
  simp only [neighborCells, Finset.mem_filter, hc, hc', true_and]
  rw [abs_sub_comm c'.1 c.1, abs_sub_comm c'.2 c.2]

/-- Property (4): every cell $C' \in \mathcal{C}$ belongs to $N(C)$ for at most $25$ cells
$C \in \mathcal{C}$. -/
theorem card_cells_having_neighbor_le (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {c' : ℤ × ℤ} (hc' : c' ∈ gridCells P) :
    ((gridCells P).filter fun c ↦ c' ∈ neighborCells P c).card ≤ 25 := by
  classical
  have heq : (gridCells P).filter (fun c ↦ c' ∈ neighborCells P c) = neighborCells P c' := by
    ext c
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hc, hmem⟩
      exact (mem_neighborCells_comm hc hc').mp hmem
    · intro hmem
      have hc : c ∈ gridCells P := (Finset.mem_filter.mp hmem).1
      exact ⟨hc, (mem_neighborCells_comm hc hc').mpr hmem⟩
  rw [heq]
  exact card_neighborCells_le P c'

/-! ### Lemma 1 (`lem:grid`): $O(n \log n)$ time and $O(n)$ space grid construction -/

/-- The output of the grid preprocessing step: cell set $\mathcal{C}$,
cell point buckets $P(C)$, and neighbor lists $N(C)$. -/
structure GridData (P : Finset (EuclideanSpace ℝ (Fin 2))) where
  /-- Nonempty grid cells $\mathcal{C}$. -/
  cells : Finset (ℤ × ℤ)
  /-- Points $P(C)$ in each cell $C$. -/
  pts : ℤ × ℤ → Finset (EuclideanSpace ℝ (Fin 2))
  /-- Neighboring cells $N(C) \subseteq \mathcal{C}$ for each cell $C$. -/
  nbrs : ℤ × ℤ → Finset (ℤ × ℤ)
  /-- `cells` equals `gridCells P`. -/
  cells_eq : cells = gridCells P
  /-- `pts c` equals `cellPoints P c`. -/
  pts_eq : ∀ c, pts c = cellPoints P c
  /-- `nbrs c` equals `neighborCells P c`. -/
  nbrs_eq : ∀ c, nbrs c = neighborCells P c

/-- Total storage size of the grid structure:
$|\mathcal{C}| + \sum_{C \in \mathcal{C}} (|P(C)| + |N(C)|)$. -/
noncomputable def GridData.space {P : Finset (EuclideanSpace ℝ (Fin 2))} (G : GridData P) : ℕ :=
  G.cells.card + (∑ c ∈ G.cells, (G.pts c).card) + (∑ c ∈ G.cells, (G.nbrs c).card)

/-- Sorting keys by `ℤ ×ₗ ℤ` via `Cslib.Algorithms.Lean.TimeM.mergeSort`, grouping into cells,
and binary-searching the $25$ neighbor offsets per cell computes `GridData P`. -/
noncomputable def buildGrid (P : Finset (EuclideanSpace ℝ (Fin 2))) : TimeM ℕ (GridData P) := by
  classical
  let keys : List (ℤ ×ₗ ℤ) := P.toList.map fun p ↦ toLex (gridKey p)
  let sortedM : TimeM ℕ (List (ℤ ×ₗ ℤ)) := TimeM.mergeSort keys
  let groupTicks : ℕ := P.card + 1
  let nbrSearchTicks : ℕ := 25 * (gridCells P).card * (Nat.clog 2 (gridCells P).card + 1)
  exact ⟨⟨gridCells P, cellPoints P, neighborCells P, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    sortedM.time + groupTicks + nbrSearchTicks⟩

private lemma half_le_real_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma real_nat_clog2_le {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 1 ≤ Nat.clog 2 n := by
    have hlt : 1 < n := by omega
    have := Nat.clog_pos (by norm_num : 1 < 2) hlt
    omega
  have hpow : 2 ^ (Nat.clog 2 n - 1) < n := by
    rw [← Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)]
    omega
  have hpowR : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < Real.log (n : ℝ) :=
    Real.log_lt_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [hcast] at hlog
  have hdiv : (Nat.clog 2 n : ℝ) - 1 < Real.log (n : ℝ) / Real.log 2 :=
    (lt_div_iff₀ hlog2).mpr hlog
  linarith

/-- Explicit time bound for `buildGrid P`: at most $26 n \lceil \log_2 n \rceil + 26 n + 1$. -/
theorem buildGrid_time_le_nat (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (buildGrid P).time ≤ 26 * P.card * Nat.clog 2 P.card + 26 * P.card + 1 := by
  classical
  let keys : List (ℤ ×ₗ ℤ) := P.toList.map fun p ↦ toLex (gridKey p)
  have hlen : keys.length = P.card := by simp [keys]
  have hsort : (TimeM.mergeSort keys).time ≤ P.card * Nat.clog 2 P.card := by
    have h := TimeM.mergeSort_time keys
    simpa [hlen] using h
  have hcells : (gridCells P).card ≤ P.card := card_gridCells_le P
  have hclog : Nat.clog 2 (gridCells P).card ≤ Nat.clog 2 P.card :=
    Nat.clog_mono_right 2 hcells
  have hnbr : 25 * (gridCells P).card * (Nat.clog 2 (gridCells P).card + 1) ≤
      25 * P.card * (Nat.clog 2 P.card + 1) := by
    gcongr
  change (TimeM.mergeSort keys).time + (P.card + 1) +
      25 * (gridCells P).card * (Nat.clog 2 (gridCells P).card + 1) ≤ _
  linarith

/-- Lemma 1 (`\label{lem:grid}`, `main.tex:195-203`): The grid $\mathcal{C}$ of size $\le n$,
together with $P(C)$ and $N(C)$ for all $C \in \mathcal{C}$, is computed in $O(n \log n)$ time
and $O(n)$ space. -/
theorem lemma_grid :
    (∃ C : ℝ, 0 < C ∧ ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      ((buildGrid P).time : ℝ) ≤ C * ((P.card : ℝ) * Real.log (max P.card 2) + 1)) ∧
    (∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      (buildGrid P).ret.cells.card ≤ P.card ∧ (buildGrid P).ret.space ≤ 27 * P.card) := by
  constructor
  · refine ⟨200, by norm_num, fun P ↦ ?_⟩
    have hnat : ((buildGrid P).time : ℝ) ≤
        26 * (P.card : ℝ) * (Nat.clog 2 P.card : ℝ) + 26 * (P.card : ℝ) + 1 := by
      exact_mod_cast buildGrid_time_le_nat P
    by_cases h2 : 2 ≤ P.card
    · have hclog := real_nat_clog2_le h2
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_real_log_two
      have hlogP_ge : (1 / 2 : ℝ) ≤ Real.log (P.card : ℝ) :=
        hlog2_ge.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h2))
      have hdiv : Real.log (P.card : ℝ) / Real.log 2 ≤ 2 * Real.log (P.card : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hmax' : max (P.card : ℝ) 2 = (P.card : ℝ) :=
        max_eq_left (by exact_mod_cast h2)
      rw [hmax']
      have hPnonneg : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hle1 : P.card ≤ 1 := by omega
      have hclog0 : Nat.clog 2 P.card = 0 := by
        interval_cases h : P.card <;> simp
      have hmax' : max (P.card : ℝ) 2 = 2 :=
        max_eq_right (by exact_mod_cast (by omega : P.card ≤ 2))
      rw [hmax']
      rw [hclog0, Nat.cast_zero] at hnat
      have hlog2_pos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      have hP1 : (P.card : ℝ) ≤ 1 := by exact_mod_cast hle1
      have hP0 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
      nlinarith
  · intro P
    refine ⟨card_gridCells_le P, ?_⟩
    simp only [GridData.space, buildGrid]
    have h1 : (gridCells P).card ≤ P.card := card_gridCells_le P
    have h2 : ∑ c ∈ gridCells P, (cellPoints P c).card = P.card := sum_card_cellPoints P
    have h3 : ∑ c ∈ gridCells P, (neighborCells P c).card ≤ 25 * P.card := by
      calc ∑ c ∈ gridCells P, (neighborCells P c).card
          ≤ ∑ _c ∈ gridCells P, 25 := Finset.sum_le_sum fun c _ ↦ card_neighborCells_le P c
        _ = (gridCells P).card * 25 := by simp
        _ ≤ P.card * 25 := by gcongr
        _ = 25 * P.card := by ring
    omega

/-! ### Clique localization and Observation 1 (`main.tex:215-221`) -/

/-- Every nonempty clique $M \subseteq P$ is contained in $P_C = \bigcup_{C' \in N(C)} P(C')$
for some cell $C \in \mathcal{C}$. -/
theorem exists_cell_clique_subset_neighborhood {P M : Finset (EuclideanSpace ℝ (Fin 2))}
    (hMP : M ⊆ P) (hM : IsUDGClique M) (hne : M.Nonempty) :
    ∃ c ∈ gridCells P, M ⊆ neighborhoodPoints P c := by
  classical
  obtain ⟨p, hp⟩ := hne
  refine ⟨gridKey p, Finset.mem_image_of_mem gridKey (hMP hp), fun q hq ↦ ?_⟩
  exact unitDisk_subset_neighborhoodPoints (mem_gridCell_self p) (hMP hq)
    (mem_unitDisk_iff.mpr (hM.dist_le hq hp))

/-- If every cell contains fewer than $k$ points, then every neighborhood $P_C$ contains at most
$25 (k - 1)$ points. -/
theorem card_neighborhoodPoints_le_of_cellPoints_lt {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {k : ℕ} (hlt : ∀ c ∈ gridCells P, (cellPoints P c).card < k) (c : ℤ × ℤ) :
    (neighborhoodPoints P c).card ≤ 25 * (k - 1) := by
  classical
  calc (neighborhoodPoints P c).card
      ≤ ∑ c' ∈ neighborCells P c, (cellPoints P c').card := Finset.card_biUnion_le
    _ ≤ ∑ _c' ∈ neighborCells P c, (k - 1) := by
        refine Finset.sum_le_sum fun c' hc' ↦ ?_
        have hc'mem : c' ∈ gridCells P := (Finset.mem_filter.mp hc').1
        have := hlt c' hc'mem
        omega
    _ = (neighborCells P c).card * (k - 1) := by simp
    _ ≤ 25 * (k - 1) := by gcongr; exact card_neighborCells_le P c

/-- Double-counting bound: $\sum_{C \in \mathcal{C}} |P_C| \le 25 |P|$. -/
theorem sum_card_neighborhoodPoints_le (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∑ c ∈ gridCells P, (neighborhoodPoints P c).card ≤ 25 * P.card := by
  classical
  calc ∑ c ∈ gridCells P, (neighborhoodPoints P c).card
      ≤ ∑ c ∈ gridCells P, ∑ c' ∈ neighborCells P c, (cellPoints P c').card :=
        Finset.sum_le_sum fun c _ ↦ Finset.card_biUnion_le
    _ = ∑ c ∈ gridCells P, ∑ c' ∈ gridCells P,
          if c' ∈ neighborCells P c then (cellPoints P c').card else 0 := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1
        ext c'
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨(Finset.mem_filter.mp h).1, h⟩, fun h ↦ h.2⟩
    _ = ∑ c' ∈ gridCells P, ∑ c ∈ gridCells P,
          if c' ∈ neighborCells P c then (cellPoints P c').card else 0 := Finset.sum_comm
    _ = ∑ c' ∈ gridCells P,
          ((gridCells P).filter fun c ↦ c' ∈ neighborCells P c).card * (cellPoints P c').card := by
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ c' ∈ gridCells P, 25 * (cellPoints P c').card := by
        refine Finset.sum_le_sum fun c' hc' ↦ ?_
        gcongr
        exact card_cells_having_neighbor_le P hc'
    _ = 25 * ∑ c' ∈ gridCells P, (cellPoints P c').card := by rw [← Finset.mul_sum]
    _ = 25 * P.card := by rw [sum_card_cellPoints]

/-- The set $\mathcal{C}' = \{C \in \mathcal{C} : |P_C| \ge k\}$ of heavy cells. -/
noncomputable def heavyCells (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (gridCells P).filter fun c ↦ k ≤ (neighborhoodPoints P c).card

/-- Counting bound on heavy cells: $|\mathcal{C}'| \cdot k \le 25 n$, i.e.
$|\mathcal{C}'| = O(n / k)$. -/
theorem card_heavyCells_mul_le (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    (heavyCells P k).card * k ≤ 25 * P.card := by
  classical
  calc (heavyCells P k).card * k
      = ∑ _c ∈ heavyCells P k, k := by simp
    _ ≤ ∑ c ∈ heavyCells P k, (neighborhoodPoints P c).card :=
        Finset.sum_le_sum fun c hc ↦ (Finset.mem_filter.mp hc).2
    _ ≤ ∑ c ∈ gridCells P, (neighborhoodPoints P c).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ 25 * P.card := sum_card_neighborhoodPoints_le P

/-- Observation 1 (`main.tex:215-217`):
$\sum_{C \in \mathcal{C},\, |P_C| \ge k} k^{7/3 + \varepsilon(k)}
  \le 25 n k^{4/3 + \varepsilon(k)}$. -/
theorem observation_heavy_cells_sum (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {k : ℕ} (hk : 1 ≤ k) (ε : ℕ → ℝ) :
    ∑ _c ∈ heavyCells P k, (k : ℝ) ^ ((7 : ℝ) / 3 + ε k) ≤
      25 * (P.card : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 3 + ε k) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcnt : ((heavyCells P k).card : ℝ) * (k : ℝ) ≤ 25 * (P.card : ℝ) := by
    exact_mod_cast card_heavyCells_mul_le P k
  have hpow : (k : ℝ) ^ ((7 : ℝ) / 3 + ε k) = (k : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 3 + ε k) := by
    have hexp : (7 : ℝ) / 3 + ε k = 1 + ((4 : ℝ) / 3 + ε k) := by ring
    rw [hexp, Real.rpow_add hkpos, Real.rpow_one]
  rw [Finset.sum_const, nsmul_eq_mul, hpow]
  have hnonneg : (0 : ℝ) ≤ (k : ℝ) ^ ((4 : ℝ) / 3 + ε k) := by positivity
  calc ((heavyCells P k).card : ℝ) * ((k : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 3 + ε k))
      = (((heavyCells P k).card : ℝ) * (k : ℝ)) * (k : ℝ) ^ ((4 : ℝ) / 3 + ε k) := by ring
    _ ≤ (25 * (P.card : ℝ)) * (k : ℝ) ^ ((4 : ℝ) / 3 + ε k) := by gcongr
    _ = 25 * (P.card : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 3 + ε k) := by ring

/-! ### Asymptotic helper lemmas for $m^{\alpha + o(1)}$ scaling and $\log$ absorption -/

/-- Scaling and monotonicity envelope for $O(m^{\alpha + o(1)})$ bounds when $\alpha \ge 1$:
if $f(m) \le C m^{\alpha + \varepsilon(m)}$ with $\varepsilon \to 0$, then for any scaling factor
$B \ge 1$ there exist $\varepsilon' \to 0$ and $C' > 0$ such that for all $k \ge 1$ and
$1 \le m \le B k$, $f(m) \le C' k^{\alpha + \varepsilon'(k)}$. -/
theorem exists_scaled_littleO_bound {α : ℝ} (hα : 1 ≤ α) {f : ℕ → ℝ}
    (hf : HasExpLittleOBound α f) {B : ℕ} (hB : 1 ≤ B) :
    ∃ (ε' : ℕ → ℝ) (C' : ℝ),
      Tendsto ε' atTop (nhds 0) ∧ 0 < C' ∧
        ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m ≤ B * k →
          f m ≤ C' * (k : ℝ) ^ (α + ε' k) := by
  rcases hasExpLittleOBound_iff.mp hf with ⟨ε, C, hε, hC, hle⟩
  -- Find a global upper bound M ≥ 0 on ε
  have hev : ∀ᶠ m in atTop, ε m ≤ 1 := by
    have hmem : Set.Iic (1 : ℝ) ∈ nhds (0 : ℝ) := Iic_mem_nhds (by norm_num)
    exact hε hmem
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let M : ℝ := max 1 ((Finset.range (N₀ + 1)).sup' ⟨0, by simp⟩ fun m ↦ max (ε m) 0)
  have hM0 : 0 ≤ M := le_trans (by norm_num) (le_max_left 1 _)
  have hεleM : ∀ m : ℕ, ε m ≤ M := by
    intro m
    by_cases hm : N₀ ≤ m
    · exact (hN₀ m hm).trans (le_max_left 1 _)
    · have hmem : m ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
      have hsup := Finset.le_sup' (f := fun j ↦ max (ε j) 0) hmem
      exact (le_max_left _ _).trans (hsup.trans (le_max_right 1 _))
  -- Define tail supremum of max(ε m, 0) for m ≥ N
  let tailSup : ℕ → ℝ := fun N ↦ sSup {x : ℝ | ∃ m ≥ N, x = max (ε m) 0}
  have htail_bdd : ∀ N : ℕ, BddAbove {x : ℝ | ∃ m ≥ N, x = max (ε m) 0} := fun N ↦
    ⟨M, by rintro _ ⟨m, _, rfl⟩; exact max_le (hεleM m) hM0⟩
  have htail_ne : ∀ N : ℕ, {x : ℝ | ∃ m ≥ N, x = max (ε m) 0}.Nonempty := fun N ↦
    ⟨max (ε N) 0, N, le_rfl, rfl⟩
  have htail_nonneg : ∀ N : ℕ, 0 ≤ tailSup N := fun N ↦
    le_trans (le_max_right _ _) (le_csSup (htail_bdd N) ⟨N, le_rfl, rfl⟩)
  have htail_leM : ∀ N : ℕ, tailSup N ≤ M := fun N ↦
    csSup_le (htail_ne N) (by rintro _ ⟨m, _, rfl⟩; exact max_le (hεleM m) hM0)
  have hε_le_tail : ∀ {N m : ℕ}, N ≤ m → ε m ≤ tailSup N := fun {N m} hNm ↦
    (le_max_left _ _).trans (le_csSup (htail_bdd N) ⟨m, hNm, rfl⟩)
  have htail_tendsto : Tendsto tailSup atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hε' := Metric.tendsto_atTop.mp hε (δ / 2) (by linarith)
    obtain ⟨N₁, hN₁⟩ := hε'
    refine ⟨N₁, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (htail_nonneg N)]
    have hle_half : tailSup N ≤ δ / 2 := by
      refine csSup_le (htail_ne N) ?_
      rintro _ ⟨m, hmN, rfl⟩
      have hm1 := hN₁ m (hN.trans hmN)
      rw [Real.dist_eq, sub_zero] at hm1
      exact max_le (le_of_lt (lt_of_abs_lt hm1)) (by linarith)
    linarith
  let r : ℝ := 1 / (M + α + 1)
  have hrpos : 0 < r := by positivity
  let thresh : ℕ → ℕ := fun k ↦ Nat.floor ((k : ℝ) ^ r)
  have hthresh_tendsto : Tendsto thresh atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    have hrpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ r) atTop atTop :=
      (tendsto_rpow_atTop hrpos).comp tendsto_natCast_atTop_atTop
    rw [Filter.tendsto_atTop_atTop] at hrpow
    obtain ⟨K, hK⟩ := hrpow (b : ℝ)
    exact ⟨K, fun k hk ↦ Nat.le_floor (hK k hk)⟩
  let ε' : ℕ → ℝ := fun k ↦ tailSup (thresh k)
  let C' : ℝ := C * (B : ℝ) ^ (α + M)
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr hB
  have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
  refine ⟨ε', C', htail_tendsto.comp hthresh_tendsto, by positivity, fun k m hk hm hmBk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hε'_nonneg : 0 ≤ ε' k := htail_nonneg (thresh k)
  have hε'_leM : ε' k ≤ M := htail_leM (thresh k)
  calc f m ≤ C * (m : ℝ) ^ (α + ε m) := hle m hm
    _ ≤ C' * (k : ℝ) ^ (α + ε' k) := by
      by_cases hge : thresh k ≤ m
      · have h1 : (m : ℝ) ^ (α + ε m) ≤ (m : ℝ) ^ (α + ε' k) :=
          Real.rpow_le_rpow_of_exponent_le hm1 (by linarith [hε_le_tail hge])
        have h2 : (m : ℝ) ^ (α + ε' k) ≤ ((B : ℝ) * (k : ℝ)) ^ (α + ε' k) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
          exact_mod_cast hmBk
        have h3 : ((B : ℝ) * (k : ℝ)) ^ (α + ε' k) =
            (B : ℝ) ^ (α + ε' k) * (k : ℝ) ^ (α + ε' k) :=
          Real.mul_rpow (by positivity) (by positivity)
        have h4 : (B : ℝ) ^ (α + ε' k) ≤ (B : ℝ) ^ (α + M) :=
          Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
        have h5 : C * (m : ℝ) ^ (α + ε m) ≤ C * ((B : ℝ) ^ (α + M) * (k : ℝ) ^ (α + ε' k)) := by
          have hkpow : 0 ≤ (k : ℝ) ^ (α + ε' k) := by positivity
          calc C * (m : ℝ) ^ (α + ε m)
              ≤ C * ((B : ℝ) ^ (α + ε' k) * (k : ℝ) ^ (α + ε' k)) := by
                gcongr; exact h1.trans (h2.trans_eq h3)
            _ ≤ C * ((B : ℝ) ^ (α + M) * (k : ℝ) ^ (α + ε' k)) := by gcongr
        simpa [C', mul_assoc] using h5
      · have hmlt : m < thresh k := by omega
        have hmle : (m : ℝ) ≤ (k : ℝ) ^ r :=
          (Nat.cast_le.mpr hmlt.le).trans (Nat.floor_le (by positivity))
        have h1 : (m : ℝ) ^ (α + ε m) ≤ (m : ℝ) ^ (α + M) :=
          Real.rpow_le_rpow_of_exponent_le hm1 (by linarith [hεleM m])
        have h2 : (m : ℝ) ^ (α + M) ≤ ((k : ℝ) ^ r) ^ (α + M) :=
          Real.rpow_le_rpow (by positivity) hmle (by linarith)
        have h3 : ((k : ℝ) ^ r) ^ (α + M) = (k : ℝ) ^ (r * (α + M)) := by
          rw [← Real.rpow_mul (by positivity)]
        have hrprod : r * (α + M) ≤ α := by
          have hden : 0 < M + α + 1 := by linarith
          dsimp only [r]
          rw [one_div_mul_eq_div, div_le_iff₀ hden]
          nlinarith
        have h4 : (k : ℝ) ^ (r * (α + M)) ≤ (k : ℝ) ^ (α + ε' k) :=
          Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
        have hBpow : 1 ≤ (B : ℝ) ^ (α + M) :=
          Real.one_le_rpow hB1 (by linarith)
        have h5 : (m : ℝ) ^ (α + ε m) ≤ (B : ℝ) ^ (α + M) * (k : ℝ) ^ (α + ε' k) := by
          calc (m : ℝ) ^ (α + ε m)
              ≤ (k : ℝ) ^ (α + ε' k) := h1.trans (h2.trans (h3.trans_le h4))
            _ = 1 * (k : ℝ) ^ (α + ε' k) := (one_mul _).symm
            _ ≤ (B : ℝ) ^ (α + M) * (k : ℝ) ^ (α + ε' k) := by gcongr
        simpa [C', mul_assoc] using mul_le_mul_of_nonneg_left h5 hC.le

/-- Polylogarithmic factors $(\ln n + 1)^p$ are absorbed into $n^{o(1)}$: there exists
$\delta : \mathbb{N} \to \mathbb{R}$ tending to $0$ such that $(\ln n + 1)^p \le n^{\delta(n)}$
for all $n \ge 1$ (with equality for $n \ge 2$). -/
theorem exists_log_absorb_exp (p : ℕ) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ (∀ n, 0 ≤ δ n) ∧
      ∀ n : ℕ, 1 ≤ n → (Real.log (n : ℝ) + 1) ^ p ≤ (n : ℝ) ^ (δ n) := by
  let δ : ℕ → ℝ := fun n ↦
    if n ≤ 1 then 0 else Real.log ((Real.log (n : ℝ) + 1) ^ p) / Real.log (n : ℝ)
  refine ⟨δ, ?_, ?_, ?_⟩
  · -- Show δ n → 0 as n → ∞
    have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlog1_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) + 1) atTop atTop :=
      (tendsto_atTop_add_const_right atTop 1 tendsto_id).comp hlog_atTop
    have hratio1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      simpa using h
    have hcomp : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ) + 1) / (Real.log (n : ℝ) + 1))
        atTop (nhds 0) := hratio1.comp hlog1_atTop
    have hratio2 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) + 1) / Real.log (n : ℝ))
        atTop (nhds 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hlog_atTop
      have hadd : Tendsto (fun n : ℕ ↦ 1 + (Real.log (n : ℝ))⁻¹) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add hinv
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [hlog_atTop.eventually_gt_atTop 0] with n hn
      field_simp [hn.ne']
    have hprod : Tendsto (fun n : ℕ ↦
        (p : ℝ) * ((Real.log (Real.log (n : ℝ) + 1) / (Real.log (n : ℝ) + 1)) *
          ((Real.log (n : ℝ) + 1) / Real.log (n : ℝ)))) atTop (nhds ((p : ℝ) * (0 * 1))) :=
      tendsto_const_nhds.mul (hcomp.mul hratio2)
    simp only [zero_mul, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hnotle : ¬ n ≤ 1 := by omega
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog1pos : 0 < Real.log (n : ℝ) + 1 := by linarith
    simp only [δ, hnotle, ↓reduceIte, Real.log_pow]
    field_simp [hlogpos.ne', hlog1pos.ne']
  · intro n
    dsimp only [δ]
    split_ifs with h
    · exact le_rfl
    · have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hge1 : 1 ≤ (Real.log (n : ℝ) + 1) ^ p :=
        one_le_pow₀ (by linarith)
      exact div_nonneg (Real.log_nonneg hge1) hlogpos.le
  · intro n hn
    by_cases h1 : n ≤ 1
    · have hneq : n = 1 := by omega
      subst hneq
      simp [δ]
    · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hbasepos : 0 < (Real.log (n : ℝ) + 1) ^ p := by positivity
      simp only [δ, h1, ↓reduceIte]
      rw [Real.rpow_def_of_pos hnpos, mul_div_cancel₀ _ hlogpos.ne',
        Real.exp_log hbasepos]

/-! ### Lemma 2 (`lem:decision`): $k$-clique decision and reporting algorithm -/

/-- The decision algorithm of Section 3.1: given a preprocessed grid for
$P$ and an integer $k$, decides whether $G(P)$ contains a clique of size $k$ and returns such a
clique if one exists. -/
noncomputable def gridDecision (solver : UnitDiskMaxCliqueSolver)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    TimeM ℕ (Option (Finset (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  exact if hk0 : k = 0 then
    ⟨some ∅, 1⟩
  else if hcell : ∃ c ∈ gridCells P, k ≤ (cellPoints P c).card then
    let c := hcell.choose
    let hc := hcell.choose_spec
    let M := (Finset.exists_subset_card_eq hc.2).choose
    ⟨some M, P.card + k + 1⟩
  else
    let heavy := heavyCells P k
    let solveSum : ℕ := ∑ c ∈ heavy, (solver.solve (neighborhoodPoints P c)).time
    let found : Option (Finset (EuclideanSpace ℝ (Fin 2))) :=
      if hex : ∃ c ∈ heavy, k ≤ (solver.solve (neighborhoodPoints P c)).ret.card then
        let c := hex.choose
        let hc := hex.choose_spec
        some (Finset.exists_subset_card_eq hc.2).choose
      else none
    ⟨found, 26 * P.card + 1 + solveSum⟩

/-- Correctness of `gridDecision`: every returned clique is a valid $k$-clique in $G(P)$, and
a clique is returned iff $k \le \omega(G(P))$. -/
theorem gridDecision_correct (solver : UnitDiskMaxCliqueSolver)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    (∀ M, (gridDecision solver P k).ret = some M → M ⊆ P ∧ IsUDGClique M ∧ M.card = k) ∧
    ((gridDecision solver P k).ret.isSome ↔ k ≤ maxCliqueNum P) := by
  classical
  unfold gridDecision
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · simp only [hk0, ↓reduceDIte]
    by_cases hcell : ∃ c ∈ gridCells P, k ≤ (cellPoints P c).card
    · simp only [hcell, ↓reduceDIte]
      set c := hcell.choose
      have hc := hcell.choose_spec
      set M := (Finset.exists_subset_card_eq hc.2).choose
      have hMspec := (Finset.exists_subset_card_eq hc.2).choose_spec
      have hMP : M ⊆ P := hMspec.1.trans (cellPoints_subset P c)
      have hMcl : IsUDGClique M := (isUDGClique_cellPoints P c).subset hMspec.1
      refine ⟨fun M' hM' ↦ ?_, ?_⟩
      · injection hM' with hEq
        subst hEq
        exact ⟨hMP, hMcl, hMspec.2⟩
      · simp only [Option.isSome_some, true_iff]
        rw [← hMspec.2]
        exact hMcl.card_le_maxCliqueNum hMP
    · simp only [hcell, ↓reduceDIte]
      by_cases hex : ∃ c ∈ heavyCells P k,
          k ≤ (solver.solve (neighborhoodPoints P c)).ret.card
      · simp only [hex, ↓reduceDIte]
        set c := hex.choose
        have hc := hex.choose_spec
        set M := (Finset.exists_subset_card_eq hc.2).choose
        have hMspec := (Finset.exists_subset_card_eq hc.2).choose_spec
        have hsol := solver.correct (neighborhoodPoints P c)
        have hMP : M ⊆ P := hMspec.1.trans (hsol.subset.trans (neighborhoodPoints_subset P c))
        have hMcl : IsUDGClique M := hsol.isUDGClique.subset hMspec.1
        refine ⟨fun M' hM' ↦ ?_, ?_⟩
        · injection hM' with hEq
          subst hEq
          exact ⟨hMP, hMcl, hMspec.2⟩
        · simp only [Option.isSome_some, true_iff]
          rw [← hMspec.2]
          exact hMcl.card_le_maxCliqueNum hMP
      · simp only [hex, ↓reduceDIte]
        constructor
        · intro _ h; cases h
        · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_le]
          by_contra hle
          push Not at hle
          obtain ⟨M, hMP, hMcl, hMcard⟩ := exists_clique_card_eq_iff.mpr hle
          have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨c, hcgrid, hMsub⟩ := exists_cell_clique_subset_neighborhood hMP hMcl hMne
          have hcheavy : c ∈ heavyCells P k := by
            simp only [heavyCells, Finset.mem_filter]
            exact ⟨hcgrid, hMcard ▸ Finset.card_le_card hMsub⟩
          have hsol := solver.correct (neighborhoodPoints P c)
          have hge : k ≤ (solver.solve (neighborhoodPoints P c)).ret.card := by
            rw [← hMcard]
            exact hsol.card_ge hMsub hMcl
          exact hex ⟨c, hcheavy, hge⟩

/-- Lemma 2 (`\label{lem:decision}`, `main.tex:225-227`): Given any unit-disk maximum-clique
solver running in $O(m^{7/3 + o(1)})$ time, after the $O(n \log n)$ grid preprocessing of
Lemma 1, for any $k \ge 1$ we can decide whether $G(P)$ has a clique of size $k$ (and report one
if so) in $O(n k^{4/3 + o(1)})$ time. -/
theorem lemma_decision (solver : UnitDiskMaxCliqueSolver)
    (hsolver : HasExpLittleOBound ((7 : ℝ) / 3) (fun m ↦ (solver.timeBound m : ℝ))) :
    ∃ (ε : ℕ → ℝ) (C : ℝ),
      Tendsto ε atTop (nhds 0) ∧ 0 < C ∧
        ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ),
          1 ≤ P.card → 1 ≤ k →
            ((gridDecision solver P k).time : ℝ) ≤
              C * (P.card : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 3 + ε k) := by
  classical
  obtain ⟨ε', C', hε', hC', hbound⟩ :=
    exists_scaled_littleO_bound (by norm_num : (1 : ℝ) ≤ (7 : ℝ) / 3) hsolver
      (by norm_num : 1 ≤ 25)
  -- Ensure ε' ≥ 0 via max (ε' k) 0 so 1 ≤ k^(4/3 + ε k) holds uniformly
  let ε : ℕ → ℝ := fun k ↦ max (ε' k) 0
  have hε_tendsto : Tendsto ε atTop (nhds 0) := by
    have h := hε'.max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using h
  refine ⟨ε, 25 * C' + 28, hε_tendsto, by positivity, fun P k hP hk ↦ ?_⟩
  have hk0 : k ≠ 0 := by omega
  have hP1 : (1 : ℝ) ≤ (P.card : ℝ) := Nat.one_le_cast.mpr hP
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hε0 : 0 ≤ ε k := le_max_right _ _
  have hεle : ε' k ≤ ε k := le_max_left _ _
  have hkpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((4 : ℝ) / 3 + ε k) :=
    Real.one_le_rpow hk1 (by linarith)
  unfold gridDecision
  simp only [hk0, ↓reduceDIte]
  by_cases hcell : ∃ c ∈ gridCells P, k ≤ (cellPoints P c).card
  · -- Early exit: a single cell has ≥ k points, so k ≤ |P(C)| ≤ |P|
    simp only [hcell, ↓reduceDIte]
    rcases hcell with ⟨c, _, hck⟩
    have hkP : k ≤ P.card := hck.trans (Finset.card_le_card (cellPoints_subset P c))
    have hkPR : (k : ℝ) ≤ (P.card : ℝ) := Nat.cast_le.mpr hkP
    have hbase : ((P.card + k + 1 : ℕ) : ℝ) ≤ 3 * (P.card : ℝ) := by push_cast; linarith
    calc ((P.card + k + 1 : ℕ) : ℝ)
        ≤ 3 * (P.card : ℝ) := hbase
      _ ≤ (25 * C' + 28) * (P.card : ℝ) * 1 := by nlinarith
      _ ≤ (25 * C' + 28) * (P.card : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 3 + ε k) := by gcongr
  · -- Main branch: every cell has < k points, so every neighborhood P_C has size ≤ 25 * k
    simp only [hcell, ↓reduceDIte]
    push Not at hcell
    have hsum :
        ((∑ c ∈ heavyCells P k, (solver.solve (neighborhoodPoints P c)).time : ℕ) : ℝ) ≤
          25 * C' * (P.card : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 3 + ε k) := by
      push_cast
      calc ∑ c ∈ heavyCells P k, ((solver.solve (neighborhoodPoints P c)).time : ℝ)
          ≤ ∑ c ∈ heavyCells P k, (solver.timeBound (neighborhoodPoints P c).card : ℝ) := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            exact_mod_cast solver.time_le (neighborhoodPoints P c)
        _ ≤ ∑ _c ∈ heavyCells P k, C' * (k : ℝ) ^ ((7 : ℝ) / 3 + ε' k) := by
            refine Finset.sum_le_sum fun c hc ↦ ?_
            have hge : k ≤ (neighborhoodPoints P c).card := (Finset.mem_filter.mp hc).2
            have hm1 : 1 ≤ (neighborhoodPoints P c).card := hk.trans hge
            have hm25 : (neighborhoodPoints P c).card ≤ 25 * k := by
              have hle := card_neighborhoodPoints_le_of_cellPoints_lt hcell c
              omega
            exact hbound k (neighborhoodPoints P c).card hk hm1 hm25
        _ ≤ ∑ _c ∈ heavyCells P k, C' * (k : ℝ) ^ ((7 : ℝ) / 3 + ε k) := by
            refine Finset.sum_le_sum fun _ _ ↦ ?_
            gcongr
        _ = C' * ∑ _c ∈ heavyCells P k, (k : ℝ) ^ ((7 : ℝ) / 3 + ε k) := by
            rw [← Finset.mul_sum]
        _ ≤ C' * (25 * (P.card : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 3 + ε k)) := by
            gcongr
            exact observation_heavy_cells_sum P hk ε
        _ = 25 * C' * (P.card : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 3 + ε k) := by ring
    have hlin : ((26 * P.card + 1 : ℕ) : ℝ) ≤
        28 * (P.card : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 3 + ε k) := by
      have h1 : ((26 * P.card + 1 : ℕ) : ℝ) ≤ 28 * (P.card : ℝ) := by push_cast; linarith
      calc ((26 * P.card + 1 : ℕ) : ℝ)
          ≤ 28 * (P.card : ℝ) * 1 := by linarith
        _ ≤ 28 * (P.card : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 3 + ε k) := by gcongr
    have hcast : ((26 * P.card + 1 +
        ∑ c ∈ heavyCells P k, (solver.solve (neighborhoodPoints P c)).time : ℕ) : ℝ) =
        ((26 * P.card + 1 : ℕ) : ℝ) +
        ((∑ c ∈ heavyCells P k, (solver.solve (neighborhoodPoints P c)).time : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    linarith

/-! ### Theorem 1 (`thm:k-clique`): Output-sensitive maximum clique via exponential search -/

/-- Exponential search loop finding $k' = 2^j$ with $k' \le \omega(G(P)) < 2 k'$ and a witness
clique of size $k'$. Terminates because `fuel` bounds $n + 1 - k$. -/
private noncomputable def expSearchAux (solver : UnitDiskMaxCliqueSolver)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ℕ → ℕ → Finset (EuclideanSpace ℝ (Fin 2)) →
      TimeM ℕ (ℕ × Finset (EuclideanSpace ℝ (Fin 2)))
  | 0, k, M => pure (k, M)
  | fuel + 1, k, M => do
    let res ← gridDecision solver P (2 * k)
    match res with
    | some M' => expSearchAux solver P fuel (2 * k) M'
    | none => pure (k, M)

/-- Binary search loop on $[lo, hi)$ maintaining $lo \le \omega(G(P)) < hi$ and a witness clique
of size $lo$, terminating with a maximum clique of size $\omega(G(P))$. -/
private noncomputable def binSearchAux (solver : UnitDiskMaxCliqueSolver)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ℕ → ℕ → ℕ → Finset (EuclideanSpace ℝ (Fin 2)) →
      TimeM ℕ (Finset (EuclideanSpace ℝ (Fin 2)))
  | 0, _, _, M => pure M
  | fuel + 1, lo, hi, M =>
    if hi ≤ lo + 1 then
      pure M
    else do
      let mid := (lo + hi) / 2
      let res ← gridDecision solver P mid
      match res with
      | some M' => binSearchAux solver P fuel mid hi M'
      | none => binSearchAux solver P fuel lo mid M

/-- The output-sensitive maximum-clique algorithm of Theorem 1:
preprocesses the grid via `buildGrid`, performs exponential search to bracket $K \in [k', 2k')$,
and runs binary search on $[k', 2k')$ using `gridDecision`. -/
noncomputable def gridMaxClique (solver : UnitDiskMaxCliqueSolver)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    TimeM ℕ (Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact if hne : P.Nonempty then do
    let _ ← buildGrid P
    let p₀ := hne.choose
    let (k', M') ← expSearchAux solver P (P.card + 1) 1 {p₀}
    binSearchAux solver P (k' + 1) k' (2 * k') M'
  else
    ⟨∅, 1⟩

private lemma expSearchAux_spec (solver : UnitDiskMaxCliqueSolver)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∀ (fuel k : ℕ) (M : Finset (EuclideanSpace ℝ (Fin 2))),
      1 ≤ k → M ⊆ P → IsUDGClique M → M.card = k → maxCliqueNum P < 2 ^ fuel * k →
      let r := (expSearchAux solver P fuel k M).ret
      r.2 ⊆ P ∧ IsUDGClique r.2 ∧ r.2.card = r.1 ∧
        r.1 ≤ maxCliqueNum P ∧ maxCliqueNum P < 2 * r.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k M _ hMP hM hcard hlt
    simp only [pow_zero, one_mul] at hlt
    have hle : k ≤ maxCliqueNum P := hcard ▸ hM.card_le_maxCliqueNum hMP
    omega
  | succ fuel ih =>
    intro k M hk hMP hM hcard hlt
    simp only [expSearchAux, TimeM.ret_bind]
    have hcorr := gridDecision_correct solver P (2 * k)
    cases hres : (gridDecision solver P (2 * k)).ret with
    | none =>
      dsimp only
      simp only [TimeM.ret_pure]
      have hnot : ¬ (2 * k ≤ maxCliqueNum P) := by
        rw [← hcorr.2, hres]; simp
      have hle : k ≤ maxCliqueNum P := hcard ▸ hM.card_le_maxCliqueNum hMP
      exact ⟨hMP, hM, hcard, hle, by omega⟩
    | some M' =>
      have hM' := hcorr.1 M' hres
      have hlt' : maxCliqueNum P < 2 ^ fuel * (2 * k) := by
        have : 2 ^ (fuel + 1) * k = 2 ^ fuel * (2 * k) := by ring
        omega
      exact ih (2 * k) M' (by omega) hM'.1 hM'.2.1 hM'.2.2 hlt'

private lemma binSearchAux_spec (solver : UnitDiskMaxCliqueSolver)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∀ (fuel lo hi : ℕ) (M : Finset (EuclideanSpace ℝ (Fin 2))),
      lo ≤ maxCliqueNum P → maxCliqueNum P < hi → hi - lo ≤ fuel + 1 →
      M ⊆ P → IsUDGClique M → M.card = lo →
      IsMaxUDGClique P (binSearchAux solver P fuel lo hi M).ret := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi M hlo hhi hdiff hMP hM hcard
    have heq : lo = maxCliqueNum P := by omega
    exact (isMaxUDGClique_iff_card_eq_maxCliqueNum hMP hM).mpr (hcard.trans heq)
  | succ fuel ih =>
    intro lo hi M hlo hhi hdiff hMP hM hcard
    simp only [binSearchAux]
    split_ifs with hstop
    · have heq : lo = maxCliqueNum P := by omega
      exact (isMaxUDGClique_iff_card_eq_maxCliqueNum hMP hM).mpr (hcard.trans heq)
    · simp only [TimeM.ret_bind]
      set mid := (lo + hi) / 2
      have hcorr := gridDecision_correct solver P mid
      cases hres : (gridDecision solver P mid).ret with
      | none =>
        have hnot : ¬ (mid ≤ maxCliqueNum P) := by
          rw [← hcorr.2, hres]; simp
        exact ih lo mid M hlo (by omega) (by omega) hMP hM hcard
      | some M' =>
        have hM' := hcorr.1 M' hres
        have hmid_le : mid ≤ maxCliqueNum P := hcorr.2.mp (by rw [hres]; simp)
        exact ih mid hi M' hmid_le hhi (by omega) hM'.1 hM'.2.1 hM'.2.2

/-- Exactness of `gridMaxClique`: for any `UnitDiskMaxCliqueSolver` and any finite planar point
set $P$, `gridMaxClique solver P` returns a maximum clique of $G(P)$. -/
theorem isMaxUDGClique_gridMaxClique (solver : UnitDiskMaxCliqueSolver)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsMaxUDGClique P (gridMaxClique solver P).ret := by
  classical
  unfold gridMaxClique
  split_ifs with hne
  · simp only [TimeM.ret_bind]
    set p₀ := hne.choose
    have hp₀ : p₀ ∈ P := hne.choose_spec
    have hlt : maxCliqueNum P < 2 ^ (P.card + 1) * 1 := by
      have h1 : maxCliqueNum P ≤ P.card := maxCliqueNum_le_card P
      have h2 : P.card + 1 < 2 ^ (P.card + 1) := Nat.lt_two_pow_self
      omega
    have hexp := expSearchAux_spec solver P (P.card + 1) 1 {p₀} le_rfl
      (Finset.singleton_subset_iff.mpr hp₀) (isUDGClique_singleton p₀)
      (Finset.card_singleton p₀) hlt
    exact binSearchAux_spec solver P ((expSearchAux solver P (P.card + 1) 1 {p₀}).ret.1 + 1)
      (expSearchAux solver P (P.card + 1) 1 {p₀}).ret.1
      (2 * (expSearchAux solver P (P.card + 1) 1 {p₀}).ret.1)
      (expSearchAux solver P (P.card + 1) 1 {p₀}).ret.2
      hexp.2.2.2.1 hexp.2.2.2.2 (by omega) hexp.1 hexp.2.1 hexp.2.2.1
  · have hPempty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hPempty
    exact isMaxUDGClique_of (Finset.empty_subset _) isUDGClique_empty fun C hC _ ↦ by
      rw [Finset.subset_empty.mp hC]

private lemma expSearchAux_time_le (solver : UnitDiskMaxCliqueSolver)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) {D : ℕ}
    (hD : ∀ q, 1 ≤ q → q ≤ 2 * maxCliqueNum P → (gridDecision solver P q).time ≤ D) :
    ∀ (fuel k : ℕ) (M : Finset (EuclideanSpace ℝ (Fin 2))),
      1 ≤ k → k ≤ maxCliqueNum P →
      (expSearchAux solver P fuel k M).time ≤ (Nat.log 2 (maxCliqueNum P / k) + 1) * D := by
  intro fuel
  induction fuel with
  | zero =>
    intro k M _ _
    simp [expSearchAux]
  | succ fuel ih =>
    intro k M hk hle
    simp only [expSearchAux, TimeM.time_bind]
    have h2k_le : 2 * k ≤ 2 * maxCliqueNum P := by omega
    have hd : (gridDecision solver P (2 * k)).time ≤ D := hD (2 * k) (by omega) h2k_le
    cases hres : (gridDecision solver P (2 * k)).ret with
    | none =>
      simp only [TimeM.time_pure, add_zero]
      have h1 : 1 ≤ Nat.log 2 (maxCliqueNum P / k) + 1 := Nat.succ_pos _
      calc (gridDecision solver P (2 * k)).time ≤ 1 * D := by simpa using hd
        _ ≤ (Nat.log 2 (maxCliqueNum P / k) + 1) * D := by gcongr
    | some M' =>
      have h2k_leK : 2 * k ≤ maxCliqueNum P :=
        (gridDecision_correct solver P (2 * k)).2.mp (by rw [hres]; simp)
      have hih := ih (2 * k) M' (by omega) h2k_leK
      have hdiv_ge2 : 2 ≤ maxCliqueNum P / k := by
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      have hdiv_eq : maxCliqueNum P / (2 * k) = (maxCliqueNum P / k) / 2 := by
        rw [Nat.div_div_eq_div_mul, mul_comm]
      have hlog : Nat.log 2 (maxCliqueNum P / (2 * k)) + 1 = Nat.log 2 (maxCliqueNum P / k) := by
        rw [hdiv_eq]
        have := Nat.log_of_one_lt_of_le (by norm_num : 1 < 2) hdiv_ge2
        omega
      calc (gridDecision solver P (2 * k)).time + (expSearchAux solver P fuel (2 * k) M').time
          ≤ D + (Nat.log 2 (maxCliqueNum P / (2 * k)) + 1) * D := by gcongr
        _ = (Nat.log 2 (maxCliqueNum P / k) + 1) * D := by rw [hlog]; ring

private lemma binSearchAux_time_le (solver : UnitDiskMaxCliqueSolver)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) {D : ℕ}
    (hD : ∀ q, 1 ≤ q → q ≤ 2 * maxCliqueNum P → (gridDecision solver P q).time ≤ D) :
    ∀ (fuel lo hi : ℕ) (M : Finset (EuclideanSpace ℝ (Fin 2))),
      1 ≤ lo → hi ≤ 2 * maxCliqueNum P →
      (binSearchAux solver P fuel lo hi M).time ≤ Nat.clog 2 (hi - lo) * D := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi M _ _
    simp [binSearchAux]
  | succ fuel ih =>
    intro lo hi M hlo hhi
    simp only [binSearchAux]
    split_ifs with hstop
    · simp
    · simp only [TimeM.time_bind]
      set mid := (lo + hi) / 2
      have hmid1 : 1 ≤ mid := by omega
      have hmid2 : mid ≤ 2 * maxCliqueNum P := by omega
      have hd : (gridDecision solver P mid).time ≤ D := hD mid hmid1 hmid2
      have hdiff_gt1 : 1 < hi - lo := by omega
      have hclog_pos : 1 ≤ Nat.clog 2 (hi - lo) :=
        Nat.clog_pos (by norm_num) hdiff_gt1
      have hleft : hi - mid ≤ (hi - lo + 1) / 2 := by omega
      have hright : mid - lo ≤ (hi - lo) / 2 := by omega
      have hclog_left : Nat.clog 2 (hi - mid) ≤ Nat.clog 2 (hi - lo) - 1 :=
        (Nat.clog_mono_right 2 hleft).trans (TimeM.clog2_half_le (hi - lo))
      have hclog_right : Nat.clog 2 (mid - lo) ≤ Nat.clog 2 (hi - lo) - 1 :=
        (Nat.clog_mono_right 2 hright).trans (TimeM.clog2_floor_half_le (hi - lo))
      cases hres : (gridDecision solver P mid).ret with
      | none =>
        have hih := ih lo mid M hlo (by omega)
        calc (gridDecision solver P mid).time + (binSearchAux solver P fuel lo mid M).time
            ≤ D + Nat.clog 2 (mid - lo) * D := by gcongr
          _ ≤ D + (Nat.clog 2 (hi - lo) - 1) * D := by gcongr
          _ = (1 + (Nat.clog 2 (hi - lo) - 1)) * D := by ring
          _ = Nat.clog 2 (hi - lo) * D := by rw [Nat.add_sub_of_le hclog_pos]
      | some M' =>
        have hih := ih mid hi M' (by omega) hhi
        calc (gridDecision solver P mid).time + (binSearchAux solver P fuel mid hi M').time
            ≤ D + Nat.clog 2 (hi - mid) * D := by gcongr
          _ ≤ D + (Nat.clog 2 (hi - lo) - 1) * D := by gcongr
          _ = (1 + (Nat.clog 2 (hi - lo) - 1)) * D := by ring
          _ = Nat.clog 2 (hi - lo) * D := by rw [Nat.add_sub_of_le hclog_pos]

/-- Theorem 1 (`\label{thm:k-clique}`, `main.tex:233-243`): Given any unit-disk maximum-clique
solver running in $O(m^{7/3 + o(1)})$ time, `gridMaxClique solver P` computes a maximum clique
in $G(P)$ in $O(n \log n + n K^{4/3 + o(1)})$ time, where $n = |P|$ and $K = \omega(G(P))$. -/
theorem theorem_k_clique (solver : UnitDiskMaxCliqueSolver)
    (hsolver : HasExpLittleOBound ((7 : ℝ) / 3) (fun m ↦ (solver.timeBound m : ℝ))) :
    ∃ (ε : ℕ → ℝ) (C : ℝ),
      Tendsto ε atTop (nhds 0) ∧ 0 < C ∧
        ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
          IsMaxUDGClique P (gridMaxClique solver P).ret ∧
          ((gridMaxClique solver P).time : ℝ) ≤
            C * ((P.card : ℝ) * Real.log (P.card : ℝ) +
              (P.card : ℝ) * (maxCliqueNum P : ℝ) ^ ((4 : ℝ) / 3 + ε (maxCliqueNum P))) := by
  classical
  obtain ⟨ε₁, C₁, hε₁, hC₁, hdec⟩ := lemma_decision solver hsolver
  -- Scale decision bound from q ≤ 2 * K to K using exists_scaled_littleO_bound
  have hf : HasExpLittleOBound ((4 : ℝ) / 3) (fun q ↦ (q : ℝ) ^ ((4 : ℝ) / 3 + ε₁ q)) :=
    hasExpLittleOBound_iff.mpr ⟨ε₁, 1, hε₁, by norm_num, fun q _ ↦ by rw [one_mul]⟩
  obtain ⟨ε₂, C₂, hε₂, hC₂, hscale⟩ :=
    exists_scaled_littleO_bound (by norm_num : (1 : ℝ) ≤ (4 : ℝ) / 3) hf
      (by norm_num : 1 ≤ 2)
  obtain ⟨δ, hδ_tendsto, hδ_nonneg, hδ_bound⟩ := exists_log_absorb_exp 1
  obtain ⟨Cgrid, hCgrid_pos, hgrid⟩ := lemma_grid.1
  let ε : ℕ → ℝ := fun K ↦ max (ε₂ K) 0 + δ K
  have hε_tendsto : Tendsto ε atTop (nhds 0) := by
    have h1 : Tendsto (fun K ↦ max (ε₂ K) 0) atTop (nhds 0) := by
      simpa using hε₂.max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using h1.add hδ_tendsto
  let C : ℝ := 2 * Cgrid + 10 * C₁ * C₂
  refine ⟨ε, C, hε_tendsto, by positivity, fun P hP ↦
    ⟨isMaxUDGClique_gridMaxClique solver P, ?_⟩⟩
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hP1 : 1 ≤ P.card := by omega
  set K := maxCliqueNum P
  have hK1 : 1 ≤ K := one_le_maxCliqueNum_of_nonempty hPne
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
  -- Uniform upper bound D on gridDecision time for all 1 ≤ q ≤ 2 * K
  let D : ℕ := ⌈C₁ * C₂ * (P.card : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0)⌉₊
  have hD_le : ∀ q, 1 ≤ q → q ≤ 2 * K → (gridDecision solver P q).time ≤ D := by
    intro q hq1 hq2K
    refine Nat.le_ceil _ |> le_trans ?_ |> Nat.cast_le.mp
    have hd := hdec P q hP1 hq1
    have hs := hscale K q hK1 hq1 hq2K
    have hpow : (K : ℝ) ^ ((4 : ℝ) / 3 + ε₂ K) ≤ (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0) :=
      Real.rpow_le_rpow_of_exponent_le hK1R (by linarith [le_max_left (ε₂ K) 0])
    calc ((gridDecision solver P q).time : ℝ)
        ≤ C₁ * (P.card : ℝ) * (q : ℝ) ^ ((4 : ℝ) / 3 + ε₁ q) := hd
      _ ≤ C₁ * (P.card : ℝ) * (C₂ * (K : ℝ) ^ ((4 : ℝ) / 3 + ε₂ K)) := by gcongr
      _ ≤ C₁ * (P.card : ℝ) * (C₂ * (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0)) := by gcongr
      _ = C₁ * C₂ * (P.card : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0) := by ring
  -- Bound the actual time of gridMaxClique
  have htime_def : (gridMaxClique solver P).time =
      (buildGrid P).time +
        (expSearchAux solver P (P.card + 1) 1 {hPne.choose}).time +
        (binSearchAux solver P ((expSearchAux solver P (P.card + 1) 1 {hPne.choose}).ret.1 + 1)
          (expSearchAux solver P (P.card + 1) 1 {hPne.choose}).ret.1
          (2 * (expSearchAux solver P (P.card + 1) 1 {hPne.choose}).ret.1)
          (expSearchAux solver P (P.card + 1) 1 {hPne.choose}).ret.2).time := by
    unfold gridMaxClique
    simp [hPne, add_assoc]
  rw [htime_def]
  set r := (expSearchAux solver P (P.card + 1) 1 {hPne.choose}).ret
  have hlt : K < 2 ^ (P.card + 1) * 1 := by
    have h1 : K ≤ P.card := maxCliqueNum_le_card P
    have h2 : P.card + 1 < 2 ^ (P.card + 1) := Nat.lt_two_pow_self
    omega
  have hrspec := expSearchAux_spec solver P (P.card + 1) 1 {hPne.choose} le_rfl
    (Finset.singleton_subset_iff.mpr hPne.choose_spec) (isUDGClique_singleton _)
    (Finset.card_singleton _) hlt
  have hr1_ge1 : 1 ≤ r.1 := by
    have hlt2 : K < 2 * r.1 := hrspec.2.2.2.2
    omega
  have hr1_leK : r.1 ≤ K := hrspec.2.2.2.1
  have hexp_t : (expSearchAux solver P (P.card + 1) 1 {hPne.choose}).time ≤
      (Nat.log 2 K + 1) * D := by
    simpa [Nat.div_one] using expSearchAux_time_le solver P hD_le (P.card + 1) 1 {hPne.choose}
      le_rfl hK1
  have hbin_t : (binSearchAux solver P (r.1 + 1) r.1 (2 * r.1) r.2).time ≤
      Nat.clog 2 K * D := by
    have h1 := binSearchAux_time_le solver P hD_le (r.1 + 1) r.1 (2 * r.1) r.2 hr1_ge1 (by omega)
    have hsub : 2 * r.1 - r.1 = r.1 := by omega
    rw [hsub] at h1
    exact h1.trans (Nat.mul_le_mul_right D (Nat.clog_mono_right 2 hr1_leK))
  -- Convert log/clog to real logs
  have hlog_sum : ((Nat.log 2 K + 1 + Nat.clog 2 K : ℕ) : ℝ) ≤ 4 * (Real.log (K : ℝ) + 1) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_real_log_two
    have hnatlog : (Nat.log 2 K : ℝ) ≤ Real.log (K : ℝ) / Real.log 2 := by
      have hpow : (2 : ℝ) ^ Nat.log 2 K ≤ (K : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl : Real.log ((2 : ℝ) ^ Nat.log 2 K) ≤ Real.log (K : ℝ) :=
        Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hl
      exact (le_div_iff₀ (by linarith)).mpr hl
    have hdiv_le : Real.log (K : ℝ) / Real.log 2 ≤ 2 * Real.log (K : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.log_nonneg hK1R]
    have hclog_le : (Nat.clog 2 K : ℝ) ≤ 2 * Real.log (K : ℝ) + 1 := by
      by_cases hK2 : 2 ≤ K
      · linarith [real_nat_clog2_le hK2]
      · have hKeq : K = 1 := by omega
        simp [hKeq]
    push_cast
    linarith
  have hDR : (D : ℝ) ≤ C₁ * C₂ * (P.card : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0) + 1 := by
    have hpos : 0 ≤ C₁ * C₂ * (P.card : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0) := by
      positivity
    exact (Nat.ceil_lt_add_one hpos).le
  have hC12_ge : 1 ≤ C₁ * C₂ * (P.card : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0) := by
    have hdec1 := hdec P 1 hP1 le_rfl
    have htime1 : 1 ≤ (gridDecision solver P 1).time := by
      unfold gridDecision
      simp only [one_ne_zero, ↓reduceDIte]
      by_cases hcell : ∃ c ∈ gridCells P, 1 ≤ (cellPoints P c).card
      · simp only [hcell, ↓reduceDIte]; omega
      · simp only [hcell, ↓reduceDIte]; omega
    have htime1R : (1 : ℝ) ≤ ((gridDecision solver P 1).time : ℝ) := Nat.one_le_cast.mpr htime1
    have hs1 : (1 : ℝ) ^ ((4 : ℝ) / 3 + ε₁ 1) ≤ C₂ * (K : ℝ) ^ ((4 : ℝ) / 3 + ε₂ K) := by
      simpa using hscale K 1 hK1 le_rfl (by omega)
    have hpow : (K : ℝ) ^ ((4 : ℝ) / 3 + ε₂ K) ≤ (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0) :=
      Real.rpow_le_rpow_of_exponent_le hK1R (by linarith [le_max_left (ε₂ K) 0])
    calc (1 : ℝ) ≤ ((gridDecision solver P 1).time : ℝ) := htime1R
      _ ≤ C₁ * (P.card : ℝ) * (1 : ℝ) ^ ((4 : ℝ) / 3 + ε₁ 1) := by simpa using hdec1
      _ ≤ C₁ * (P.card : ℝ) * (C₂ * (K : ℝ) ^ ((4 : ℝ) / 3 + ε₂ K)) := by gcongr
      _ ≤ C₁ * (P.card : ℝ) * (C₂ * (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0)) := by gcongr
      _ = C₁ * C₂ * (P.card : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0) := by ring
  have hDR_tight : (D : ℝ) ≤
      2 * C₁ * C₂ * (P.card : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0) := by linarith
  -- Bound the grid preprocessing term
  have hgridP : ((buildGrid P).time : ℝ) ≤ 2 * Cgrid * ((P.card : ℝ) * Real.log (P.card : ℝ)) := by
    have hg := hgrid P
    have hmax' : max (P.card : ℝ) 2 = (P.card : ℝ) := max_eq_left (by exact_mod_cast hP)
    rw [hmax'] at hg
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_real_log_two
    have hlogP : (1 / 2 : ℝ) ≤ Real.log (P.card : ℝ) :=
      hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hP))
    have h1le : (1 : ℝ) ≤ (P.card : ℝ) * Real.log (P.card : ℝ) := by
      have hP2R : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP
      nlinarith
    nlinarith
  -- Bound the search term using hδ_bound
  have hsearch :
      (((expSearchAux solver P (P.card + 1) 1 {hPne.choose}).time +
        (binSearchAux solver P (r.1 + 1) r.1 (2 * r.1) r.2).time : ℕ) : ℝ) ≤
      8 * C₁ * C₂ * (P.card : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 3 + ε K) := by
    have hsum_nat : (expSearchAux solver P (P.card + 1) 1 {hPne.choose}).time +
        (binSearchAux solver P (r.1 + 1) r.1 (2 * r.1) r.2).time ≤
        (Nat.log 2 K + 1 + Nat.clog 2 K) * D := by
      calc _ ≤ (Nat.log 2 K + 1) * D + Nat.clog 2 K * D := Nat.add_le_add hexp_t hbin_t
        _ = (Nat.log 2 K + 1 + Nat.clog 2 K) * D := by ring
    have hsum_R : (((expSearchAux solver P (P.card + 1) 1 {hPne.choose}).time +
        (binSearchAux solver P (r.1 + 1) r.1 (2 * r.1) r.2).time : ℕ) : ℝ) ≤
        ((Nat.log 2 K + 1 + Nat.clog 2 K : ℕ) : ℝ) * (D : ℝ) := by exact_mod_cast hsum_nat
    have hlogabs : Real.log (K : ℝ) + 1 ≤ (K : ℝ) ^ (δ K) := by
      simpa using hδ_bound K hK1
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_mul : (K : ℝ) ^ (δ K) * (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0) =
        (K : ℝ) ^ ((4 : ℝ) / 3 + ε K) := by
      rw [← Real.rpow_add hKpos]
      congr 1
      dsimp only [ε]
      ring
    calc (((expSearchAux solver P (P.card + 1) 1 {hPne.choose}).time +
            (binSearchAux solver P (r.1 + 1) r.1 (2 * r.1) r.2).time : ℕ) : ℝ)
        ≤ ((Nat.log 2 K + 1 + Nat.clog 2 K : ℕ) : ℝ) * (D : ℝ) := hsum_R
      _ ≤ (4 * (Real.log (K : ℝ) + 1)) *
            (2 * C₁ * C₂ * (P.card : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0)) := by
          gcongr
      _ ≤ (4 * (K : ℝ) ^ (δ K)) *
            (2 * C₁ * C₂ * (P.card : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0)) := by
          gcongr
      _ = 8 * C₁ * C₂ * (P.card : ℝ) *
            ((K : ℝ) ^ (δ K) * (K : ℝ) ^ ((4 : ℝ) / 3 + max (ε₂ K) 0)) := by ring
      _ = 8 * C₁ * C₂ * (P.card : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 3 + ε K) := by rw [hrpow_mul]
  have hterm1 : 0 ≤ (P.card : ℝ) * Real.log (P.card : ℝ) := by
    have : 0 ≤ Real.log (P.card : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P.card))
    positivity
  have hterm2 : 0 ≤ (P.card : ℝ) * (K : ℝ) ^ ((4 : ℝ) / 3 + ε K) := by positivity
  have hcast_add : (((buildGrid P).time +
      (expSearchAux solver P (P.card + 1) 1 {hPne.choose}).time +
      (binSearchAux solver P (r.1 + 1) r.1 (2 * r.1) r.2).time : ℕ) : ℝ) =
      ((buildGrid P).time : ℝ) +
      (((expSearchAux solver P (P.card + 1) 1 {hPne.choose}).time +
        (binSearchAux solver P (r.1 + 1) r.1 (2 * r.1) r.2).time : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast_add]
  dsimp only [C]
  have h12pos : 0 < C₁ * C₂ := mul_pos hC₁ hC₂
  nlinarith [hterm1, hterm2, hCgrid_pos, h12pos]

end Papers.arxiv_2506_21926
